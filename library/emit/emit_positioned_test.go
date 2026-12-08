package emit

import (
	"os/exec"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/prover/proof"
	"google.golang.org/protobuf/types/known/emptypb"
)

func TestEmitClearUsesHypothesisContent(t *testing.T) {
	env := makeTestEnv(t)
	p := ext.Var("p", core.TypeBool()).Core()
	q := ext.Var("q", core.TypeBool()).Core()
	withBoth := prop.MakeProp(p, q)
	withP := prop.MakeProp(p)
	pool := ext.NewPoolBuilder()
	steps := []*proof.StepProto{
		{
			Goal:     pool.PropRef(withBoth),
			SubGoals: []*ext.HolPropProto{pool.PropRef(withP)},
			Step:     &proof.StepProto_ClearHyps{ClearHyps: &proof.ClearHypsProto{HypIndices: []int32{0}}},
		},
		{
			Goal: pool.PropRef(withP),
			Step: &proof.StepProto_TrivialSimplify{TrivialSimplify: &emptypb.Empty{}},
		},
	}
	const pkg = "contentclearemit"
	out := emitMember(t, env, EmitOptions{Family: "tmp/" + pkg, FuncName: "Build_ContentClear"}, detailed(pool, steps...))
	if strings.Contains(out.Source, "ClearHyps(") || !strings.Contains(out.Source, "Clear(ResidentHyp(ctx.MakePropText(\"q\"))") {
		t.Fatalf("the dropped hypothesis is not addressed by its proposition:\n%s", out.Source)
	}
	if goBin, err := exec.LookPath("go"); err == nil {
		vetMember(t, goBin, pkg, out.Source)
	}
}

func TestEmitGivenDoesNotReuseDroppedHypothesis(t *testing.T) {
	env := makeTestEnv(t)
	x := ext.Var("x", core.TypeA())
	y := ext.Var("y", core.TypeA())
	f := ext.Var("f", core.MakeFun(core.TypeA(), core.TypeA()))
	predicate := ext.Var("P", core.MakeFun(core.TypeA(), core.TypeBool()))
	equality := x.Eq(f.Apply(y)).Core()
	goal := prop.MakeProp(predicate.Apply(x).Core())
	yes := prop.MakeProp(goal.Conclusion(), equality)
	no := prop.MakeProp(goal.Conclusion(), ext.Not(equality))
	claim := prop.MakeProp(equality)
	rewritten := prop.MakeProp(predicate.Apply(f.Apply(y).Core()).Core(), equality)
	pool := ext.NewPoolBuilder()
	steps := []*proof.StepProto{
		{
			Goal:     pool.PropRef(goal),
			SubGoals: []*ext.HolPropProto{pool.PropRef(yes), pool.PropRef(no)},
			Step:     &proof.StepProto_ByCase{ByCase: pool.TermRef(equality)},
		},
		{
			Goal:     pool.PropRef(yes),
			SubGoals: []*ext.HolPropProto{pool.PropRef(goal)},
			Step:     &proof.StepProto_ClearHyps{ClearHyps: &proof.ClearHypsProto{HypIndices: []int32{0}}},
		},
		{
			Goal:     pool.PropRef(goal),
			SubGoals: []*ext.HolPropProto{pool.PropRef(claim), pool.PropRef(yes)},
			Step:     &proof.StepProto_Assert{Assert: pool.PropRef(claim)},
		},
		{Goal: pool.PropRef(claim), Step: &proof.StepProto_CnfRefute{}},
		{
			Goal:     pool.PropRef(yes),
			SubGoals: []*ext.HolPropProto{pool.PropRef(rewritten)},
			Step:     &proof.StepProto_Rw{Rw: &proof.RwProto{HypIndex: 0}},
		},
		{Goal: pool.PropRef(rewritten), Step: &proof.StepProto_CnfRefute{}},
		{Goal: pool.PropRef(no), Step: &proof.StepProto_CnfRefute{}},
	}
	out := emitMember(t, env, EmitOptions{
		Family:   "tmp/reintroducedhyp",
		FuncName: "Build_ReintroducedHyp",
	}, detailed(pool, steps...)).Source
	clear := strings.Index(out, "Clear(")
	assertion := strings.Index(out, "AssertStep(")
	given := strings.Index(out, "Given(func(")
	if clear < 0 || assertion <= clear || given <= assertion || !strings.Contains(out, "h.Rw()") {
		t.Fatalf("the rewrite must use the handle introduced by the new assertion:\n%s", out)
	}
}
