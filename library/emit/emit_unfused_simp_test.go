package emit

import (
	"os/exec"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/prover/proof"
)

func TestEmitUnfusedSimpDoesNotBindRuleHandle(t *testing.T) {
	env := makeTestEnv(t)
	p := ext.Var("p", core.TypeBool())
	q := ext.Var("q", core.TypeBool())
	r := ext.Var("r", core.TypeBool())
	equality, conjunction := p.Eq(q).Core(), p.And(r).Core()
	given := p.Eq(q).And(p.And(r)).Core()
	goal := core.MakeProp(q.Core(), given)
	withEquation := core.MakeProp(q.Core(), given, equality)
	withRules := core.MakeProp(q.Core(), given, equality, conjunction)
	afterSimp := core.MakeProp(q.Core(), given, equality, r.And(q).Core())
	// The ground commutation has no entry to cite. Its explicit proof is
	// kept beside the residual of the recorded simp-at action.
	commute := core.MakeProp(q.And(r).Eq(r.And(q)).Core())
	var at int32
	for i, hyp := range withRules.Hyps() {
		if hyp.AlphaEquals(conjunction) {
			at = int32(i + 1)
		}
	}
	pool := ext.NewPoolBuilder()
	assert := func(from, claim, next core.Prop) *proof.StepProto {
		return &proof.StepProto{Goal: pool.PropRef(from), SubGoals: []*ext.HolPropProto{pool.PropRef(claim), pool.PropRef(next)},
			Step: &proof.StepProto_Assert{Assert: pool.PropRef(core.MakeProp(claim.Conclusion()))}}
	}
	close := func(goal core.Prop) *proof.StepProto {
		return &proof.StepProto{Goal: pool.PropRef(goal), Step: &proof.StepProto_CnfRefute{}}
	}
	equationClaim := core.MakeProp(equality, given)
	conjunctionClaim := core.MakeProp(conjunction, given, equality)
	steps := []*proof.StepProto{
		assert(goal, equationClaim, withEquation), close(equationClaim),
		assert(withEquation, conjunctionClaim, withRules), close(conjunctionClaim),
		{Goal: pool.PropRef(withRules), SubGoals: []*ext.HolPropProto{pool.PropRef(commute), pool.PropRef(afterSimp)},
			Step: &proof.StepProto_SimpWith{SimpWith: &proof.SimpWithProto{
				AtHyp: at, Rules: []*ext.HolPropProto{pool.PropRef(core.Assume(equality)), pool.PropRef(commute)},
			}}},
		close(commute), close(afterSimp),
	}
	const pkg = "unfusedsimprules"
	out := emitMember(t, env, EmitOptions{Family: "tmp/" + pkg, FuncName: "Build_UnfusedSimpRules"}, detailed(pool, steps...))
	if !strings.Contains(out.Source, "ctx.SimpWithAt(") || strings.Contains(unspaced(out.Source), `:=a.Have("p⇔q"`) {
		t.Fatalf("the resident rule is transported by its recorded proposition:\n%s", out.Source)
	}
	if goBin, err := exec.LookPath("go"); err == nil {
		vetMember(t, goBin, pkg, out.Source)
	}
}
