package emit

import (
	"strings"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/prover/proof"
)

func TestEmit_SimpFusionRecoversGroundRuleSource(t *testing.T) {
	fx := newStatedFixture()
	x := ext.Var("a", core.TypeA())
	grounded := prop.WrapProp(fx.stated).ConclForAllInst(x).AsProp()
	left, right, _ := ext.MatchesEQ(grounded.Conclusion())
	pred := ext.Var("P", core.MakeFun(core.TypeA(), core.TypeBool()))
	goal := prop.MakeProp(pred.Apply(x), pred.Apply(left))
	residual := prop.MakeProp(pred.Apply(x), pred.Apply(right))

	pb := ext.NewPoolBuilder()
	rewrite := &proof.StepProto{
		Goal: pb.PropRef(goal),
		Step: &proof.StepProto_SimpWith{SimpWith: &proof.SimpWithProto{
			AtHyp: 1,
			Rules: []*ext.HolPropProto{pb.PropRef(grounded)},
		}},
	}
	closeRule := &proof.StepProto{Goal: pb.PropRef(grounded), Step: &proof.StepProto_TypeInst{TypeInst: pb.PropRef(fx.stated)}}
	continueProof := &proof.StepProto{Goal: pb.PropRef(residual)}
	differentResidual := &proof.StepProto{Goal: pb.PropRef(goal)}
	env := makeTestEnv(t)
	e, err := newEmitter(env.ProofService.LoadConstMeta, EmitOptions{
		Family: emitTestFamily,
		ResolveExternalLeaf: func(key core.PropKey) (ExternalLeaf, bool) {
			if key != fx.stated.AlphaKey() {
				return ExternalLeaf{}, false
			}
			return ExternalLeaf{Key: key, Kind: LeafLibraryThm, ThmName: "LAW", Stated: fx.stated}, true
		},
	}, nil, nil)
	if err != nil {
		t.Fatal(err)
	}
	e.reader = ext.NewPoolReader(pb.Pool(), env.ProofService.LoadConstMeta)
	e.hypHandleByUse = map[_HypUse]string{{step: rewrite}: "hyp"}
	byRule := &proof.StepProto{
		Goal: closeRule.Goal,
		Step: &proof.StepProto_By{By: &proof.ByProto{Premises: []*proof.ByPremiseProto{
			{Install: closeRule.GetTypeInst()},
		}}},
	}
	for _, ruleProof := range []*proof.StepProto{closeRule, byRule} {
		matched := &msNode{step: rewrite, children: []*msNode{{step: ruleProof}, {step: continueProof}}}
		got, rest, ok := e.trySimpFusion(matched)
		if !ok || got != `hyp.Simp(Fwd("LAW"))` || len(rest) != 1 || rest[0].step != continueProof {
			t.Fatalf("grounded rule fusion from %T = %q, %d children, ok=%v", ruleProof.Step, got, len(rest), ok)
		}
	}
	mismatched := &msNode{step: rewrite, children: []*msNode{{step: closeRule}, {step: differentResidual}}}
	if got, _, ok := e.trySimpFusion(mismatched); ok {
		t.Fatalf("changed residual accepted a different rewrite: %s", got)
	}
	if got := e.emitMiniStep(rewrite); !strings.HasPrefix(got, "ctx.SimpWithAt(hyp, []Prop{") {
		t.Fatalf("unfused at-hypothesis rule lost its explicit proof obligation: %s", got)
	}
}
