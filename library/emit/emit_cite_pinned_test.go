package emit

import (
	"strings"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/prover/proof"
)

// TestEmit_WitnessedCitePinsTheLettersItsWitnessesLeave: a cite of a
// named theorem fused with its grounding names the theorem bare where
// the witnesses' types fix every type letter of its statement — the
// verb infers the instance from them — and pins the recorded instance
// where they leave one loose: grounded at its first binder alone,
// `∀x:A. ∀y:B. R(x, y)` has B fixed by nothing the cite is handed.
func TestEmit_WitnessedCitePinsTheLettersItsWitnessesLeave(t *testing.T) {
	a, b := core.TypeA(), core.MakeVarType("B")
	x, y := ext.Var("x", a), ext.Var("y", b)
	c, d := ext.Var("c", a), ext.Var("d", b)
	R := ext.WrapTerm(ext.Var("R", core.MakeFun(a, core.MakeFun(b, core.TypeBool()))))
	G := ext.Var("G", core.TypeBool())
	stated := prop.MakeProp(ext.ForAll(x, y)(R.Apply(x, y)).Core())

	for _, tc := range []struct {
		name      string
		witnesses []core.Term
		instance  core.Term
		want      string
	}{
		{"every letter fixed", []core.Term{c.Core(), d.Core()}, R.Apply(c, d).Core(), `Cite("TWO_LETTERS", c, d),`},
		{"a letter left loose", []core.Term{c.Core()}, ext.ForAll(y)(R.Apply(c, y)).Core(),
			`Cite(ctx.AtTypes(ctx.Dep("TWO_LETTERS"), MakeVarType("A"), MakeVarType("B")), c),`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			env := makeTestEnv(t)
			goal := prop.MakeProp(G.Core())
			installed := prop.MakeProp(G.Core(), stated.Conclusion())
			ground := prop.MakeProp(G.Core(), tc.instance)
			pb := ext.NewPoolBuilder()
			refs := make([]uint32, len(tc.witnesses))
			for i, w := range tc.witnesses {
				refs[i] = pb.TermRef(w)
			}
			steps := []*proof.StepProto{
				{
					Goal:     pb.PropRef(goal),
					SubGoals: []*ext.HolPropProto{pb.PropRef(stated), pb.PropRef(installed)},
					Step:     &proof.StepProto_LemmaPreserve{LemmaPreserve: pb.PropRef(stated)},
				},
				{Goal: pb.PropRef(stated), Step: &proof.StepProto_KnownThm{KnownThm: &proof.KnownThmProto{StrongerGoal: pb.PropRef(stated)}}},
				{
					Goal:     pb.PropRef(installed),
					SubGoals: []*ext.HolPropProto{pb.PropRef(ground)},
					Step: &proof.StepProto_Specialize{Specialize: &proof.SpecializeProto{
						Hyps: []*proof.SpecializeProto_Hyp{{HypIndex: 0, Witnesses: refs}},
					}},
				},
				{Goal: pb.PropRef(ground), Step: &proof.StepProto_TrivialSimplify{}},
			}
			normalized, _ := proof.Normalize(stated)
			resolve := func(key core.PropKey) (ExternalLeaf, bool) {
				if key == stated.AlphaKey() || key == normalized.AlphaKey() {
					return ExternalLeaf{Key: key, Kind: LeafLibraryThm, ThmName: "TWO_LETTERS", Stated: stated}, true
				}
				return ExternalLeaf{}, false
			}
			src := emitMember(t, env, EmitOptions{FuncName: "BuildPinned", ResolveExternalLeaf: resolve}, detailed(pb, steps...)).Source
			if !strings.Contains(unspaced(src), unspaced(tc.want)) {
				t.Errorf("the cite does not read %s\n--- source: ---\n%s", tc.want, src)
			}
		})
	}
}
