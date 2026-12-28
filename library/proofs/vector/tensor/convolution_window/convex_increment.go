package convolution_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// ConvexIncrementNoRise compares the costs at unit and zero energy. A
// uniform bound on the increase along the ray and the chord inequalities
// at one suffice, even when the costs themselves diverge along the filter.
var ConvexIncrementNoRise = convexIncrementNoRiseThm{family.Add(registry.ProofEntry{
	Name: "ConvexIncrementNoRise",
	Key:  "prop_b549ff09462c4918",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). ∀F:(real → D → real). ∀B:real.",
		Hypotheses: []string{
			"ultra_on(U)",
			"∀t:real. &1 ≤ t ⇒ ultra_below(U, F(t), λi:D. F(&0, i) + B)",
			"∀a:real. &0 < a ∧ a ≤ &1 ⇒ ultra_below(U, F(&1), λi:D. (&1 - a) * F(&0, i) + a * F(&1 / a, i))",
		},
		Conclusion: "ultra_below(U, F(&1), F(&0))",
	}, Opening(Unfold(probe_limit.UltraBelowDef), func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		F *Arrow[Real, Fun[D, Real]],
		B *Expr[Real],
		filter, bound, chords Fact,
	) {
		e := arg.FixAs[Real]("e")
		positive := arg.Assume()
		a, weight := arg.LetAs[Real]("a", "e / (&2 * (|B| + e))")
		scale := arg.Have(
			"Weight the distant endpoint so that its excess uses at most half the tolerance",
			"&0 < a ∧ a ≤ &1 ∧ &1 ≤ &1 / a ∧ a * (B + e) ≤ e / &2",
			ByArith(weight, positive))
		far := arg.Have(
			"The distant cost exceeds the initial one by at most B up to error e",
			"{i:D | F(&1 / a, i) < F(&0, i) + B + e} ∈ U",
			By(bound.At(arg.TermAs[Real]("&1 / a"), e), positive, scale))
		chord := arg.Have(
			"Allow the other half of the tolerance in the chord inequality",
			"{i:D | F(&1, i) < (&1 - a) * F(&0, i) + a * F(&1 / a, i) + e / &2} ∈ U",
			ByArith(chords.At(a, arg.TermAs[Real]("e / &2")), positive, scale))
		estimate := arg.Have(
			"Substitute the bound at the distant endpoint into the chord",
			Statement{Binders: "∀i:D.", Hypotheses: []string{
				"F(&1, i) < (&1 - a) * F(&0, i) + a * F(&1 / a, i) + e / &2",
				"F(&1 / a, i) < F(&0, i) + B + e",
			}, Conclusion: "F(&1, i) < F(&0, i) + e"},
			ByArith(scale))
		within := arg.Have(
			"The two large sets meet inside the desired comparison set",
			"{i:D | F(&1, i) < (&1 - a) * F(&0, i) + a * F(&1 / a, i) + e / &2} ∩ "+
				"{i:D | F(&1 / a, i) < F(&0, i) + B + e} ⊆ "+
				"{i:D | F(&1, i) < F(&0, i) + e}",
			BySets(estimate))
		arg.Show(
			"The comparison therefore holds on a large set",
			By(filter, chord, far, within, ultrafilter.UltraOnDef.At(U)))
	})),
})}
