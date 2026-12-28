package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/registry"
)

// UltraBelowRightOfEqual — replacing an upper bound by another representative
// of its ultrafilter class preserves the comparison. Split the tolerance
// between the bound and the change of representative.
var UltraBelowRightOfEqual = ultraBelowRightOfEqualThm{family.Add(registry.ProofEntry{
	Name: "UltraBelowRightOfEqual",
	Key:  "prop_2d018f7acf291895",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). ∀A B C:(D → real).",
		Hypotheses: []string{
			"ultra_on(U)",
			"ultra_below(U, A, B)",
			"ultra_equal(U, C, B)",
		},
		Conclusion: "ultra_below(U, A, C)",
	}, func(a *Argument, U *Expr[Set[Set[D]]], A, B, C *Arrow[D, Real], proper, bound, equal Fact) {
		a.Do(Simp(Fwd(UltraBelowDef)))
		a.FixAs[Real]("e")
		positive := a.Assume()
		half := a.TermAs[Real]("e / &2")
		filter := a.Conjuncts(
			a.Unfolded(proper, ultrafilter.UltraOnDef),
			"The empty set is small",
			"Intersections of large sets are large",
			"Supersets of large sets are large",
			"The filter decides each set")
		estimates := a.Have(
			"Each estimate holds on a large set at half the tolerance",
			"{i:D | A(i) < B(i) + e / &2} ∈ U ∧ {i:D | |C(i) - B(i)| < e / &2} ∈ U",
			ByArith(
				positive,
				a.Unfolded(bound, UltraBelowDef).At(half),
				a.Unfolded(equal, UltraEqualDef).At(half)))
		combine := a.Have(
			"The absolute error bounds the increase from C to B",
			"∀i:D. A(i) < B(i) + e / &2 ∧ |C(i) - B(i)| < e / &2 ⇒ A(i) < C(i) + e",
			ByArith())
		inside := a.Have(
			"The comparison with C holds on the intersection",
			"{i:D | A(i) < B(i) + e / &2} ∩ {i:D | |C(i) - B(i)| < e / &2} ⊆ {i:D | A(i) < C(i) + e}",
			BySets(combine))
		a.Show(
			"The comparison set contains a large set",
			By(filter[1], filter[2], estimates, inside))
	}),
})}
