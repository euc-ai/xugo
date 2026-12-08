// The connecting map of a short exact sequence read through the members of
// a class: a quotient cocycle lifts to a cochain whose coboundary pulls back
// to a cocycle lying in the connecting class.

package cohomology_long_exact

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/registry"
)

// CoconnectingRepresentative — a cocycle of the quotient complex has a lift
// to the middle complex whose coboundary is the image of a cocycle of the
// subcomplex, and that cocycle lies in the connecting class of the cocycle's
// class.
var CoconnectingRepresentative = coconnectingRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "CoconnectingRepresentative",
	Key:  "prop_fa793c5b7e2521b",
	Build: ShortExactCochainComplexes.Law(Statement{
		Binders:    "∀n:num. ∀z:D.",
		Hypotheses: []string{"z ∈ cocycles(Q'', n)"},
		Conclusion: "∃u:C. ∃w:B. " +
			"    u ∈ Q.terms(n) ∧ " +
			"    p(n)(u) = z ∧ " +
			"    w ∈ cocycles(Q', n + 1) ∧ " +
			"    i(n + 1)(w) = Q.d(n)(u) ∧ " +
			"    «connecting» ∈ cohomology(Q', n + 1) ∧ " +
			"    w ∈ «connecting»",
		Abbrev: Abbrev{{
			Name: "connecting",
			Text: "coconnecting_hom(Q', Q, i, p, n, left_coset(Q''.add, z, coboundaries(Q'', n)))",
		}},
	}, func(
		a *Argument,
		S ShortExactCochainComplexesFact[on.R],
		n *Expr[Nat],
		z *Expr[D],
		cocycle Fact,
	) {
		sub := Read(ShortExactCochainSubComplex, S)
		next := a.TermAs[Nat]("n + 1")
		u, w, lift := a.Obtain2As[C, B](
			"lift z and pull the coboundary of the lift back to the subcomplex",
			"∃u:C. ∃w:B. "+
				"    u ∈ Q.terms(n) ∧ "+
				"    p(n)(u) = z ∧ "+
				"    w ∈ Q'.terms(n + 1) ∧ "+
				"    i(n + 1)(w) = Q.d(n)(u) ∧ "+
				"    w ∈ cocycles(Q', n + 1)",
			By(cocycle, CocycleLiftPullback.Read(S).At(n, z)))
		connecting := a.Have(
			"the connecting map takes the class of z to the class of w",
			"«connecting» = left_coset(Q'.add, w, coboundaries(Q', n + 1))",
			By(lift, CoconnectingHomCoset.Read(S).At(n, z, u, w)))
		a.Take(u)
		a.Take(w)
		a.Show(
			"w lies in its own class",
			By(lift, connecting, Read(cochain_complex.CocycleOwnClass, sub).At(next, w)))
	}),
})}
