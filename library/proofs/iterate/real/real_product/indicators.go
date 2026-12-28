// indicators.go — the product of the indicators of a
// property over a finite set is the indicator that the property holds on the
// whole set.

package real_product

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// ProductOfIndicators — over a finite set the product of the indicators of P is
// 1 when P holds at every point of the set and 0 otherwise: every factor is 1
// in the first case, and a point where P fails contributes the factor 0 in
// the second.
var ProductOfIndicators = productOfIndicatorsThm{family.Add(registry.ProofEntry{
	Name: "ProductOfIndicators",
	Key:  "prop_ab68272b2ee4a464",
	Build: family.Theorem(Statement{
		Binders:    "∀s:set(A). ∀P:(A → bool).",
		Hypotheses: []string{"finite(s)"},
		Conclusion: "Π_{x∈s} COND(P(x), &1, &0) = COND(∀x:A. x ∈ s ⇒ P(x), &1, &0)",
	}, func(a *Argument, s *Expr[Set[A]], P *Arrow[A, Bool], finite Fact) {
		indicator := a.TermAs[Fun[A, Real]]("λx:A. COND(P(x), &1, &0)")
		a.Cases(a.TermAs[Bool]("∀x:A. x ∈ s ⇒ P(x)"))
		a.When(
			"where P holds on all of s",
			func(b *Argument, everywhere Fact) {
				b.Show(
					"every factor is 1, and so is the product",
					By(everywhere, EqOne.At(s, indicator)))
			})
		a.Otherwise(
			"where P fails somewhere on s",
			func(b *Argument, somewhere Fact) {
				j, fails := b.ObtainAs[A](
					"a point of s where P fails",
					"∃j:A. j ∈ s ∧ ¬P(j)",
					By(somewhere))
				b.Show(
					"its factor is 0, and so is the product",
					By(finite, somewhere, fails, ProductZero.At(s, indicator, j)))
			})
	}),
})}
