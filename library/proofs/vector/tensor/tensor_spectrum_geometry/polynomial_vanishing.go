package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_roots"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// PolynomialVanishingOffPointIsZero — a polynomial over an infinite integral domain that vanishes at
// every point but one is the zero polynomial: every point other than the exceptional one is a root, and
// a nonzero polynomial has only finitely many roots, which would leave the domain finite.
var PolynomialVanishingOffPointIsZero = polynomialVanishingOffPointIsZeroThm{family.Add(registry.ProofEntry{
	Name: "PolynomialVanishingOffPointIsZero",
	Key:  "prop_82f8e3254a5cd11",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). ∀p:(num → A). ∀c:A.",
		Hypotheses: []string{
			"infinite(R.carrier)",
			"polynomial_over(R.carrier, p)",
			"∀t:A. t ∈ R.carrier ∧ t ≠ c ⇒ polynomial_eval(p, t) = R.zero",
		},
		Conclusion: "p = vec_zero",
	}, func(
		a *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		p *Arrow[Nat, A],
		c *Expr[A],
		infiniteCarrier, over, vanishes Fact,
	) {
		roots := a.TermAs[Set[A]]("polynomial_roots(R.carrier, p)")
		covered := a.Have(
			"every point of R other than c is a root of p",
			"R.carrier ⊆ insert(c, polynomial_roots(R.carrier, p))",
			BySets(vanishes, polynomial_roots.PolynomialRootsDef))
		a.Show(
			"a nonzero p has finitely many roots, and they would cover R up to one point",
			By(
				covered,
				infiniteCarrier,
				over,
				polynomial_roots.RootBound.Read(R).At(p),
				finite_set.InfiniteDef,
				finite_set.FiniteInsert.At(c, roots),
				finite_set.FiniteSubset.At(
					a.TermAs[Set[A]]("R.carrier"),
					a.TermAs[Set[A]]("insert(c, polynomial_roots(R.carrier, p))"))))
	}),
})}
