// cards.go — the Riemann hypothesis read on the Tate module, stated ahead of its
// proof.

package weil_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_tate_module"
	"github.com/euc-ai/xugo/library/proofs/scheme/numerator_companion"
	"github.com/euc-ai/xugo/library/registry"
)

// FrobeniusEigenvalueModulus — The Frobenius on the Tate module has the characteristic polynomial of an integer polynomial whose complex reciprocal roots have modulus the square root of q.
var FrobeniusEigenvalueModulus = frobeniusEigenvalueModulusThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusEigenvalueModulus",
	Key:  "prop_f998cf97c39de68a",
	Deps: []registry.EntryLike{
		curve_tate_module.FrobeniusCharacteristicPolynomialTate,
		numerator_companion.NumeratorIntegerCoefficients,
		RiemannHypothesisGeneralCurves,
	},
	Build: family.Card(Statement{
		Abbrev: Abbrev{
			// The Frobenius on the Tate module, and the integer zeta numerator.
			{Name: "frobeniusOnTate", Text: "tate_module_map(«frobeniusOnClasses»)"},
			{Name: "integerNumerator", Text: "curve_integer_numerator(«functionRing», " +
				"    X.constants, " +
				"    X.chart0, " +
				"    X.chart1, " +
				"    X.overlap)"},
		},
		Binders: "∀X:geometric_curve_on(A). ∀l:num. ∀a:(num → complex).",
		Hypotheses: []string{
			"nat_prime(l)",
			"¬(l ∣ card(X.constants))",
			"curve_reciprocal_roots(restrict_ring(field_ring(X.ambient), X.functions), " +
				"    X.constants, " +
				"    X.chart0, " +
				"    X.chart1, " +
				"    X.overlap, " +
				"    a)",
		},
		Conclusion: "module_reciprocal_polynomial(adic_integer_ring(l), " +
			"    tate_module(«geometricPicZero», l), " +
			"    «frobeniusOnTate») = " +
			"(λn:num. integer_map(adic_integer_ring(l), «integerNumerator»(n))) ∧ " +
			"(λn:num. &real_of_int(«integerNumerator»(n))) = reciprocal_product(2 * «genus», a) ∧ " +
			"(∀i:num. i < 2 * «genus» ⇒ |a(i)| = real_sqrt(&card(X.constants)))",
	},
		"The first conjunct is FrobeniusCharacteristicPolynomialTate. The integer "+
			"numerator read in the reals is the numerator (NumeratorIntegerCoefficients), "+
			"which read in the complex numbers is the product over the reciprocal roots by "+
			"the hypothesis on a, and those have modulus √q by RiemannHypothesisGeneralCurves."),
	Reading: "The eigenvalues are ℓ-adic and the modulus is complex; what compares them " +
		"is the integer polynomial both are roots of. The sequence a lists the reciprocal " +
		"roots of the numerator with multiplicity, the first 2g of its terms being read.",
})}
