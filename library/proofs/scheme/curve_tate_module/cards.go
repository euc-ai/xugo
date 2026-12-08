package curve_tate_module

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/characteristic_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/formal_series"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/proofs/scheme/numerator_companion"
	"github.com/euc-ai/xugo/library/registry"
)

// FrobeniusTraceOnTateModule — Weil's trace theorem: the trace of the m-th power of the Frobenius on the Tate module of the classes of degree zero is q^m + 1 minus the number of points over the extension of degree m.
var FrobeniusTraceOnTateModule = frobeniusTraceOnTateModuleThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusTraceOnTateModule",
	Key:  "prop_d46200471f1944d9",
	Deps: []registry.EntryLike{
		GeometricPicZeroTateRank,
		tate_module.TateModuleOn,
	},
	Build: family.Card(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀l m:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"¬(l ∣ card(X.constants))",
			"0 < m",
		},
		Conclusion: "module_trace(adic_integer_ring(l), " +
			"    tate_module(«geometricPicZero», l), " +
			"    function_iterate(«frobeniusOnTate», m)) = " +
			"integer_map(adic_integer_ring(l), " +
			"    &card(X.constants) ^ m + " +
			"    1 - " +
			"    &curve_extension_count(field_ring(X.ambient), X.constants, X.chart0, X.chart1, X.overlap, m))",
	},
		"Weil's theorem. The known proofs leave the curve: on the Jacobian, the degree of an "+
			"endomorphism is its determinant on the Tate module, and the degree of 1 − φ^m is the "+
			"number of its fixed points, which with the class numbers of the levels and the Riemann "+
			"hypothesis determines the characteristic polynomial; or, on the product of the curve "+
			"with itself, the class of the diagonal decomposes and the trace is the intersection "+
			"number of the graph of the Frobenius with the diagonal. Neither a Jacobian nor a surface "+
			"is in the corpus. GeometricPicZeroTateRank gives the free module the trace is taken on."),
	Reading: "The counts of classes alone do not give this: they determine only the ℓ-adic " +
		"valuations of the determinants of 1 − φ^m, which do not change when the Frobenius is " +
		"replaced by its inverse, while the trace does. The Frobenius here is the arithmetic one, " +
		"acting by transport on classes of pairs; the trace is in the ℓ-adic integers and the " +
		"right side is the image of an integer. Transport by the Frobenius carries the ideal of a " +
		"point to the ideal of the point whose coordinates are raised to the q-th power, so on " +
		"classes of divisors it is the push-forward by the q-Frobenius of the curve, the Frobenius " +
		"endomorphism of the Jacobian on its points, and not its inverse, for which the trace " +
		"would be the right side divided by q^m. At m = 0 the left side is 2g and the right side 2.",
})}

// FrobeniusCharacteristicPolynomialTate — The reciprocal characteristic polynomial of the Frobenius on the Tate module is the numerator of the zeta function of the curve.
var FrobeniusCharacteristicPolynomialTate = frobeniusCharacteristicPolynomialTateThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusCharacteristicPolynomialTate",
	Key:  "prop_932974a3e36ffc9c",
	Deps: []registry.EntryLike{
		GeometricPicZeroTateRank,
		FrobeniusTraceOnTateModule,
		tate_module.TateModuleOn,
		geometric_curve.GeometricPicZeroGroup,
		characteristic_polynomial.ReciprocalPolynomialBasisFree,
		characteristic_polynomial.ReciprocalPolynomialTraces,
		numerator_companion.NumeratorIntegerCoefficients,
		numerator_companion.NumeratorCompanionTraces,
		adic_integers.AdicIntegerRing,
		formal_series.RecurrenceRingMap,
		formal_series.RecurrenceDeterminesCoefficients,
	},
	Build: family.Card(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀l:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"¬(l ∣ card(X.constants))",
		},
		Conclusion: "module_reciprocal_polynomial(adic_integer_ring(l), " +
			"    tate_module(«geometricPicZero», l), " +
			"    «frobeniusOnTate») = " +
			"(λn:num. integer_map(adic_integer_ring(l), «integerNumerator»(n)))",
	},
		"In a basis of the Tate module (GeometricPicZeroTateRank) the polynomial is that of the "+
			"matrix of the Frobenius, and the traces of its iterates are the traces of the powers of "+
			"that matrix (ReciprocalPolynomialBasisFree), so by ReciprocalPolynomialTraces it satisfies "+
			"the recurrence with the negated traces. The numerator is the polynomial of its companion "+
			"matrix, whose traces are q^m + 1 − N(m) (NumeratorCompanionTraces), so its image in the "+
			"ℓ-adic integers satisfies the recurrence with the images of those numbers "+
			"(RecurrenceRingMap along the integers' embedding). FrobeniusTraceOnTateModule says the two "+
			"recurrences are one, and over an integral domain of characteristic zero (AdicIntegerRing) "+
			"a recurrence determines its coefficients (RecurrenceDeterminesCoefficients)."),
	Reading: "The equality is of polynomials over the ℓ-adic integers, coefficient by " +
		"coefficient; the multiplicities of repeated roots are determined with it. It " +
		"stands on Weil's trace theorem and on nothing else that is not proved by counting.",
})}
