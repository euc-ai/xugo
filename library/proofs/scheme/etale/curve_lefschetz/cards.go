package curve_lefschetz

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_tate_module"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_cohomology"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_first_cohomology"
	"github.com/euc-ai/xugo/library/registry"
)

// FrobeniusCharacteristicPolynomial — The reciprocal characteristic polynomial of the Frobenius on the first ℓ-adic cohomology of the geometric curve is the numerator of the zeta function of the curve.
var FrobeniusCharacteristicPolynomial = frobeniusCharacteristicPolynomialThm{family.Add(registry.ProofEntry{
	Name: "FrobeniusCharacteristicPolynomial",
	Key:  "prop_4cd37d99e595e78b",
	Deps: []registry.EntryLike{
		curve_etale_first_cohomology.CurveAdicFirstCohomology,
		curve_tate_module.FrobeniusCharacteristicPolynomialTate,
	},
	Build: family.Card(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀l:num. ∀p:permutation(A).",
		Hypotheses: []string{
			"nat_prime(l)",
			"¬(l ∣ card(X.constants))",
			"«frobeniusExtends»(p)",
		},
		Conclusion: "module_reciprocal_polynomial(adic_integer_ring(l), " +
			"    «adicFirst»(l), " +
			"    «frobeniusOnAdicFirst»(p, l)) = " +
			"(λn:num. integer_map(adic_integer_ring(l), «integerNumerator»(n)))",
	},
		"CurveAdicFirstCohomology gives an isomorphism from the first ℓ-adic "+
			"cohomology to the Tate module of the classes of degree zero that carries the "+
			"Frobenius to the Frobenius, so the matrix of the one in a basis is the matrix "+
			"of the other in the image basis and the two reciprocal polynomials are equal; "+
			"the Tate module's is the numerator by FrobeniusCharacteristicPolynomialTate."),
	Reading: "The cohomology is the inverse limit of the first Čech cohomology of the ℓ^j-th " +
		"roots of unity, so the coefficients are twisted once and the Frobenius is the arithmetic " +
		"one, transport by any extension p of the Frobenius of the function field to its separable " +
		"closure; the statement holds for each. The equality is of polynomials over the ℓ-adic " +
		"integers. It stands on Weil's trace theorem, curve_tate_module.FrobeniusTraceOnTateModule, " +
		"through the Tate module; what étale cohomology contributes is proved without it.",
})}

// LefschetzTraceFormulaCurve — The Lefschetz trace formula of a curve over a finite field: the number of points over the extension of degree m is the alternating sum of the traces of the m-th power of the Frobenius on the ℓ-adic cohomology of the geometric curve.
var LefschetzTraceFormulaCurve = lefschetzTraceFormulaCurveThm{family.Add(registry.ProofEntry{
	Name: "LefschetzTraceFormulaCurve",
	Key:  "prop_7b804b1282d80a57",
	Deps: []registry.EntryLike{
		curve_etale_cohomology.EtaleCohomologyOfCurve,
		curve_tate_module.FrobeniusTraceOnTateModule,
		adic_integers.AdicIntegerRing,
	},
	Build: family.Card(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀l m:num. ∀p:permutation(A).",
		Hypotheses: []string{
			"nat_prime(l)",
			"¬(l ∣ card(X.constants))",
			"«frobeniusExtends»(p)",
			"0 < m",
		},
		Conclusion: "integer_map(adic_integer_ring(l), " +
			"    int_of_num(curve_extension_count(field_ring(X.ambient), " +
			"            X.constants, " +
			"            X.chart0, " +
			"            X.chart1, " +
			"            X.overlap, " +
			"            m))) = " +
			"adic_integer_ring(l).add(adic_integer_ring(l).sub(«trace»(0), «trace»(1)), «trace»(2))",
		Abbrev: Abbrev{
			// The trace of the m-th iterate of the Frobenius on the ℓ-adic cohomology of degree i.
			{Name: "trace", Text: "λi:num. " +
				"    module_trace(adic_integer_ring(l), " +
				"        «adicCohomology»(l, i), " +
				"        function_iterate(«frobeniusOnAdicCohomology»(p, l, i), m))"},
		},
	},
		"By EtaleCohomologyOfCurve the ℓ-adic cohomology is free of rank one in degrees zero "+
			"and two, where the Frobenius is multiplication by the number q of constants and the "+
			"identity: the traces of its m-th iterate are the images of q^m and of 1. In degree "+
			"one the cohomology is the Tate module of the classes of degree zero, the Frobenius "+
			"going to the Frobenius, so the trace is that of FrobeniusTraceOnTateModule, the "+
			"image of q^m + 1 − N(m). The alternating sum is the image of N(m), the integers "+
			"mapping to the ℓ-adic integers by a ring homomorphism (AdicIntegerRing)."),
	Reading: "The cohomology in each degree is the inverse limit over j of the cohomology " +
		"of the ℓ^j-th roots of unity, and the trace is taken in the ℓ-adic integers; the " +
		"right side is the trace on degree zero minus that on degree one plus that on degree " +
		"two. The iterates are of the map of the limit module, composed m times. With these " +
		"coefficients and the arithmetic Frobenius the contributions of degrees zero and two " +
		"are q^m and 1; the usual statement, for constant coefficients and the geometric " +
		"Frobenius, has them the other way round and the same sum. It stands on Weil's trace " +
		"theorem for the term of degree one and on nothing else unproved by counting.",
})}
