// extended_primes.go — a nonzero prime P of F seen from an extension E: an element
// of F of nonnegative order at P has order ord_P(x) · ord_W(t) at a prime W of E
// above P, t a uniformizer at P, and the exponent at W of the ideal P𝒪_E is the
// relative ramification index e(W/P).

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/registry"
)

// UnitOrderInExtension — an element of F of order zero at a nonzero prime P has
// order zero at every prime W of E above P: x · d is an integer off P for some
// integer d off P, and both are integers of E off W.
var UnitOrderInExtension = unitOrderInExtensionThm{family.Add(registry.ProofEntry{
	Name: "UnitOrderInExtension",
	Key:  "prop_c99009c59e80850f",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"x ∈ F.carrier",
			"x ≠ F.zero",
			"nf_order(F, P, x) = 0",
		},
		Conclusion: "nf_order(E, W, x) = 0",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		x *Expr[Complex],
		extension, prime, above, inF, nonzero, unit Fact,
	) {
		subfield := a.Have(
			"F lies in E, and its integers in those of E",
			"nf_host(F) ∧ nf_host(E) ∧ F.carrier ⊆ E.carrier ∧ nf_integers(F).carrier ⊆ nf_integers(E).carrier",
			By(extension, ExtensionSubfield.At(F, E)))
		operations := a.Have(
			"F and E multiply as ℂ does and share its zero",
			"F.mul = complex_mul ∧ F.zero = &0 ∧ E.mul = complex_mul ∧ E.zero = &0",
			By(subfield, HostComplexOperations.At(F), HostComplexOperations.At(E)))
		integersInF := a.Have(
			"the integers of F lie in F",
			"nf_integers(F).carrier ⊆ F.carrier",
			By(subfield, FieldRingProjections.At(F)))
		contraction := a.Have(
			"W is a prime of E meeting the integers of F in P",
			"nf_prime(E, W) ∧ P ⊆ W ∧ nf_integers(F).carrier ∩ W = P",
			By(extension, prime, above, PrimeAboveContraction.At(F, E, P, W)))
		local := a.Have(
			"x has order zero, so lies in the localization at P",
			"x ∈ nf_localized(F, F, P)",
			ByArith(subfield, prime, inF, unit, LocalizationByOrder.At(F, P, x)))
		d, cleared := a.ObtainAs[Complex](
			"so x · d is an integer for some integer d off P",
			"∃d:complex. d ∈ nf_integers(F).carrier ∧ d ∉ P ∧ x * d ∈ nf_integers(F).carrier",
			BySets(local, NfLocalizedDef.At(F, F, P)),
			Named("d"))
		zeroInP := a.Have(
			"0 lies in P",
			"F.zero ∈ P",
			By(
				subfield,
				prime,
				IntegerRingProjections.At(F),
				NonzeroPrimeIdeal.At(F, P),
				ring_ideal.IdealZero.At(a.TermAs[module_record.RingOps[Complex]]("nf_integers(F)"), P)))
		dNonzero := a.Have(
			"so d is a nonzero element of F",
			"d ∈ F.carrier ∧ d ≠ F.zero",
			BySets(zeroInP, cleared, integersInF))
		dOrder := a.Have(
			"d is an integer off P, so of order zero at P",
			"nf_order(F, P, d) = 0",
			By(subfield, prime, cleared, dNonzero, IntegralOrder.At(F, P, d)))
		productNonzero := a.Have(
			"x · d ≠ 0",
			"x * d ≠ F.zero",
			ByArith(nonzero, dNonzero, operations))
		productOrder := a.Have(
			"so x · d has order zero at P",
			"nf_order(F, P, x * d) = 0",
			ByArith(subfield, operations, inF, nonzero, dNonzero, dOrder, unit, OrderProduct.At(F, P, x, d)))
		productOffP := a.Have(
			"an integer of order zero lies off P = P¹",
			"x * d ∉ P",
			ByArith(
				subfield,
				prime,
				productNonzero,
				productOrder,
				cleared,
				PrimeFirstPowers.At(F, P),
				PrimePowerMembership.At(F, P, a.TermAs[Nat]("1"), a.TermAs[Complex]("x * d"))))
		dOffW := a.Have(
			"d is an integer of E off W, as W meets the integers of F in P",
			"d ∈ nf_integers(E).carrier ∧ d ∉ W",
			BySets(subfield, contraction, cleared))
		dOrderW := a.Have(
			"so d has order zero at W",
			"nf_order(E, W, d) = 0",
			By(Normalized, subfield, contraction, operations, dOffW, dNonzero, IntegralOrder.At(E, W, d)))
		productOffW := a.Have(
			"likewise x · d is an integer of E off W",
			"x * d ∈ nf_integers(E).carrier ∧ x * d ∉ W",
			BySets(subfield, contraction, cleared, productOffP))
		productOrderW := a.Have(
			"so x · d has order zero at W",
			"nf_order(E, W, x * d) = 0",
			By(
				subfield,
				contraction,
				operations,
				productOffW,
				productNonzero,
				IntegralOrder.At(E, W, a.TermAs[Complex]("x * d"))))
		inE := a.Have(
			"x and d are nonzero elements of E",
			"x ∈ E.carrier ∧ x ≠ E.zero ∧ d ∈ E.carrier ∧ d ≠ E.zero",
			BySets(inF, nonzero, subfield, dNonzero, operations))
		a.Show(
			"so ord_W(x) = ord_W(x · d) - ord_W(d) = 0",
			ByArith(
				subfield,
				operations,
				contraction,
				inE,
				dOrderW,
				productOrderW,
				OrderProduct.At(E, W, x, d)))
	}),
})}

// OrderInExtension — let t be a uniformizer at a nonzero prime P of F; an element
// x of F of nonnegative order at P has order ord_P(x) · ord_W(t) at every prime W
// of E above P: x = (x · t⁻ⁿ) · tⁿ with n = ord_P(x), and x · t⁻ⁿ has order zero.
var OrderInExtension = orderInExtensionThm{family.Add(registry.ProofEntry{
	Name: "OrderInExtension",
	Key:  "prop_8e592cbbf547c594",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀t x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"t ∈ F.carrier",
			"t ≠ F.zero",
			"nf_order(F, P, t) = 1",
			"x ∈ F.carrier",
			"x ≠ F.zero",
			"0 ≤ nf_order(F, P, x)",
		},
		Conclusion: "nf_order(E, W, x) = nf_order(F, P, x) * nf_order(E, W, t)",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		t, x *Expr[Complex],
		extension, prime, above, tInF, tNonzero, tOrder, xInF, xNonzero, xNonnegative Fact,
	) {
		n := a.TermAs[Nat]("num_of_int(nf_order(F, P, x))")
		power := a.TermAs[Complex]("monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x)))")
		inverse := a.TermAs[Complex](
			"complex_inv(monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x))))")
		subfield := a.Have(
			"F and E are hosts, F inside E",
			"nf_host(F) ∧ nf_host(E) ∧ F.carrier ⊆ E.carrier",
			By(extension, ExtensionSubfield.At(F, E)))
		fields := a.Have(
			"F and E are fields",
			"field_on(F) ∧ field_on(E)",
			By(subfield, IntegersSubring.At(F), IntegersSubring.At(E)))
		operationsF := a.Have(
			"F computes as ℂ does",
			"F.mul = complex_mul ∧ "+
				"F.inv = complex_inv ∧ "+
				"F.zero = &0 ∧ "+
				"F.one = &1 ∧ "+
				"field_ring(F).carrier = F.carrier",
			By(subfield, HostOperations.At(F), HostRestriction.At(F), HostRingOperations.At(F)))
		operationsE := a.Have(
			"E computes as ℂ does",
			"E.mul = complex_mul ∧ "+
				"E.inv = complex_inv ∧ "+
				"E.zero = &0 ∧ "+
				"E.one = &1 ∧ "+
				"field_ring(E).carrier = E.carrier",
			By(subfield, HostOperations.At(E), HostRestriction.At(E), HostRingOperations.At(E)))
		contraction := a.Have(
			"W is a prime of E containing P",
			"nf_prime(E, W) ∧ P ⊆ W",
			By(extension, prime, above, PrimeAboveContraction.At(F, E, P, W)))
		valuationF := a.Have(
			"the order at P is a valuation of F",
			"valuation_order(field_ring(F), nf_order(F, P))",
			By(subfield, FinitePlaceValuation.At(F, P)))
		valuationE := a.Have(
			"the order at W is a valuation of E",
			"valuation_order(field_ring(E), nf_order(E, W))",
			By(subfield, FinitePlaceValuation.At(E, W)))
		inE := a.Have(
			"x and t are nonzero elements of E",
			"x ∈ E.carrier ∧ x ≠ E.zero ∧ t ∈ E.carrier ∧ t ≠ E.zero",
			BySets(subfield, operationsF, operationsE, xInF, xNonzero, tInF, tNonzero))
		natural := a.Have(
			"the order of x at P is a natural number n",
			"num_of_int(nf_order(F, P, x)) = nf_order(F, P, x)",
			By(xNonnegative, int_embed.NumOfIntSection.At(a.TermAs[Int]("nf_order(F, P, x)"))))
		powerInF := a.Have(
			"tⁿ lies in F",
			"monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x))) ∈ F.carrier",
			By(
				Normalized,
				fields,
				operationsF,
				tInF,
				field.RingOn.At(F),
				comm_ring.RingOn.At(a.TermAs[module_record.RingOps[Complex]]("field_ring(F)")),
				ring.PowIn.At(a.TermAs[module_record.RingOps[Complex]]("field_ring(F)"), t, n)))
		powerOrderF := a.Have(
			"tⁿ is nonzero of order n at P",
			"monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x))) ≠ F.zero ∧ "+
				"nf_order(F, P, monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x)))) = nf_order(F, P, x)",
			ByArith(
				valuationF,
				fields,
				natural,
				tInF,
				tNonzero,
				tOrder,
				operationsF,
				valuation_order.PowerOrder.At(F, a.TermAs[Fun[Complex, Int]]("nf_order(F, P)"), t, n)))
		powerOrderE := a.Have(
			"tⁿ is nonzero of order n · ord_W(t) at W",
			"monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x))) ≠ E.zero ∧ "+
				"nf_order(E, W, monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x)))) = "+
				"num_of_int(nf_order(F, P, x)) * nf_order(E, W, t)",
			By(
				valuationE,
				fields,
				inE,
				operationsE,
				valuation_order.PowerOrder.At(E, a.TermAs[Fun[Complex, Int]]("nf_order(E, W)"), t, n)))
		powerInE := a.Have(
			"tⁿ lies in E",
			"monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x))) ∈ E.carrier",
			BySets(powerInF, subfield))
		inverseInF := a.Have(
			"t⁻ⁿ is a nonzero element of F",
			"complex_inv(monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x)))) ∈ F.carrier ∧ "+
				"complex_inv(monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x)))) ≠ F.zero",
			By(
				operationsF,
				fields,
				powerInF,
				powerOrderF,
				field.InvIn.At(F, power),
				field.InvEqZeroOn.At(F, power)))
		inverseInE := a.Have(
			"and of E",
			"complex_inv(monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x)))) ∈ E.carrier ∧ "+
				"complex_inv(monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x)))) ≠ E.zero",
			BySets(subfield, operationsF, operationsE, inverseInF))
		quotientInF := a.Have(
			"x · t⁻ⁿ is a nonzero element of F",
			"x * complex_inv(monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x)))) ∈ F.carrier ∧ "+
				"x * complex_inv(monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x)))) ≠ F.zero",
			By(
				operationsF,
				fields,
				xInF,
				xNonzero,
				inverseInF,
				field.RingOn.At(F),
				comm_ring.MulIn.At(a.TermAs[module_record.RingOps[Complex]]("field_ring(F)"), x, inverse),
				field.MulEqZeroOn.At(F, x, inverse)))
		inverseOrderF := a.Have(
			"inverting negates the order at P",
			"nf_order(F, P, complex_inv(monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x))))) = "+
				"-nf_order(F, P, monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x))))",
			By(
				operationsF,
				valuationF,
				fields,
				powerInF,
				powerOrderF,
				valuation_order.InverseOrder.At(F, a.TermAs[Fun[Complex, Int]]("nf_order(F, P)"))))
		quotientOrderF := a.Have(
			"so x · t⁻ⁿ has order zero at P",
			"nf_order(F, "+
				"    P, "+
				"    x * complex_inv(monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x))))) = "+
				"0",
			ByArith(
				subfield,
				operationsF,
				xInF,
				xNonzero,
				inverseInF,
				powerOrderF,
				inverseOrderF,
				OrderProduct.At(F, P, x, inverse)))
		quotientOrderE := a.Have(
			"and so order zero at W",
			"nf_order(E, "+
				"    W, "+
				"    x * complex_inv(monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x))))) = "+
				"0",
			By(
				extension,
				prime,
				above,
				quotientInF,
				quotientOrderF,
				UnitOrderInExtension.At(
					F,
					E,
					P,
					W,
					a.TermAs[Complex](
						"x * complex_inv(monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x))))"))))
		inverseOrderE := a.Have(
			"inverting negates the order at W",
			"nf_order(E, W, complex_inv(monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x))))) = "+
				"-nf_order(E, W, monoid_pow(complex_mul, &1, t, num_of_int(nf_order(F, P, x))))",
			By(
				operationsE,
				valuationE,
				fields,
				powerInE,
				powerOrderE,
				valuation_order.InverseOrder.At(E, a.TermAs[Fun[Complex, Int]]("nf_order(E, W)"))))
		a.Show(
			"so ord_W(x) = ord_W(x · t⁻ⁿ) + ord_W(tⁿ) = n · ord_W(t)",
			ByArith(
				operationsE,
				subfield,
				contraction,
				inE,
				inverseInE,
				quotientOrderE,
				inverseOrderE,
				powerOrderE,
				natural,
				OrderProduct.At(E, W, x, inverse)))
	}),
})}

// ExtendedPrimeIdeal — a nonzero prime P of F generates a nonzero ideal P𝒪_E of
// the integers of E, which contains P.
var ExtendedPrimeIdeal = extendedPrimeIdealThm{family.Add(registry.ProofEntry{
	Name: "ExtendedPrimeIdeal",
	Key:  "prop_ccbdc488a72c4b03",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
		},
		Conclusion: "ring_ideal(nf_integers(E), ideal_span(nf_integers(E), P)) ∧ " +
			"ideal_span(nf_integers(E), P) ≠ {E.zero} ∧ " +
			"P ⊆ ideal_span(nf_integers(E), P)",
	}, func(a *Argument, F, E *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], extension, prime Fact) {
		integersE := a.TermAs[module_record.RingOps[Complex]]("nf_integers(E)")
		subfield := a.Have(
			"F and E are hosts, the integers of F inside those of E",
			"nf_host(F) ∧ nf_host(E) ∧ nf_integers(F).carrier ⊆ nf_integers(E).carrier",
			By(extension, ExtensionSubfield.At(F, E)))
		structure := a.Have(
			"F is a field with its integers a subring, those "+
				"of E a commutative ring, and F and E share ℂ's zero",
			"field_on(F) ∧ "+
				"subring(field_ring(F), nf_integers(F).carrier) ∧ "+
				"comm_ring_on(nf_integers(E)) ∧ "+
				"F.zero = &0 ∧ "+
				"E.zero = &0",
			By(
				subfield,
				IntegersSubring.At(F),
				IntegersCommRing.At(E),
				HostComplexOperations.At(F),
				HostComplexOperations.At(E)))
		primeP := a.Have(
			"P is an invertible ideal of the integers of F, inside them",
			"P ⊆ nf_integers(F).carrier ∧ invertible_fractional(field_ring(F), nf_integers(F).carrier, P)",
			By(subfield, prime, NonzeroPrimeIdeal.At(F, P)))
		inside := a.Have(
			"so P lies in the integers of E",
			"P ⊆ nf_integers(E).carrier",
			BySets(subfield, primeP))
		ideal := a.Have(
			"the ideal P generates is an ideal of the integers of E",
			"ring_ideal(nf_integers(E), ideal_span(nf_integers(E), P))",
			By(structure, inside, ring_ideal.SpanIdeal.At(integersE, P)))
		contains := a.Have(
			"and contains P",
			"P ⊆ ideal_span(nf_integers(E), P)",
			By(ring_ideal.SpanContains.At(integersE, P)))
		nonzero := a.Have(
			"P is invertible, so not zero, and nor is the ideal it generates",
			"ideal_span(nf_integers(E), P) ≠ {E.zero}",
			BySets(
				structure,
				primeP,
				contains,
				fractional_ideal.InvertibleFractionalNonzero.At(
					F, a.TermAs[Set[Complex]]("nf_integers(F).carrier"), P)))
		a.Show(
			"P𝒪_E is a nonzero ideal containing P",
			By(ideal, nonzero, contains))
	}),
})}

// ExtendedPrimeUniformizerExponent — the exponent at a prime W above P of the
// ideal P𝒪_E is the order at W of a uniformizer t at P: t ∈ P𝒪_E bounds it
// above, and P ⊆ W^{ord_W(t)} bounds it below.
var ExtendedPrimeUniformizerExponent = extendedPrimeUniformizerExponentThm{family.Add(registry.ProofEntry{
	Name: "ExtendedPrimeUniformizerExponent",
	Key:  "prop_aaff149312437a70",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀t:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
			"t ∈ P",
			"t ≠ F.zero",
			"nf_order(F, P, t) = 1",
		},
		Conclusion: "fractional_exponents(field_ring(E), " +
			"    nf_integers(E).carrier, " +
			"    ideal_span(nf_integers(E), P), " +
			"    W) = " +
			"nf_order(E, W, t)",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		t *Expr[Complex],
		extension, prime, above, tInP, tNonzero, tOrder Fact,
	) {
		n := a.TermAs[Nat]("num_of_int(nf_order(E, W, t))")
		extended := a.TermAs[Set[Complex]]("ideal_span(nf_integers(E), P)")
		power := a.TermAs[Set[Complex]]("ideal_pow(nf_integers(E), W, num_of_int(nf_order(E, W, t)))")
		subfield := a.Have(
			"F and E are hosts, F inside E and the integers of F inside those of E",
			"nf_host(F) ∧ nf_host(E) ∧ F.carrier ⊆ E.carrier ∧ nf_integers(F).carrier ⊆ nf_integers(E).carrier",
			By(extension, ExtensionSubfield.At(F, E)))
		zeros := a.Have(
			"F and E share ℂ's zero",
			"F.zero = &0 ∧ E.zero = &0",
			By(subfield, HostComplexOperations.At(F), HostComplexOperations.At(E)))
		extendedIdeal := a.Have(
			"P𝒪_E is a nonzero ideal containing P",
			"ring_ideal(nf_integers(E), ideal_span(nf_integers(E), P)) ∧ "+
				"ideal_span(nf_integers(E), P) ≠ {E.zero} ∧ "+
				"P ⊆ ideal_span(nf_integers(E), P)",
			By(extension, prime, ExtendedPrimeIdeal.At(F, E, P)))
		primeW := a.Have(
			"W is a prime of E containing P",
			"nf_prime(E, W) ∧ P ⊆ W",
			By(extension, prime, above, PrimeAboveContraction.At(F, E, P, W)))
		primeP := a.Have(
			"P lies in the integers of F",
			"P ⊆ nf_integers(F).carrier",
			By(subfield, prime, NonzeroPrimeIdeal.At(F, P)))
		integersInF := a.Have(
			"the integers of F lie in F",
			"nf_integers(F).carrier ⊆ F.carrier",
			By(subfield, FieldRingProjections.At(F)))
		tIntegral := a.Have(
			"t is a nonzero integer of F and of E",
			"t ∈ nf_integers(F).carrier ∧ t ∈ nf_integers(E).carrier ∧ t ∈ F.carrier ∧ t ≠ E.zero",
			BySets(tInP, tNonzero, subfield, zeros, primeP, integersInF))
		tInExtended := a.Have(
			"t lies in P𝒪_E",
			"t ∈ ideal_span(nf_integers(E), P)",
			BySets(tInP, extendedIdeal))
		tBoundsExponents := a.Have(
			"so the orders of t bound the exponents of P𝒪_E",
			"∀Q:set(complex). "+
				"    fractional_exponents(field_ring(E), "+
				"        nf_integers(E).carrier, "+
				"        ideal_span(nf_integers(E), P), "+
				"        Q) ≤ "+
				"    nf_order(E, Q, t)",
			By(subfield, extendedIdeal, tIntegral, tInExtended, IdealMembershipByOrders.At(E, t, extended)))
		upperBound := a.Have(
			"in particular at W",
			"fractional_exponents(field_ring(E), nf_integers(E).carrier, ideal_span(nf_integers(E), P), W) ≤ "+
				"nf_order(E, W, t)",
			By(tBoundsExponents.At(W)))
		tNonnegative := a.Have(
			"t is an integer of E, of nonnegative order at W",
			"0 ≤ nf_order(E, W, t)",
			By(subfield, primeW, tIntegral, IntegralOrder.At(E, W, t)))
		natural := a.Have(
			"so its order at W is a natural number",
			"num_of_int(nf_order(E, W, t)) = nf_order(E, W, t)",
			By(tNonnegative, int_embed.NumOfIntSection.At(a.TermAs[Int]("nf_order(E, W, t)"))))
		powerExponents := a.Have(
			"W to that power is a nonzero ideal with exponent ord_W(t) at W alone",
			"ring_ideal(nf_integers(E), ideal_pow(nf_integers(E), W, num_of_int(nf_order(E, W, t)))) ∧ "+
				"ideal_pow(nf_integers(E), W, num_of_int(nf_order(E, W, t))) ≠ {E.zero} ∧ "+
				"fractional_exponents(field_ring(E), "+
				"    nf_integers(E).carrier, "+
				"    ideal_pow(nf_integers(E), W, num_of_int(nf_order(E, W, t)))) = "+
				"λQ:set(complex). int_of_num(COND(Q = W, num_of_int(nf_order(E, W, t)), 0))",
			By(subfield, primeW, PrimePowerExponents.At(E, W, n)))
		primeInPower := a.Have(
			"every element of P lies in that power of W",
			"∀y:complex. y ∈ P ⇒ y ∈ ideal_pow(nf_integers(E), W, num_of_int(nf_order(E, W, t)))",
			Derive(func(b *Argument) {
				y := b.FixAs[Complex]("y")
				inP := b.Assume()
				integral := b.Have(
					"y is an integer of F and of E",
					"y ∈ nf_integers(F).carrier ∧ y ∈ nf_integers(E).carrier ∧ y ∈ F.carrier",
					BySets(inP, subfield, primeP, integersInF))
				b.Cases(b.TermAs[Bool]("y = F.zero"))
				b.When(
					"zero lies in every power",
					func(c *Argument, zero Fact) {
						c.Show(
							"0 lies in the power of W",
							By(zero, integral, subfield, primeW, zeros, PrimePowerMembership.At(E, W, n, y)))
					})
				b.Otherwise(
					"a nonzero y has order at least ord_W(t) at W",
					func(c *Argument, yNonzero Fact) {
						orderAtP := c.Have(
							"y ∈ P = P¹ has order at least one at P",
							"1 ≤ nf_order(F, P, y)",
							By(
								subfield,
								prime,
								inP,
								integral,
								yNonzero,
								PrimeFirstPowers.At(F, P),
								PrimePowerMembership.At(F, P, c.TermAs[Nat]("1"), y)))
						orderAtW := c.Have(
							"so its order at W is ord_P(y) · ord_W(t)",
							"nf_order(E, W, y) = nf_order(F, P, y) * nf_order(E, W, t)",
							ByArith(
								extension,
								prime,
								above,
								tIntegral,
								tNonzero,
								tOrder,
								orderAtP,
								integral,
								yNonzero,
								OrderInExtension.At(F, E, P, W, t, y)))
						excess := c.Have(
							"(ord_P(y) - 1) · ord_W(t) ≥ 0",
							"0 ≤ (nf_order(F, P, y) - 1) * nf_order(E, W, t)",
							ByArith(tNonnegative, orderAtP))
						atLeast := c.Have(
							"so ord_W(y) ≥ ord_W(t)",
							"nf_order(E, W, t) ≤ nf_order(E, W, y)",
							ByArith(orderAtW, excess))
						c.Show(
							"so y lies in the power of W",
							By(subfield, primeW, integral, natural, atLeast, PrimePowerMembership.At(E, W, n, y)))
					})
			}))
		primeContained := a.Have(
			"so P lies in that power",
			"P ⊆ ideal_pow(nf_integers(E), W, num_of_int(nf_order(E, W, t)))",
			BySets(primeInPower))
		extendedContained := a.Have(
			"and so does the ideal P generates",
			"ideal_span(nf_integers(E), P) ⊆ ideal_pow(nf_integers(E), W, num_of_int(nf_order(E, W, t)))",
			By(
				primeContained,
				powerExponents,
				ring_ideal.SpanLeast.At(a.TermAs[module_record.RingOps[Complex]]("nf_integers(E)"), P, power)))
		exponentsDominate := a.Have(
			"so the exponent of P𝒪_E at W is at least that of the power",
			"fractional_exponents(field_ring(E), "+
				"    nf_integers(E).carrier, "+
				"    ideal_pow(nf_integers(E), W, num_of_int(nf_order(E, W, t))), "+
				"    W) ≤ "+
				"fractional_exponents(field_ring(E), nf_integers(E).carrier, ideal_span(nf_integers(E), P), W)",
			By(
				subfield,
				extendedIdeal,
				powerExponents,
				extendedContained,
				IdealContainmentExponents.At(E, extended, power)))
		lowerBound := a.Have(
			"which is ord_W(t)",
			"nf_order(E, W, t) ≤ "+
				"fractional_exponents(field_ring(E), nf_integers(E).carrier, ideal_span(nf_integers(E), P), W)",
			By(Normalized, powerExponents, natural, exponentsDominate))
		a.Show(
			"the two bounds meet",
			ByArith(upperBound, lowerBound))
	}),
})}

// ExtendedPrimeExponent — the exponent at a prime W above P of the ideal P𝒪_E is
// the relative ramification index e(W/P): both P and W lie above one rational
// prime p, and ord_W(p) = ord_P(p) · ord_W(t) for a uniformizer t at P.
var ExtendedPrimeExponent = extendedPrimeExponentThm{family.Add(registry.ProofEntry{
	Name: "ExtendedPrimeExponent",
	Key:  "prop_51da9204a1e5b9d8",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "fractional_exponents(field_ring(E), " +
			"    nf_integers(E).carrier, " +
			"    ideal_span(nf_integers(E), P), " +
			"    W) = " +
			"nf_rel_e(F, E, P, W)",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, above Fact,
	) {
		p := a.TermAs[Nat]("nf_below(F, P)")
		rationalPrime := a.TermAs[Complex]("complex_of_real(&nf_below(F, P))")
		subfield := a.Have(
			"F and E are hosts, F inside E and the integers of F inside those of E",
			"nf_host(F) ∧ nf_host(E) ∧ F.carrier ⊆ E.carrier ∧ nf_integers(F).carrier ⊆ nf_integers(E).carrier",
			By(extension, ExtensionSubfield.At(F, E)))
		zeros := a.Have(
			"F and E share ℂ's zero",
			"F.zero = &0 ∧ E.zero = &0",
			By(subfield, HostComplexOperations.At(F), HostComplexOperations.At(E)))
		primeW := a.Have(
			"W is a prime of E containing P",
			"nf_prime(E, W) ∧ P ⊆ W",
			By(extension, prime, above, PrimeAboveContraction.At(F, E, P, W)))
		primeP := a.Have(
			"P lies in the integers of F",
			"P ⊆ nf_integers(F).carrier",
			By(subfield, prime, NonzeroPrimeIdeal.At(F, P)))
		integersInF := a.Have(
			"the integers of F lie in F",
			"nf_integers(F).carrier ⊆ F.carrier",
			By(subfield, FieldRingProjections.At(F)))
		placeP := a.Have(
			"P lies above a rational prime p, with positive ramification",
			"nat_prime(nf_below(F, P)) ∧ P ∈ nf_above(F, nf_below(F, P)) ∧ 0 < nf_e(F, P)",
			By(subfield, prime, FinitePlaceData.At(F, P)))
		placeW := a.Have(
			"W lies above a rational prime",
			"nat_prime(nf_below(E, W)) ∧ W ∈ nf_above(E, nf_below(E, W))",
			By(subfield, primeW, FinitePlaceData.At(E, W)))
		pInP := a.Have(
			"p lies in P",
			"complex_of_real(&nf_below(F, P)) ∈ P",
			BySets(placeP, NfAboveDef.At(F, p)))
		belowWInW := a.Have(
			"the rational prime below W lies in W",
			"complex_of_real(&nf_below(E, W)) ∈ W",
			BySets(placeW, NfAboveDef.At(E, a.TermAs[Nat]("nf_below(E, W)"))))
		pInW := a.Have(
			"p lies in W as well",
			"complex_of_real(&nf_below(F, P)) ∈ W",
			BySets(pInP, primeW))
		sameRationalPrime := a.Have(
			"so p is the rational prime below W",
			"nf_below(E, W) = nf_below(F, P)",
			By(
				subfield,
				primeW,
				placeP,
				placeW,
				pInW,
				belowWInW,
				RationalPrimeUnique.At(E, W, a.TermAs[Nat]("nf_below(E, W)"), p)))
		t, uniformizer := a.ObtainAs[Complex](
			"take a uniformizer t at P",
			"∃t:complex. t ∈ P ∧ t ≠ F.zero ∧ nf_order(F, P, t) = 1",
			By(subfield, prime, PrimeUniformizer.At(F, P)),
			Named("t"))
		exponentAtW := a.Have(
			"the exponent of P𝒪_E at W is ord_W(t)",
			"fractional_exponents(field_ring(E), nf_integers(E).carrier, ideal_span(nf_integers(E), P), W) = "+
				"nf_order(E, W, t)",
			By(extension, prime, above, uniformizer, ExtendedPrimeUniformizerExponent.At(F, E, P, W, t)))
		tIntegral := a.Have(
			"t is a nonzero integer of E in F",
			"t ∈ F.carrier ∧ t ∈ nf_integers(E).carrier ∧ t ≠ E.zero",
			BySets(subfield, zeros, integersInF, uniformizer, primeP))
		tNonnegative := a.Have(
			"so of nonnegative order at W",
			"0 ≤ nf_order(E, W, t)",
			By(subfield, primeW, tIntegral, IntegralOrder.At(E, W, t)))
		pNonzeroF := a.Have(
			"p ≥ 2 is not zero in F",
			"complex_of_real(&nf_below(F, P)) ≠ F.zero",
			ByArith(zeros, placeP, nat_prime.PrimeAtLeastTwo.At(p)))
		pNonzeroE := a.Have(
			"nor in E",
			"complex_of_real(&nf_below(F, P)) ≠ E.zero",
			By(Normalized, zeros, pNonzeroF))
		pIntegral := a.Have(
			"p is an integer of F and of E",
			"complex_of_real(&nf_below(F, P)) ∈ nf_integers(F).carrier ∧ "+
				"complex_of_real(&nf_below(F, P)) ∈ F.carrier ∧ "+
				"complex_of_real(&nf_below(F, P)) ∈ nf_integers(E).carrier",
			BySets(primeP, subfield, integersInF, pInP))
		pOrderP := a.Have(
			"p is an integer, of nonnegative order at P",
			"0 ≤ nf_order(F, P, &nf_below(F, P))",
			By(subfield, prime, pIntegral, pNonzeroF, IntegralOrder.At(F, P, rationalPrime)))
		ramificationP := a.Have(
			"e(P) is the order of p at P",
			"nf_e(F, P) = nf_order(F, P, &nf_below(F, P))",
			By(
				pOrderP,
				int_embed.NumOfIntSection.At(a.TermAs[Int]("nf_order(F, P, &nf_below(F, P))")),
				NfEDef.At(F, P)))
		pOrderW := a.Have(
			"and at W",
			"0 ≤ nf_order(E, W, &nf_below(F, P))",
			By(subfield, primeW, pIntegral, pNonzeroE, IntegralOrder.At(E, W, rationalPrime)))
		ramificationW := a.Have(
			"e(W) is the order of p at W",
			"nf_e(E, W) = nf_order(E, W, &nf_below(F, P))",
			By(
				pOrderW,
				sameRationalPrime,
				int_embed.NumOfIntSection.At(a.TermAs[Int]("nf_order(E, W, &nf_below(F, P))")),
				NfEDef.At(E, W)))
		ordersRelated := a.Have(
			"ord_W(p) = ord_P(p) · ord_W(t)",
			"nf_order(E, W, &nf_below(F, P)) = nf_order(F, P, &nf_below(F, P)) * nf_order(E, W, t)",
			By(
				extension,
				prime,
				above,
				tIntegral,
				uniformizer,
				pIntegral,
				pNonzeroF,
				pOrderP,
				OrderInExtension.At(F, E, P, W, t, rationalPrime)))
		natural := a.Have(
			"the order of t at W is a natural number",
			"num_of_int(nf_order(E, W, t)) = nf_order(E, W, t)",
			By(tNonnegative, int_embed.NumOfIntSection.At(a.TermAs[Int]("nf_order(E, W, t)"))))
		ramificationProduct := a.Have(
			"so e(W) = e(P) · ord_W(t)",
			"nf_e(E, W) = nf_e(F, P) * num_of_int(nf_order(E, W, t))",
			By(
				ramificationP,
				ramificationW,
				ordersRelated,
				natural,
				int_embed.OfNumMul.At(a.TermAs[Nat]("nf_e(F, P)"), a.TermAs[Nat]("num_of_int(nf_order(E, W, t))")),
				int_embed.OfNumEq.At(
					a.TermAs[Nat]("nf_e(E, W)"),
					a.TermAs[Nat]("nf_e(F, P) * num_of_int(nf_order(E, W, t))"))))
		ramificationNonzero := a.Have(
			"e(P) is not zero",
			"nf_e(F, P) ≠ 0",
			ByArith(placeP))
		relative := a.Have(
			"so e(W/P) = e(W)/e(P) = ord_W(t)",
			"nf_rel_e(F, E, P, W) = num_of_int(nf_order(E, W, t))",
			By(
				ramificationProduct,
				ramificationNonzero,
				NfRelEDef.At(F, E, P, W),
				nat_div_mod.DivMult.At(
					a.TermAs[Nat]("nf_e(F, P)"), a.TermAs[Nat]("num_of_int(nf_order(E, W, t))"))))
		a.Show(
			"the exponent of P𝒪_E at W is e(W/P)",
			By(exponentAtW, relative, natural))
	}),
})}
