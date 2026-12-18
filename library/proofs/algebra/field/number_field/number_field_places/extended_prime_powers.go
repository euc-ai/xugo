// extended_prime_powers.go — powers of ideals of the integers and of the
// extension P𝒪_E of a nonzero prime P of F to the integers of E: powers along an
// inclusion of rings, the exponents of a power, and membership in the powers of
// P𝒪_E read off the orders at the primes of E above P.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// PrimePowerInExtension — for a prime W of E above a nonzero prime P of F, each power
// Pⁿ in the integers of F lies in the power Wⁿ in the integers of E.
var PrimePowerInExtension = primePowerInExtensionThm{family.Add(registry.ProofEntry{
	Name: "PrimePowerInExtension",
	Key:  "prop_b923d7a51685f236",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex). ∀n:num.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "ideal_pow(nf_integers(F), P, n) ⊆ ideal_pow(nf_integers(E), W, n)",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		n *Expr[Nat],
		extension, prime, above Fact,
	) {
		hosts := a.Have(
			"F and E are hosts",
			"nf_host(F) ∧ nf_host(E)",
			By(extension, NfExtensionDef.At(F, E)))
		rings := a.Have(
			"the integers of F and of E are commutative rings",
			"comm_ring_on(nf_integers(F)) ∧ comm_ring_on(nf_integers(E))",
			By(hosts, IntegersCommRing.At(F), IntegersCommRing.At(E)))
		upper := a.Have(
			"W is a prime of E containing P",
			"nf_prime(E, W) ∧ P ⊆ W",
			By(extension, prime, above, PrimeAboveContraction.At(F, E, P, W)))
		ideals := a.Have(
			"P and W are ideals of the integers of F and of E",
			"ring_ideal(nf_integers(F), P) ∧ ring_ideal(nf_integers(E), W)",
			By(hosts, prime, upper, NonzeroPrimeIdeal.At(F, P), NonzeroPrimeIdeal.At(E, W)))
		inclusion := a.Have(
			"the integers of F are a subring of those of E",
			"ring_homomorphism(nf_integers(F), nf_integers(E), λz:complex. z) ∧ "+
				"nf_integers(F).mul = nf_integers(E).mul",
			By(extension, IntegersInclusion.At(F, E)))
		a.Show(
			"so Pⁿ ⊆ Wⁿ",
			By(
				rings,
				upper,
				ideals,
				inclusion,
				ring_homomorphism.IdealPowerInclusion.At(
					a.TermAs[RingOps[Complex]]("nf_integers(F)"),
					a.TermAs[RingOps[Complex]]("nf_integers(E)"),
					P,
					W,
					n)))
	}),
})}

// IdealPowerExponents — the power Jⁿ of a nonzero ideal J of the integers of a host is
// a nonzero ideal whose exponent at each prime is n times that of J: J = ∏ Q^{v(Q)}
// gives Jⁿ = ∏ Q^{n·v(Q)}.
var IdealPowerExponents = idealPowerExponentsThm{family.Add(registry.ProofEntry{
	Name: "IdealPowerExponents",
	Key:  "prop_ad21cb3faf49cb5b",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀J:set(complex). ∀n:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"ring_ideal(nf_integers(K), J)",
			"J ≠ {K.zero}",
		},
		Conclusion: "ring_ideal(nf_integers(K), ideal_pow(nf_integers(K), J, n)) ∧ " +
			"ideal_pow(nf_integers(K), J, n) ≠ {K.zero} ∧ " +
			"(∀Q:set(complex). " +
			"    fractional_exponents(field_ring(K), " +
			"        nf_integers(K).carrier, " +
			"        ideal_pow(nf_integers(K), J, n), " +
			"        Q) = " +
			"    n * fractional_exponents(field_ring(K), nf_integers(K).carrier, J, Q))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		J *Expr[Set[Complex]],
		n *Expr[Nat],
		host, ideal, nonzero Fact,
	) {
		integers := a.TermAs[RingOps[Complex]]("nf_integers(K)")
		carrier := a.TermAs[Set[Complex]]("nf_integers(K).carrier")
		power := a.TermAs[Set[Complex]]("ideal_pow(nf_integers(K), J, n)")
		data := a.Have(
			"the integers are a commutative subring of K, whose fraction field K is",
			"number_field(K) ∧ "+
				"field_on(K) ∧ "+
				"nf_integers(K) = restrict_ring(field_ring(K), nf_integers(K).carrier) ∧ "+
				"subring(field_ring(K), nf_integers(K).carrier) ∧ "+
				"fraction_field_carrier(field_ring(K), nf_integers(K).carrier) ∧ "+
				"comm_ring_on(nf_integers(K))",
			By(host, IntegersSubring.At(K), IntegersFractionField.At(K), IntegersCommRing.At(K)))
		invertible := a.Have(
			"J is invertible as a fractional ideal",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, J)",
			By(host, ideal, nonzero, IntegerRingProjections.At(K), NonzeroIdealInvertible.At(K, J)))
		inside := a.Have(
			"J lies in the integers",
			"J ⊆ nf_integers(K).carrier",
			By(ideal, ring_ideal.IdealSubset.At(integers, J)))
		powerIdeal := a.Have(
			"Jⁿ is an ideal",
			"ring_ideal(nf_integers(K), ideal_pow(nf_integers(K), J, n))",
			By(data, ideal, ring_ideal.IdealPowIdeal.At(integers, J, n)))
		fractional := a.Have(
			"Jⁿ is the n-th power of J as a fractional ideal",
			"ideal_pow(nf_integers(K), J, n) = "+
				"monoid_pow(fractional_mul(field_ring(K), nf_integers(K).carrier), nf_integers(K).carrier, J, n)",
			By(data, ideal, ideal_factorization.IntegralPowAsFractional.At(K, carrier, J, n)))
		fractionalPower := a.TermAs[Set[Complex]](
			"monoid_pow(fractional_mul(field_ring(K), nf_integers(K).carrier), nf_integers(K).carrier, J, n)")
		invertiblePower := a.Have(
			"so Jⁿ is invertible",
			"invertible_fractional(field_ring(K), "+
				"    nf_integers(K).carrier, "+
				"    monoid_pow(fractional_mul(field_ring(K), nf_integers(K).carrier), "+
				"        nf_integers(K).carrier, "+
				"        J, "+
				"        n))",
			By(data, invertible, inside, fractional_ideal.InvertibleIdealPowers.At(K, carrier, J, n)))
		powerNonzero := a.Have(
			"so Jⁿ is not zero",
			"ideal_pow(nf_integers(K), J, n) ≠ {K.zero}",
			BySets(
				data,
				fractional,
				invertiblePower,
				fractional_ideal.InvertibleFractionalNonzero.At(K, carrier, fractionalPower)))
		v, factors := a.ObtainAs[Fun[Set[Complex], Nat]](
			"J factors as ∏ Q^{v(Q)} over nonzero primes Q, v giving its exponents",
			"∃v:(set(complex) → num). "+
				"    finite(fun_support(0, v)) ∧ "+
				"    (∀Q:set(complex). v(Q) ≠ 0 ⇒ nf_prime(K, Q)) ∧ "+
				"    J = ideal_exponent_product(nf_integers(K), v) ∧ "+
				"    fractional_exponents(field_ring(K), nf_integers(K).carrier, J) = "+
				"    λQ:set(complex). int_of_num(v(Q))",
			By(host, ideal, nonzero, IntegralIdealFactorization.At(K, J)),
			Named("v"))
		ideals := a.Have(
			"its primes are ideals",
			"∀Q:set(complex). v(Q) ≠ 0 ⇒ ring_ideal(nf_integers(K), Q)",
			By(factors, At(NfPrimeDef, K), At(ring_ideal.PrimeIdealIdeal.Inst[Complex](), integers)))
		powerFactors := a.Have(
			"so Jⁿ = ∏ Q^{n·v(Q)}",
			"ideal_pow(nf_integers(K), J, n) = "+
				"ideal_exponent_product(nf_integers(K), λQ:set(complex). n * v(Q))",
			By(data, factors, ideals, ideal_factorization.IdealExponentProductPower.At(integers, v, n)))
		support := a.Have(
			"n·v vanishes where v does",
			"fun_support(0, λQ:set(complex). n * v(Q)) ⊆ fun_support(0, v)",
			BySets(nat_arith.MulZero.At(n)))
		finite := a.Have(
			"so n·v has finite support",
			"finite(fun_support(0, λQ:set(complex). n * v(Q)))",
			By(
				factors,
				support,
				finite_set.FiniteSubset.At(
					a.TermAs[Set[Set[Complex]]]("fun_support(0, λQ:set(complex). n * v(Q))"),
					a.TermAs[Set[Set[Complex]]]("fun_support(0, v)"))))
		primes := a.Have(
			"and is supported on primes",
			"∀Q:set(complex). n * v(Q) ≠ 0 ⇒ nf_prime(K, Q)",
			Derive(func(b *Argument) {
				b.FixAs[Set[Complex]]("Q")
				nonzero := b.Assume()
				b.Show(
					"as v(Q) ≠ 0 there",
					By(Normalized, factors, nonzero, nat_arith.MulZero.At(n)))
			}))
		exponents := a.Have(
			"so the exponents of Jⁿ are n·v",
			"fractional_exponents(field_ring(K), nf_integers(K).carrier, ideal_pow(nf_integers(K), J, n)) = "+
				"λQ:set(complex). int_of_num(n * v(Q))",
			By(
				host,
				powerIdeal,
				powerNonzero,
				powerFactors,
				primes,
				finite,
				PrimeProductExponents.At(K, power, a.TermAs[Fun[Set[Complex], Nat]]("λQ:set(complex). n * v(Q)"))))
		scaled := a.Have(
			"n times those of J",
			"∀Q:set(complex). "+
				"    fractional_exponents(field_ring(K), "+
				"        nf_integers(K).carrier, "+
				"        ideal_pow(nf_integers(K), J, n), "+
				"        Q) = "+
				"    n * fractional_exponents(field_ring(K), nf_integers(K).carrier, J, Q)",
			Derive(func(b *Argument) {
				b.FixAs[Set[Complex]]("Q")
				b.Show(
					"as n·v(Q) is the product of naturals n and v(Q)",
					By(exponents, factors, int_embed.OfNumMul.At(n, b.TermAs[Nat]("v(Q)"))))
			}))
		a.Show(
			"so Jⁿ is a nonzero ideal with n times the exponents of J",
			By(powerIdeal, powerNonzero, scaled))
	}),
})}

// ExtendedPrimeExponentOffFibre — the ideal P𝒪_E generated by a nonzero prime P of F
// has exponent zero at each prime W of E not above P: a prime of its factorization
// contains P𝒪_E, so P.
var ExtendedPrimeExponentOffFibre = extendedPrimeExponentOffFibreThm{family.Add(registry.ProofEntry{
	Name: "ExtendedPrimeExponentOffFibre",
	Key:  "prop_8fd0f176ccfc8772",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∉ nf_fibre(F, E, P)",
		},
		Conclusion: "fractional_exponents(field_ring(E), " +
			"    nf_integers(E).carrier, " +
			"    ideal_span(nf_integers(E), P), " +
			"    W) = " +
			"0",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, off Fact,
	) {
		upperIntegers := a.TermAs[RingOps[Complex]]("nf_integers(E)")
		hosts := a.Have(
			"F and E are hosts",
			"nf_host(F) ∧ nf_host(E)",
			By(extension, NfExtensionDef.At(F, E)))
		ring := a.Have(
			"the integers of E form a commutative ring",
			"comm_ring_on(nf_integers(E))",
			By(hosts, IntegersCommRing.At(E)))
		extended := a.Have(
			"P𝒪_E is a nonzero ideal of the integers of E holding P",
			"ring_ideal(nf_integers(E), ideal_span(nf_integers(E), P)) ∧ "+
				"ideal_span(nf_integers(E), P) ≠ {E.zero} ∧ "+
				"P ⊆ ideal_span(nf_integers(E), P)",
			By(extension, prime, ExtendedPrimeIdeal.At(F, E, P)))
		v, factors := a.ObtainAs[Fun[Set[Complex], Nat]](
			"P𝒪_E factors as ∏ Q^{v(Q)} over nonzero primes Q, v giving its exponents",
			"∃v:(set(complex) → num). "+
				"    finite(fun_support(0, v)) ∧ "+
				"    (∀Q:set(complex). v(Q) ≠ 0 ⇒ nf_prime(E, Q)) ∧ "+
				"    ideal_span(nf_integers(E), P) = ideal_exponent_product(nf_integers(E), v) ∧ "+
				"    fractional_exponents(field_ring(E), "+
				"        nf_integers(E).carrier, "+
				"        ideal_span(nf_integers(E), P)) = "+
				"    λQ:set(complex). int_of_num(v(Q))",
			By(
				hosts,
				extended,
				IntegralIdealFactorization.At(E, a.TermAs[Set[Complex]]("ideal_span(nf_integers(E), P)"))),
			Named("v"))
		ideals := a.Have(
			"its primes are ideals",
			"∀Q:set(complex). v(Q) ≠ 0 ⇒ ring_ideal(nf_integers(E), Q)",
			By(factors, At(NfPrimeDef, E), At(ring_ideal.PrimeIdealIdeal.Inst[Complex](), upperIntegers)))
		a.Cases(a.TermAs[Bool]("v(W) = 0"))
		a.When(
			"W is no prime of P𝒪_E",
			func(b *Argument, absent Fact) {
				b.Show(
					"so its exponent there is zero",
					By(Normalized, factors, absent))
			})
		a.Otherwise(
			"a prime W of P𝒪_E would lie above P",
			func(b *Argument, present Fact) {
				primeW := b.Have(
					"W is a prime of E",
					"nf_prime(E, W)",
					By(factors, present))
				contains := b.Have(
					"W contains P𝒪_E, of which it is a factor",
					"ideal_span(nf_integers(E), P) ⊆ W",
					By(
						Normalized,
						factors,
						ring,
						present,
						ideals,
						ideal_factorization.IdealExponentProductInFactor.At(upperIntegers, v, W)))
				containsP := b.Have(
					"so W contains P",
					"P ⊆ W",
					BySets(contains, extended))
				b.Show(
					"so W is above P, which it is not",
					BySets(off, primeW, containsP, NfFibreDef.At(F, E, P)))
			})
	}),
})}

// ExtendedPrimePowerMembership — an integer x of E lies in the r-th power of the
// ideal P𝒪_E generated by a nonzero prime P of F exactly when it is zero or its
// order at each prime W of E above P is at least r·e(W/P): the exponents of
// (P𝒪_E)ʳ are r·e(W/P) above P and zero elsewhere, and a nonzero integer lies in
// a nonzero ideal when its orders dominate the exponents of the ideal.
var ExtendedPrimePowerMembership = extendedPrimePowerMembershipThm{family.Add(registry.ProofEntry{
	Name: "ExtendedPrimePowerMembership",
	Key:  "prop_e863faa8515a9e41",
	Build: family.Sections(Statement{
		Binders: "∀F E:field_ops(complex). ∀P:set(complex). ∀r:num. ∀x:complex.",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"x ∈ nf_integers(E).carrier",
		},
		Conclusion: "x ∈ «extendedPower» ⇔ " +
			"∀W:set(complex). " +
			"    W ∈ nf_fibre(F, E, P) ⇒ x = &0 ∨ int_of_num(r * nf_rel_e(F, E, P, W)) ≤ nf_order(E, W, x)",
		Abbrev: Abbrev{
			{Name: "extendedPower", Text: "ideal_pow(nf_integers(E), ideal_span(nf_integers(E), P), r)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The exponents of (P𝒪_E)ʳ are r·e(W/P) at the primes W above P and zero at
		// the others, where the orders of a nonzero integer are nonnegative: so the
		// orders of x dominate them all exactly when they dominate those above P.
		onFibre := ctx.Lemma(Statement{
			Binders: "∀F E:field_ops(complex). ∀P:set(complex). ∀r:num. ∀x:complex.",
			Hypotheses: []string{
				"nf_extension(F, E)",
				"nf_prime(F, P)",
				"x ≠ &0",
				"∀Q:set(complex). 0 ≤ nf_order(E, Q, x)",
			},
			Conclusion: "(∀Q:set(complex). " +
				"    fractional_exponents(field_ring(E), nf_integers(E).carrier, «extendedPower», Q) ≤ " +
				"    nf_order(E, Q, x)) ⇔ " +
				"∀W:set(complex). " +
				"    W ∈ nf_fibre(F, E, P) ⇒ x = &0 ∨ int_of_num(r * nf_rel_e(F, E, P, W)) ≤ nf_order(E, W, x)",
		}, func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			r *Expr[Nat],
			x *Expr[Complex],
			extension, prime, nonzero, nonnegative Fact,
		) {
			span := a.TermAs[Set[Complex]]("ideal_span(nf_integers(E), P)")
			hosts := a.Have(
				"F and E are hosts",
				"nf_host(F) ∧ nf_host(E)",
				By(extension, NfExtensionDef.At(F, E)))
			extended := a.Have(
				"P𝒪_E is a nonzero ideal of the integers of E",
				"ring_ideal(nf_integers(E), ideal_span(nf_integers(E), P)) ∧ "+
					"ideal_span(nf_integers(E), P) ≠ {E.zero} ∧ "+
					"P ⊆ ideal_span(nf_integers(E), P)",
				By(extension, prime, ExtendedPrimeIdeal.At(F, E, P)))
			exponents := a.Have(
				"(P𝒪_E)ʳ is a nonzero ideal with r times the exponents of P𝒪_E",
				"ring_ideal(nf_integers(E), «extendedPower») ∧ "+
					"«extendedPower» ≠ {E.zero} ∧ "+
					"(∀Q:set(complex). "+
					"    fractional_exponents(field_ring(E), nf_integers(E).carrier, «extendedPower», Q) = "+
					"    r * "+
					"    fractional_exponents(field_ring(E), "+
					"        nf_integers(E).carrier, "+
					"        ideal_span(nf_integers(E), P), "+
					"        Q))",
				By(hosts, extended, IdealPowerExponents.At(E, span, r)))
			aboveP := a.Have(
				"at a prime W above P that exponent is r·e(W/P)",
				Statement{
					Binders: "∀W:set(complex).",
					Hypotheses: []string{
						"W ∈ nf_fibre(F, E, P)",
					},
					Conclusion: "fractional_exponents(field_ring(E), nf_integers(E).carrier, «extendedPower», W) = " +
						"r * nf_rel_e(F, E, P, W)",
				},
				Derive(func(b *Argument) {
					W := b.FixAs[Set[Complex]]("W")
					above := b.Assume()
					exponent := b.Have(
						"the exponent of P𝒪_E at W is e(W/P)",
						"fractional_exponents(field_ring(E), nf_integers(E).carrier, ideal_span(nf_integers(E), P), W) = "+
							"nf_rel_e(F, E, P, W)",
						By(extension, prime, above, ExtendedPrimeExponent.At(F, E, P, W)))
					b.Show(
						"so that of the r-th power is r times it",
						By(exponents, exponent, above, int_embed.OfNumMul.At(r, b.TermAs[Nat]("nf_rel_e(F, E, P, W)"))))
				}))
			a.Iff()
			a.Forward(
				"above P the bound is the exponent's",
				func(b *Argument, dominates Fact) {
					W := b.FixAs[Set[Complex]]("W")
					above := b.Assume()
					b.Show(
						"r·e(W/P) is the exponent at W",
						By(dominates.At(W), aboveP.At(W), above))
				})
			a.Backward(
				"the bounds above P extend to every prime",
				func(b *Argument, onP Fact) {
					Q := b.FixAs[Set[Complex]]("Q")
					b.Cases(b.TermAs[Bool]("Q ∈ nf_fibre(F, E, P)"))
					b.When(
						"above P the exponent is r·e(Q/P), which the order of x bounds",
						func(c *Argument, above Fact) {
							c.Show(
								"x being nonzero",
								By(onP.At(Q), aboveP.At(Q), above, nonzero))
						})
					b.Otherwise(
						"off P the exponent is zero, below the nonnegative order of x",
						func(c *Argument, off Fact) {
							c.Show(
								"P𝒪_E having exponent zero at Q",
								ByArith(
									exponents,
									nonnegative.At(Q),
									off,
									extension,
									prime,
									ExtendedPrimeExponentOffFibre.At(F, E, P, Q)))
						})
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			F, E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			r *Expr[Nat],
			x *Expr[Complex],
			extension, prime, integral Fact,
		) {
			upperIntegers := a.TermAs[RingOps[Complex]]("nf_integers(E)")
			span := a.TermAs[Set[Complex]]("ideal_span(nf_integers(E), P)")
			power := a.TermAs[Set[Complex]]("«extendedPower»")
			hosts := a.Have(
				"F and E are hosts",
				"nf_host(F) ∧ nf_host(E)",
				By(extension, NfExtensionDef.At(F, E)))
			zero := a.Have(
				"E has zero 0",
				"E.zero = complex_of_real(&0)",
				By(hosts, HostComplexOperations.At(E)))
			extended := a.Have(
				"P𝒪_E is a nonzero ideal of the integers of E",
				"ring_ideal(nf_integers(E), ideal_span(nf_integers(E), P)) ∧ "+
					"ideal_span(nf_integers(E), P) ≠ {E.zero} ∧ "+
					"P ⊆ ideal_span(nf_integers(E), P)",
				By(extension, prime, ExtendedPrimeIdeal.At(F, E, P)))
			exponents := a.Have(
				"(P𝒪_E)ʳ is a nonzero ideal with r times the exponents of P𝒪_E",
				"ring_ideal(nf_integers(E), «extendedPower») ∧ "+
					"«extendedPower» ≠ {E.zero} ∧ "+
					"(∀Q:set(complex). "+
					"    fractional_exponents(field_ring(E), nf_integers(E).carrier, «extendedPower», Q) = "+
					"    r * "+
					"    fractional_exponents(field_ring(E), "+
					"        nf_integers(E).carrier, "+
					"        ideal_span(nf_integers(E), P), "+
					"        Q))",
				By(hosts, extended, IdealPowerExponents.At(E, span, r)))
			a.Cases(a.TermAs[Bool]("x = &0"))
			a.When(
				"0 lies in the ideal and meets the bound",
				func(b *Argument, isZero Fact) {
					b.Show(
						"both sides hold",
						By(
							isZero,
							zero,
							IntegerRingProjections.At(E),
							exponents,
							ring_ideal.IdealZero.At(upperIntegers, power)))
				})
			a.Otherwise(
				"a nonzero x lies in the ideal when its orders dominate the exponents",
				func(b *Argument, nonzero Fact) {
					xNonzero := b.Have(
						"x ≠ 0 in E",
						"x ≠ E.zero",
						By(Normalized, nonzero, zero))
					_, factors := b.ObtainAs[Fun[Set[Complex], Nat]](
						"(x) factors with the orders of x as exponents",
						"∃v:(set(complex) → num). "+
							"    finite(fun_support(0, v)) ∧ "+
							"    (∀Q:set(complex). v(Q) ≠ 0 ⇒ nf_prime(E, Q)) ∧ "+
							"    image(E.mul(x), nf_integers(E).carrier) = ideal_exponent_product(nf_integers(E), v) ∧ "+
							"    (∀Q:set(complex). nf_order(E, Q, x) = v(Q))",
						By(hosts, xNonzero, integral, IntegralPrincipalFactorization.At(E, x)),
						Named("v"))
					nonnegative := b.Have(
						"so its orders are natural numbers",
						"∀Q:set(complex). 0 ≤ nf_order(E, Q, x)",
						b.ForEach(func(Q *Expr[Set[Complex]]) Action {
							return ByArith(factors)
						}))
					membership := b.Have(
						"x lies in (P𝒪_E)ʳ exactly when its orders dominate the exponents of (P𝒪_E)ʳ",
						"x ∈ «extendedPower» ⇔ "+
							"∀Q:set(complex). "+
							"    fractional_exponents(field_ring(E), nf_integers(E).carrier, «extendedPower», Q) ≤ "+
							"    nf_order(E, Q, x)",
						By(hosts, integral, xNonzero, exponents, IdealMembershipByOrders.At(E, x, power)))
					b.Show(
						"which they do exactly when they meet the bounds above P",
						By(membership, extension, prime, nonzero, nonnegative, At(onFibre, F, E, P, r, x)))
				})
		})
	}),
})}
