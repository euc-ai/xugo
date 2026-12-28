// prime_ideals.go — the nonzero primes of the integers of a host and the
// factorization of nonzero ideals into them: a nonzero ideal is a finite product
// of nonzero primes whose exponents are its fractional exponents, the exponents
// of a principal ideal are the orders of its generator, and membership in an
// ideal, a prime power above all, is read off those orders; powers of two
// distinct primes are comaximal.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_ideals"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// NonzeroPrimeIdeal — a nonzero prime of the integers of a host is a maximal and
// invertible ideal of them, other than the zero ideal and inside the integers.
var NonzeroPrimeIdeal = nonzeroPrimeIdealThm{family.Add(registry.ProofEntry{
	Name: "NonzeroPrimeIdeal",
	Key:  "prop_65769f9caed821cd",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "prime_ideal(nf_integers(K), P) ∧ " +
			"ring_ideal(nf_integers(K), P) ∧ " +
			"maximal_ideal(nf_integers(K), P) ∧ " +
			"P ≠ {K.zero} ∧ " +
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, P) ∧ " +
			"P ⊆ nf_integers(K).carrier",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], host, prime Fact) {
		integers := a.TermAs[module_record.RingOps[Complex]]("nf_integers(K)")
		primeIdeal := a.Have(
			"P is a prime ideal of the integers other than the zero ideal",
			"prime_ideal(nf_integers(K), P) ∧ ring_ideal(nf_integers(K), P) ∧ P ≠ {K.zero}",
			By(host, prime, NfPrimeDef.At(K, P), HostOperations.At(K), ring_ideal.PrimeIdealIdeal))
		invertible := a.Have(
			"a nonzero ideal of the integers is invertible",
			"invertible_fractional(field_ring(K), nf_integers(K).carrier, P)",
			By(host, primeIdeal, IntegerRingProjections.At(K), NonzeroIdealInvertible.At(K, P)))
		a.Show(
			"a nonzero prime is maximal, and an ideal lies in the integers",
			By(
				primeIdeal,
				invertible,
				host,
				prime,
				NonzeroPrimeMaximal.At(K, P),
				ring_ideal.IdealSubset.At(integers, P)))
	}),
})}

// PrimeProductExponents — an ideal that is a finite product of nonzero primes has
// the exponents of the product as its fractional exponents.
var PrimeProductExponents = primeProductExponentsThm{family.Add(registry.ProofEntry{
	Name: "PrimeProductExponents",
	Key:  "prop_e51ffae6e6a310b5",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex). ∀v:(set(complex) → num).",
		Hypotheses: []string{
			"nf_host(K)",
			"finite(fun_support(0, v))",
			"∀Q:set(complex). v(Q) ≠ 0 ⇒ nf_prime(K, Q)",
			"I = ideal_exponent_product(nf_integers(K), v)",
		},
		Conclusion: "fractional_exponents(field_ring(K), nf_integers(K).carrier, I) = " +
			"λQ:set(complex). int_of_num(v(Q))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		I *Expr[Set[Complex]],
		v *Arrow[Set[Complex], Nat],
		host, finite, primes, product Fact,
	) {
		maximal := a.Have(
			"each prime of the product is a nonzero maximal ideal",
			"∀Q:set(complex). v(Q) ≠ 0 ⇒ maximal_ideal(nf_integers(K), Q) ∧ Q ≠ {K.zero}",
			Derive(func(b *Argument) {
				Q := b.FixAs[Set[Complex]]("Q")
				occurs := b.Assume()
				b.Show(
					"a nonzero prime is a nonzero maximal ideal",
					By(host, occurs, primes.At(Q), NonzeroPrimeIdeal.At(K, Q)))
			}))
		a.Show(
			"the exponents of a product of maximal ideals of a Dedekind subring are its exponents",
			By(
				Normalized,
				product,
				host,
				IntegersDedekind.At(K),
				finite,
				maximal,
				ideal_factorization.IntegralProductExponents.At(
					K, a.TermAs[Set[Complex]]("nf_integers(K).carrier"), v)))
	}),
})}

// IntegralIdealFactorization — a nonzero ideal of the integers is a finite
// product of nonzero primes, whose exponents are its fractional exponents.
var IntegralIdealFactorization = integralIdealFactorizationThm{family.Add(registry.ProofEntry{
	Name: "IntegralIdealFactorization",
	Key:  "prop_f8cc0c4b9bac5b39",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"ring_ideal(nf_integers(K), I)",
			"I ≠ {K.zero}",
		},
		Conclusion: "∃v:(set(complex) → num). " +
			"    finite(fun_support(0, v)) ∧ " +
			"    (∀Q:set(complex). v(Q) ≠ 0 ⇒ nf_prime(K, Q)) ∧ " +
			"    I = ideal_exponent_product(nf_integers(K), v) ∧ " +
			"    fractional_exponents(field_ring(K), nf_integers(K).carrier, I) = " +
			"    λQ:set(complex). int_of_num(v(Q))",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], I *Expr[Set[Complex]], host, ideal, nonzero Fact) {
		integral := a.Have(
			"I is an ideal of the ring of integers of K",
			"ring_ideal(restrict_ring(field_ring(K), ring_of_integers(field_ring(K))), I)",
			By(Normalized, ideal, NfIntegersDef.At(K)))
		v, factorization := a.ObtainAs[Fun[Set[Complex], Nat]](
			"a nonzero ideal of a number ring is a finite product of nonzero primes",
			"∃v:(set(complex) → num). "+
				"    finite(fun_support(0, v)) ∧ "+
				"    (∀Q:set(complex). "+
				"        v(Q) ≠ 0 ⇒ "+
				"        prime_ideal(restrict_ring(field_ring(K), ring_of_integers(field_ring(K))), Q) ∧ "+
				"        Q ≠ {K.zero}) ∧ "+
				"    I = ideal_exponent_product(restrict_ring(field_ring(K), ring_of_integers(field_ring(K))), v)",
			By(host, IntegersSubring.At(K), integral, nonzero, number_ideals.NumberRingFactorization.At(K, I)),
			Named("v"))
		primes := a.Have(
			"the primes of the factorization are primes of K",
			"∀Q:set(complex). v(Q) ≠ 0 ⇒ nf_prime(K, Q)",
			Derive(func(b *Argument) {
				Q := b.FixAs[Set[Complex]]("Q")
				occurs := b.Assume()
				b.Show(
					"a nonzero prime ideal of the integers is a prime of K",
					By(
						Normalized,
						host,
						factorization,
						occurs,
						HostOperations.At(K),
						NfIntegersDef.At(K),
						NfPrimeDef.At(K, Q)))
			}))
		product := a.Have(
			"so I is the product of the primes over the integers of K",
			"I = ideal_exponent_product(nf_integers(K), v)",
			By(Normalized, factorization, NfIntegersDef.At(K)))
		a.Take(v)
		a.Show(
			"and the exponents of the product are its fractional exponents",
			By(factorization, primes, product, host, PrimeProductExponents.At(K, I, v)))
	}),
})}

// IntegralPrincipalFactorization — the principal ideal of a nonzero algebraic
// integer x is a finite product of nonzero primes whose exponents are the
// orders of x.
var IntegralPrincipalFactorization = integralPrincipalFactorizationThm{family.Add(registry.ProofEntry{
	Name: "IntegralPrincipalFactorization",
	Key:  "prop_e8fd7f47b2fd4297",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ nf_integers(K).carrier",
			"x ≠ K.zero",
		},
		Conclusion: "∃v:(set(complex) → num). " +
			"    finite(fun_support(0, v)) ∧ " +
			"    (∀Q:set(complex). v(Q) ≠ 0 ⇒ nf_prime(K, Q)) ∧ " +
			"    image(K.mul(x), nf_integers(K).carrier) = ideal_exponent_product(nf_integers(K), v) ∧ " +
			"    (∀Q:set(complex). nf_order(K, Q, x) = v(Q))",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], x *Expr[Complex], host, integral, nonzero Fact) {
		principal := GroupPremises(host, integral, IntegralPrincipalIdeal.At(K, x))
		nonzeroIdeal := a.Have(
			"(x) is not the zero ideal, as it contains x",
			"image(K.mul(x), nf_integers(K).carrier) ≠ {K.zero}",
			BySets(nonzero, principal))
		v, factorization := a.ObtainAs[Fun[Set[Complex], Nat]](
			"(x) is a finite product of nonzero primes with its fractional exponents",
			"∃v:(set(complex) → num). "+
				"    finite(fun_support(0, v)) ∧ "+
				"    (∀Q:set(complex). v(Q) ≠ 0 ⇒ nf_prime(K, Q)) ∧ "+
				"    image(K.mul(x), nf_integers(K).carrier) = ideal_exponent_product(nf_integers(K), v) ∧ "+
				"    fractional_exponents(field_ring(K), "+
				"        nf_integers(K).carrier, "+
				"        image(K.mul(x), nf_integers(K).carrier)) = "+
				"    λQ:set(complex). int_of_num(v(Q))",
			By(
				host,
				principal,
				nonzeroIdeal,
				IntegralIdealFactorization.At(
					K, a.TermAs[Set[Complex]]("image(K.mul(x), nf_integers(K).carrier)"))),
			Named("v"))
		orders := a.Have(
			"the orders of x are the fractional exponents of (x)",
			"∀Q:set(complex). nf_order(K, Q, x) = v(Q)",
			a.ForEach(func(Q *Expr[Set[Complex]]) Action {
				return By(factorization, NfOrderDef.At(K, Q, x))
			}))
		a.Take(v)
		a.Show(
			"so the factorization of (x) has the orders of x as exponents",
			By(orders, factorization))
	}),
})}

// IdealMembershipByOrders — a nonzero algebraic integer x lies in a nonzero ideal
// I exactly when its order at each prime is at least the exponent of I there.
var IdealMembershipByOrders = idealMembershipByOrdersThm{family.Add(registry.ProofEntry{
	Name: "IdealMembershipByOrders",
	Key:  "prop_93b66c6d070b2627",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀x:complex. ∀I:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"x ∈ nf_integers(K).carrier",
			"x ≠ K.zero",
			"ring_ideal(nf_integers(K), I)",
			"I ≠ {K.zero}",
		},
		Conclusion: "x ∈ I ⇔ " +
			"∀Q:set(complex). " +
			"    fractional_exponents(field_ring(K), nf_integers(K).carrier, I, Q) ≤ nf_order(K, Q, x)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		x *Expr[Complex],
		I *Expr[Set[Complex]],
		host, integral, nonzero, ideal, nonzeroIdeal Fact,
	) {
		integers := a.TermAs[module_record.RingOps[Complex]]("nf_integers(K)")
		principalIdeal := a.TermAs[Set[Complex]]("image(K.mul(x), nf_integers(K).carrier)")
		principal := GroupPremises(host, integral, IntegralPrincipalIdeal.At(K, x))
		nonzeroPrincipal := a.Have(
			"(x) is not the zero ideal, as it contains x",
			"image(K.mul(x), nf_integers(K).carrier) ≠ {K.zero}",
			BySets(nonzero, principal))
		generated := a.Have(
			"(x) ⊆ I exactly when x ∈ I",
			"image(K.mul(x), nf_integers(K).carrier) ⊆ I ⇔ x ∈ I",
			BySets(ideal, principal, ring_ideal.SpanLeast.At(integers, a.TermAs[Set[Complex]]("{x}"), I)))
		dominates := a.Have(
			"(x) ⊆ I exactly when the exponents of (x) dominate those of I",
			"image(K.mul(x), nf_integers(K).carrier) ⊆ I ⇔ "+
				"∀Q:set(complex). "+
				"    fractional_exponents(field_ring(K), nf_integers(K).carrier, I, Q) ≤ "+
				"    fractional_exponents(field_ring(K), "+
				"        nf_integers(K).carrier, "+
				"        image(K.mul(x), nf_integers(K).carrier), "+
				"        Q)",
			By(
				host,
				principal,
				nonzeroPrincipal,
				ideal,
				nonzeroIdeal,
				IdealContainmentExponents.At(K, principalIdeal, I)))
		a.Show(
			"and the exponents of (x) are the orders of x",
			Simp(Fwd(NfOrderDef)),
			By(generated, dominates))
	}),
})}

// PrimePowerExponents — the power Pⁿ of a nonzero prime is a nonzero ideal of the
// integers whose exponent is n at P and zero at every other prime.
var PrimePowerExponents = primePowerExponentsThm{family.Add(registry.ProofEntry{
	Name: "PrimePowerExponents",
	Key:  "prop_d0e673704df445e0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "ring_ideal(nf_integers(K), ideal_pow(nf_integers(K), P, n)) ∧ " +
			"ideal_pow(nf_integers(K), P, n) ≠ {K.zero} ∧ " +
			"fractional_exponents(field_ring(K), nf_integers(K).carrier, ideal_pow(nf_integers(K), P, n)) = " +
			"λQ:set(complex). int_of_num(COND(Q = P, n, 0))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		n *Expr[Nat],
		host, prime Fact,
	) {
		integers := a.TermAs[module_record.RingOps[Complex]]("nf_integers(K)")
		carrier := a.TermAs[Set[Complex]]("nf_integers(K).carrier")
		power := a.TermAs[Set[Complex]]("ideal_pow(nf_integers(K), P, n)")
		fractionalPower := a.TermAs[Set[Complex]](
			"monoid_pow(fractional_mul(field_ring(K), nf_integers(K).carrier), nf_integers(K).carrier, P, n)")
		structure := a.Have(
			"K is a field and its integers a commutative subring",
			"field_on(K) ∧ "+
				"subring(field_ring(K), nf_integers(K).carrier) ∧ "+
				"nf_integers(K) = restrict_ring(field_ring(K), nf_integers(K).carrier) ∧ "+
				"comm_ring_on(nf_integers(K))",
			By(host, IntegersSubring.At(K), IntegersCommRing.At(K)))
		primeIdeal := GroupPremises(host, prime, NonzeroPrimeIdeal.At(K, P))
		powerIdeal := a.Have(
			"Pⁿ is an ideal",
			"ring_ideal(nf_integers(K), ideal_pow(nf_integers(K), P, n))",
			By(structure, primeIdeal, ring_ideal.IdealPowIdeal.At(integers, P, n)))
		asFractional := a.Have(
			"Pⁿ is the n-th power of P as a fractional ideal",
			"ideal_pow(nf_integers(K), P, n) = "+
				"monoid_pow(fractional_mul(field_ring(K), nf_integers(K).carrier), nf_integers(K).carrier, P, n)",
			By(structure, primeIdeal, ideal_factorization.IntegralPowAsFractional.At(K, carrier, P, n)))
		invertible := a.Have(
			"a power of an invertible ideal is invertible",
			"invertible_fractional(field_ring(K), "+
				"    nf_integers(K).carrier, "+
				"    monoid_pow(fractional_mul(field_ring(K), nf_integers(K).carrier), "+
				"        nf_integers(K).carrier, "+
				"        P, "+
				"        n))",
			By(structure, primeIdeal, fractional_ideal.InvertibleIdealPowers.At(K, carrier, P, n)))
		nonzero := a.Have(
			"so Pⁿ is not the zero ideal",
			"ideal_pow(nf_integers(K), P, n) ≠ {K.zero}",
			BySets(
				structure,
				asFractional,
				invertible,
				fractional_ideal.InvertibleFractionalNonzero.At(K, carrier, fractionalPower)))
		onlyP := a.Have(
			"the vector n·[P] is nonzero at P alone",
			"∀Q:set(complex). COND(Q = P, n, 0) ≠ 0 ⇒ Q = P",
			Derive(func(b *Argument) {
				b.FixAs[Set[Complex]]("Q")
				occurs := b.Assume()
				b.Show(
					"away from P the entry is zero",
					By(Normalized, occurs))
			}))
		supportInP := a.Have(
			"so its support lies in {P}",
			"fun_support(0, λQ:set(complex). COND(Q = P, n, 0)) ⊆ {P}",
			BySets(onlyP))
		finite := a.Have(
			"and is finite",
			"finite(fun_support(0, λQ:set(complex). COND(Q = P, n, 0)))",
			By(
				supportInP,
				finite_set.FiniteSing.At(P),
				finite_set.FiniteSubset.At(
					a.TermAs[Set[Set[Complex]]]("fun_support(0, λQ:set(complex). COND(Q = P, n, 0))"),
					a.TermAs[Set[Set[Complex]]]("{P}"))))
		primes := a.Have(
			"its support consists of primes",
			"∀Q:set(complex). COND(Q = P, n, 0) ≠ 0 ⇒ nf_prime(K, Q)",
			Derive(func(b *Argument) {
				Q := b.FixAs[Set[Complex]]("Q")
				occurs := b.Assume()
				b.Show(
					"the only prime of the support is P",
					By(Normalized, prime, occurs, onlyP.At(Q)))
			}))
		product := a.Have(
			"Pⁿ is the exponent product of n·[P]",
			"ideal_pow(nf_integers(K), P, n) = "+
				"ideal_exponent_product(nf_integers(K), λQ:set(complex). COND(Q = P, n, 0))",
			By(structure, primeIdeal, ideal_factorization.IdealPowExponentProduct.At(integers, P, n)))
		a.Show(
			"so the exponents of Pⁿ are n·[P]",
			By(
				powerIdeal,
				nonzero,
				host,
				finite,
				primes,
				product,
				PrimeProductExponents.At(
					K,
					power,
					a.TermAs[Fun[Set[Complex], Nat]]("λQ:set(complex). COND(Q = P, n, 0)"))))
	}),
})}

// PrimePowerMembership — an algebraic integer x lies in the power Pⁿ of a nonzero
// prime exactly when x is zero or its order at P is at least n.
var PrimePowerMembership = primePowerMembershipThm{family.Add(registry.ProofEntry{
	Name: "PrimePowerMembership",
	Key:  "prop_d8b8b8cc790dd79e",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n:num. ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"x ∈ nf_integers(K).carrier",
		},
		Conclusion: "x ∈ ideal_pow(nf_integers(K), P, n) ⇔ x = K.zero ∨ n ≤ nf_order(K, P, x)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		n *Expr[Nat],
		x *Expr[Complex],
		host, prime, integral Fact,
	) {
		integers := a.TermAs[module_record.RingOps[Complex]]("nf_integers(K)")
		power := a.TermAs[Set[Complex]]("ideal_pow(nf_integers(K), P, n)")
		exponents := PrimePowerExponents.At(K, P, n)
		a.Cases(a.TermAs[Bool]("x = K.zero"))
		a.When(
			"zero lies in every ideal",
			func(b *Argument, zero Fact) {
				b.Show(
					"so 0 lies in Pⁿ",
					By(
						Normalized,
						zero,
						host,
						prime,
						exponents,
						IntegerRingProjections.At(K),
						ring_ideal.IdealZero.At(integers, power)))
			})
		a.Otherwise(
			"a nonzero x is compared with the exponents of Pⁿ",
			func(b *Argument, nonzero Fact) {
				_, xFactors := b.ObtainAs[Fun[Set[Complex], Nat]](
					"(x) factors with the orders of x as exponents",
					"∃v:(set(complex) → num). "+
						"    finite(fun_support(0, v)) ∧ "+
						"    (∀Q:set(complex). v(Q) ≠ 0 ⇒ nf_prime(K, Q)) ∧ "+
						"    image(K.mul(x), nf_integers(K).carrier) = ideal_exponent_product(nf_integers(K), v) ∧ "+
						"    (∀Q:set(complex). nf_order(K, Q, x) = v(Q))",
					By(host, integral, nonzero, IntegralPrincipalFactorization.At(K, x)),
					Named("v"))
				nonnegative := b.Have(
					"so the orders of x are nonnegative",
					"∀Q:set(complex). 0 ≤ nf_order(K, Q, x)",
					b.ForEach(func(Q *Expr[Set[Complex]]) Action { return ByArith(xFactors) }))
				membership := b.Have(
					"x ∈ Pⁿ exactly when the orders of x bound the exponents of Pⁿ",
					"x ∈ ideal_pow(nf_integers(K), P, n) ⇔ "+
						"∀Q:set(complex). "+
						"    fractional_exponents(field_ring(K), "+
						"        nf_integers(K).carrier, "+
						"        ideal_pow(nf_integers(K), P, n), "+
						"        Q) ≤ "+
						"    nf_order(K, Q, x)",
					By(host, prime, integral, nonzero, exponents, IdealMembershipByOrders.At(K, x, power)))
				atP := b.Have(
					"the exponent of Pⁿ is n at P and zero elsewhere",
					"∀Q:set(complex). "+
						"    fractional_exponents(field_ring(K), "+
						"        nf_integers(K).carrier, "+
						"        ideal_pow(nf_integers(K), P, n), "+
						"        Q) = "+
						"    COND(Q = P, n, 0)",
					b.ForEach(func(Q *Expr[Set[Complex]]) Action { return By(host, prime, exponents) }))
				bound := b.Have(
					"those bounds come down to the one at P",
					"(∀Q:set(complex). "+
						"    fractional_exponents(field_ring(K), "+
						"        nf_integers(K).carrier, "+
						"        ideal_pow(nf_integers(K), P, n), "+
						"        Q) ≤ "+
						"    nf_order(K, Q, x)) ⇔ "+
						"n ≤ nf_order(K, P, x)",
					Derive(func(c *Argument) {
						c.Iff()
						c.Forward(
							"read the bound at P",
							func(d *Argument, everywhere Fact) {
								d.Show(
									"at P the exponent is n",
									By(atP.At(P), everywhere.At(P)))
							})
						c.Backward(
							"check the bound at every prime",
							func(d *Argument, atPBound Fact) {
								Q := d.FixAs[Set[Complex]]("Q")
								d.Cases(d.TermAs[Bool]("Q = P"))
								d.When(
									"at P it is the bound assumed",
									func(e *Argument, isP Fact) {
										e.Show(
											"the exponent at P is n",
											By(isP, atP.At(Q), atPBound))
									})
								d.Otherwise(
									"elsewhere the exponent is zero and the order nonnegative",
									func(e *Argument, notP Fact) {
										e.Show(
											"zero is at most the order",
											By(notP, atP.At(Q), nonnegative.At(Q)))
									})
							})
					}))
				b.Show(
					"so x ∈ Pⁿ exactly when n is at most the order of x at P",
					By(nonzero, membership, bound))
			})
	}),
})}

// PrimeFirstPowers — the first power of a nonzero prime is the prime itself, and
// its square lies inside it.
var PrimeFirstPowers = primeFirstPowersThm{family.Add(registry.ProofEntry{
	Name: "PrimeFirstPowers",
	Key:  "prop_2676bef606bdf9fd",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "ideal_pow(nf_integers(K), P, 1) = P ∧ ideal_pow(nf_integers(K), P, 2) ⊆ P",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], host, prime Fact) {
		integers := a.TermAs[module_record.RingOps[Complex]]("nf_integers(K)")
		carrier := a.TermAs[Set[Complex]]("nf_integers(K).carrier")
		ring := GroupPremises(host, IntegersCommRing.At(K))
		ideal := a.Have(
			"P is an ideal of the integers",
			"ring_ideal(nf_integers(K), P) ∧ P ⊆ nf_integers(K).carrier",
			By(host, prime, NonzeroPrimeIdeal.At(K, P)))
		commute := a.Have(
			"P · 𝒪 = 𝒪 · P",
			"ideal_mul(nf_integers(K), P, nf_integers(K).carrier) = "+
				"ideal_mul(nf_integers(K), nf_integers(K).carrier, P)",
			BySets(ring, ideal, ring_ideal.IdealMulComm.At(integers, P, carrier)))
		first := a.Have(
			"P¹ = P · 𝒪 = P",
			"ideal_pow(nf_integers(K), P, 1) = P",
			By(
				Normalized,
				ring,
				ideal,
				commute,
				ring_ideal.IdealPowSuc.At(integers, P, a.TermAs[Nat]("0")),
				ring_ideal.IdealPowZero.At(integers, P),
				ring_ideal.IdealMulOne.At(integers, P),
				nat_arith.OneIsSucZero))
		square := a.Have(
			"P² = P · P",
			"ideal_pow(nf_integers(K), P, 2) = ideal_mul(nf_integers(K), P, P)",
			By(first, ring_ideal.IdealPowSuc.At(integers, P, a.TermAs[Nat]("1")), nat_arith.Two))
		a.Show(
			"and P · P lies in P",
			BySets(ring, ideal, first, square, ring_ideal.IdealMulSubsetInter.At(integers, P, P)))
	}),
})}

// IntegralOrder — a nonzero algebraic integer has nonnegative order at a nonzero
// prime, and order zero there when the prime does not contain it.
var IntegralOrder = integralOrderThm{family.Add(registry.ProofEntry{
	Name: "IntegralOrder",
	Key:  "prop_418cbe5567180757",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"x ∈ nf_integers(K).carrier",
			"x ≠ K.zero",
		},
		Conclusion: "0 ≤ nf_order(K, P, x) ∧ (x ∉ P ⇒ nf_order(K, P, x) = 0)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		x *Expr[Complex],
		host, prime, integral, nonzero Fact,
	) {
		_, factors := a.ObtainAs[Fun[Set[Complex], Nat]](
			"(x) factors with the orders of x as exponents",
			"∃v:(set(complex) → num). "+
				"    finite(fun_support(0, v)) ∧ "+
				"    (∀Q:set(complex). v(Q) ≠ 0 ⇒ nf_prime(K, Q)) ∧ "+
				"    image(K.mul(x), nf_integers(K).carrier) = ideal_exponent_product(nf_integers(K), v) ∧ "+
				"    (∀Q:set(complex). nf_order(K, Q, x) = v(Q))",
			By(host, integral, nonzero, IntegralPrincipalFactorization.At(K, x)),
			Named("v"))
		nonnegative := a.Have(
			"so the order of x at P is a natural number",
			"0 ≤ nf_order(K, P, x)",
			ByArith(factors))
		inP := a.Have(
			"x lies in P = P¹ exactly when its order there is at least one",
			"x ∈ P ⇔ 1 ≤ nf_order(K, P, x)",
			By(
				host,
				prime,
				integral,
				nonzero,
				PrimeFirstPowers.At(K, P),
				PrimePowerMembership.At(K, P, a.TermAs[Nat]("1"), x)))
		a.Show(
			"so off P the order is zero",
			ByArith(nonnegative, inP))
	}),
})}

// PrimeUniformizer — a nonzero prime contains an element of order one at it.
var PrimeUniformizer = primeUniformizerThm{family.Add(registry.ProofEntry{
	Name: "PrimeUniformizer",
	Key:  "prop_1527528e755cc53",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "∃t:complex. t ∈ P ∧ t ≠ K.zero ∧ nf_order(K, P, t) = 1",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], host, prime Fact) {
		powers := GroupPremises(host, prime, PrimeFirstPowers.At(K, P))
		first := a.Have(
			"the exponent of P¹ at P is one",
			"fractional_exponents(field_ring(K), "+
				"    nf_integers(K).carrier, "+
				"    ideal_pow(nf_integers(K), P, 1), "+
				"    P) = "+
				"1",
			By(host, prime, PrimePowerExponents.At(K, P, a.TermAs[Nat]("1"))))
		second := a.Have(
			"the exponent of P² at P is two",
			"fractional_exponents(field_ring(K), "+
				"    nf_integers(K).carrier, "+
				"    ideal_pow(nf_integers(K), P, 2), "+
				"    P) = "+
				"2",
			By(host, prime, PrimePowerExponents.At(K, P, a.TermAs[Nat]("2"))))
		distinct := a.Have(
			"so P ≠ P²",
			"P ≠ ideal_pow(nf_integers(K), P, 2)",
			Derive(func(b *Argument) {
				equal := b.SupposeNot()
				b.Show(
					"P = P² would give P¹ and P² one exponent at P, but one is not two",
					ByArith(Normalized, equal, powers, first, second))
			}))
		t, outside := a.ObtainAs[Complex](
			"so P has an element outside P²",
			"∃t:complex. t ∈ P ∧ t ∉ ideal_pow(nf_integers(K), P, 2)",
			BySets(powers, distinct),
			Named("t"))
		integral := a.Have(
			"t is an algebraic integer",
			"t ∈ nf_integers(K).carrier",
			BySets(outside, host, prime, NonzeroPrimeIdeal.At(K, P)))
		bounds := a.Have(
			"t is nonzero, of order at least one and not at least two",
			"t ≠ K.zero ∧ 1 ≤ nf_order(K, P, t) ∧ ¬(2 ≤ nf_order(K, P, t))",
			By(
				host,
				prime,
				powers,
				outside,
				integral,
				PrimePowerMembership.At(K, P, a.TermAs[Nat]("1"), t),
				PrimePowerMembership.At(K, P, a.TermAs[Nat]("2"), t)))
		a.Take(t)
		a.Show(
			"so t has order one at P",
			ByArith(outside, bounds))
	}),
})}

// IdealContainmentExponents — a nonzero ideal I of the integers lies in a nonzero
// ideal J exactly when the exponent of I at every prime is at least that of J.
var IdealContainmentExponents = idealContainmentExponentsThm{family.Add(registry.ProofEntry{
	Name: "IdealContainmentExponents",
	Key:  "prop_a0c8dcafcfd45b3e",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀I J:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"ring_ideal(nf_integers(K), I)",
			"I ≠ {K.zero}",
			"ring_ideal(nf_integers(K), J)",
			"J ≠ {K.zero}",
		},
		Conclusion: "I ⊆ J ⇔ " +
			"∀Q:set(complex). " +
			"    fractional_exponents(field_ring(K), nf_integers(K).carrier, J, Q) ≤ " +
			"    fractional_exponents(field_ring(K), nf_integers(K).carrier, I, Q)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		I, J *Expr[Set[Complex]],
		host, idealI, nonzeroI, idealJ, nonzeroJ Fact,
	) {
		structure := GroupPremises(host, IntegersSubring.At(K))
		v, iFactors := a.ObtainAs[Fun[Set[Complex], Nat]](
			"I factors with its fractional exponents",
			"∃v:(set(complex) → num). "+
				"    finite(fun_support(0, v)) ∧ "+
				"    (∀Q:set(complex). v(Q) ≠ 0 ⇒ nf_prime(K, Q)) ∧ "+
				"    I = ideal_exponent_product(nf_integers(K), v) ∧ "+
				"    fractional_exponents(field_ring(K), nf_integers(K).carrier, I) = "+
				"    λQ:set(complex). int_of_num(v(Q))",
			By(host, idealI, nonzeroI, IntegralIdealFactorization.At(K, I)),
			Named("v"))
		w, jFactors := a.ObtainAs[Fun[Set[Complex], Nat]](
			"J factors with its fractional exponents",
			"∃w:(set(complex) → num). "+
				"    finite(fun_support(0, w)) ∧ "+
				"    (∀Q:set(complex). w(Q) ≠ 0 ⇒ nf_prime(K, Q)) ∧ "+
				"    J = ideal_exponent_product(nf_integers(K), w) ∧ "+
				"    fractional_exponents(field_ring(K), nf_integers(K).carrier, J) = "+
				"    λQ:set(complex). int_of_num(w(Q))",
			By(host, idealJ, nonzeroJ, IntegralIdealFactorization.At(K, J)),
			Named("w"))
		vPrimes := a.Have(
			"the primes of I are maximal and invertible",
			Statement{
				Binders: "∀Q:set(complex).",
				Hypotheses: []string{
					"v(Q) ≠ 0",
				},
				Conclusion: "maximal_ideal(restrict_ring(field_ring(K), nf_integers(K).carrier), Q) ∧ " +
					"invertible_fractional(field_ring(K), nf_integers(K).carrier, Q)",
			},
			Derive(func(b *Argument) {
				Q := b.FixAs[Set[Complex]]("Q")
				occurs := b.Assume()
				b.Show(
					"a nonzero prime is maximal and invertible",
					By(Normalized, host, structure, iFactors, occurs, NonzeroPrimeIdeal.At(K, Q)))
			}))
		wPrimes := a.Have(
			"the primes of J are maximal and invertible",
			Statement{
				Binders: "∀Q:set(complex).",
				Hypotheses: []string{
					"w(Q) ≠ 0",
				},
				Conclusion: "maximal_ideal(restrict_ring(field_ring(K), nf_integers(K).carrier), Q) ∧ " +
					"invertible_fractional(field_ring(K), nf_integers(K).carrier, Q)",
			},
			Derive(func(b *Argument) {
				Q := b.FixAs[Set[Complex]]("Q")
				occurs := b.Assume()
				b.Show(
					"a nonzero prime is maximal and invertible",
					By(Normalized, host, structure, jFactors, occurs, NonzeroPrimeIdeal.At(K, Q)))
			}))
		compare := a.Have(
			"the exponents of the factorizations are the fractional exponents",
			"∀Q:set(complex). "+
				"    w(Q) ≤ v(Q) ⇔ "+
				"    fractional_exponents(field_ring(K), nf_integers(K).carrier, J, Q) ≤ "+
				"    fractional_exponents(field_ring(K), nf_integers(K).carrier, I, Q)",
			Derive(func(b *Argument) {
				b.FixAs[Set[Complex]]("Q")
				b.Show(
					"compare the two exponents as integers",
					By(
						Normalized,
						iFactors,
						jFactors,
						int_embed.OfNumLe.At(b.TermAs[Nat]("w(Q)"), b.TermAs[Nat]("v(Q)"))))
			}))
		a.Show(
			"a product of primes lies in another exactly when its exponents dominate",
			By(
				structure,
				iFactors,
				jFactors,
				vPrimes,
				wPrimes,
				compare,
				ideal_factorization.IdealContainmentByExponents.At(
					K, a.TermAs[Set[Complex]]("nf_integers(K).carrier"), v, w)))
	}),
})}

// RationalPrimeUnique — a nonzero prime contains at most one rational prime, the
// rational prime below it.
var RationalPrimeUnique = rationalPrimeUniqueThm{family.Add(registry.ProofEntry{
	Name: "RationalPrimeUnique",
	Key:  "prop_df0fb5be35664bad",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n m:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"nat_prime(n)",
			"nat_prime(m)",
			"complex_of_real(&n) ∈ P",
			"complex_of_real(&m) ∈ P",
		},
		Conclusion: "n = m",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		n, m *Expr[Nat],
		host, prime, primeN, primeM, nInP, mInP Fact,
	) {
		aboveN := a.Have(
			"P lies above n",
			"P ∈ nf_above(K, n)",
			BySets(prime, nInP, NfAboveDef.At(K, n)))
		aboveM := a.Have(
			"and above m",
			"P ∈ nf_above(K, m)",
			BySets(prime, mInP, NfAboveDef.At(K, m)))
		a.Show(
			"each is the rational prime below P",
			By(host, prime, primeN, primeM, aboveN, aboveM, ResidueDegree.At(K, P)))
	}),
})}

// PrimePowersComaximal — powers of two distinct primes of a number field are
// comaximal: the ideal they generate together is the whole ring of integers.
// Q is no subset of P: the maximal ideal Q inside the proper ideal P would be
// P. So some e of Q lies outside P. Its power eⁿ has order at least n at Q, so
// lies in Qⁿ, and lies outside the prime P, so it is a unit modulo Pᵐ:
// one = c·eⁿ + t with t ∈ Pᵐ and c·eⁿ ∈ Qⁿ.
var PrimePowersComaximal = primePowersComaximalThm{family.Add(registry.ProofEntry{
	Name: "PrimePowersComaximal",
	Key:  "prop_f3081a0c32d016d2",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P Q:set(complex). ∀m n:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"nf_prime(K, Q)",
			"P ≠ Q",
		},
		Conclusion: "ideal_span(nf_integers(K), " +
			"    ideal_pow(nf_integers(K), P, m) ∪ ideal_pow(nf_integers(K), Q, n)) = " +
			"nf_integers(K).carrier",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P, Q *Expr[Set[Complex]],
		m, n *Expr[Nat],
		host, primeP, primeQ, distinct Fact,
	) {
		integers := a.TermAs[RingOps[Complex]]("nf_integers(K)")
		ring := a.Have(
			"the integers of K form a commutative ring",
			"comm_ring_on(nf_integers(K))",
			By(host, IntegersCommRing.At(K)))
		e, outside := a.ObtainAs[Complex](
			"Q is no subset of P: the maximal ideal Q inside the proper ideal P would be P",
			"∃e:complex. e ∈ Q ∧ e ∉ P",
			BySets(
				host,
				distinct,
				primeP,
				primeQ,
				NonzeroPrimeIdeal.At(K, P),
				NonzeroPrimeIdeal.At(K, Q),
				ring_ideal.MaximalIdealMaximal.At(integers, Q, P),
				ring_ideal.PrimeIdealProper.At(integers, P)))
		integral := a.Have(
			"e is a nonzero integer of K, lying in Q and outside P ∋ 0",
			"e ∈ nf_integers(K).carrier ∧ e ≠ K.zero",
			BySets(
				host,
				primeP,
				primeQ,
				outside,
				NonzeroPrimeIdeal.At(K, P),
				NonzeroPrimeIdeal.At(K, Q),
				ring_ideal.IdealZero.At(integers, P)))
		positive := a.Have(
			"e has positive order at Q, lying in Q, the first power of Q",
			"1 ≤ nf_order(K, Q, e)",
			By(
				host,
				primeQ,
				outside,
				integral,
				PrimePowerMembership.At(K, Q, a.TermAs[Nat]("1"), e),
				PrimeFirstPowers.At(K, Q)))
		power := a.TermAs[Complex]("monoid_pow(complex_mul, &1, e, n)")
		powerOrder := a.Have(
			"eⁿ is a nonzero integer of K whose order at Q is n times that of e",
			"monoid_pow(complex_mul, &1, e, n) ∈ nf_integers(K).carrier ∧ "+
				"monoid_pow(complex_mul, &1, e, n) ≠ K.zero ∧ "+
				"nf_order(K, Q, monoid_pow(complex_mul, &1, e, n)) = &n * nf_order(K, Q, e)",
			By(
				host,
				a.Have(
					"e lies in K",
					"e ∈ K.carrier",
					BySets(host, integral, HostRingOperations.At(K))),
				integral,
				HostOperations.At(K),
				IntegerRingProjections.At(K),
				OrderPower.At(K, Q, e, n),
				comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(ring))))
		inQ := a.Have(
			"eⁿ lies in Qⁿ, its order at Q being at least n",
			"monoid_pow(complex_mul, &1, e, n) ∈ ideal_pow(nf_integers(K), Q, n)",
			ByArith(host, primeQ, positive, powerOrder, PrimePowerMembership.At(K, Q, n, power)))
		notInP := a.Have(
			"eⁿ lies outside the prime P, as e does",
			"monoid_pow(complex_mul, &1, e, n) ∉ P",
			By(
				host,
				primeP,
				ring,
				outside,
				integral,
				HostOperations.At(K),
				IntegerRingProjections.At(K),
				NonzeroPrimeIdeal.At(K, P),
				ring_ideal.PrimeIdealPow.At(integers, P, e, n)))
		c, t, unit := a.Obtain2As[Complex, Complex](
			"so eⁿ is a unit modulo Pᵐ: one is a multiple of eⁿ plus an element of Pᵐ",
			"∃c t:complex. "+
				"    c ∈ nf_integers(K).carrier ∧ "+
				"    t ∈ ideal_pow(nf_integers(K), P, m) ∧ "+
				"    &1 = c * monoid_pow(complex_mul, &1, e, n) + t",
			By(
				host,
				primeP,
				ring,
				notInP,
				powerOrder,
				HostOperations.At(K),
				IntegerRingProjections.At(K),
				NonzeroPrimeIdeal.At(K, P),
				ring_ideal.MaximalPowerUnitModulo.At(integers, P, power, m)))
		pieces := a.Conjuncts(
			unit,
			"c is an integer",
			"t lies in Pᵐ",
			"one is c·eⁿ + t")
		powerP := a.TermAs[Set[Complex]]("ideal_pow(nf_integers(K), P, m)")
		powerQ := a.TermAs[Set[Complex]]("ideal_pow(nf_integers(K), Q, n)")
		both := a.TermAs[Set[Complex]]("ideal_pow(nf_integers(K), P, m) ∪ ideal_pow(nf_integers(K), Q, n)")
		span := a.TermAs[Set[Complex]](
			"ideal_span(nf_integers(K), ideal_pow(nf_integers(K), P, m) ∪ ideal_pow(nf_integers(K), Q, n))")
		spanIdeal := a.Have(
			"the span of Pᵐ ∪ Qⁿ is an ideal, both powers being ideals of the integers",
			"ring_ideal(nf_integers(K), "+
				"    ideal_span(nf_integers(K), "+
				"        ideal_pow(nf_integers(K), P, m) ∪ ideal_pow(nf_integers(K), Q, n)))",
			BySets(
				host,
				primeP,
				primeQ,
				ring,
				PrimePowerExponents.At(K, P, m),
				PrimePowerExponents.At(K, Q, n),
				ring_ideal.IdealSubset.At(integers, powerP),
				ring_ideal.IdealSubset.At(integers, powerQ),
				ring_ideal.SpanIdeal.At(integers, both)))
		a.Show(
			"one = c·eⁿ + t lies in the span, c·eⁿ in Qⁿ and t in Pᵐ, so the span is the whole ring",
			By(
				spanIdeal,
				a.Have(
					"one lies in the span",
					"nf_integers(K).one ∈ "+
						"ideal_span(nf_integers(K), ideal_pow(nf_integers(K), P, m) ∪ ideal_pow(nf_integers(K), Q, n))",
					BySets(
						host,
						spanIdeal,
						unit,
						a.Have(
							"c·eⁿ lies in Qⁿ",
							"c * monoid_pow(complex_mul, &1, e, n) ∈ ideal_pow(nf_integers(K), Q, n)",
							By(
								host,
								primeQ,
								inQ,
								pieces[0],
								HostOperations.At(K),
								IntegerRingProjections.At(K),
								PrimePowerExponents.At(K, Q, n),
								ring_ideal.IdealMul.At(integers, powerQ, c, power))),
						HostOperations.At(K),
						ring_ideal.SpanContains.At(integers, both),
						ring_ideal.IdealAdd.At(
							integers, span, a.TermAs[Complex]("c * monoid_pow(complex_mul, &1, e, n)"), t))),
				ring,
				ring_ideal.IdealOneIff.At(integers, span)))
	}),
})}
