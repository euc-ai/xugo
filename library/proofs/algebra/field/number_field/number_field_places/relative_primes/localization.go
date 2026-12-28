// localization.go — the integers of a host localized at a nonzero prime P: the
// subring localization of the integers at P, a subring of the host holding the
// integers and the inverses of the integers off P, whose nonzero members are the
// elements of nonnegative order at P. Going up a tower of hosts, the
// localization at a prime above P meets the smaller host in its localization at P.

package relative_primes

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_factorization"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// LocalizationAtPrime — the integers of a host localized at P are the subring
// localization of the integers at P: both are the x ∈ K with x·d integral for
// some integral d off P.
var LocalizationAtPrime = localizationAtPrimeThm{family.Add(registry.ProofEntry{
	Name: "LocalizationAtPrime",
	Key:  "prop_4952414e2f1f7d5c",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "nf_localized(K, K, P) = " +
			"subring_localization(field_ring(K), nf_integers(K).carrier, P)",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], host Fact) {
		fieldRing := a.TermAs[module_record.RingOps[Complex]]("field_ring(K)")
		carrier := a.TermAs[Set[Complex]]("nf_integers(K).carrier")
		multiplication := GroupPremises(host, number_field_places.HostOperations.At(K))
		members := a.Have(
			"the two sets have the same members",
			"∀x:complex. "+
				"    x ∈ nf_localized(K, K, P) ⇔ "+
				"    x ∈ subring_localization(field_ring(K), nf_integers(K).carrier, P)",
			Derive(func(b *Argument) {
				b.FixAs[Complex]("x")
				b.Iff()
				b.Forward(
					"an integral multiple x · d with d off P writes x as a fraction",
					func(c *Argument, local Fact) {
						inK := c.Have(
							"x lies in K and some integral d off P makes x · d integral",
							"x ∈ K.carrier ∧ "+
								"(∃d:complex. d ∈ nf_integers(K).carrier ∧ d ∉ P ∧ K.mul(x, d) ∈ nf_integers(K).carrier)",
							BySets(local, multiplication, number_field_places.NfLocalizedDef.At(K, K, P)))
						d, cleared := c.ObtainAs[Complex](
							"take such a d",
							"∃d:complex. d ∈ nf_integers(K).carrier ∧ d ∉ P ∧ K.mul(x, d) ∈ nf_integers(K).carrier",
							By(inK),
							Named("d"))
						fraction := c.Have(
							"x · d = a with a = x · d integral",
							"∃a d:complex. a ∈ nf_integers(K).carrier ∧ d ∈ nf_integers(K).carrier ∧ d ∉ P ∧ K.mul(x, d) = a",
							Derive(func(e *Argument) {
								e.Take(e.TermAs[Complex]("K.mul(x, d)"))
								e.Take(d)
								e.Show(
									"the numerator is x · d",
									By(cleared))
							}))
						c.Show(
							"so x lies in the subring localization",
							BySets(inK, fraction, subring_localization.SubringLocalizationDef.At(fieldRing, carrier, P)))
					})
				b.Backward(
					"a fraction a/d with d off P has the integral multiple x · d = a",
					func(c *Argument, fractionOf Fact) {
						inK := c.Have(
							"x lies in K and x · d = a for integral a and d with d off P",
							"x ∈ K.carrier ∧ "+
								"(∃a d:complex. a ∈ nf_integers(K).carrier ∧ d ∈ nf_integers(K).carrier ∧ d ∉ P ∧ K.mul(x, d) = a)",
							BySets(fractionOf, subring_localization.SubringLocalizationDef.At(fieldRing, carrier, P)))
						_, d, presentation := c.Obtain2As[Complex, Complex](
							"take such a and d",
							"∃a d:complex. a ∈ nf_integers(K).carrier ∧ d ∈ nf_integers(K).carrier ∧ d ∉ P ∧ K.mul(x, d) = a",
							By(inK),
							Named("a", "d"))
						cleared := c.Have(
							"so d is integral, off P, and makes x · d integral",
							"∃d:complex. d ∈ nf_integers(K).carrier ∧ d ∉ P ∧ K.mul(x, d) ∈ nf_integers(K).carrier",
							Derive(func(e *Argument) {
								e.Take(d)
								e.Show(
									"x · d is the integral a",
									By(Normalized, presentation))
							}))
						c.Show(
							"so x lies in the localization at P",
							BySets(multiplication, inK, cleared, number_field_places.NfLocalizedDef.At(K, K, P)))
					})
			}))
		a.Show(
			"so the two sets are equal",
			BySets(members))
	}),
})}

// LocalizationSubring — the integers of a host localized at a nonzero prime P form
// a subring of the host holding the integers and the inverse of every integer
// off P.
var LocalizationSubring = localizationSubringThm{family.Add(registry.ProofEntry{
	Name: "LocalizationSubring",
	Key:  "prop_45c22850fc9d241d",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "subring(field_ring(K), nf_localized(K, K, P)) ∧ " +
			"nf_integers(K).carrier ⊆ nf_localized(K, K, P) ∧ " +
			"(∀u:complex. " +
			"    u ∈ nf_integers(K).carrier ∧ u ∉ P ⇒ " +
			"    K.inv(u) ∈ nf_localized(K, K, P) ∧ K.mul(u, K.inv(u)) = K.one)",
	}, func(a *Argument, K *Expr[FieldOps[Complex]], P *Expr[Set[Complex]], host, prime Fact) {
		a.Show(
			"the localization of a subring at a prime ideal is a subring holding it and its inverted units",
			By(
				Normalized,
				host,
				prime,
				number_field_places.IntegersSubring.At(K),
				number_field_places.NfPrimeDef.At(K, P),
				LocalizationAtPrime.At(K, P),
				subring_localization.LocalRingSubring.At(K, a.TermAs[Set[Complex]]("nf_integers(K).carrier"), P)))
	}),
})}

// LocalizationByOrder — an element of a host lies in the localization of its
// integers at a nonzero prime P exactly when it is zero or has nonnegative order
// at P.
var LocalizationByOrder = localizationByOrderThm{family.Add(registry.ProofEntry{
	Name: "LocalizationByOrder",
	Key:  "prop_6dc7302e5ae7a6b3",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"x ∈ K.carrier",
		},
		Conclusion: "x ∈ nf_localized(K, K, P) ⇔ x = K.zero ∨ 0 ≤ nf_order(K, P, x)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// An element a of Pⁿ over a denominator d of order n at P is a fraction
		// c/b with b off P: (d) = Pⁿ · J with J the product of the other primes
		// of (d), J is not inside P, and an element b of J off P gives a · b in
		// Pⁿ · J = (d).
		offPrime := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀d a:complex. ∀n:num.",
			Hypotheses: []string{
				"nf_host(K)",
				"nf_prime(K, P)",
				"d ∈ nf_integers(K).carrier",
				"d ≠ K.zero",
				"a ∈ ideal_pow(nf_integers(K), P, n)",
				"nf_order(K, P, d) = n",
			},
			Conclusion: "∃b c:complex. " +
				"    b ∈ nf_integers(K).carrier ∧ b ∉ P ∧ c ∈ nf_integers(K).carrier ∧ K.mul(a, b) = K.mul(d, c)",
		}, func(
			arg *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			d, a *Expr[Complex],
			n *Expr[Nat],
			host, prime, integral, nonzero, inPower, order Fact,
		) {
			integers := arg.TermAs[module_record.RingOps[Complex]]("nf_integers(K)")
			ring := arg.Have(
				"the integers form a commutative ring, the subring of K they carry",
				"comm_ring_on(nf_integers(K)) ∧ "+
					"nf_integers(K) = restrict_ring(field_ring(K), nf_integers(K).carrier)",
				By(host, number_field_places.IntegersCommRing.At(K), number_field_places.IntegersSubring.At(K)))
			v, factors := arg.ObtainAs[Fun[Set[Complex], Nat]](
				"(d) factors with the orders of d as exponents",
				"∃v:(set(complex) → num). "+
					"    finite(fun_support(0, v)) ∧ "+
					"    (∀Q:set(complex). v(Q) ≠ 0 ⇒ nf_prime(K, Q)) ∧ "+
					"    image(K.mul(d), nf_integers(K).carrier) = ideal_exponent_product(nf_integers(K), v) ∧ "+
					"    (∀Q:set(complex). nf_order(K, Q, d) = v(Q))",
				By(host, integral, nonzero, number_field_places.IntegralPrincipalFactorization.At(K, d)),
				Named("v"))
			rest := arg.TermAs[Fun[Set[Complex], Nat]]("λQ:set(complex). COND(Q = P, 0, v(Q))")
			atP := arg.Have(
				"the exponent of (d) at P is n",
				"v(P) = n",
				By(Normalized, order, factors, int_embed.OfNumEq.At(arg.TermAs[Nat]("v(P)"), n)))
			ideals := arg.Have(
				"the primes of (d) are ideals of the integers",
				"∀Q:set(complex). v(Q) ≠ 0 ⇒ ring_ideal(nf_integers(K), Q)",
				By(
					factors,
					At(number_field_places.NfPrimeDef, K),
					At(ring_ideal.PrimeIdealIdeal.Inst[Complex](), integers)))
			restPrimes := arg.Have(
				"the primes of (d) other than P are primes of K",
				"∀Q:set(complex). COND(Q = P, 0, v(Q)) ≠ 0 ⇒ nf_prime(K, Q)",
				Derive(func(b *Argument) {
					b.FixAs[Set[Complex]]("Q")
					occurs := b.Assume()
					b.Show(
						"they are primes of (d)",
						By(factors, occurs))
				}))
			restIdeals := arg.Have(
				"and ideals of the integers",
				"∀Q:set(complex). COND(Q = P, 0, v(Q)) ≠ 0 ⇒ ring_ideal(nf_integers(K), Q)",
				By(
					restPrimes,
					At(number_field_places.NfPrimeDef, K),
					At(ring_ideal.PrimeIdealIdeal.Inst[Complex](), integers)))
			restSupport := arg.Have(
				"dropping P keeps the support inside that of (d)",
				"fun_support(0, λQ:set(complex). COND(Q = P, 0, v(Q))) ⊆ fun_support(0, v)",
				BySets())
			restFinite := arg.Have(
				"so the remaining support is finite",
				"finite(fun_support(0, λQ:set(complex). COND(Q = P, 0, v(Q))))",
				By(
					factors,
					restSupport,
					finite_set.FiniteSubset.At(
						arg.TermAs[Set[Set[Complex]]]("fun_support(0, λQ:set(complex). COND(Q = P, 0, v(Q)))"),
						arg.TermAs[Set[Set[Complex]]]("fun_support(0, v)"))))
			restIdeal := arg.Have(
				"the product J of the other primes of (d) is an ideal",
				"ring_ideal(nf_integers(K), "+
					"    ideal_exponent_product(nf_integers(K), λQ:set(complex). COND(Q = P, 0, v(Q))))",
				By(
					ring,
					restFinite,
					restIdeals,
					ideal_factorization.IdealExponentProductIntegral.At(integers, rest)))
			notInP := arg.Have(
				"J is not inside P, as P is not among its primes",
				"¬(ideal_exponent_product(nf_integers(K), λQ:set(complex). COND(Q = P, 0, v(Q))) ⊆ P)",
				By(host, prime, restFinite, restPrimes, number_field_places.ExponentProductInPrime.At(K, rest, P)))
			b, outside := arg.ObtainAs[Complex](
				"so J has an element b off P",
				"∃b:complex. "+
					"    b ∈ ideal_exponent_product(nf_integers(K), λQ:set(complex). COND(Q = P, 0, v(Q))) ∧ b ∉ P",
				BySets(notInP),
				Named("b"))
			bIntegral := arg.Have(
				"b is an integer, as J is an ideal",
				"b ∈ nf_integers(K).carrier",
				BySets(
					outside,
					restIdeal,
					ring_ideal.IdealSubset.At(
						integers,
						arg.TermAs[Set[Complex]](
							"ideal_exponent_product(nf_integers(K), λQ:set(complex). COND(Q = P, 0, v(Q)))"))))
			split := arg.Have(
				"(d) = Pⁿ · J",
				"image(K.mul(d), nf_integers(K).carrier) = "+
					"ideal_mul(nf_integers(K), "+
					"    ideal_pow(nf_integers(K), P, n), "+
					"    ideal_exponent_product(nf_integers(K), λQ:set(complex). COND(Q = P, 0, v(Q))))",
				By(ring, factors, atP, ideals, ideal_factorization.IdealExponentProductSplit.At(integers, v, P)))
			product := arg.Have(
				"so a · b lies in Pⁿ · J = (d)",
				"K.mul(a, b) ∈ image(K.mul(d), nf_integers(K).carrier)",
				By(
					inPower,
					split,
					outside,
					number_field_places.IntegerRingProjections.At(K),
					ring_ideal.IdealMulHolds.At(
						integers,
						arg.TermAs[Set[Complex]]("ideal_pow(nf_integers(K), P, n)"),
						arg.TermAs[Set[Complex]](
							"ideal_exponent_product(nf_integers(K), λQ:set(complex). COND(Q = P, 0, v(Q)))"),
						a,
						b)))
			arg.Take(b)
			arg.Show(
				"a · b = d · c for an integral c",
				BySets(product, outside, bIntegral))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			x *Expr[Complex],
			host, prime, inK Fact,
		) {
			fieldRing := a.TermAs[module_record.RingOps[Complex]]("field_ring(K)")
			carrier := a.TermAs[Set[Complex]]("nf_integers(K).carrier")
			local := a.TermAs[Set[Complex]]("nf_localized(K, K, P)")
			operations := a.Have(
				"K and its field ring compute as ℂ does",
				"K.mul = complex_mul ∧ "+
					"K.zero = &0 ∧ "+
					"field_ring(K).carrier = K.carrier ∧ "+
					"field_ring(K).zero = K.zero ∧ "+
					"field_ring(K).mul = complex_mul",
				By(host, number_field_places.HostOperations.At(K), number_field_places.HostRingOperations.At(K)))
			integersInK := GroupPremises(host, number_field_places.HostRingOperations.At(K))
			zeroInP := a.Have(
				"0 lies in P",
				"K.zero ∈ P",
				By(
					host,
					prime,
					number_field_places.IntegerRingProjections.At(K),
					number_field_places.NonzeroPrimeIdeal.At(K, P),
					ring_ideal.IdealZero.At(a.TermAs[module_record.RingOps[Complex]]("nf_integers(K)"), P)))
			a.Cases(a.TermAs[Bool]("x = K.zero"))
			a.When(
				"zero lies in the subring",
				func(b *Argument, zero Fact) {
					b.Show(
						"0 lies in the localization",
						By(
							Normalized,
							zero,
							operations,
							host,
							prime,
							LocalizationSubring.At(K, P),
							comm_ring.SubringZero.At(fieldRing, local)))
				})
			a.Otherwise(
				"a nonzero x is compared with its order",
				func(b *Argument, nonzero Fact) {
					b.Iff()
					b.Forward(
						"x · d integral with d off P gives ord(x) = ord(x · d) - ord(d) ≥ 0",
						func(c *Argument, isLocal Fact) {
							d, cleared := c.ObtainAs[Complex](
								"some integral d off P makes x · d integral",
								"∃d:complex. d ∈ nf_integers(K).carrier ∧ d ∉ P ∧ K.mul(x, d) ∈ nf_integers(K).carrier",
								BySets(isLocal, operations, number_field_places.NfLocalizedDef.At(K, K, P)),
								Named("d"))
							dNonzero := c.Have(
								"d is a nonzero element of K, as 0 lies in P",
								"d ∈ K.carrier ∧ d ≠ K.zero",
								BySets(cleared, integersInK, zeroInP))
							productNonzero := c.Have(
								"so x · d ≠ 0",
								"K.mul(x, d) ≠ K.zero",
								By(
									inK,
									dNonzero,
									nonzero,
									host,
									number_field_places.IntegersSubring.At(K),
									field.MulEqZeroOn.At(K, x, d)))
							productOrder := c.Have(
								"ord(x · d) = ord(x) + ord(d)",
								"nf_order(K, P, K.mul(x, d)) = nf_order(K, P, x) + nf_order(K, P, d)",
								By(host, operations, inK, dNonzero, nonzero, number_field_places.OrderProduct.At(K, P, x, d)))
							dOrder := c.Have(
								"d is an integer off P, so of order zero",
								"nf_order(K, P, d) = 0",
								By(host, prime, cleared, dNonzero, number_field_places.IntegralOrder.At(K, P, d)))
							productIntegral := c.Have(
								"x · d is a nonzero integer, so of nonnegative order",
								"0 ≤ nf_order(K, P, K.mul(x, d))",
								By(
									host,
									prime,
									cleared,
									productNonzero,
									number_field_places.IntegralOrder.At(K, P, c.TermAs[Complex]("K.mul(x, d)"))))
							c.Show(
								"so 0 ≤ ord(x)",
								ByArith(productIntegral, productOrder, dOrder))
						})
					b.Backward(
						"x = a/d with ord(a) ≥ ord(d) clears the P part of d",
						func(c *Argument, nonnegative Fact) {
							numerator, d, fraction := c.Obtain2As[Complex, Complex](
								"K is the fraction field of its integers: x · d = a",
								"∃a d:complex. "+
									"    a ∈ nf_integers(K).carrier ∧ d ∈ nf_integers(K).carrier ∧ d ≠ K.zero ∧ K.mul(x, d) = a",
								By(
									inK,
									host,
									operations,
									number_field_places.IntegersFractionField.At(K),
									field.FractionFieldCarrierDef.At(fieldRing, carrier)),
								Named("a", "d"))
							dInK := c.Have(
								"d is a nonzero element of K",
								"d ∈ K.carrier ∧ d ≠ K.zero",
								BySets(fraction, integersInK))
							productOrder := c.Have(
								"ord(a) = ord(x) + ord(d)",
								"nf_order(K, P, a) = nf_order(K, P, x) + nf_order(K, P, d)",
								By(host, operations, fraction, dInK, inK, nonzero, number_field_places.OrderProduct.At(K, P, x, d)))
							dNonnegative := c.Have(
								"d is an integer, so of nonnegative order",
								"0 ≤ nf_order(K, P, d)",
								By(host, prime, fraction, dInK, number_field_places.IntegralOrder.At(K, P, d)))
							dNatural := c.Have(
								"so the order of d is a natural number",
								"nf_order(K, P, d) = num_of_int(nf_order(K, P, d))",
								By(dNonnegative, int_embed.NumOfIntSection.At(c.TermAs[Int]("nf_order(K, P, d)"))))
							aBound := c.Have(
								"and ord(a) ≥ ord(d), as ord(x) ≥ 0",
								"num_of_int(nf_order(K, P, d)) ≤ nf_order(K, P, a)",
								ByArith(dNatural, productOrder, nonnegative, nonzero))
							inPower := c.Have(
								"so a lies in P to the order of d",
								"a ∈ ideal_pow(nf_integers(K), P, num_of_int(nf_order(K, P, d)))",
								By(
									host,
									prime,
									fraction,
									aBound,
									number_field_places.PrimePowerMembership.At(
										K, P, c.TermAs[Nat]("num_of_int(nf_order(K, P, d))"), numerator)))
							e, _, cleared := c.Obtain2As[Complex, Complex](
								"so a · e = d · f for integers e off P and f",
								"∃e f:complex. "+
									"    e ∈ nf_integers(K).carrier ∧ e ∉ P ∧ f ∈ nf_integers(K).carrier ∧ K.mul(a, e) = K.mul(d, f)",
								By(
									host,
									prime,
									fraction,
									inPower,
									dNatural,
									At(offPrime, K, P, d, numerator, c.TermAs[Nat]("num_of_int(nf_order(K, P, d))"))),
								Named("e", "f"))
							clearing := c.Have(
								"cancelling d: x · e = f",
								"K.mul(x, e) = f",
								ByArith(operations, fraction, cleared, dInK))
							integralMultiple := c.Have(
								"so e is an integer off P making x · e integral",
								"∃e:complex. e ∈ nf_integers(K).carrier ∧ e ∉ P ∧ K.mul(x, e) ∈ nf_integers(K).carrier",
								Derive(func(g *Argument) {
									g.Take(e)
									g.Show(
										"x · e is the integer f",
										By(Normalized, cleared, clearing))
								}))
							c.Show(
								"so x lies in the localization",
								BySets(operations, inK, integralMultiple, number_field_places.NfLocalizedDef.At(K, K, P)))
						})
				})
		})
	}),
})}

// LocalizationInExtension — for hosts F ⊆ E and a prime W of E over a prime P
// of F, the localization of the integers of E at W meets F in the localization
// of the integers of F at P. Each localization is zero and the elements of
// nonnegative order, and a nonzero x of F has order e(W|P) · ord_P(x) at W with
// e(W|P) > 0, so its two orders have one sign.
var LocalizationInExtension = localizationInExtensionThm{family.Add(registry.ProofEntry{
	Name: "LocalizationInExtension",
	Key:  "prop_8cbb7da1f2f0194e",
	Build: family.Theorem(Statement{
		Binders: "∀F E:field_ops(complex). ∀P W:set(complex).",
		Hypotheses: []string{
			"nf_extension(F, E)",
			"nf_prime(F, P)",
			"W ∈ nf_fibre(F, E, P)",
		},
		Conclusion: "nf_localized(E, E, W) ∩ F.carrier = nf_localized(F, F, P)",
	}, func(
		a *Argument,
		F, E *Expr[FieldOps[Complex]],
		P, W *Expr[Set[Complex]],
		extension, prime, fibre Fact,
	) {
		hosts := a.Conjuncts(
			a.Unfolded(extension, number_field_places.NfExtensionDef),
			"F is a host",
			"E is a host",
			"F lies in E")
		over := a.Have(
			"W is a prime of E, of positive ramification index over P",
			"nf_prime(E, W) ∧ 0 < nf_rel_e(F, E, P, W)",
			ByArith(
				hosts[1],
				extension,
				prime,
				fibre,
				a.Unfolded(fibre, number_field_places.NfFibreDef),
				RamificationProduct.At(F, E, P, W),
				number_field_places.PositiveRamification.At(E, W)))
		a.Do(Simp(Fwd(set_basic.Extension)))
		x := a.FixAs[Complex]("x")
		inF := a.Assuming(
			a.TermAs[Bool]("x ∈ F.carrier"),
			"an x outside F lies on neither side, the localization of F lying in F",
			Given(func(b *Argument, outside Fact) {
				b.Show(
					"x is in neither F nor its localization",
					BySets(outside, number_field_places.NfLocalizedDef.At(F, F, P)))
			}))
		sign := a.Have(
			"a nonzero x has orders of one sign at W and at P, e(W|P) being positive",
			"x ≠ &0 ⇒ (0 ≤ nf_order(E, W, x) ⇔ 0 ≤ nf_order(F, P, x))",
			Derive(func(b *Argument) {
				nonzero := b.Assume()
				b.Show(
					"the order of x at W is e(W|P) times its order at P",
					ByArith(nonzero, extension, prime, inF, fibre, over, OrderRestriction.At(F, E, P, W, x)))
			}))
		a.Show(
			"each localization is zero and the elements of nonnegative order",
			BySets(
				hosts[0],
				hosts[1],
				prime,
				over,
				hosts[2],
				inF,
				sign,
				LocalizationByOrder.At(F, P, x),
				LocalizationByOrder.At(E, W, x),
				number_field_places.HostOperations.At(F),
				number_field_places.HostOperations.At(E)))
	}),
})}
