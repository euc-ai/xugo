// prime_order_levels.go — the levels a scaled order threshold at a nonzero
// prime P cuts out of the integers: an integer x is at level k in degree i
// when x = 0 or k ≤ N·ord_P(x) + i. A threshold is membership in a prime
// power, the integers at a level form an additive monoid, products add
// levels, a convolution of two level sequences modulo Tᴺ − δ keeps the
// combined level, a power of a uniformizer times the integers represents
// every class of Pᵗ modulo Pᵗ⁺¹, and a multiple cδᵗ of a uniformizer power
// reaches the next level exactly when c lies in P.

package number_field_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// OrderThresholdPrimePower — an integer x meets the threshold tN + s ≤ N·ord_P(x) + i,
// read with i < N, exactly when it lies in P to the power t + 1 for i < s and t
// otherwise: each complete block of N imposes one factor of P, and a final
// block of s one further factor on the first s positions.
var OrderThresholdPrimePower = orderThresholdPrimePowerThm{family.Add(registry.ProofEntry{
	Name: "OrderThresholdPrimePower",
	Key:  "prop_eea1fd71b0645be9",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀N t s i k:num. ∀x:complex.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
			"s < N",
			"i < N",
			"k = t * N + s",
			"x ∈ nf_integers(E).carrier",
		},
		Conclusion: "x = &0 ∨ &k ≤ &N * real_of_int(nf_order(E, P, x)) + &i ⇔ " +
			"x ∈ ideal_pow(nf_integers(E), P, «e»)",
		Abbrev: Abbrev{
			{Name: "e", Text: "COND(i < s, t + 1, t)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		threshold := ctx.Lemma(Statement{
			Binders: "∀N t s i:num. ∀q:int.",
			Hypotheses: []string{
				"s < N",
				"i < N",
			},
			Conclusion: "&(t * N + s) ≤ &N * real_of_int(q) + &i ⇔ int_of_num(«e») ≤ q",
		}, func(a *Argument, N, t, s, i *Expr[Nat], q *Expr[Int], remainder, index Fact) {
			interval := a.Have(
				"the weight at e lies in the first block of length N beginning at the threshold",
				"t * N + s ≤ «e» * N + i ∧ «e» * N + i < t * N + s + N",
				Derive(func(b *Argument) {
					b.Cases(b.TermAs[Bool]("i < s"))
					b.When(
						"a position before the cut needs the next block",
						func(c *Argument, before Fact) {
							c.Show(
								"t + 1 puts the weight in the interval",
								ByArith(index, before, remainder))
						})
					b.Otherwise(
						"a position from the cut onwards is already far enough",
						func(c *Argument, after Fact) {
							c.Show(
								"t puts the weight in the interval",
								ByArith(after, index, remainder))
						})
				}))
			exponent := a.TermAs[Int]("int_of_num(«e»)")
			embed := real_int.OfNumBridge.At(a.TermAs[Nat]("«e»"))
			size := a.TermAs[Real]("&N")
			cutoff := a.TermAs[Real]("&«e»")
			a.Cases(a.TermAs[Bool]("int_of_num(«e») ≤ q"))
			a.When(
				"the order reaches the required exponent",
				func(b *Argument, enough Fact) {
					b.Show(
						"multiplying by N gives at least the lower endpoint after adding i",
						ByArith(
							enough,
							interval,
							real_int.LessEqBridge.At(exponent, q),
							embed,
							real_order_ring.LessEqMulLeft.At(size, cutoff, b.TermAs[Real]("real_of_int(q)"))))
				})
			a.Otherwise(
				"the order falls short of the exponent",
				func(b *Argument, short Fact) {
					gap := b.Have(
						"an integral order misses by at least one",
						"q + 1 ≤ int_of_num(«e»)",
						ByArith(short))
					next := b.TermAs[Int]("q + 1")
					b.Show(
						"a loss of one full block puts the weight below the lower endpoint",
						ByArith(
							short,
							gap,
							interval,
							real_int.LessEqBridge.At(next, exponent),
							embed,
							real_int.AddBridge.At(q, b.TermAs[Int]("int_of_num(1)")),
							real_int.OfNumBridge.At(ctx.Nat(1)),
							real_order_ring.LessEqMulLeft.At(size, b.TermAs[Real]("real_of_int(q) + &1"), cutoff)))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			N, t, s, i, k *Expr[Nat],
			x *Expr[Complex],
			host, prime, remainder, index, division, integral Fact,
		) {
			a.Show(
				"read the integral order threshold as membership in the prime power",
				By(
					host,
					index,
					remainder,
					division,
					prime,
					integral,
					HostOperations.At(E),
					PrimePowerMembership.At(E, P, a.TermAs[Nat]("«e»"), x),
					At(threshold, N, t, s, i, a.TermAs[Int]("nf_order(E, P, x)"))))
		})
	}),
})}

// PrimePowerLayerRepresentatives — multiplying integral coefficients by an
// element of order at most t gives every class in Pᵗ modulo Pᵗ⁺¹.
var PrimePowerLayerRepresentatives = primePowerLayerRepresentativesThm{family.Add(registry.ProofEntry{
	Name: "PrimePowerLayerRepresentatives",
	Key:  "prop_f69182240f0ef831",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀t:num. ∀u v:complex.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
			"u ∈ nf_integers(E).carrier",
			"u ≠ &0",
			"nf_order(E, P, u) ≤ int_of_num(t)",
			"v ∈ «power»(t)",
		},
		Conclusion: "∃c:complex. c ∈ nf_integers(E).carrier ∧ v - u * c ∈ «nextPower»",
		Abbrev: Abbrev{
			{Name: "power", Text: "λk:num. ideal_pow(nf_integers(E), P, k)"},
			{Name: "exponent", Text: "λI:set(complex). " +
				"    fractional_exponents(field_ring(E), nf_integers(E).carrier, I)"},
			{Name: "nextPower", Text: "ideal_pow(nf_integers(E), P, t + 1)"},
			{Name: "span", Text: "ideal_span(nf_integers(E), insert(u, «nextPower»))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		containsLayer := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀t:num. ∀u:complex. ∀J:set(complex).",
			Hypotheses: []string{
				"nf_host(E)",
				"nf_prime(E, P)",
				"u ∈ nf_integers(E).carrier",
				"u ≠ &0",
				"nf_order(E, P, u) ≤ int_of_num(t)",
				"ring_ideal(nf_integers(E), J)",
				"u ∈ J",
				"«nextPower» ⊆ J",
			},
			Conclusion: "«power»(t) ⊆ J",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			t *Expr[Nat],
			u *Expr[Complex],
			J *Expr[Set[Complex]],
			host, prime, integral, nonzero, order, ideal, containsU, containsNext Fact,
		) {
			fieldNonzero := a.Have(
				"The host and the complex numbers have the same zero",
				"u ≠ E.zero",
				By(Normalized, host, nonzero, HostOperations.At(E)))
			nonzeroIdeal := a.Have(
				"The nonzero element u witnesses that J is nonzero",
				"J ≠ {E.zero}",
				BySets(fieldNonzero, containsU))
			fromElement := a.Have(
				"The orders of u bound the exponents of J",
				"∀Q:set(complex). «exponent»(J, Q) ≤ nf_order(E, Q, u)",
				By(
					host,
					integral,
					fieldNonzero,
					ideal,
					nonzeroIdeal,
					containsU,
					IdealMembershipByOrders.At(E, u, J)))
			next := a.Have(
				"The next power has exponent t + 1 at P and zero elsewhere",
				"ring_ideal(nf_integers(E), «nextPower») ∧ "+
					"«nextPower» ≠ {E.zero} ∧ "+
					"«exponent»(«nextPower») = λQ:set(complex). int_of_num(COND(Q = P, t + 1, 0))",
				By(host, prime, PrimePowerExponents.At(E, P, a.TermAs[Nat]("t + 1"))))
			fromPower := a.Have(
				"The inclusion of the next power gives a second bound",
				"∀Q:set(complex). «exponent»(J, Q) ≤ «exponent»(«nextPower», Q)",
				By(
					host,
					next,
					ideal,
					nonzeroIdeal,
					containsNext,
					IdealContainmentExponents.At(E, a.TermAs[Set[Complex]]("«nextPower»"), J)))
			current := a.Have(
				"Lowering the power changes only the exponent at P",
				"ring_ideal(nf_integers(E), «power»(t)) ∧ "+
					"«power»(t) ≠ {E.zero} ∧ "+
					"«exponent»(«power»(t)) = λQ:set(complex). int_of_num(COND(Q = P, t, 0))",
				By(host, prime, PrimePowerExponents.At(E, P, t)))
			bounds := a.Have(
				"Compare J with the current power one coordinate at a time",
				"∀Q:set(complex). «exponent»(J, Q) ≤ «exponent»(«power»(t), Q)",
				Derive(func(b *Argument) {
					Q := b.FixAs[Set[Complex]]("Q")
					b.Cases(b.TermAs[Bool]("Q = P"))
					b.When(
						"At P",
						func(c *Argument, same Fact) {
							c.Show(
								"Use the upper bound for the order of u",
								ByArith(fromElement.At(P), same, order, current))
						})
					b.Otherwise(
						"Away from P",
						func(c *Argument, different Fact) {
							c.Show(
								"Both powers have exponent zero",
								By(different, fromPower.At(Q), current, next))
						})
				}))
			a.Show(
				"Order reversal for ideal exponents gives the inclusion",
				By(
					host,
					current,
					ideal,
					nonzeroIdeal,
					bounds,
					IdealContainmentExponents.At(E, a.TermAs[Set[Complex]]("«power»(t)"), J)))
		})
		return ctx.Theorem(headline,
			func(
				a *Argument,
				E *Expr[FieldOps[Complex]],
				P *Expr[Set[Complex]],
				t *Expr[Nat],
				u, v *Expr[Complex],
				host, prime, integral, nonzero, order, member Fact,
			) {
				integers := a.Have(
					"The integers of E form a ring",
					"comm_ring_on(nf_integers(E))",
					By(host, IntegersCommRing))
				next := a.TermAs[Set[Complex]]("«nextPower»")
				ideal := a.Have(
					"The next power is an integral ideal",
					"ring_ideal(nf_integers(E), «nextPower»)",
					By(host, prime, PrimePowerExponents.At(E, P, a.TermAs[Nat]("t + 1"))))
				subset := a.Have(
					"Its elements are integral",
					"«nextPower» ⊆ nf_integers(E).carrier",
					By(ideal, ring_ideal.IdealSubset))
				span := a.Have(
					"Adjoin u to the next power",
					"ring_ideal(nf_integers(E), «span») ∧ «nextPower» ⊆ «span» ∧ u ∈ «span»",
					By(integral, subset, ring_ideal.SpanInsertAbove.Read(integers).AsFact().At(next, u)))
				inclusion := a.Have(
					"The resulting ideal contains every element of the current power",
					"«power»(t) ⊆ «span»",
					By(
						host,
						prime,
						integral,
						nonzero,
						order,
						span,
						At(containsLayer, E, P, t, u, a.TermAs[Set[Complex]]("«span»"))))
				multiples := a.Have(
					"The span consists of integral multiples of u plus elements of the next power",
					"«span» = {b * u + r | b:complex, r:complex | b ∈ nf_integers(E).carrier ∧ r ∈ «nextPower»}",
					By(
						host,
						ideal,
						integral,
						HostComplexArithmetic.At(E),
						ring_ideal.SpanInsertIdeal.Read(integers).AsFact().At(next, u)))
				b, _, decomposition := a.Obtain2(
					"Write v as a multiple of u with remainder in the next power",
					"∃b r:complex. b ∈ nf_integers(E).carrier ∧ r ∈ «nextPower» ∧ v = b * u + r",
					BySets(multiples, member, inclusion))
				remainder := a.Have(
					"Subtracting the multiple leaves the remainder",
					"v - u * b = r",
					ByArith(decomposition))
				a.Show(
					"Take b as the residue coefficient",
					Witness(b),
					By(remainder, decomposition))
			})
	}),
})}

// OrderLevelMonoid — the integers whose scaled order at P meets a threshold in
// degree r form an additive monoid. For a nonzero sum the smaller order
// suffices to check the bound.
var OrderLevelMonoid = orderLevelMonoidThm{family.Add(registry.ProofEntry{
	Name: "OrderLevelMonoid",
	Key:  "prop_eee546305601573d",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀N m r:num.",
		Hypotheses: []string{
			"nf_host(E)",
		},
		Conclusion: "comm_monoid_on(«digitLevel»(m, r), complex_add, &0)",
		Abbrev: Abbrev{
			{Name: "digitLevel", Text: "λk t:num. " +
				"    {z:complex | " +
				"        z ∈ nf_integers(E).carrier ∧ (z = &0 ∨ &k ≤ &N * real_of_int(nf_order(E, P, z)) + &t)}"},
			{Name: "lesser", Text: "COND(nf_order(E, P, x) ≤ nf_order(E, P, y), " +
				"    nf_order(E, P, x), " +
				"    nf_order(E, P, y))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		addition := comm_ring.AddMonoid.Read(complex_field.CommRing)
		sum := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀N m r:num. ∀x y:complex.",
			Hypotheses: []string{
				"nf_host(E)",
				"x ∈ «digitLevel»(m, r)",
				"y ∈ «digitLevel»(m, r)",
			},
			Conclusion: "x + y ∈ «digitLevel»(m, r)",
		}, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			N, m, r *Expr[Nat],
			x, y *Expr[Complex],
			host, xIn, yIn Fact,
		) {
			integers := a.Have(
				"the integers of E form a ring",
				"comm_ring_on(nf_integers(E))",
				By(host, IntegersCommRing))
			integral := a.Have(
				"the sum is integral",
				"x + y ∈ nf_integers(E).carrier",
				By(
					Normalized,
					host,
					xIn,
					yIn,
					HostComplexArithmetic.At(E),
					At(comm_ring.AddIn.Read(integers), x, y)))
			xNonzero := a.Unless(
				a.TermAs[Bool]("x = &0"),
				"a zero first summand leaves y",
				Given(func(b *Argument, zero Fact) {
					b.Show(
						"use the bound on y",
						By(zero, yIn, comm_monoid.LeftIdentity.Read(addition)))
				}))
			yNonzero := a.Unless(
				a.TermAs[Bool]("y = &0"),
				"a zero second summand leaves x",
				Given(func(b *Argument, zero Fact) {
					b.Show(
						"use the bound on x",
						By(zero, xIn, comm_monoid.RightIdentity.Read(addition)))
				}))
			sumNonzero := a.Unless(
				a.TermAs[Bool]("x + y = &0"),
				"the summands cancel",
				Given(func(b *Argument, zero Fact) {
					b.Show(
						"zero meets every digit bound",
						By(zero, integral))
				}))
			inField := a.Have(
				"both summands lie in the field",
				"x ∈ E.carrier ∧ y ∈ E.carrier",
				BySets(host, xIn, yIn, HostRingOperations.At(E)))
			order := a.Have(
				"the order of the sum is at least the smaller order",
				"«lesser» ≤ nf_order(E, P, x + y)",
				By(
					host,
					xNonzero,
					yNonzero,
					sumNonzero,
					inField,
					HostOperations.At(E),
					OrderSumLowerBound.At(E, P, x, y)))
			scaled := a.Have(
				"multiplication by the batch size preserves the order bound",
				"&N * real_of_int(«lesser») ≤ &N * real_of_int(nf_order(E, P, x + y))",
				ByArith(
					order,
					real_int.LessEqBridge.At(a.TermAs[Int]("«lesser»"), a.TermAs[Int]("nf_order(E, P, x + y)")),
					real_order_ring.LessEqMulLeft.At(
						a.TermAs[Real]("&N"),
						a.TermAs[Real]("real_of_int(«lesser»)"),
						a.TermAs[Real]("real_of_int(nf_order(E, P, x + y))"))))
			bound := a.Have(
				"either summand supplies the bound for the smaller order",
				"&m ≤ &N * real_of_int(«lesser») + &r",
				By(xNonzero, yNonzero, xIn, yIn))
			a.Show(
				"the sum meets the same bound in degree r",
				ByArith(bound, scaled, integral))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			N, m, r *Expr[Nat],
			host Fact,
		) {
			integers := a.Have(
				"the integers of E form a ring",
				"comm_ring_on(nf_integers(E))",
				By(host, IntegersCommRing))
			zero := a.Have(
				"zero belongs to every level",
				"complex_of_real(&0) ∈ «digitLevel»(m, r)",
				By(Normalized, comm_ring.ZeroIn.Read(integers), host, HostComplexArithmetic.At(E)))
			closed := a.Have(
				"the level is closed under addition",
				"∀x y:complex. x ∈ «digitLevel»(m, r) ∧ y ∈ «digitLevel»(m, r) ⇒ x + y ∈ «digitLevel»(m, r)",
				By(host, At(sum, E, P, N, m, r)))
			a.Show(
				"restrict complex addition to the level",
				By(
					closed,
					zero,
					comm_monoid.CommMonoidOn.At(
						a.TermAs[Set[Complex]]("«digitLevel»(m, r)"),
						a.TermAs[Op[Complex]]("complex_add"),
						a.TermAs[Complex]("complex_of_real(&0)")),
					comm_monoid.Comm.Read(addition),
					comm_monoid.Assoc.Read(addition),
					comm_monoid.LeftIdentity.Read(addition)))
		})
	}),
})}

// OrderLevelProduct — the product of two integers carries the sum of their
// order levels, adjusted for the change of degree.
var OrderLevelProduct = orderLevelProductThm{family.Add(registry.ProofEntry{
	Name: "OrderLevelProduct",
	Key:  "prop_8ca850d267ed153f",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀N a b i j m r:num. ∀x y:complex.",
		Hypotheses: []string{
			"nf_host(E)",
			"x ∈ «digitLevel»(a, i)",
			"y ∈ «digitLevel»(b, j)",
			"m + i + j ≤ a + b + r",
		},
		Conclusion: "x * y ∈ «digitLevel»(m, r)",
		Abbrev: Abbrev{
			{Name: "digitLevel", Text: "λk t:num. " +
				"    {z:complex | " +
				"        z ∈ nf_integers(E).carrier ∧ (z = &0 ∨ &k ≤ &N * real_of_int(nf_order(E, P, z)) + &t)}"},
		},
	}, func(
		arg *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		N, a, b, i, j, m, r *Expr[Nat],
		x, y *Expr[Complex],
		host, xIn, yIn, degrees Fact,
	) {
		integers := arg.Have(
			"the integers of E form a ring",
			"comm_ring_on(nf_integers(E))",
			By(host, IntegersCommRing))
		integral := arg.Have(
			"the product is integral",
			"x * y ∈ nf_integers(E).carrier",
			By(
				Normalized,
				host,
				xIn,
				yIn,
				HostComplexArithmetic.At(E),
				At(comm_ring.MulIn.Read(integers), x, y)))
		xNonzero := arg.Unless(
			arg.TermAs[Bool]("x = &0"),
			"the first factor vanishes",
			Given(func(c *Argument, zero Fact) {
				c.Show(
					"the product is zero",
					By(Normalized, zero, integral, comm_ring.MulLeftZero.Read(complex_field.CommRing)))
			}))
		yNonzero := arg.Unless(
			arg.TermAs[Bool]("y = &0"),
			"the second factor vanishes",
			Given(func(c *Argument, zero Fact) {
				c.Show(
					"the product is zero",
					By(Normalized, zero, integral, comm_ring.MulRightZero.Read(complex_field.CommRing)))
			}))
		inField := arg.Have(
			"both factors lie in the field",
			"x ∈ E.carrier ∧ y ∈ E.carrier",
			BySets(host, xIn, yIn, HostRingOperations.At(E)))
		order := arg.Have(
			"orders add on nonzero factors",
			"nf_order(E, P, x * y) = nf_order(E, P, x) + nf_order(E, P, y)",
			By(host, xNonzero, yNonzero, inField, HostOperations.At(E), OrderProduct.At(E, P, x, y)))
		arg.Show(
			"add the input bounds and account for the change of degree",
			ByArith(
				xNonzero,
				yNonzero,
				degrees,
				order,
				xIn,
				yIn,
				integral,
				real_int.AddBridge.At(arg.TermAs[Int]("nf_order(E, P, x)"), arg.TermAs[Int]("nf_order(E, P, y)"))))
	}),
})}

// OrderLevelConvolution — every coefficient of the convolution of two
// level sequences modulo Tᴺ − δ has the combined level. A term of degree
// r + N loses N powers of T and gains at least this weight from the factor δ.
var OrderLevelConvolution = orderLevelConvolutionThm{family.Add(registry.ProofEntry{
	Name: "OrderLevelConvolution",
	Key:  "prop_a10edaddc1aac720",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀N a b:num. " +
			"∀δ:complex. " +
			"∀v w:(num → complex). " +
			"∀r:num.",
		Hypotheses: []string{
			"nf_host(E)",
			"δ ∈ «digitLevel»(N, 0)",
			"∀i:num. i < N ⇒ v(i) ∈ «digitLevel»(a, i)",
			"∀j:num. j < N ⇒ w(j) ∈ «digitLevel»(b, j)",
		},
		Conclusion: "«coefficient»(r) ∈ «digitLevel»(a + b, r)",
		Abbrev: Abbrev{
			{Name: "digitLevel", Text: "λk t:num. " +
				"    {z:complex | " +
				"        z ∈ nf_integers(E).carrier ∧ (z = &0 ∨ &k ≤ &N * real_of_int(nf_order(E, P, z)) + &t)}"},
			{Name: "pair", Text: "λi j r:num. λx y:complex. " +
				"    COND(i + j = r, x * y, COND(i + j = r + N, δ * (x * y), &0))"},
			{Name: "row", Text: "λr i:num. " +
				"    module_sum(complex_add, &0, {j:num | j < N}, λj:num. «pair»(i, j, r, v(i), w(j)))"},
			{Name: "coefficient", Text: "λr:num. module_sum(complex_add, &0, {i:num | i < N}, «row»(r))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		term := ctx.Lemma(Statement{
			Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀N a b i j r:num. ∀δ x y:complex.",
			Hypotheses: []string{
				"nf_host(E)",
				"δ ∈ «digitLevel»(N, 0)",
				"x ∈ «digitLevel»(a, i)",
				"y ∈ «digitLevel»(b, j)",
			},
			Conclusion: "«pair»(i, j, r, x, y) ∈ «digitLevel»(a + b, r)",
		}, func(
			arg *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			N, a, b, i, j, r *Expr[Nat],
			δ, x, y *Expr[Complex],
			host, shift, xIn, yIn Fact,
		) {
			total := arg.TermAs[Nat]("a + b")
			degree := arg.TermAs[Nat]("i + j")
			product := arg.Have(
				"before reduction the product meets the bound in degree i + j",
				"x * y ∈ «digitLevel»(a + b, i + j)",
				ByArith(host, xIn, yIn, OrderLevelProduct.At(E, P, N, a, b, i, j, total, degree, x, y)))
			offDegree := arg.Unless(
				arg.TermAs[Bool]("i + j = r"),
				"the term already has the required degree",
				Given(func(c *Argument, same Fact) {
					c.Show(
						"take the product unchanged",
						By(same, product))
				}))
			arg.Cases(arg.TermAs[Bool]("i + j = r + N"))
			arg.When(
				"reduce one power of Tᴺ",
				func(c *Argument, carry Fact) {
					c.Show(
						"multiplication by δ compensates for the drop in degree",
						ByArith(
							host,
							offDegree,
							carry,
							shift,
							product,
							OrderLevelProduct.At(
								E, P, N, N, total, ctx.Nat(0), degree, total, r, δ, c.TermAs[Complex]("x * y"))))
				})
			arg.Otherwise(
				"neither degree contributes",
				func(c *Argument, absent Fact) {
					level := c.Have(
						"the output level is an additive monoid",
						"comm_monoid_on(«digitLevel»(a + b, r), complex_add, &0)",
						By(host, OrderLevelMonoid.At(E, P, N, total, r)))
					c.Show(
						"the contribution is its zero",
						By(comm_monoid.IdentityIn.Read(level), offDegree, absent))
				})
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			E *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			N, a, b *Expr[Nat],
			δ *Expr[Complex],
			v, w *Arrow[Nat, Complex],
			r *Expr[Nat],
			host, shift, vIn, wIn Fact,
		) {
			level := arg.Have(
				"the output level is an additive monoid",
				"comm_monoid_on(«digitLevel»(a + b, r), complex_add, &0)",
				By(host, OrderLevelMonoid.At(E, P, N, arg.TermAs[Nat]("a + b"), r)))
			finite := arg.Have(
				"both indices run over a finite set",
				"finite({i:num | i < N})",
				Cite(num_segment.FiniteBelowStrict))
			rows := arg.Have(
				"each row of the convolution lies in the output level",
				"∀i:num. i ∈ {k:num | k < N} ⇒ «row»(r, i) ∈ «digitLevel»(a + b, r)",
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					iIn := c.Assume()
					terms := c.Have(
						"each pair contributes an allowed coefficient",
						"∀j:num. j ∈ {k:num | k < N} ⇒ «pair»(i, j, r, v(i), w(j)) ∈ «digitLevel»(a + b, r)",
						Derive(func(d *Argument) {
							j := d.FixAs[Nat]("j")
							jIn := d.Assume()
							d.Show(
								"apply the two degree tests to these input coefficients",
								By(
									host,
									vIn.At(i),
									wIn.At(j),
									shift,
									iIn,
									jIn,
									At(term, E, P, N, a, b, i, j, r, δ, v.Apply(i), w.Apply(j))))
						}))
					c.Show(
						"sum over the degrees of w",
						By(finite, terms, finite_sum.ModuleSumIn.Read(level)))
				}))
			arg.Show(
				"sum the rows over the degrees of v",
				By(finite, rows, finite_sum.ModuleSumIn.Read(level)))
		})
	}),
})}

// UniformizerPowerLevel — for a uniformizer δ at P, the multiple cδᵗ placed in
// degree s meets the level tN + s, and the next level exactly when c lies in P.
var UniformizerPowerLevel = uniformizerPowerLevelThm{family.Add(registry.ProofEntry{
	Name: "UniformizerPowerLevel",
	Key:  "prop_63b36488623f9894",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀P:set(complex). ∀N t s j:num. ∀δ c:complex.",
		Hypotheses: []string{
			"nf_host(E)",
			"nf_prime(E, P)",
			"0 < N",
			"j = t * N + s",
			"δ ∈ nf_integers(E).carrier",
			"δ ≠ &0",
			"nf_order(E, P, δ) = 1",
			"c ∈ nf_integers(E).carrier",
		},
		Conclusion: "«lift» ∈ «digitLevel»(j, s) ∧ («lift» ∈ «digitLevel»(j + 1, s) ⇔ c ∈ P)",
		Abbrev: Abbrev{
			{Name: "power", Text: "monoid_pow(complex_mul, &1, δ, t)"},
			{Name: "lift", Text: "c * «power»"},
			{Name: "digitLevel", Text: "λk r:num. " +
				"    {z:complex | " +
				"        z ∈ nf_integers(E).carrier ∧ (z = &0 ∨ &k ≤ &N * real_of_int(nf_order(E, P, z)) + &r)}"},
		},
	}, func(
		a *Argument,
		E *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		N, t, s, j *Expr[Nat],
		δ, c *Expr[Complex],
		host, prime, positive, position, shiftIn, shiftNonzero, shiftOrder, cIn Fact,
	) {
		integers := a.Have(
			"the integers of E form a ring",
			"comm_ring_on(nf_integers(E))",
			By(host, IntegersCommRing))
		power := a.TermAs[Complex]("«power»")
		arithmetic := HostComplexArithmetic.At(E)
		powerIn := a.Have(
			"the power of the shift is integral",
			"«power» ∈ nf_integers(E).carrier",
			By(
				Normalized,
				host,
				shiftIn,
				arithmetic,
				At(comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(integers)), δ, t)))
		integral := a.Have(
			"multiplication by c preserves integrality",
			"«lift» ∈ nf_integers(E).carrier",
			By(host, cIn, powerIn, arithmetic, At(comm_ring.MulIn.Read(integers), c, power)))
		operations := HostOperations.At(E)
		residue := a.Have(
			"the first power of P detects positive order or zero",
			"c ∈ P ⇔ c = &0 ∨ 1 ≤ nf_order(E, P, c)",
			By(
				host,
				prime,
				cIn,
				operations,
				PrimeFirstPowers.At(E, P),
				PrimePowerMembership.At(E, P, a.Ctx().Nat(1), c)))
		nonzero := a.Unless(
			a.TermAs[Bool]("c = &0"),
			"a zero coefficient has zero lift",
			Given(func(b *Argument, zero Fact) {
				b.Show(
					"the residue vanishes and the lift meets both bounds",
					By(zero, residue, integral, comm_ring.MulLeftZero.Read(complex_field.CommRing)))
			}))
		inField := a.Have(
			"the shift and coefficient lie in the field",
			"δ ∈ E.carrier ∧ c ∈ E.carrier",
			BySets(host, cIn, shiftIn, HostRingOperations.At(E)))
		powerOrder := a.Have(
			"the nonzero shift of order one has t-th power of order t",
			"«power» ∈ E.carrier ∧ «power» ≠ &0 ∧ nf_order(E, P, «power») = int_of_num(t)",
			ByArith(host, shiftNonzero, shiftOrder, inField, operations, OrderPower.At(E, P, δ, t)))
		liftOrder := a.Have(
			"the nonzero lift adds t to the order of c",
			"«lift» ≠ &0 ∧ nf_order(E, P, «lift») = nf_order(E, P, c) + int_of_num(t)",
			By(
				host,
				nonzero,
				inField,
				powerOrder,
				operations,
				OrderProduct.At(E, P, c, power),
				At(field.MulEqZero.Read(complex_field.Field), c, power)))
		a.Cases(a.TermAs[Bool]("c ∈ P"))
		a.When(
			"the residue vanishes",
			func(b *Argument, vanishes Fact) {
				order := b.TermAs[Int]("nf_order(E, P, c)")
				block := b.Have(
					"the coefficient contributes at least one extra block of N digits",
					"&N ≤ &N * real_of_int(nf_order(E, P, c))",
					ByArith(
						nonzero,
						residue,
						vanishes,
						real_int.LessEqBridge.At(b.TermAs[Int]("int_of_num(1)"), order),
						real_int.OfNumBridge.At(b.Ctx().Nat(1)),
						real_order_ring.LessEqMulLeft.At(
							b.TermAs[Real]("&N"), b.TermAs[Real]("&1"), b.TermAs[Real]("real_of_int(nf_order(E, P, c))"))))
				b.Show(
					"one extra block reaches the next digit since N is positive",
					ByArith(
						positive,
						position,
						block,
						vanishes,
						integral,
						liftOrder,
						real_int.AddBridge.At(order, b.TermAs[Int]("int_of_num(t)")),
						real_int.OfNumBridge.At(t)))
			})
		a.Otherwise(
			"the residue is nonzero",
			func(b *Argument, unit Fact) {
				orderZero := b.Have(
					"an integral coefficient outside P has order zero",
					"nf_order(E, P, c) = 0",
					By(Normalized, host, nonzero, unit, prime, cIn, operations, IntegralOrder.At(E, P, c)))
				b.Show(
					"the weight is exactly j",
					ByArith(unit, orderZero, position, integral, liftOrder, real_int.OfNumBridge.At(t)))
			})
	}),
})}
