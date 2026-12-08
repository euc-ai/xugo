// power.go — the order of an element of a group on a set, and the
// powers of the element it governs.

package cyclic_group

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_congruence"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_gcd"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_multiplicity"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// OrderLeast — when x has a positive period n, its order is a positive
// period too, and at most n: the positive periods have a least one by
// well-ordering, so the choice the order is defined by is a positive
// period at most every other, and the definition's condition holds.
var OrderLeast = orderLeastThm{family.Add(registry.ProofEntry{
	Name: "OrderLeast",
	Key:  "prop_5c57802c051722a0",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀x:A. ∀n:num.",
		Hypotheses: []string{
			"0 < n",
			"monoid_pow(G.mul, G.one, x, n) = G.one",
		},
		Conclusion: "0 < group_element_order(G, x) ∧ " +
			"monoid_pow(G.mul, G.one, x, group_element_order(G, x)) = G.one ∧ " +
			"group_element_order(G, x) ≤ n",
	},
		func(a *Argument, G *Expr[GroupOps[A]], x *Expr[A], n *Expr[Nat], positive, period Fact) {
			some := a.Have(
				"x has a positive period",
				"∃k:num. 0 < k ∧ monoid_pow(G.mul, G.one, x, k) = G.one",
				By(positive, period))
			e, least := a.ObtainAs[Nat](
				"so its positive periods have a least one, e",
				"∃e:num. "+
					"    0 < e ∧ "+
					"    monoid_pow(G.mul, G.one, x, e) = G.one ∧ "+
					"    (∀m:num. m < e ⇒ ¬(0 < m ∧ monoid_pow(G.mul, G.one, x, m) = G.one))",
				By(
					some,
					nat_order.WellOrdering.At(
						a.TermAs[Set[Nat]]("λk:num. 0 < k ∧ monoid_pow(G.mul, G.one, x, k) = G.one"))))
			leastExists := a.Have(
				"so some positive period is at most every positive period — e is one",
				"∃k:num. "+
					"    0 < k ∧ "+
					"    monoid_pow(G.mul, G.one, x, k) = G.one ∧ "+
					"    (∀d:num. 0 < d ∧ monoid_pow(G.mul, G.one, x, d) = G.one ⇒ k ≤ d)",
				Witness(e),
				By(least, nat_order.NotLessThan))
			a.Show(
				"the order is the choice among such periods, x having a positive period",
				Simp(Fwd(GroupElementOrderDef)),
				By(leastExists, positive, period))
		}),
})}

// PowOrderIsOne — x to the power of its order is the identity: when x
// has a positive period, the order is one (OrderLeast); when it has
// none, the order is 0, and x⁰ is the identity.
var PowOrderIsOne = powOrderIsOneThm{family.Add(registry.ProofEntry{
	Name: "PowOrderIsOne",
	Key:  "prop_f5ba2e0ae3c13f51",
	Build: family.Theorem("∀G:group_ops(A). ∀x:A. "+
		"    monoid_pow(G.mul, G.one, x, group_element_order(G, x)) = G.one",
		func(a *Argument, G *Expr[GroupOps[A]], x *Expr[A]) {
			a.Cases(a.Term("∃n:num. 0 < n ∧ monoid_pow(G.mul, G.one, x, n) = G.one"))
			a.When(
				"x has a positive period n, so its order is a period",
				func(b *Argument, some Fact) {
					_, period := b.UnpackAs[Nat](some)
					b.Show(
						"the order is a positive period at most n",
						By(period, OrderLeast))
				})
			a.Otherwise(
				"x has no positive period, so its order is 0, and x ^ 0 is the identity",
				Simp(Fwd(GroupElementOrderDef), Fwd(comm_monoid.MonoidPowDef)),
				Refl())
		}),
})}

// PowOrderMulIsOne — every multiple of the order is a period:
// x ^ (ord · k) is (x ^ ord) ^ k, a power of the identity.
var PowOrderMulIsOne = powOrderMulIsOneThm{family.Add(registry.ProofEntry{
	Name: "PowOrderMulIsOne",
	Key:  "prop_c413f2dfcdb8b3e9",
	Build: group.GroupOn.Law(Statement{
		Binders: "∀x:A. ∀k:num.",
		Hypotheses: []string{
			"x ∈ G.carrier",
		},
		Conclusion: "monoid_pow(G.mul, G.one, x, group_element_order(G, x) * k) = G.one",
	},
		func(a *Argument, grp group.GroupFact[on.G], x *Member[A, on.G], k *Expr[Nat]) {
			a.Show(
				"x ^ (ord · k) is a power of x ^ ord, which is the identity",
				CalcEq(
					Leg(
						a.TermAs[A]("monoid_pow(G.mul, G.one, monoid_pow(G.mul, G.one, x, group_element_order(G, x)), k)"),
						"a power of a power",
						By(group.PowPow, grp, x)),
					Leg(
						a.TermAs[A]("monoid_pow(G.mul, G.one, G.one, k)"),
						"x to its order is the identity",
						Simp(Fwd(PowOrderIsOne)),
						Basic()),
					FinalLeg(
						"and so are the identity's powers",
						By(group.OnePow, grp)),
				))
		}),
})}

// PowRemOrder — a power of a member depends only on the exponent's
// remainder by the order: n is a multiple ord · q of the order plus that
// remainder, and the multiple is a period (PowOrderMulIsOne). By 0 the
// remainder is n itself.
var PowRemOrder = powRemOrderThm{family.Add(registry.ProofEntry{
	Name: "PowRemOrder",
	Key:  "prop_42524e551566ca0a",
	Build: group.GroupOn.Law(Statement{
		Binders: "∀x:A. ∀n:num.",
		Hypotheses: []string{
			"x ∈ G.carrier",
		},
		Conclusion: "monoid_pow(G.mul, G.one, x, n) = " +
			"monoid_pow(G.mul, G.one, x, rem(n, group_element_order(G, x)))",
	},
		func(a *Argument, grp group.GroupFact[on.G], x *Member[A, on.G], n *Expr[Nat]) {
			order := a.TermAs[Nat]("group_element_order(G, x)")
			nonzero := a.Unless(
				a.TermAs[Bool]("group_element_order(G, x) = 0"),
				"the remainder by 0 is n itself",
				Given(func(b *Argument, zero Fact) {
					b.Do(By(zero, nat_div_mod.ModZero))
				}))
			division := a.Have(
				"n is a multiple of the order plus its remainder",
				"n = "+
					"group_element_order(G, x) * div(n, group_element_order(G, x)) + rem(n, group_element_order(G, x))",
				ByArith(nonzero, nat_div_mod.Division.At(n, order)))
			a.LetAs[Nat]("q", "div(n, group_element_order(G, x))")
			a.LetAs[Nat]("r", "rem(n, group_element_order(G, x))")
			a.Show(
				"x ^ n is x ^ (ord · q) * x ^ r, and the first factor is the identity",
				CalcEq(
					Leg(
						a.TermAs[A]("monoid_pow(G.mul, G.one, x, group_element_order(G, x) * q + r)"),
						"n is ord · q + r",
						division.Rw(),
						Basic()),
					Leg(
						a.TermAs[A](
							"monoid_pow(G.mul, G.one, x, group_element_order(G, x) * q) * monoid_pow(G.mul, G.one, x, r)"),
						"exponents add",
						By(group.PowAdd, grp, x)),
					Leg(
						a.TermAs[A]("G.one * monoid_pow(G.mul, G.one, x, r)"),
						"ord · q, a multiple of the order, is a period",
						Simp(Fwd(PowOrderMulIsOne)),
						Basic()),
					FinalLeg(
						"and the identity drops off",
						By(group.LeftIdentityOn, grp, x, group.PowIn)),
				))
		}),
})}

// OrderDividesIff — a power of a member is the identity exactly when the
// exponent is a multiple of the order. The power depends only on the
// exponent's remainder by the order (PowRemOrder), which is 0 for a
// multiple; and the remainder of a period is a period too, which the
// order's minimality forces to be 0, being below the order.
var OrderDividesIff = orderDividesIffThm{family.Add(registry.ProofEntry{
	Name: "OrderDividesIff",
	Key:  "prop_27d7e0680bbd9a34",
	Build: group.GroupOn.Law(Statement{
		Binders: "∀x:A. ∀n:num.",
		Hypotheses: []string{
			"x ∈ G.carrier",
		},
		Conclusion: "monoid_pow(G.mul, G.one, x, n) = G.one ⇔ group_element_order(G, x) ∣ n",
	},
		func(a *Argument, grp group.GroupFact[on.G], x *Member[A, on.G], n *Expr[Nat]) {
			G := a.TermAs[GroupOps[A]]("G")
			order := a.TermAs[Nat]("group_element_order(G, x)")
			remainder := a.TermAs[Nat]("rem(n, group_element_order(G, x))")
			a.Iff()
			a.Backward(
				"a multiple of the order leaves remainder 0, and x ^ 0 is the identity",
				func(b *Argument, divides Fact) {
					b.Show(
						"x ^ n is x to its remainder by the order",
						By(divides, nat_divides.DividesMod, PowRemOrder.Read(grp).At(x, n), comm_monoid.MonoidPowDef))
				})
			a.Forward(
				"a period is a multiple of the order",
				func(b *Argument, period Fact) {
					remainderPeriod := b.Have(
						"the remainder of n by the order is a period too",
						"monoid_pow(G.mul, G.one, x, rem(n, group_element_order(G, x))) = G.one",
						By(period, PowRemOrder.Read(grp).At(x, n)))
					b.Cases(b.Term("rem(n, group_element_order(G, x)) = 0"))
					b.When(
						"no remainder: the order divides n",
						func(c *Argument, zero Fact) {
							c.Show(
								"a zero remainder is divisibility",
								By(zero, nat_divides.DividesMod))
						})
					b.Otherwise(
						"a positive remainder would be a period below the order",
						func(c *Argument, nonzero Fact) {
							c.Show(
								"the order is positive and at most the remainder, which is below it",
								ByArith(
									nonzero,
									remainderPeriod,
									OrderLeast.At(G, x, remainder),
									nat_div_mod.Division.At(n, order)))
						})
				})
		}),
})}

// PrimeOrderPower — in a group, an element x ≠ 1 with xⁿ = 1 for some n > 0
// has a power of prime order p, p dividing n. The order d of x is positive
// and divides n, and it is not 1 since x¹ = x is not the identity, so a prime
// p divides d. With d = p·e, (xᵉ)ᵖ = xᵈ = 1, while xᵉ = 1 would bound the
// order p·e by e.
var PrimeOrderPower = primeOrderPowerThm{family.Add(registry.ProofEntry{
	Name: "PrimeOrderPower",
	Key:  "prop_b4b7cb2a19868f9",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_ops(A). ∀x:A. ∀n:num.",
		Hypotheses: []string{
			"group_on(G)",
			"x ∈ G.carrier",
			"x ≠ G.one",
			"0 < n",
			"monoid_pow(G.mul, G.one, x, n) = G.one",
		},
		Conclusion: "∃p k:num. " +
			"    nat_prime(p) ∧ " +
			"    p ∣ n ∧ " +
			"    monoid_pow(G.mul, G.one, monoid_pow(G.mul, G.one, x, k), p) = G.one ∧ " +
			"    monoid_pow(G.mul, G.one, x, k) ≠ G.one",
	},
		func(
			a *Argument,
			G *Expr[GroupOps[A]],
			x *Expr[A],
			n *Expr[Nat],
			grp group.GroupFact[on.G],
			xIn, nontrivial, positive, period Fact,
		) {
			xm := a.MemberOf[on.G](x, xIn)
			d, dDef := a.LetAs[Nat]("d", "group_element_order(G, x)")
			order := a.Have(
				"x has a positive order d, a period of x",
				"0 < d ∧ monoid_pow(G.mul, G.one, x, d) = G.one",
				By(Normalized, positive, period, dDef, OrderLeast.At(G, x, n)))
			notOne := a.Have(
				"d is not 1, x¹ = x not being the identity",
				"d ≠ 1",
				By(nontrivial, order, group.PowOne.Read(grp).At(xm)))
			p, divisor := a.ObtainAs[Nat](
				"d exceeds 1, so a prime p divides it",
				"∃p:num. nat_prime(p) ∧ p ∣ d",
				ByArith(notOne, order, nat_prime.PrimeFactor.At(d)))
			e, factor := a.ObtainAs[Nat](
				"write d = p·e",
				"∃e:num. d = p * e",
				By(divisor, nat_divides.DividesFactor.At(p, d)))
			divides := a.Have(
				"p divides d, which divides the period n",
				"p ∣ n",
				By(
					divisor,
					period,
					dDef,
					OrderDividesIff.Read(grp).At(xm, n),
					nat_divides.DividesTrans.At(p, d, n)))
			cycle := a.Have(
				"(xᵉ)ᵖ = x^(e·p) = xᵈ = 1",
				"monoid_pow(G.mul, G.one, monoid_pow(G.mul, G.one, x, e), p) = G.one",
				By(factor, order, group.PowPow.Read(grp).At(xm, e, p), nat_arith.MulSym.At(e, p)))
			moved := a.Have(
				"xᵉ ≠ 1: else the order p·e, with p ≥ 2 and e > 0, would be at most e",
				"monoid_pow(G.mul, G.one, x, e) ≠ G.one",
				ByArith(divisor, factor, dDef, order, nat_prime.PrimeAtLeastTwo.At(p), OrderLeast.At(G, x, e)))
			a.Take(p)
			a.Take(e)
			a.Show(
				"p is a prime dividing n, and xᵉ has order p",
				By(divisor, divides, cycle, moved))
		}),
})}

// PrimaryPowerRepresentative — modulo the l-th powers, for a prime l, an
// element x of finite order has a representative of l-power order in its
// own cyclic subgroup. Write the period n as l^v·b with l not dividing b,
// and take c with b·c ≡ 1 (mod l): y = x^(b·c) is killed by l^v, since
// (b·c)·l^v = n·c, and b·c = 1 + q·l makes y = x·(x^q)^l.
var PrimaryPowerRepresentative = primaryPowerRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "PrimaryPowerRepresentative",
	Key:  "prop_7d3afbd5353f4208",
	Build: group.GroupOn.Law(Statement{
		Abbrev:     Abbrev{{Name: "pow", Text: "λx:A. λi:num. monoid_pow(G.mul, G.one, x, i)"}},
		Binders:    "∀x:A. ∀n l:num.",
		Hypotheses: []string{"x ∈ G.carrier", "0 < n", "«pow»(x, n) = G.one", "nat_prime(l)"},
		Conclusion: "∃y z:A. " +
			"    y ∈ G.carrier ∧ z ∈ G.carrier ∧ (∃i:num. «pow»(y, l ^ i) = G.one) ∧ y = x * «pow»(z, l)",
	}, func(a *Argument, grp group.GroupFact[on.G], x *Member[A, on.G], n, l *Expr[Nat], given Fact) {
		parts := a.Conjuncts(
			given,
			"the exponent is positive",
			"the power is one",
			"the divisor is prime")
		positive, killed, prime := parts[0], parts[1], parts[2]
		one := a.TermAs[Nat]("1")
		v := a.TermAs[Nat]("nat_multiplicity(l, n)")
		powerL := a.TermAs[Nat]("l ^ nat_multiplicity(l, n)")
		large := a.Have(
			"the prime is at least two",
			"2 ≤ l",
			By(prime, nat_prime.PrimeAtLeastTwo.At(l)))
		nonzero := a.Have(
			"the exponent is nonzero",
			"n ≠ 0",
			ByArith(positive))
		b, cofactor := a.ObtainAs[Nat](
			"remove the full l-part of n",
			"∃b:num. n = l ^ nat_multiplicity(l, n) * b ∧ ¬(l ∣ b)",
			By(large, nonzero, nat_multiplicity.MultiplicityCofactor.At(l, n)))
		coprime := a.Have(
			"the remaining factor is coprime to l",
			"nat_coprime(b, l)",
			By(
				Normalized,
				prime,
				cofactor,
				nat_prime.PrimeCoprimeIffNotDivides.At(l),
				nat_gcd.CoprimeSym.At(l, b)))
		posL := a.Have(
			"l is positive",
			"0 < l",
			ByArith(large))
		c, inverse := a.ObtainAs[Nat](
			"invert the cofactor modulo l",
			"∃c:num. c < l ∧ b * c ≡ 1 (mod l)",
			By(posL, coprime, nat_congruence.InverseExists.At(l, b)))
		bc := a.TermAs[Nat]("b * c")
		q := a.TermAs[Nat]("div(b * c, l)")
		ql := a.TermAs[Nat]("div(b * c, l) * l")
		rem := a.Have(
			"the product has remainder one",
			"rem(b * c, l) = 1",
			ByArith(
				a.Simplified(inverse, Fwd(nat_congruence.CongDef)),
				large,
				nat_div_mod.ModLessThan.At(one, l)))
		split := a.Have(
			"the exponent is one plus a multiple of l",
			"b * c = 1 + div(b * c, l) * l",
			ByArith(rem, posL, nat_div_mod.Division.At(bc, l)))
		y := a.TermAs[A]("«pow»(x, b * c)")
		z := a.TermAs[A]("«pow»(x, div(b * c, l))")
		match := a.Have(
			"multiplication by the l-part restores a multiple of n",
			"(b * c) * l ^ nat_multiplicity(l, n) = n * c",
			By(cofactor, nat_arith.MulAssoc, nat_arith.MulSym))
		tors := a.Have(
			"the l-part kills the chosen representative",
			"«pow»(«pow»(x, b * c), l ^ nat_multiplicity(l, n)) = G.one",
			By(
				x,
				killed,
				match,
				group.PowPow.Read(grp).At(x, bc, powerL),
				group.PowPow.Read(grp).At(x, n, c),
				group.OnePow.Read(grp).At(c)))
		primary := a.Have(
			"the valuation witnesses primary order",
			"∃i:num. «pow»(«pow»(x, b * c), l ^ i) = G.one",
			Witness(v),
			By(tors))
		diff := a.Have(
			"the representative is x times a power",
			"«pow»(x, b * c) = x * «pow»(«pow»(x, div(b * c, l)), l)",
			By(
				x,
				split,
				group.PowAdd.Read(grp).At(x, one, ql),
				group.PowOne.Read(grp).At(x),
				group.PowPow.Read(grp).At(x, q, l)))
		a.Show(
			"both powers of x belong to the carrier",
			Witness(y),
			Witness(z),
			By(x, primary, diff, group.PowIn.Read(grp).At(x, bc), group.PowIn.Read(grp).At(x, q)))
	}),
})}

// OrderAtMostGap — two equal powers xⁱ = xʲ at distinct exponents
// make the gap between them a positive period, so the order of x is
// positive and at most that gap: for m < n, writing n = m + suc(d),
// xᵐ * x ^ suc(d) is xⁿ = xᵐ, and xᵐ cancels.
var OrderAtMostGap = orderAtMostGapThm{family.Add(registry.ProofEntry{
	Name: "OrderAtMostGap",
	Key:  "prop_af438afd99c2cb8f",
	Build: group.GroupOn.Law(Statement{
		Binders: "∀x:A. ∀i j:num.",
		Hypotheses: []string{
			"x ∈ G.carrier",
			"i ≠ j",
			"monoid_pow(G.mul, G.one, x, i) = monoid_pow(G.mul, G.one, x, j)",
		},
		Conclusion: "0 < group_element_order(G, x) ∧ " +
			"(group_element_order(G, x) ≤ j - i ∨ group_element_order(G, x) ≤ i - j)",
	},
		func(
			a *Argument,
			grp group.GroupFact[on.G],
			x *Member[A, on.G],
			i, j *Expr[Nat],
			distinct, equal Fact,
		) {
			G := a.TermAs[GroupOps[A]]("G")
			ordered := a.Have(
				"for exponents m < n with equal powers, the gap n − m is a positive period",
				Statement{
					Binders: "∀m n:num.",
					Hypotheses: []string{
						"m < n",
						"monoid_pow(G.mul, G.one, x, m) = monoid_pow(G.mul, G.one, x, n)",
					},
					Conclusion: "0 < group_element_order(G, x) ∧ group_element_order(G, x) ≤ n - m",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("m")
					b.FixAs[Nat]("n")
					given := b.Conjuncts(
						b.Assume(),
						"m is below n",
						"x ^ m = x ^ n")
					_, gap := b.ObtainAs[Nat](
						"write n as m + suc(d)",
						"∃d:num. n = m + suc(d)",
						By(given[0], nat_order.LessThanExists))
					cancellable := b.Have(
						"x ^ m * x ^ suc(d) is x ^ n, which is x ^ m",
						"monoid_pow(G.mul, G.one, x, m) * monoid_pow(G.mul, G.one, x, suc(d)) = "+
							"monoid_pow(G.mul, G.one, x, m) * G.one",
						CalcEq(
							Leg(
								b.TermAs[A]("monoid_pow(G.mul, G.one, x, m + suc(d))"),
								"exponents add",
								By(group.PowAdd, grp, x)),
							Leg(
								b.TermAs[A]("monoid_pow(G.mul, G.one, x, n)"),
								"m + suc(d) is n",
								gap.Rw(),
								Basic()),
							Leg(
								b.TermAs[A]("monoid_pow(G.mul, G.one, x, m)"),
								"the two powers agree",
								By(given[1])),
							FinalLeg(
								"the identity on the right changes nothing",
								By(group.RightIdentityOn, grp, x, group.PowIn)),
						))
					period := b.Have(
						"so x ^ m cancels, and the gap suc(d) is a period",
						"monoid_pow(G.mul, G.one, x, suc(d)) = G.one",
						By(cancellable, group.LeftCancelOn, grp, x, group.PowIn, group.OneIn))
					b.Show(
						"the order is positive and at most suc(d), which is n − m",
						ByArith(gap, period, OrderLeast.At(G, x, b.TermAs[Nat]("suc(d)"))))
				}))
			a.Show(
				"whichever of i and j is smaller, the gap between them is a positive period",
				ByArith(distinct, equal, ordered.At(i, j), ordered.At(j, i)))
		}),
})}

// PowersBelowOrderInjective — the powers of a member at exponents below its
// order are distinct: two of them that agree would leave a positive period
// below the order (OrderAtMostGap).
var PowersBelowOrderInjective = powersBelowOrderInjectiveThm{family.Add(registry.ProofEntry{
	Name: "PowersBelowOrderInjective",
	Key:  "prop_626108f4248f464a",
	Build: group.GroupOn.Law(Statement{
		Binders: "∀x:A.",
		Hypotheses: []string{
			"x ∈ G.carrier",
		},
		Conclusion: "injective_on({k:num | k < group_element_order(G, x)}, " +
			"    λk:num. monoid_pow(G.mul, G.one, x, k))",
	},
		func(a *Argument, grp group.GroupFact[on.G], x *Member[A, on.G]) {
			a.Do(Unfold(functions.InjectiveOnDef))
			i := a.FixAs[Nat]("i")
			j := a.FixAs[Nat]("j")
			parts := a.Conjuncts(
				a.Assume(),
				"i is below the order",
				"so is j",
				"x ^ i = x ^ j")
			a.Show(
				"were i and j distinct, the gap between them would be a positive period below the order",
				ByArith(parts[0], parts[1], parts[2], OrderAtMostGap.Read(grp).At(x, i, j)))
		}),
})}

// IterateOnPowers — when x has a positive order at which the iterates of f
// at y return to y, the n-th iterate of f at y depends on xⁿ alone: some F
// sends each power xⁿ to fⁿ(y). By induction on n, xⁿ and fⁿ(y) are the
// power and the iterate at one exponent below the order, the two wrapping
// to the start together at the order; the powers below the order are
// distinct (PowersBelowOrderInjective), so F reads that exponent back off
// the power.
var IterateOnPowers = iterateOnPowersThm{family.Add(registry.ProofEntry{
	Name: "IterateOnPowers",
	Key:  "prop_fc729285eda6309",
	Build: group.GroupOn.Law(Statement{
		Binders: "∀x:A. ∀f:(B → B). ∀y:B.",
		Hypotheses: []string{
			"x ∈ G.carrier",
			"0 < group_element_order(G, x)",
			"function_iterate(f, group_element_order(G, x), y) = y",
		},
		Conclusion: "∃F:(A → B). ∀n:num. F(monoid_pow(G.mul, G.one, x, n)) = function_iterate(f, n, y)",
	},
		func(
			a *Argument,
			grp group.GroupFact[on.G],
			x *Expr[A],
			f *Arrow[B, B],
			y *Expr[B],
			xIn, positive, period Fact,
		) {
			below := a.TermAs[Set[Nat]]("{k:num | k < group_element_order(G, x)}")
			power := a.TermAs[Fun[Nat, A]]("λk:num. monoid_pow(G.mul, G.one, x, k)")
			xm := a.MemberOf[on.G](x, xIn)
			representative := a.Have(
				"each power and its iterate are the power and the iterate at one exponent below the order",
				"∀n:num. ∃r:num. "+
					"    r < group_element_order(G, x) ∧ "+
					"    monoid_pow(G.mul, G.one, x, n) = monoid_pow(G.mul, G.one, x, r) ∧ "+
					"    function_iterate(f, n, y) = function_iterate(f, r, y)",
				Derive(func(b *Argument) {
					n := b.FixAs[Nat]("n")
					b.Induct(n)
					b.Base(
						"zero is below the order",
						Witness(b.TermAs[Nat]("0")),
						By(positive))
					b.Step(
						"one more step advances the exponent, wrapping power and iterate together at the order",
						func(c *Argument, previous Fact) {
							_, earlier := c.UnpackAs[Nat](previous, "r")
							next := c.Have(
								"the next power and the next iterate agree",
								"monoid_pow(G.mul, G.one, x, suc(n)) = monoid_pow(G.mul, G.one, x, suc(r)) ∧ "+
									"function_iterate(f, suc(n), y) = function_iterate(f, suc(r), y)",
								By(earlier, comm_monoid.MonoidPowDef, nat_arith.FunctionIterateSuc))
							c.Cases(c.TermAs[Bool]("suc(r) < group_element_order(G, x)"))
							c.When(
								"the next exponent is still below the order",
								func(d *Argument, stays Fact) {
									d.Take(d.TermAs[Nat]("suc(r)"))
									d.Show(
										"it is the representative",
										By(next, stays))
								})
							c.Otherwise(
								"the next exponent is the order, where both return to the start",
								func(d *Argument, reaches Fact) {
									top := d.Have(
										"suc(r) is the order",
										"suc(r) = group_element_order(G, x)",
										ByArith(earlier, reaches))
									d.Take(d.TermAs[Nat]("0"))
									d.Show(
										"zero is the representative",
										By(
											Normalized,
											next,
											top,
											positive,
											period,
											PowOrderIsOne,
											comm_monoid.MonoidPowDef,
											nat_arith.FunctionIterateZero))
								})
						})
				}))
			a.Take(a.TermAs[Fun[A, B]](
				"λz:A. " +
					"    function_iterate(f, " +
					"        inverse_on({k:num | k < group_element_order(G, x)}, " +
					"            λk:num. monoid_pow(G.mul, G.one, x, k), " +
					"            z), " +
					"        y)"))
			n := a.FixAs[Nat]("n")
			r, both := a.UnpackAs[Nat](representative.At(n), "r")
			member := a.Have(
				"the representative is an exponent below the order",
				"r ∈ {k:num | k < group_element_order(G, x)}",
				BySets(both))
			a.Show(
				"F reads the representative back off the power, and the iterate there is the n-th",
				By(
					both,
					member,
					PowersBelowOrderInjective.Read(grp).At(xm),
					functions.InverseOnLeft.At(below, power, r)))
		}),
})}

// FiniteOrderPositive — in a finite group every element has positive
// order: the card(G.carrier) + 1 powers x ^ 0, …, x ^ card(G.carrier) lie
// in the carrier, so two of them coincide (pigeonhole), and the gap
// between their exponents is a positive period (OrderAtMostGap).
var FiniteOrderPositive = finiteOrderPositiveThm{family.Add(registry.ProofEntry{
	Name: "FiniteOrderPositive",
	Key:  "prop_3fec37fd814f6cf9",
	Build: group.GroupOn.Law(Statement{
		Binders: "∀x:A.",
		Hypotheses: []string{
			"x ∈ G.carrier",
			"finite(G.carrier)",
		},
		Conclusion: "0 < group_element_order(G, x)",
	},
		func(a *Argument, grp group.GroupFact[on.G], x *Member[A, on.G], finite Fact) {
			i, j, collision := a.Obtain2As[Nat, Nat](
				"two of the powers x ^ 0, …, x ^ card(G.carrier) coincide, all lying in the carrier",
				"∃i j:num. "+
					"    i ≤ card(G.carrier) ∧ "+
					"    j ≤ card(G.carrier) ∧ "+
					"    i ≠ j ∧ "+
					"    monoid_pow(G.mul, G.one, x, i) = monoid_pow(G.mul, G.one, x, j)",
				By(
					grp,
					x,
					finite,
					num_segment.FiniteRangeRepeats.At(
						a.TermAs[Set[A]]("G.carrier"),
						a.TermAs[Fun[Nat, A]]("λk:num. monoid_pow(G.mul, G.one, x, k)"),
						a.TermAs[Nat]("card(G.carrier)")),
					group.PowIn,
					nat_order.LessEqRefl))
			a.Show(
				"the gap between i and j is a positive period",
				ByArith(collision, OrderAtMostGap.Read(grp).At(x, i, j)))
		}),
})}
