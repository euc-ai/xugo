// reciprocity.go — the functional equation of the class sums
// σ(n) = (c − 1)·a(n − 1) + h, σ(0) = h, carries over to the numerator
// (1 − T)(1 − cT)·a: c^g·σ(n) = c^n·σ(2g − n) for every n gives
// c^g·P(n) = c^n·P(2g − n) for n up to 2g, through the expression of c − 1
// times each coefficient of the numerator by three adjacent class sums.

package formal_series

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// NumeratorClassSums — c − 1 times the n-th coefficient of the numerator
// (1 − T)(1 − cT)·a is the combination of the class sums at n + 1, n and
// n − 1 with weights 1, −(c + 1) and c: the constant h cancels between the
// weights, and at the two lowest indices the class sum h at 0 stands for the
// terms of a below 0. The numerator is 1 − T times U = (1 − cT)·a, the two
// binomials polynomials over the ring (BinomialOver), and each of them
// subtracts the coefficient before, scaled by c and by one
// (BinomialConvolution); at n = 0, at n = 1 and from n = 2 on the two sides
// then agree as ring expressions in the terms of a.
var NumeratorClassSums = numeratorClassSumsThm{family.Add(registry.ProofEntry{
	Name: "NumeratorClassSums",
	Key:  "prop_f2933b00e29b8d19",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀c h:A. ∀a:(num → A). ∀n:num.",
		Hypotheses: []string{
			"c ∈ R.carrier",
			"h ∈ R.carrier",
			"∀m:num. a(m) ∈ R.carrier",
		},
		Conclusion: "(c - R.one) * «numerator»(n) = «σ»(n + 1) - (c + R.one) * «σ»(n) + c * «σ»(n - 1)",
		Abbrev: Abbrev{
			{Name: "σ", Text: "λm:num. COND(m = 0, h, (c - R.one) * a(m - 1) + h)"},
			{Name: "1−cT", Text: "basis_vector(0) - c • basis_vector(1)"},
			{Name: "numerator", Text: "polynomial_mul(polynomial_mul(«1−T», «1−cT»), a)"},
		},
	}, func(
		arg *Argument,
		ring comm_ring.CommRingFact[on.R],
		c, h *Member[A, on.R],
		a *Arrow[Nat, A],
		n *Expr[Nat],
		coefficients Fact,
	) {
		one := arg.MemberOf[on.R](arg.TermAs[A]("R.one"), comm_ring.OneIn.Read(ring))
		first := arg.TermAs[Nat]("1")
		oneMinusT, oneMinusCT :=
			arg.TermAs[Fun[Nat, A]]("«1−T»"), arg.TermAs[Fun[Nat, A]]("«1−cT»")
		U := arg.TermAs[Fun[Nat, A]]("polynomial_mul(«1−cT», a)")
		variable := arg.Have(
			"T is a polynomial over the ring, so every coefficient of it lies there",
			"∀i:num. basis_vector(1, i) ∈ R.carrier",
			By(polynomial.BasisVectorOver.Read(ring).At(first), polynomial.PolynomialOverDef))
		unitScalar := vec_space.SmulOneOn.Read(ring).At(arg.TermAs[Fun[Nat, A]]("basis_vector(1)"))
		binomials := arg.Have(
			"1 − T, the binomial 1 − 1·T, and 1 − cT are polynomials over the ring",
			"polynomial_over(R.carrier, «1−T») ∧ polynomial_over(R.carrier, «1−cT»)",
			By(
				one,
				c,
				variable,
				unitScalar,
				At(Read(polynomial.BinomialOver, ring), one, first),
				At(Read(polynomial.BinomialOver, ring), c, first)))
		factors := arg.Have(
			"so every coefficient of them lies in the ring, as every term of a does",
			"∀i:num. «1−T»(i) ∈ R.carrier ∧ «1−cT»(i) ∈ R.carrier ∧ a(i) ∈ R.carrier",
			By(binomials, coefficients, polynomial.PolynomialOverDef))
		linearProduct := arg.Have(
			"(1 − cT)·a at k is a(k) less c·a(k − 1), the subtracted term present from k = 1 on",
			"∀k:num. polynomial_mul(«1−cT», a, k) = a(k) + COND(1 ≤ k, -(c * a(k - 1)), R.zero)",
			arg.ForEach(func(k *Expr[Nat]) Action {
				return By(coefficients, polynomial.BinomialConvolution.Read(ring).At(c, first, k, a))
			}))
		numerator := arg.Have(
			"the numerator is 1 − 1·T times U = (1 − cT)·a, so at n it subtracts the coefficient of U before",
			"«numerator»(n) = "+
				"polynomial_mul(«1−cT», a, n) + COND(1 ≤ n, -(R.one * polynomial_mul(«1−cT», a, n - 1)), R.zero)",
			By(
				factors,
				variable,
				polynomial.SeriesMulIn.Read(ring).AsFact().At(oneMinusCT, a),
				polynomial.PolynomialMulAssoc.Read(ring).At(oneMinusT, oneMinusCT, a),
				unitScalar,
				polynomial.BinomialConvolution.Read(ring).At(one, first, n, U)))
		started := arg.Unless(
			arg.TermAs[Bool]("n = 0"),
			"at n = 0 the coefficient is a(0), and the class sum h at 0 stands for the one before",
			Given(func(arg *Argument, atZero Fact) {
				arg.Show(
					"both sides are (c − 1)·a(0)",
					ByArith(ring, c, h, coefficients.At(n), atZero, numerator, linearProduct.At(n)))
			}))
		past := arg.Unless(
			arg.TermAs[Bool]("n = 1"),
			"at n = 1 the coefficient is a(1) − (c + 1)·a(0), "+
				"and the class sum h at 0 stands for the term below 0",
			Given(func(arg *Argument, unit Fact) {
				previous := arg.TermAs[Nat]("n - 1")
				arg.Show(
					"both sides are (c − 1)·(a(1) − (c + 1)·a(0))",
					ByArith(
						ring,
						c,
						h,
						coefficients.At(n),
						coefficients.At(previous),
						unit,
						numerator,
						linearProduct.At(n),
						linearProduct.At(previous)))
			}))
		previous, beforeThat := arg.TermAs[Nat]("n - 1"), arg.TermAs[Nat]("n - 1 - 1")
		arg.Show(
			"from n = 2 on every term is present: c − 1 times a(n) − (c + 1)·a(n − 1) + c·a(n − 2)",
			ByArith(
				ring,
				c,
				h,
				coefficients.At(n),
				coefficients.At(previous),
				coefficients.At(beforeThat),
				started,
				past,
				numerator,
				linearProduct.At(n),
				linearProduct.At(previous)))
	}),
})}

// RiemannRochReciprocity — when the class sums of a pair across 2g under
// their functional equation, the coefficients of the numerator
// (1 − T)(1 − cT)·a pair across 2g in the same way, up to 2g. The pairing
// passes from s to p along any relation in which c − 1 times p(m) is the
// combination of s at m + 1, m and m − 1 with weights 1, −(c + 1) and c (the
// section transfer), and NumeratorClassSums is that relation between the
// class sums and the numerator. For 1 ≤ k ≤ 2g the symmetry of s at k − 1, k
// and k + 1 carries the relation at 2g − k, scaled by c^k, to the relation at
// k, scaled by c^g; what is left is c − 1 times c^k·p(2g − k) against c − 1
// times c^g·p(k), and c − 1 cancels in the domain. At n = 0 the pairing at
// 2g, with c^(2g) = c^g·c^g, gives p(2g) = c^g·p(0) once c^g, which is not
// zero, cancels.
var RiemannRochReciprocity = riemannRochReciprocityThm{family.Add(registry.ProofEntry{
	Name: "RiemannRochReciprocity",
	Key:  "prop_2346e39a206888a1",
	Build: family.Sections(integral_domain.IntegralDomainOn.Statement(Statement{
		Binders: "∀c h:A. ∀g:num. ∀a:(num → A). ∀n:num.",
		Hypotheses: []string{
			"c ∈ R.carrier",
			"h ∈ R.carrier",
			"∀m:num. a(m) ∈ R.carrier",
			"c ≠ R.zero",
			"c ≠ R.one",
			"∀m:num. «power»(g) * «σ»(m) = «power»(m) * «σ»(2 * g - m)",
			"n ≤ 2 * g",
		},
		Conclusion: "«power»(g) * «numerator»(n) = «power»(n) * «numerator»(2 * g - n)",
		Abbrev: Abbrev{
			{Name: "power", Text: "λn:num. monoid_pow(R.mul, R.one, c, n)"},
			{Name: "σ", Text: "λm:num. COND(m = 0, h, (c - R.one) * a(m - 1) + h)"},
			{Name: "1−cT", Text: "basis_vector(0) - c • basis_vector(1)"},
			{Name: "numerator", Text: "polynomial_mul(polynomial_mul(«1−T», «1−cT»), a)"},
		},
	}), func(ctx *Script, headline string) *GoalStackNode {
		transfer := ctx.Lemma(integral_domain.IntegralDomainOn.Statement(Statement{
			Binders: "∀c:A. ∀g:num. ∀s p:(num → A). ∀n:num.",
			Hypotheses: []string{
				"c ∈ R.carrier",
				"∀m:num. s(m) ∈ R.carrier",
				"∀m:num. p(m) ∈ R.carrier",
				"c ≠ R.zero",
				"c ≠ R.one",
				"∀m:num. (c - R.one) * p(m) = s(m + 1) - (c + R.one) * s(m) + c * s(m - 1)",
				"∀m:num. «power»(g) * s(m) = «power»(m) * s(2 * g - m)",
				"n ≤ 2 * g",
			},
			Conclusion: "«power»(g) * p(n) = «power»(n) * p(2 * g - n)",
		}), func(
			arg *Argument,
			domain integral_domain.IntegralDomainFact[on.R],
			c *Member[A, on.R],
			g *Expr[Nat],
			s, p *Arrow[Nat, A],
			n *Expr[Nat],
			sums, values, nonzero, notOne, relation, symmetry, bound Fact,
		) {
			ring := integral_domain.Ring.Read(domain)
			multiplicative := comm_ring.MulMonoidOn.Read(ring)
			powers := comm_monoid.PowIn.Read(multiplicative)
			one := arg.MemberOf[on.R](arg.TermAs[A]("R.one"), comm_ring.OneIn.Read(ring))
			cMinusOne := comm_ring.SubIn.Read(ring).At(c, one)
			cMinusOneNonzero := arg.Have(
				"c − 1 is not zero, since c is not one",
				"c - R.one ≠ R.zero",
				ByArith(ring, c, notOne))
			pairing := arg.Have(
				"from 1 to 2g the terms of p pair across 2g",
				"∀k:num. 1 ≤ k ∧ k ≤ 2 * g ⇒ «power»(g) * p(k) = «power»(k) * p(2 * g - k)",
				Derive(func(arg *Argument) {
					k := arg.FixAs[Nat]("k")
					inRange := arg.Assume()
					below, above := arg.TermAs[Nat]("k - 1"), arg.TermAs[Nat]("k + 1")
					reflected := arg.TermAs[Nat]("2 * g - k")
					reflectedBelow, reflectedAbove :=
						arg.TermAs[Nat]("2 * g - k + 1"), arg.TermAs[Nat]("2 * g - k - 1")
					first := arg.TermAs[Nat]("1")
					lowerPower := arg.Have(
						"c^k is c¹·c^(k − 1), and c¹ is c",
						"«power»(k) = c * «power»(k - 1)",
						ByArith(
							inRange,
							comm_monoid.PowAddOn.Read(multiplicative).At(c, first, below),
							comm_monoid.PowOneOn.Read(multiplicative).At(c)))
					upperPower := arg.Have(
						"and c^(k + 1) is c¹·c^k",
						"«power»(k + 1) = c * «power»(k)",
						ByArith(
							comm_monoid.PowAddOn.Read(multiplicative).At(c, first, k),
							comm_monoid.PowOneOn.Read(multiplicative).At(c)))
					lower := arg.Have(
						"the symmetry at k − 1, times c, reaches 2g − k + 1",
						"c * («power»(g) * s(k - 1)) = «power»(k) * s(2 * g - k + 1)",
						ByArith(
							ring,
							c,
							inRange,
							sums.At(below),
							sums.At(reflectedBelow),
							Scaled(c, symmetry.At(below)),
							Scaled(arg.TermAs[A]("s(2 * g - k + 1)"), lowerPower)))
					upper := arg.Have(
						"the symmetry at k + 1 reaches 2g − k − 1",
						"«power»(g) * s(k + 1) = c * «power»(k) * s(2 * g - k - 1)",
						ByArith(
							ring,
							c,
							inRange,
							sums.At(above),
							sums.At(reflectedAbove),
							symmetry.At(above),
							Scaled(arg.TermAs[A]("s(2 * g - k - 1)"), upperPower)))
					weighted := arg.Have(
						"weighted 1, −(c + 1), c, the three instances carry the "+
							"relation at 2g − k, times c^k, to the one at k, times c^g",
						"(c - R.one) * («power»(k) * p(2 * g - k)) = (c - R.one) * («power»(g) * p(k))",
						ByArith(
							ring,
							c,
							sums.At(below),
							sums.At(k),
							sums.At(above),
							sums.At(reflectedBelow),
							sums.At(reflected),
							sums.At(reflectedAbove),
							values.At(k),
							values.At(reflected),
							Scaled(arg.TermAs[A]("«power»(k)"), relation.At(reflected)),
							Scaled(arg.TermAs[A]("«power»(g)"), relation.At(k)),
							lower,
							Scaled(arg.TermAs[A]("c + R.one"), symmetry.At(k)),
							upper))
					atReflection := arg.MemberOf[on.R](arg.TermAs[A]("p(2 * g - k)"), values.At(reflected))
					atIndex := arg.MemberOf[on.R](arg.TermAs[A]("p(k)"), values.At(k))
					arg.Show(
						"c − 1 cancels in the domain",
						By(
							weighted,
							cMinusOneNonzero,
							integral_domain.MulCancelLeft.Read(domain).At(
								cMinusOne,
								comm_ring.MulIn.Read(ring).At(powers.At(c, k), atReflection),
								comm_ring.MulIn.Read(ring).At(powers.At(c, g), atIndex))))
				}))
			arg.Cases(arg.TermAs[Bool]("n = 0"))
			arg.When(
				"at n = 0 the pairing at 2g, with c^g cancelled, gives p(2g) = c^g·p(0)",
				func(arg *Argument, start Fact) {
					origin, top := arg.TermAs[Nat]("0"), arg.TermAs[Nat]("2 * g")
					positiveGenus := arg.Unless(
						arg.TermAs[Bool]("g = 0"),
						"with no genus, n is 2g and both sides are c⁰·p(0)",
						Given(func(arg *Argument, noGenus Fact) {
							arg.Show(
								"n and 2g − n are both 0",
								ByArith(start, noGenus))
						}))
					doubled := arg.Have(
						"c^(2g) is c^g·c^g",
						"«power»(2 * g) = «power»(g) * «power»(g)",
						ByArith(comm_monoid.PowAddOn.Read(multiplicative).At(c, g, g)))
					reflected := arg.Have(
						"the pairing at 2g, with c^(2g) written as c^g·c^g",
						"«power»(g) * p(2 * g) = «power»(g) * («power»(g) * p(0))",
						ByArith(
							ring,
							c,
							values.At(origin),
							values.At(top),
							positiveGenus,
							pairing.At(top),
							Scaled(arg.TermAs[A]("p(0)"), doubled)))
					constant := arg.MemberOf[on.R](arg.TermAs[A]("p(0)"), values.At(origin))
					highest := arg.MemberOf[on.R](arg.TermAs[A]("p(2 * g)"), values.At(top))
					cancelled := arg.Have(
						"so c^g cancels",
						"p(2 * g) = «power»(g) * p(0)",
						By(
							reflected,
							nonzero,
							integral_domain.PowEqZero.Read(domain).At(c, g),
							integral_domain.MulCancelLeft.Read(domain).At(
								powers.At(c, g),
								highest,
								comm_ring.MulIn.Read(ring).At(powers.At(c, g), constant))))
					arg.Show(
						"and c^g·p(0) is p(2g), which is c⁰·p(2g − 0)",
						ByArith(ring, c, start, cancelled, constant, highest))
				})
			arg.Otherwise(
				"from 1 to 2g the pairing applies",
				func(arg *Argument, positive Fact) {
					arg.Show(
						"n lies between 1 and 2g",
						ByArith(positive, bound, pairing.At(n)))
				})
		})

		return ctx.Theorem(headline, func(
			arg *Argument,
			domain integral_domain.IntegralDomainFact[on.R],
			c, h *Member[A, on.R],
			g *Expr[Nat],
			a *Arrow[Nat, A],
			n *Expr[Nat],
			coefficients, nonzero, notOne, symmetry, bound Fact,
		) {
			ring := integral_domain.Ring.Read(domain)
			one := arg.MemberOf[on.R](arg.TermAs[A]("R.one"), comm_ring.OneIn.Read(ring))
			first := arg.TermAs[Nat]("1")
			oneMinusT, oneMinusCT :=
				arg.TermAs[Fun[Nat, A]]("«1−T»"), arg.TermAs[Fun[Nat, A]]("«1−cT»")
			linearFactors := arg.TermAs[Fun[Nat, A]]("polynomial_mul(«1−T», «1−cT»)")
			sums := arg.Have(
				"each class sum is h or (c − 1)·a(m − 1) + h, so it lies in the ring",
				"∀m:num. «σ»(m) ∈ R.carrier",
				Derive(func(arg *Argument) {
					arg.FixAs[Nat]("m")
					previous := arg.MemberOf[on.R](
						arg.TermAs[A]("a(m - 1)"), coefficients.At(arg.TermAs[Nat]("m - 1")))
					arg.Show(
						"both values lie in the ring",
						By(
							h,
							comm_ring.AddIn.Read(ring).At(
								comm_ring.MulIn.Read(ring).At(comm_ring.SubIn.Read(ring).At(c, one), previous),
								h)))
				}))
			variable := arg.Have(
				"T is a polynomial over the ring, so every coefficient of it lies there",
				"∀i:num. basis_vector(1, i) ∈ R.carrier",
				By(polynomial.BasisVectorOver.Read(ring).At(first), polynomial.PolynomialOverDef))
			binomials := arg.Have(
				"1 − T, the binomial 1 − 1·T, and 1 − cT are polynomials over the ring",
				"polynomial_over(R.carrier, «1−T») ∧ polynomial_over(R.carrier, «1−cT»)",
				By(
					one,
					c,
					variable,
					vec_space.SmulOneOn.Read(ring).At(arg.TermAs[Fun[Nat, A]]("basis_vector(1)")),
					At(Read(polynomial.BinomialOver, ring), one, first),
					At(Read(polynomial.BinomialOver, ring), c, first)))
			factors := arg.Have(
				"so every coefficient of them lies in the ring",
				"∀i:num. «1−T»(i) ∈ R.carrier ∧ «1−cT»(i) ∈ R.carrier",
				By(binomials, polynomial.PolynomialOverDef))
			values := arg.Have(
				"so every coefficient of their product, and of that product times a, lies in the ring",
				"∀m:num. «numerator»(m) ∈ R.carrier",
				By(
					factors,
					coefficients,
					polynomial.SeriesMulIn.Read(ring).AsFact().At(oneMinusT, oneMinusCT),
					polynomial.SeriesMulIn.Read(ring).AsFact().At(linearFactors, a)))
			arg.Show(
				"so the functional equation passes from the class sums to the numerator",
				By(
					c,
					h,
					coefficients,
					sums,
					values,
					nonzero,
					notOne,
					NumeratorClassSums.Read(ring),
					symmetry,
					bound,
					At(
						Read(transfer, domain),
						c,
						g,
						arg.TermAs[Fun[Nat, A]]("«σ»"),
						arg.TermAs[Fun[Nat, A]]("«numerator»"),
						n)))
		})
	}),
})}
