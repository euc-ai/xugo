// adjoin.go — the values at x of the polynomials over an ideal of a subring B form
// an ideal of B[x], so an ideal stays proper when an element is adjoined.

package valuation_ring

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// idealPolynomialImage — the values at x of the polynomials over an ideal
// J of B form an ideal of B[x], the values of the polynomials over B: they
// lie in B[x], hold zero and are closed under sums; and a value r over B
// times a value u over J is a value over J, by induction on the length of
// r — split off its leading term c xᵏ⁺¹, and c (xᵏ⁺¹ u) and the shorter
// part times u are values over J.
var idealPolynomialImage = idealPolynomialImageThm{family.Add(registry.ProofEntry{
	Name: "idealPolynomialImage",
	Key:  "prop_b449a06cec306cec",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀B J:set(A). ∀x:A.",
		Hypotheses: []string{
			"subring(R, B)",
			"ring_ideal(restrict_ring(R, B), J)",
			"x ∈ R.carrier",
		},
		Conclusion: "ring_ideal(restrict_ring(R, polynomial_image(R, B, x)), polynomial_image(R, J, x))",
		Abbrev: Abbrev{
			{Name: "values", Text: "λz:A. λk:num. " +
				"    {polynomial_eval(p, z):A | p:num → A | polynomial_over(J, p) ∧ vec⟨k⟩(p)}"},
			{Name: "ringValues", Text: "λz:A. λk:num. " +
				"    {polynomial_eval(p, z):A | p:num → A | polynomial_over(B, p) ∧ vec⟨k⟩(p)}"},
		},
	}, func(a *Argument, ring comm_ring.CommRingFact[on.R], B, J *Expr[Set[A]], x *Expr[A], h Fact) {
		given := a.Conjuncts(
			h,
			"B is a subring of R",
			"J is an ideal of B",
			"x lies in R")
		ringB := a.Have(
			"B is a ring under the operations of R",
			"comm_ring_on(restrict_ring(R, B))",
			By(given[0], comm_ring.SubringRingOn.Read(ring)))
		whole := a.Have(
			"B is an ideal of itself",
			"ring_ideal(restrict_ring(R, B), B)",
			By(ring_ideal.CarrierIdeal.Read(ringB)))
		jInB := a.Have(
			"J lies in B",
			"J ⊆ B",
			By(ring_ideal.IdealSubset.Read(given[1])))
		image := Read(idealValuesImage, ring)
		zeroAt := a.TermAs[A]("R.zero")
		inside := a.Have(
			"the values over J are values over B",
			"polynomial_image(R, J, x) ⊆ polynomial_image(R, B, x)",
			Simp(Fwd(set_basic.SubsetDef), Fwd(algebraic_element.PolynomialImageDef)),
			By(jInB, polynomial.PolynomialOverMono))
		zero := a.Have(
			"zero is a value over J",
			"R.zero ∈ polynomial_image(R, J, x)",
			By(
				given[1],
				given[2],
				Read(idealValuesZero, ring).At(B, J, x, a.TermAs[Nat]("0")),
				image.At(J, x, zeroAt)))
		sums := a.Have(
			"a sum of values over J is one",
			Statement{
				Binders: "∀u v:A.",
				Hypotheses: []string{
					"u ∈ polynomial_image(R, J, x)",
					"v ∈ polynomial_image(R, J, x)",
				},
				Conclusion: "u + v ∈ polynomial_image(R, J, x)",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[A]("u")
				v := b.FixAs[A]("v")
				values := b.Conjuncts(
					b.Assume(),
					"u is a value over J",
					"v is a value over J")
				n, uAt := b.UnpackAs[Nat](
					b.Have(
						"of some length n",
						"∃n:num. u ∈ «values»(x, n)",
						By(values[0], image.At(J, x, u))),
					"n")
				m, vAt := b.UnpackAs[Nat](
					b.Have(
						"and v of some length m",
						"∃m:num. v ∈ «values»(x, m)",
						By(values[1], image.At(J, x, v))),
					"m")
				bounds := b.Conjuncts(
					b.Have(
						"both lengths are at most n + m",
						"n ≤ n + m ∧ m ≤ n + m",
						ByArith()),
					"n is at most n + m",
					"m is at most n + m")
				total := b.TermAs[Nat]("n + m")
				uLonger := b.Have(
					"u is a value of length n + m",
					"u ∈ «values»(x, n + m)",
					BySets(uAt, bounds[0], Read(idealValuesMono, ring).At(J, x, n, total)))
				vLonger := b.Have(
					"and so is v",
					"v ∈ «values»(x, n + m)",
					BySets(vAt, bounds[1], Read(idealValuesMono, ring).At(J, x, m, total)))
				combination := b.Have(
					"so is one times u plus v",
					"R.one * u + v ∈ «values»(x, n + m)",
					By(
						given[0],
						given[1],
						given[2],
						comm_ring.SubringOne.Read(given[0]),
						uLonger,
						vLonger,
						Read(idealValuesCombination, ring)))
				uIn := b.Have(
					"u lies in R",
					"u ∈ R.carrier",
					BySets(uLonger, given[0], given[1], given[2], Read(idealValuesIn, ring).At(B, J, x, total)))
				b.Show(
					"and one times u is u",
					By(
						combination,
						comm_monoid.LeftIdentityOn.Read(comm_ring.MulMonoidOn.Read(ring)).At(b.MemberOf[on.R](u, uIn)),
						image.At(J, x, b.TermAs[A]("u + v"))))
			}))
		bounded := a.Have(
			"a value over B of length k + 1 times a value over J is a value over J",
			Statement{
				Binders: "∀k:num. ∀r u:A.",
				Hypotheses: []string{
					"r ∈ «ringValues»(x, k + 1)",
					"u ∈ polynomial_image(R, J, x)",
				},
				Conclusion: "r * u ∈ polynomial_image(R, J, x)",
			},
			Derive(func(b *Argument) {
				b.Induct("k")
				b.Base(
					"of length one, r is a member of B and r * u a value over J",
					func(c *Argument) {
						c.FixAs[A]("r")
						u := c.FixAs[A]("u")
						facts := c.Conjuncts(
							c.Assume(),
							"r is a value over B of length 1",
							"u is a value over J")
						rInB := c.Have(
							"r lies in B",
							"r ∈ B",
							By(given[0], whole, given[2], facts[0], Read(idealValuesOne, ring)))
						n, uAt := c.UnpackAs[Nat](
							c.Have(
								"u is a value of some length n",
								"∃n:num. u ∈ «values»(x, n)",
								By(facts[1], image.At(J, x, u))),
							"n")
						combination := c.Have(
							"r * u + 0 is a value of length n",
							"r * u + R.zero ∈ «values»(x, n)",
							By(
								given[0],
								given[1],
								given[2],
								rInB,
								uAt,
								Read(idealValuesZero, ring).At(B, J, x, n),
								Read(idealValuesCombination, ring)))
						inR := c.Have(
							"r and u lie in R",
							"r ∈ R.carrier ∧ u ∈ R.carrier",
							BySets(
								rInB,
								uAt,
								comm_ring.SubringSubset.Read(given[0]),
								given[0],
								given[1],
								given[2],
								Read(idealValuesIn, ring).At(B, J, x, n)))
						c.Show(
							"and r * u + 0 is r * u",
							By(
								combination,
								inR,
								comm_ring.MulIn.Read(ring),
								comm_monoid.RightIdentityOn.Read(comm_ring.AddMonoidOn.Read(ring)),
								image.At(J, x, c.TermAs[A]("r * u"))))
					})
				b.Step(
					"of length k + 2, r is c xᵏ⁺¹ plus a value w of length k + 1",
					func(c *Argument, shorter Fact) {
						successor := c.Have(
							"suc(k) is k + 1",
							"suc(k) = k + 1",
							ByArith())
						c.Do(successor.Rw())
						r := c.FixAs[A]("r")
						u := c.FixAs[A]("u")
						facts := c.Conjuncts(
							c.Assume(),
							"r is a value over B of length k + 1 + 1",
							"u is a value over J")
						k1 := c.TermAs[Nat]("k + 1")
						_, w, rSplit := c.Unpack2As[A, A](
							GroupPremises(
								given[0],
								whole,
								given[2],
								facts[0],
								Read(idealValuesLeading, ring).At(B, B, x, k1, r)),
							"c",
							"w")
						leading := c.Conjuncts(
							rSplit,
							"c lies in B",
							"w is a value over B of length k + 1",
							"r is w plus c * xᵏ⁺¹")
						wTimesU := c.Have(
							"w * u is a value over J, w being shorter",
							"w * u ∈ polynomial_image(R, J, x)",
							By(leading[1], facts[1], shorter.At(w, u)))
						n, uAt := c.UnpackAs[Nat](
							c.Have(
								"u is a value of some length n",
								"∃n:num. u ∈ «values»(x, n)",
								By(facts[1], image.At(J, x, u))),
							"n")
						n2, wuAt := c.UnpackAs[Nat](
							c.Have(
								"w * u is a value of some length n₂",
								"∃n₂:num. w * u ∈ «values»(x, n₂)",
								By(wTimesU, image.At(J, x, c.TermAs[A]("w * u")))),
							"n₂")
						total := c.TermAs[Nat]("n₂ + (n + (k + 1))")
						bounds := c.Conjuncts(
							c.Have(
								"both lengths are at most n₂ + (n + (k + 1))",
								"n + (k + 1) ≤ n₂ + (n + (k + 1)) ∧ n₂ ≤ n₂ + (n + (k + 1))",
								ByArith()),
							"n + (k + 1) is at most the total",
							"n₂ is at most the total")
						shifted := c.Have(
							"xᵏ⁺¹ * u is a value over J of length n + (k + 1)",
							"monoid_pow(R.mul, R.one, x, k + 1) * u ∈ «values»(x, n + (k + 1))",
							By(given[0], given[1], given[2], uAt, Read(idealValuesShift, ring).At(B, J, x, n, k1, u)))
						shiftedLonger := c.Have(
							"and of the total length",
							"monoid_pow(R.mul, R.one, x, k + 1) * u ∈ «values»(x, n₂ + (n + (k + 1)))",
							BySets(
								shifted,
								bounds[0],
								Read(idealValuesMono, ring).At(J, x, c.TermAs[Nat]("n + (k + 1)"), total)))
						wuLonger := c.Have(
							"so is w * u",
							"w * u ∈ «values»(x, n₂ + (n + (k + 1)))",
							BySets(wuAt, bounds[1], Read(idealValuesMono, ring).At(J, x, n2, total)))
						combination := c.Have(
							"so c * (xᵏ⁺¹ * u) + w * u is a value over J",
							"c * (monoid_pow(R.mul, R.one, x, k + 1) * u) + w * u ∈ «values»(x, n₂ + (n + (k + 1)))",
							By(
								given[0],
								given[1],
								given[2],
								leading[0],
								shiftedLonger,
								wuLonger,
								Read(idealValuesCombination, ring)))
						inR := c.Have(
							"c, w and u lie in R",
							"c ∈ R.carrier ∧ w ∈ R.carrier ∧ u ∈ R.carrier",
							BySets(
								leading[0],
								leading[1],
								uAt,
								comm_ring.SubringSubset.Read(given[0]),
								given[0],
								whole,
								given[1],
								given[2],
								Read(idealValuesIn, ring).At(B, B, x, k1),
								Read(idealValuesIn, ring).At(B, J, x, n)))
						_, power := c.LetAs[A]("X", "monoid_pow(R.mul, R.one, x, k + 1)")
						powerIn := c.Have(
							"X lies in R",
							"X ∈ R.carrier",
							By(
								Normalized,
								power,
								comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(ring)).At(c.MemberOf[on.R](x, given[2]), k1)))
						identity := c.Have(
							"r * u is c * (X * u) + w * u",
							"r * u = c * (X * u) + w * u",
							ByArith(ring, inR, powerIn, leading[2]))
						c.Show(
							"so r * u is a value over J",
							By(identity, combination, image.At(J, x, c.TermAs[A]("r * u"))))
					})
			}))
		products := a.Have(
			"a value over B times a value over J is a value over J",
			Statement{
				Binders: "∀r u:A.",
				Hypotheses: []string{
					"r ∈ polynomial_image(R, B, x)",
					"u ∈ polynomial_image(R, J, x)",
				},
				Conclusion: "r * u ∈ polynomial_image(R, J, x)",
			},
			Derive(func(b *Argument) {
				r := b.FixAs[A]("r")
				u := b.FixAs[A]("u")
				facts := b.Conjuncts(
					b.Assume(),
					"r is a value over B",
					"u is a value over J")
				k, rAt := b.UnpackAs[Nat](
					b.Have(
						"r is a value over B of some length k",
						"∃k:num. r ∈ «ringValues»(x, k)",
						By(facts[0], image.At(B, x, r))),
					"k")
				growth := b.Have(
					"k is at most k + 1",
					"k ≤ k + 1",
					ByArith())
				longer := b.Have(
					"so r is one of length k + 1",
					"r ∈ «ringValues»(x, k + 1)",
					BySets(rAt, growth, Read(idealValuesMono, ring).At(B, x, k, b.TermAs[Nat]("k + 1"))))
				b.Show(
					"and the bounded claim applies",
					By(longer, facts[1], bounded.At(k, r, u)))
			}))
		a.Show(
			"the four conditions of an ideal of B[x]",
			Simp(Fwd(ring_ideal.RingIdealDef)),
			By(inside, zero, sums, products))
	}),
})}

// valuationAdjoin — adjoin a point y of a field to a subring V: when one is
// not the value at y of a polynomial over the ideal K that I generates in
// V, I generates a proper ideal in V[y] too, since the values at y of the
// polynomials over K are an ideal of V[y] (idealPolynomialImage) holding K
// and so I.
var valuationAdjoin = valuationAdjoinThm{family.Add(registry.ProofEntry{
	Name: "valuationAdjoin",
	Key:  "prop_232501461027349b",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀V I:set(A). ∀y:A.",
		Hypotheses: []string{
			"subring(field_ring(F), V)",
			"I ⊆ V",
			"y ∈ F.carrier",
			"F.one ∉ polynomial_image(field_ring(F), «generated», y)",
		},
		Conclusion: "subring(field_ring(F), «adjoined») ∧ " +
			"V ⊆ «adjoined» ∧ " +
			"y ∈ «adjoined» ∧ " +
			"F.one ∉ ideal_span(restrict_ring(field_ring(F), «adjoined»), I)",
		Abbrev: Abbrev{
			{Name: "generated", Text: "ideal_span(restrict_ring(field_ring(F), V), I)"},
			{Name: "adjoined", Text: "polynomial_image(field_ring(F), V, y)"},
		},
	}, func(a *Argument, F field.FieldFact[on.F], V, I *Expr[Set[A]], y *Expr[A], h Fact) {
		given := a.Conjuncts(
			h,
			"V is a subring of F",
			"I lies in V",
			"y lies in F",
			"one is not a value at y over the ideal I generates in V")
		ring := field.RingOn.Read(F)
		adjoined := a.Have(
			"V[y] is a subring holding V and y",
			"subring(field_ring(F), «adjoined») ∧ V ⊆ «adjoined» ∧ y ∈ «adjoined»",
			By(given[0], given[2], algebraic_element.PolynomialImageSubring.Read(F)))
		ringV := a.Have(
			"V is a ring under the operations of F",
			"comm_ring_on(restrict_ring(field_ring(F), V))",
			By(given[0], comm_ring.SubringRingOn.Read(ring)))
		generated := a.Have(
			"I generates an ideal K of V",
			"ring_ideal(restrict_ring(field_ring(F), V), «generated»)",
			By(given[1], ring_ideal.SpanIdeal.Read(ringV)))
		extended := a.Have(
			"the values at y over K are an ideal of V[y]",
			"ring_ideal(restrict_ring(field_ring(F), «adjoined»), "+
				"    polynomial_image(field_ring(F), «generated», y))",
			By(given[0], generated, given[2], Read(idealPolynomialImage, ring)))
		constants := a.Have(
			"which holds K, its members being constant polynomials",
			"«generated» ⊆ polynomial_image(field_ring(F), «generated», y)",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				u := b.FixAs[A]("u")
				uIn := b.Assume()
				generatedSet := b.TermAs[Set[A]]("«generated»")
				b.Show(
					"a value of length 1",
					By(
						given[0],
						generated,
						given[2],
						uIn,
						Read(idealValuesConstant, ring).At(V, generatedSet, y, b.TermAs[Nat]("1"), u),
						Read(idealValuesImage, ring).At(generatedSet, y, u)))
			}))
		holds := a.Have(
			"and so I",
			"I ⊆ polynomial_image(field_ring(F), «generated», y)",
			BySets(constants, ring_ideal.SpanContains))
		least := a.Have(
			"so the ideal I generates in V[y] lies in it",
			"ideal_span(restrict_ring(field_ring(F), «adjoined»), I) ⊆ "+
				"polynomial_image(field_ring(F), «generated», y)",
			By(extended, holds, ring_ideal.SpanLeast))
		proper := a.Have(
			"which does not hold one",
			"F.one ∉ ideal_span(restrict_ring(field_ring(F), «adjoined»), I)",
			BySets(least, given[3]))
		a.Show(
			"V[y] holds V and y, and I generates a proper ideal in it",
			By(adjoined, proper))
	}),
})}
