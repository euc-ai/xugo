// value_degrees.go — a relation between the values at x and at its inverse
// shortens until one lies in the ideal.

package valuation_ring

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// idealValuesReversal — when x * y = 1, a value v at y of length m + 1,
// multiplied by xᵐ, is a member a of J times xᵐ plus a value at x of length
// m: the coefficients are read in the other order. By induction on m: a
// value at y of length m + 2 is one of length m + 1 plus c * yᵐ⁺¹, and
// xᵐ⁺¹ times it is x times xᵐ times the first, which the induction
// rewrites, plus c, as xᵐ⁺¹ * yᵐ⁺¹ = 1.
var idealValuesReversal = idealValuesReversalThm{family.Add(registry.ProofEntry{
	Name: "idealValuesReversal",
	Key:  "prop_be7becad84531a67",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀B J:set(A). ∀x y:A. ∀m:num. ∀v:A.",
		Hypotheses: []string{
			"subring(R, B)",
			"ring_ideal(restrict_ring(R, B), J)",
			"x ∈ R.carrier",
			"y ∈ R.carrier",
			"x * y = R.one",
			"v ∈ «values»(y, m + 1)",
		},
		Conclusion: "∃a w:A. a ∈ J ∧ w ∈ «values»(x, m) ∧ «power»(m) * v = a * «power»(m) + w",
		Abbrev: Abbrev{
			{Name: "values", Text: "λz:A. λk:num. " +
				"    {polynomial_eval(p, z):A | p:num → A | polynomial_over(J, p) ∧ vec⟨k⟩(p)}"},
			{Name: "power", Text: "λk:num. monoid_pow(R.mul, R.one, x, k)"},
		},
	}, func(a *Argument, ring comm_ring.CommRingFact[on.R], B, J *Expr[Set[A]], x, y *Expr[A], h Fact) {
		given := a.Conjuncts(
			h,
			"B is a subring of R",
			"J is an ideal of B",
			"x lies in R",
			"y lies in R",
			"y is the inverse of x")
		jIn := a.Have(
			"J lies in R",
			"J ⊆ R.carrier",
			BySets(comm_ring.SubringSubset.Read(given[0]), ring_ideal.IdealSubset.Read(given[1])))
		xm, ym := a.MemberOf[on.R](x, given[2]), a.MemberOf[on.R](y, given[3])
		multiplication := comm_ring.MulMonoidOn.Read(ring)
		a.Induct("m")
		a.Base(
			"at m = 0, v is a member of J, and x⁰ * v = v * x⁰ + 0",
			func(b *Argument) {
				v := b.FixAs[A]("v")
				vIn := b.Assume()
				vInJ := b.Have(
					"v is a value of length 1, a member of J",
					"v ∈ J",
					By(vIn, given[0], given[1], given[3], Read(idealValuesOne, ring)))
				zero := b.Have(
					"zero is a value of length 0",
					"R.zero ∈ «values»(x, 0)",
					By(given[1], given[2], Read(idealValuesZero, ring)))
				identity := b.Have(
					"x⁰ is one",
					"«power»(0) * v = v * «power»(0) + R.zero",
					ByArith(
						ring,
						b.MemberOf[on.R](v, b.Have(
							"v lies in R",
							"v ∈ R.carrier",
							BySets(vInJ, jIn))),
						comm_monoid.MonoidPowDef))
				b.Take(v)
				b.Take(b.TermAs[A]("R.zero"))
				b.Show(
					"v and zero witness the claim",
					By(vInJ, zero, identity))
			})
		a.Step(
			"from m to m + 1: split off the leading term c * yᵐ⁺¹ and reverse the rest",
			func(b *Argument, reversed Fact) {
				successor := b.Have(
					"suc(m) is m + 1",
					"suc(m) = m + 1",
					ByArith())
				b.Do(successor.Rw())
				b.FixAs[A]("v")
				vIn := b.Assume()
				c, w0, vSplit := b.Obtain2As[A, A](
					"v is a value at y of length m + 1 plus c * yᵐ⁺¹, c in J",
					"∃c w:A. c ∈ J ∧ w ∈ «values»(y, m + 1) ∧ v = w + c * monoid_pow(R.mul, R.one, y, m + 1)",
					By(vIn, given[0], given[1], given[3], Read(idealValuesLeading, ring)),
					Named("c", "w₀"))
				leading := b.Conjuncts(
					vSplit,
					"c lies in J",
					"w₀ is a value at y of length m + 1",
					"v is w₀ plus c * yᵐ⁺¹")
				a0, w1, rest := b.Unpack2As[A, A](GroupPremises(leading[1], reversed.At(w0)), "a", "w₁")
				restParts := b.Conjuncts(
					rest,
					"a lies in J",
					"w₁ is a value at x of length m",
					"xᵐ * w₀ = a * xᵐ + w₁")
				positive := b.Have(
					"m + 1 is positive",
					"1 ≤ m + 1",
					ByArith())
				shifted := b.Have(
					"x * w₁ is a value at x of length m + 1",
					"x * w₁ ∈ «values»(x, m + 1)",
					By(
						given[0],
						given[1],
						given[2],
						restParts[1],
						Read(idealValuesShift, ring).At(B, J, x, b.TermAs[Nat]("m"), b.TermAs[Nat]("1"), w1),
						comm_monoid.PowOneOn.Read(multiplication).At(xm)))
				constant := b.Have(
					"c is a value at x of length m + 1",
					"c ∈ «values»(x, m + 1)",
					By(given[0], given[1], given[2], positive, leading[0], Read(idealValuesConstant, ring)))
				sum := b.Have(
					"so is one times x * w₁ plus c",
					"R.one * (x * w₁) + c ∈ «values»(x, m + 1)",
					By(
						given[0],
						given[1],
						given[2],
						comm_ring.SubringOne.Read(given[0]),
						shifted,
						constant,
						Read(idealValuesCombination, ring)))
				inR := b.Have(
					"w₀, w₁, a and c lie in R",
					"w₀ ∈ R.carrier ∧ w₁ ∈ R.carrier ∧ a ∈ R.carrier ∧ c ∈ R.carrier",
					BySets(
						jIn,
						leading[0],
						leading[1],
						restParts[0],
						restParts[1],
						Read(idealValuesIn, ring).At(B, J, y, b.TermAs[Nat]("m + 1")),
						Read(idealValuesIn, ring).At(B, J, x, b.TermAs[Nat]("m")),
						given[0],
						given[1],
						given[2],
						given[3]))
				_, lower := b.LetAs[A]("X", "monoid_pow(R.mul, R.one, x, m)")
				_, upper := b.LetAs[A]("P", "monoid_pow(R.mul, R.one, x, m + 1)")
				_, inversePower := b.LetAs[A]("Y", "monoid_pow(R.mul, R.one, y, m + 1)")
				powers := b.Have(
					"X, P and Y lie in R",
					"X ∈ R.carrier ∧ P ∈ R.carrier ∧ Y ∈ R.carrier",
					By(
						Normalized,
						lower,
						upper,
						inversePower,
						comm_monoid.PowIn.Read(multiplication).At(xm, b.TermAs[Nat]("m")),
						comm_monoid.PowIn.Read(multiplication).At(xm, b.TermAs[Nat]("m + 1")),
						comm_monoid.PowIn.Read(multiplication).At(ym, b.TermAs[Nat]("m + 1"))))
				step := b.Have(
					"xᵐ⁺¹ is xᵐ times x",
					"P = X * x",
					By(
						Normalized,
						lower,
						upper,
						comm_monoid.PowAddOn.Read(multiplication).At(xm, b.TermAs[Nat]("m"), b.TermAs[Nat]("1")),
						comm_monoid.PowOneOn.Read(multiplication).At(xm)))
				inverse := b.Have(
					"xᵐ⁺¹ * yᵐ⁺¹ = 1",
					"P * Y = R.one",
					By(
						Normalized,
						given[4],
						upper,
						inversePower,
						comm_monoid.PowInverseOn.Read(multiplication).At(xm, ym, b.TermAs[Nat]("m + 1"))))
				identity := b.Have(
					"xᵐ⁺¹ * v is a * xᵐ⁺¹ plus x * w₁ plus c",
					"P * v = a * P + (R.one * (x * w₁) + c)",
					ByArith(ring, xm, ym, inR, powers, leading[2], step, Scaled(c, inverse), Scaled(x, restParts[2])))
				b.Take(a0)
				b.Take(b.TermAs[A]("R.one * (x * w₁) + c"))
				b.Show(
					"a and that value witness the claim",
					By(restParts[0], sum, identity))
			})
	}),
})}

// idealValuesShorten — when x * y = 1, a relation one = (a value at x of
// length n + 1) shortens to length n, given a relation at y of length
// m + 1 ≤ n + 1. Reversed, the relation at y says (1 - a) xᵐ = w for a in J
// and w a value at x of length m; the relation at x says 1 = w₂ + c xⁿ;
// and then 1 = (1 - a) w₂ + c xⁿ⁻ᵐ w + a, a value of length n.
var idealValuesShorten = idealValuesShortenThm{family.Add(registry.ProofEntry{
	Name: "idealValuesShorten",
	Key:  "prop_6b30bb22883ce4fe",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀B J:set(A). ∀x y:A. ∀n m:num.",
		Hypotheses: []string{
			"subring(R, B)",
			"ring_ideal(restrict_ring(R, B), J)",
			"x ∈ R.carrier",
			"y ∈ R.carrier",
			"x * y = R.one",
			"m ≤ n",
			"1 ≤ n",
			"R.one ∈ «values»(x, n + 1)",
			"R.one ∈ «values»(y, m + 1)",
		},
		Conclusion: "R.one ∈ «values»(x, n)",
		Abbrev: Abbrev{
			{Name: "values", Text: "λz:A. λk:num. " +
				"    {polynomial_eval(p, z):A | p:num → A | polynomial_over(J, p) ∧ vec⟨k⟩(p)}"},
		},
	}, func(
		arg *Argument,
		ring comm_ring.CommRingFact[on.R],
		B, J *Expr[Set[A]],
		x, y *Expr[A],
		n, m *Expr[Nat],
		h Fact,
	) {
		given := arg.Conjuncts(
			h,
			"B is a subring of R",
			"J is an ideal of B",
			"x lies in R",
			"y lies in R",
			"y is the inverse of x",
			"m is at most n",
			"n is positive",
			"one is a value at x of length n + 1",
			"one is a value at y of length m + 1")
		one := arg.TermAs[A]("R.one")
		a, w, reversed := arg.Unpack2As[A, A](
			GroupPremises(given[0], given[1], given[2], given[3], given[4], given[8],
				At(Read(idealValuesReversal, ring), B, J, x, y, m, one)),
			"a", "w")
		reversal := arg.Conjuncts(
			reversed,
			"a lies in J",
			"w is a value at x of length m",
			"xᵐ = a * xᵐ + w")
		_, _, leading := arg.Unpack2As[A, A](
			GroupPremises(
				given[0], given[1], given[2], given[7], At(Read(idealValuesLeading, ring), B, J, x, n, one)),
			"c", "w₂")
		relation := arg.Conjuncts(
			leading,
			"c lies in J",
			"w₂ is a value at x of length n",
			"one is w₂ plus c * xⁿ")
		jInB := arg.Have(
			"J lies in B",
			"J ⊆ B",
			By(ring_ideal.IdealSubset.Read(given[1])))
		reach := arg.Have(
			"m + (n - m) is n",
			"m + (n - m) ≤ n",
			ByArith(given[5]))
		shifted := arg.Have(
			"xⁿ⁻ᵐ * w is a value at x of length n",
			"monoid_pow(R.mul, R.one, x, n - m) * w ∈ «values»(x, n)",
			BySets(
				reach,
				reversal[1],
				At(Read(idealValuesShift, ring), B, J, x, m, arg.TermAs[Nat]("n - m"), w),
				At(Read(idealValuesMono, ring), J, x, arg.TermAs[Nat]("m + (n - m)"), n),
				given[0],
				given[1],
				given[2]))
		aValue := arg.Have(
			"a is a value at x of length n",
			"a ∈ «values»(x, n)",
			By(given[0], given[1], given[2], given[6], reversal[0], Read(idealValuesConstant, ring)))
		cInB := arg.Have(
			"c lies in B",
			"c ∈ B",
			BySets(jInB, relation[0]))
		inner := arg.Have(
			"so is c * (xⁿ⁻ᵐ * w) + a, c lying in B",
			"c * (monoid_pow(R.mul, R.one, x, n - m) * w) + a ∈ «values»(x, n)",
			By(given[0], given[1], given[2], cInB, shifted, aValue, Read(idealValuesCombination, ring)))
		coefficient := arg.Have(
			"1 - a lies in B",
			"R.one + -a ∈ B",
			By(
				comm_ring.SubringOne.Read(given[0]),
				comm_ring.SubringNeg.Read(given[0]),
				comm_ring.SubringAdd.Read(given[0]),
				jInB,
				reversal[0],
				set_basic.SubsetDef))
		outer := arg.Have(
			"so is (1 - a) * w₂ + c * (xⁿ⁻ᵐ * w) + a",
			"(R.one + -a) * w₂ + (c * (monoid_pow(R.mul, R.one, x, n - m) * w) + a) ∈ «values»(x, n)",
			By(
				given[0],
				given[1],
				given[2],
				coefficient,
				relation[1],
				inner,
				Read(idealValuesCombination, ring)))
		jIn := arg.Have(
			"J lies in R",
			"J ⊆ R.carrier",
			BySets(comm_ring.SubringSubset.Read(given[0]), ring_ideal.IdealSubset.Read(given[1])))
		inR := arg.Have(
			"a, c, w and w₂ lie in R",
			"a ∈ R.carrier ∧ c ∈ R.carrier ∧ w ∈ R.carrier ∧ w₂ ∈ R.carrier",
			BySets(
				jIn,
				reversal[0],
				reversal[1],
				relation[0],
				relation[1],
				At(Read(idealValuesIn, ring), B, J, x, m),
				At(Read(idealValuesIn, ring), B, J, x, n),
				given[0],
				given[1],
				given[2]))
		xm := arg.MemberOf[on.R](x, given[2])
		multiplication := comm_ring.MulMonoidOn.Read(ring)
		_, lower := arg.LetAs[A]("X", "monoid_pow(R.mul, R.one, x, m)")
		_, gap := arg.LetAs[A]("D", "monoid_pow(R.mul, R.one, x, n - m)")
		_, upper := arg.LetAs[A]("N", "monoid_pow(R.mul, R.one, x, n)")
		powers := arg.Have(
			"X, D and N lie in R",
			"X ∈ R.carrier ∧ D ∈ R.carrier ∧ N ∈ R.carrier",
			By(
				Normalized,
				lower,
				gap,
				upper,
				comm_monoid.PowIn.Read(multiplication).At(xm, m),
				comm_monoid.PowIn.Read(multiplication).At(xm, arg.TermAs[Nat]("n - m")),
				comm_monoid.PowIn.Read(multiplication).At(xm, n)))
		exact := arg.Have(
			"n - m + m is n",
			"n - m + m = n",
			ByArith(given[5]))
		split := arg.Have(
			"xⁿ is xⁿ⁻ᵐ times xᵐ",
			"N = D * X",
			By(
				Normalized,
				lower,
				gap,
				upper,
				exact,
				comm_monoid.PowAddOn.Read(multiplication).At(xm, arg.TermAs[Nat]("n - m"), m)))
		identity := arg.Have(
			"one is (1 - a) * w₂ + c * D * w + a",
			"R.one = (R.one + -a) * w₂ + (c * (D * w) + a)",
			ByArith(
				ring,
				inR,
				powers,
				split,
				Scaled(a, relation[2]),
				Scaled(arg.TermAs[A]("c * D"), reversal[2])))
		arg.Show(
			"so one is a value at x of length n",
			By(identity, outer))
	}),
})}

// idealValuesUnitRelations — when x * y = 1 and one is the value at x and
// the value at y of polynomials over J, one lies in J: by induction on a
// bound for the sum of the lengths, the longer relation shortens
// (idealValuesShorten) until a relation of length one says one is a member
// of J.
var idealValuesUnitRelations = idealValuesUnitRelationsThm{family.Add(registry.ProofEntry{
	Name: "idealValuesUnitRelations",
	Key:  "prop_b5bcf708806e84ab",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀B J:set(A). ∀x y:A.",
		Hypotheses: []string{
			"subring(R, B)",
			"ring_ideal(restrict_ring(R, B), J)",
			"x ∈ R.carrier",
			"y ∈ R.carrier",
			"x * y = R.one",
			"R.one ∈ polynomial_image(R, J, x)",
			"R.one ∈ polynomial_image(R, J, y)",
		},
		Conclusion: "R.one ∈ J",
		Abbrev: Abbrev{
			{Name: "values", Text: "λz:A. λk:num. " +
				"    {polynomial_eval(p, z):A | p:num → A | polynomial_over(J, p) ∧ vec⟨k⟩(p)}"},
		},
	}, func(a *Argument, ring comm_ring.CommRingFact[on.R], B, J *Expr[Set[A]], x, y *Expr[A], h Fact) {
		given := a.Conjuncts(
			h,
			"B is a subring of R",
			"J is an ideal of B",
			"x lies in R",
			"y lies in R",
			"y is the inverse of x",
			"one is a value at x",
			"one is a value at y")
		backwards := a.Have(
			"x is the inverse of y",
			"y * x = R.one",
			By(given[2], given[3], given[4], comm_monoid.CommOn.Read(comm_ring.MulMonoidOn.Read(ring))))
		bounded := a.Have(
			"for every bound k on the sum of the lengths, two such relations put one in J",
			"∀k n m:num. n + m ≤ k ∧ R.one ∈ «values»(x, n + 1) ∧ R.one ∈ «values»(y, m + 1) ⇒ R.one ∈ J",
			Derive(func(b *Argument) {
				b.Induct("k")
				b.Base(
					"at k = 0 the relation at x has length one, so one lies in J",
					func(c *Argument) {
						c.FixAs[Nat]("n")
						c.FixAs[Nat]("m")
						relations := c.Conjuncts(
							c.Assume(),
							"n + m is 0",
							"one is a value at x of length n + 1",
							"one is a value at y of length m + 1")
						short := c.Have(
							"n + 1 is at most 1",
							"n + 1 ≤ 1",
							ByArith(relations[0]))
						atOne := c.Have(
							"so one is a value at x of length 1",
							"R.one ∈ «values»(x, 1)",
							BySets(
								relations[1],
								short,
								Read(idealValuesMono, ring).At(J, x, c.TermAs[Nat]("n + 1"), c.TermAs[Nat]("1"))))
						c.Show(
							"a member of J",
							By(given[0], given[1], given[2], atOne, Read(idealValuesOne, ring)))
					})
				b.Step(
					"under the bound suc(k), shorten the longer relation and use the bound k",
					func(c *Argument, shorter Fact) {
						n := c.FixAs[Nat]("n")
						m := c.FixAs[Nat]("m")
						relations := c.Conjuncts(
							c.Assume(),
							"n + m is at most suc(k)",
							"one is a value at x of length n + 1",
							"one is a value at y of length m + 1")
						c.Cases(c.Term("m ≤ n"))
						c.When(
							"the relation at x is the longer one",
							func(d *Argument, mLeN Fact) {
								d.Cases(d.Term("n = 0"))
								d.When(
									"of length one, it puts one in J",
									func(e *Argument, zero Fact) {
										short := e.Have(
											"n + 1 is at most 1",
											"n + 1 ≤ 1",
											ByArith(zero))
										atOne := e.Have(
											"one is a value at x of length 1",
											"R.one ∈ «values»(x, 1)",
											BySets(
												relations[1],
												short,
												Read(idealValuesMono, ring).At(J, x, e.TermAs[Nat]("n + 1"), e.TermAs[Nat]("1"))))
										e.Show(
											"a member of J",
											By(given[0], given[1], given[2], atOne, Read(idealValuesOne, ring)))
									})
								d.Otherwise(
									"longer than one, it shortens to length n",
									func(e *Argument, nonzero Fact) {
										lengths := e.Conjuncts(
											e.Have(
												"1 ≤ n, n ≤ n - 1 + 1, and n - 1 + m ≤ k",
												"1 ≤ n ∧ n ≤ n - 1 + 1 ∧ n - 1 + m ≤ k",
												ByArith(nonzero, relations[0])),
											"n is positive",
											"n is at most n - 1 + 1",
											"the shorter pair is within the bound k")
										shortened := e.Have(
											"one is a value at x of length n",
											"R.one ∈ «values»(x, n)",
											By(
												given[0],
												given[1],
												given[2],
												given[3],
												given[4],
												mLeN,
												lengths[0],
												relations[1],
												relations[2],
												Read(idealValuesShorten, ring).At(B, J, x, y, n, m)))
										again := e.Have(
											"so of length n - 1 + 1",
											"R.one ∈ «values»(x, n - 1 + 1)",
											BySets(shortened, lengths[1], Read(idealValuesMono, ring).At(J, x, n, e.TermAs[Nat]("n - 1 + 1"))))
										e.Show(
											"and the bound k puts one in J",
											By(lengths[2], again, relations[2], shorter.At(e.TermAs[Nat]("n - 1"), m)))
									})
							})
						c.Otherwise(
							"the relation at y is the longer one, and it shortens to length m",
							func(d *Argument, nLtM Fact) {
								lengths := d.Conjuncts(
									d.Have(
										"1 ≤ m, n ≤ m, m ≤ m - 1 + 1, and n + (m - 1) ≤ k",
										"1 ≤ m ∧ n ≤ m ∧ m ≤ m - 1 + 1 ∧ n + (m - 1) ≤ k",
										ByArith(nLtM, relations[0])),
									"m is positive",
									"n is at most m",
									"m is at most m - 1 + 1",
									"the shorter pair is within the bound k")
								shortened := d.Have(
									"one is a value at y of length m",
									"R.one ∈ «values»(y, m)",
									By(
										given[0],
										given[1],
										given[3],
										given[2],
										backwards,
										lengths[1],
										lengths[0],
										relations[2],
										relations[1],
										Read(idealValuesShorten, ring).At(B, J, y, x, m, n)))
								again := d.Have(
									"so of length m - 1 + 1",
									"R.one ∈ «values»(y, m - 1 + 1)",
									BySets(shortened, lengths[2], Read(idealValuesMono, ring).At(J, y, m, d.TermAs[Nat]("m - 1 + 1"))))
								d.Show(
									"and the bound k puts one in J",
									By(lengths[3], relations[1], again, shorter.At(n, d.TermAs[Nat]("m - 1"))))
							})
					})
			}))
		one := a.TermAs[A]("R.one")
		lengthX, atX := a.UnpackAs[Nat](
			a.Have(
				"one is a value at x of some length",
				"∃n:num. R.one ∈ «values»(x, n)",
				By(given[5], Read(idealValuesImage, ring).At(J, x, one))),
			"n")
		lengthY, atY := a.UnpackAs[Nat](
			a.Have(
				"and at y",
				"∃m:num. R.one ∈ «values»(y, m)",
				By(given[6], Read(idealValuesImage, ring).At(J, y, one))),
			"m")
		growth := a.Have(
			"lengths only grow by one, and n + m bounds their sum",
			"n ≤ n + 1 ∧ m ≤ m + 1 ∧ n + m ≤ n + m",
			ByArith())
		longer := a.Conjuncts(
			growth,
			"n ≤ n + 1",
			"m ≤ m + 1",
			"n + m ≤ n + m")
		xLonger := a.Have(
			"so one is a value at x of length n + 1",
			"R.one ∈ «values»(x, n + 1)",
			BySets(atX, longer[0], Read(idealValuesMono, ring).At(J, x, lengthX, a.TermAs[Nat]("n + 1"))))
		yLonger := a.Have(
			"and at y of length m + 1",
			"R.one ∈ «values»(y, m + 1)",
			BySets(atY, longer[1], Read(idealValuesMono, ring).At(J, y, lengthY, a.TermAs[Nat]("m + 1"))))
		a.Show(
			"so one lies in J",
			By(longer[2], xLonger, yLonger, bounded.At(a.TermAs[Nat]("n + m"), lengthX, lengthY)))
	}),
})}
