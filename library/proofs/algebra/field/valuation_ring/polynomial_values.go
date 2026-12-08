// polynomial_values.go — the values at x of the polynomials of length n with
// coefficients in an ideal: zero, constants, sums and products, shifts and
// leading terms.

package valuation_ring

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// idealValuesZero — zero is a value of every length: the zero polynomial,
// its coefficients the zero of J, vanishes from n on and takes the value
// zero.
var idealValuesZero = idealValuesZeroThm{family.Add(registry.ProofEntry{
	Name: "idealValuesZero",
	Key:  "prop_bfe8bbfd892d9df8",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀B J:set(A). ∀x:A. ∀n:num.",
		Hypotheses: []string{
			"ring_ideal(restrict_ring(R, B), J)",
			"x ∈ R.carrier",
		},
		Conclusion: "R.zero ∈ «values»(x, n)",
		Abbrev: Abbrev{
			{Name: "values", Text: "λz:A. λk:num. " +
				"    {polynomial_eval(p, z):A | p:num → A | polynomial_over(J, p) ∧ vec⟨k⟩(p)}"},
		},
	}, func(
		a *Argument,
		ring comm_ring.CommRingFact[on.R],
		B, J *Expr[Set[A]],
		x *Expr[A],
		n *Expr[Nat],
		ideal, xIn Fact,
	) {
		zeroPolynomial := a.Have(
			"the zero polynomial is over J and vanishes from n on",
			"polynomial_over(J, vec_zero) ∧ vec⟨n⟩(vec_zero)",
			Simp(Fwd(polynomial.PolynomialOverDef), Fwd(vec_space.VecDef), Fwd(vec_space.VecZeroDef)),
			By(ring_ideal.IdealZero.Read(ideal)))
		a.Show(
			"and takes the value zero",
			By(zeroPolynomial, polynomial_evaluation.EvalVecZero.Read(ring).At(a.MemberOf[on.R](x, xIn))))
	}),
})}

// idealValuesMono — a polynomial vanishing from n on vanishes from every
// m ≥ n on, so the values of length n are values of length m.
var idealValuesMono = idealValuesMonoThm{family.Add(registry.ProofEntry{
	Name: "idealValuesMono",
	Key:  "prop_18d0fe39deb5e149",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀J:set(A). ∀x:A. ∀n m:num.",
		Hypotheses: []string{
			"n ≤ m",
		},
		Conclusion: "«values»(x, n) ⊆ «values»(x, m)",
		Abbrev: Abbrev{
			{Name: "values", Text: "λz:A. λk:num. " +
				"    {polynomial_eval(p, z):A | p:num → A | polynomial_over(J, p) ∧ vec⟨k⟩(p)}"},
		},
	}, func(
		a *Argument,
		_ comm_ring.CommRingFact[on.R],
		J *Expr[Set[A]],
		x *Expr[A],
		n, m *Expr[Nat],
		longer Fact,
	) {
		a.Show(
			"a vector vanishing from n on vanishes from m on",
			BySets(longer, vec_space.VecMono))
	}),
})}

// idealValuesConstant — a member a of J is a value of every positive
// length: the constant polynomial a • basis_vector(0) is over J, its one
// nonzero coefficient a, vanishes from 1 on and so from n on, and takes the
// value a.
var idealValuesConstant = idealValuesConstantThm{family.Add(registry.ProofEntry{
	Name: "idealValuesConstant",
	Key:  "prop_14c769bd94d36595",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀B J:set(A). ∀x:A. ∀n:num. ∀a:A.",
		Hypotheses: []string{
			"subring(R, B)",
			"ring_ideal(restrict_ring(R, B), J)",
			"x ∈ R.carrier",
			"1 ≤ n",
			"a ∈ J",
		},
		Conclusion: "a ∈ «values»(x, n)",
		Abbrev: Abbrev{
			{Name: "values", Text: "λz:A. λk:num. " +
				"    {polynomial_eval(p, z):A | p:num → A | polynomial_over(J, p) ∧ vec⟨k⟩(p)}"},
		},
	}, func(
		arg *Argument,
		ring comm_ring.CommRingFact[on.R],
		B, J *Expr[Set[A]],
		x *Expr[A],
		n *Expr[Nat],
		a *Expr[A],
		h Fact,
	) {
		given := arg.Conjuncts(
			h,
			"B is a subring of R",
			"J is an ideal of B",
			"x lies in R",
			"n is positive",
			"a lies in J")
		aIn := arg.Have(
			"a lies in R",
			"a ∈ R.carrier",
			BySets(given[4], comm_ring.SubringSubset.Read(given[0]), ring_ideal.IdealSubset.Read(given[1])))
		vanishing := arg.Have(
			"a • basis_vector(0) vanishes from 1 on, where basis_vector(0) does",
			"∀i:num. 1 ≤ i ⇒ a * COND(i = 0, R.one, R.zero) = R.zero",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				positive := b.Assume()
				nonzero := b.Have(
					"so i is not 0",
					"i ≠ 0",
					ByArith(positive))
				b.Show(
					"and the coefficient is a times zero",
					By(nonzero, aIn, comm_ring.MulRightZeroOn.Read(ring)))
			}))
		constant := arg.Have(
			"a • basis_vector(0) is a polynomial over J vanishing from 1 on: its coefficients are a and zero",
			"polynomial_over(J, a • basis_vector(0)) ∧ vec⟨1⟩(a • basis_vector(0))",
			Simp(
				Fwd(polynomial.PolynomialOverDef),
				Fwd(vec_space.VecDef),
				Fwd(vec_space.VecScalarMulDef),
				Fwd(vec_space.BasisVectorDef)),
			By(
				vanishing,
				given[4],
				aIn,
				comm_ring.MulRightZeroOn.Read(ring),
				comm_monoid.RightIdentityOn.Read(comm_ring.MulMonoidOn.Read(ring)),
				ring_ideal.IdealZero.Read(given[1])))
		arg.Show(
			"vanishing from n on, it takes the value a",
			By(
				given[3],
				constant,
				vec_space.VecMono,
				polynomial_evaluation.EvalConstant.Read(ring).At(
					arg.MemberOf[on.R](a, aIn),
					arg.MemberOf[on.R](x, given[2]))))
	}),
})}

// idealValuesOne — the values of length 1 are members of J: a polynomial
// vanishing from 1 on takes the value p(0) + p(1) * x with p(1) zero, its
// constant coefficient.
var idealValuesOne = idealValuesOneThm{family.Add(registry.ProofEntry{
	Name: "idealValuesOne",
	Key:  "prop_d72ad5c743381e49",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀B J:set(A). ∀x u:A.",
		Hypotheses: []string{
			"subring(R, B)",
			"ring_ideal(restrict_ring(R, B), J)",
			"x ∈ R.carrier",
			"u ∈ «values»(x, 1)",
		},
		Conclusion: "u ∈ J",
		Abbrev: Abbrev{
			{Name: "values", Text: "λz:A. λk:num. " +
				"    {polynomial_eval(p, z):A | p:num → A | polynomial_over(J, p) ∧ vec⟨k⟩(p)}"},
		},
	}, func(a *Argument, ring comm_ring.CommRingFact[on.R], B, J *Expr[Set[A]], x, u *Expr[A], h Fact) {
		given := a.Conjuncts(
			h,
			"B is a subring of R",
			"J is an ideal of B",
			"x lies in R",
			"u is a value of length 1")
		p, uIs := a.UnpackAs[Fun[Nat, A]](given[3], "p")
		polynomialP := a.Conjuncts(
			uIs,
			"p is over J",
			"p vanishes from 1 on",
			"u is its value")
		jIn := a.Have(
			"J lies in R",
			"J ⊆ R.carrier",
			BySets(comm_ring.SubringSubset.Read(given[0]), ring_ideal.IdealSubset.Read(given[1])))
		short := a.Have(
			"p is a polynomial over R vanishing from 2 on, its coefficient at 1 zero",
			"polynomial_over(R.carrier, p) ∧ vec⟨suc(1)⟩(p) ∧ p(1) = R.zero",
			By(
				jIn,
				polynomialP[0],
				polynomialP[1],
				polynomial.PolynomialOverMono,
				vec_space.VecMono,
				vec_space.VecDef))
		a.Show(
			"so u = p(0) + 0 * x = p(0), a coefficient of p",
			By(
				polynomialP[2],
				short,
				polynomialP[0],
				polynomial_evaluation.EvalVecTwo.Read(ring).At(p, a.MemberOf[on.R](x, given[2])),
				comm_ring.MulLeftZeroOn.Read(ring),
				comm_monoid.RightIdentityOn.Read(comm_ring.AddMonoidOn.Read(ring)),
				polynomial.CoefficientIn))
	}),
})}

// idealValuesCombination — the values of length n are closed under
// b * u + v for b in B: with u and v the values of p and q, b • p + q has
// the coefficients b * p(i) + q(i), in J as J is an ideal of B, and zero
// from n on, and its value is b * u + v.
var idealValuesCombination = idealValuesCombinationThm{family.Add(registry.ProofEntry{
	Name: "idealValuesCombination",
	Key:  "prop_824fd2d2ed77994d",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀B J:set(A). ∀x:A. ∀n:num. ∀b u v:A.",
		Hypotheses: []string{
			"subring(R, B)",
			"ring_ideal(restrict_ring(R, B), J)",
			"x ∈ R.carrier",
			"b ∈ B",
			"u ∈ «values»(x, n)",
			"v ∈ «values»(x, n)",
		},
		Conclusion: "b * u + v ∈ «values»(x, n)",
		Abbrev: Abbrev{
			{Name: "values", Text: "λz:A. λk:num. " +
				"    {polynomial_eval(p, z):A | p:num → A | polynomial_over(J, p) ∧ vec⟨k⟩(p)}"},
		},
	}, func(
		a *Argument,
		ring comm_ring.CommRingFact[on.R],
		B, J *Expr[Set[A]],
		x *Expr[A],
		n *Expr[Nat],
		b, u, v *Expr[A],
		h Fact,
	) {
		given := a.Conjuncts(
			h,
			"B is a subring of R",
			"J is an ideal of B",
			"x lies in R",
			"b lies in B",
			"u is a value of length n",
			"v is a value of length n")
		p, uIs := a.UnpackAs[Fun[Nat, A]](given[4], "p")
		q, vIs := a.UnpackAs[Fun[Nat, A]](given[5], "q")
		polynomialP := a.Conjuncts(
			uIs,
			"p is over J",
			"p vanishes from n on",
			"u is its value")
		polynomialQ := a.Conjuncts(
			vIs,
			"q is over J",
			"q vanishes from n on",
			"v is its value")
		inR := a.Conjuncts(
			a.Have(
				"J and b lie in R",
				"J ⊆ R.carrier ∧ b ∈ R.carrier",
				BySets(comm_ring.SubringSubset.Read(given[0]), ring_ideal.IdealSubset.Read(given[1]), given[3])),
			"J lies in R",
			"b lies in R")
		coefficients := a.Have(
			"each coefficient b * p(i) + q(i) lies in J",
			"∀i:num. b * p(i) + q(i) ∈ J",
			a.ForEach(func(i *Expr[Nat]) Action {
				return By(
					ring_ideal.IdealAdd.Read(given[1]),
					ring_ideal.IdealMul.Read(given[1]),
					given[3],
					polynomialP[0],
					polynomialQ[0],
					polynomial.CoefficientIn)
			}))
		vanishing := a.Have(
			"and vanishes from n on, where p(i) and q(i) do",
			"∀i:num. n ≤ i ⇒ b * p(i) + q(i) = R.zero",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("i")
				past := c.Assume()
				zeros := c.Have(
					"p(i) and q(i) are zero",
					"p(i) = R.zero ∧ q(i) = R.zero",
					By(past, polynomialP[1], polynomialQ[1], vec_space.VecDef))
				c.Show(
					"so b * 0 + 0 = 0",
					By(
						comm_ring.MulRightZeroOn.Read(ring),
						comm_monoid.LeftIdentityOn.Read(comm_ring.AddMonoidOn.Read(ring)),
						comm_ring.ZeroIn.Read(ring),
						inR[1],
						zeros))
			}))
		combination := a.Have(
			"so b • p + q is a polynomial over J vanishing from n on",
			"polynomial_over(J, b • p + q) ∧ vec⟨n⟩(b • p + q)",
			Simp(
				Fwd(polynomial.PolynomialOverDef),
				Fwd(vec_space.VecDef),
				Fwd(vec_space.VecAddDef),
				Fwd(vec_space.VecScalarMulDef)),
			By(coefficients, vanishing))
		overR := a.Have(
			"p and q are polynomials over R",
			"polynomial_over(R.carrier, p) ∧ polynomial_over(R.carrier, q)",
			By(inR[0], polynomialP[0], polynomialQ[0], polynomial.PolynomialOverMono))
		xm := a.MemberOf[on.R](x, given[2])
		value := a.Have(
			"its value is b * u + v, evaluation being additive and taking out b",
			"polynomial_eval(b • p + q, x) = b * u + v",
			By(
				module.SmulIn.Read(polynomial.PolynomialModuleOn.Read(ring)),
				polynomialP[2],
				polynomialQ[2],
				overR,
				polynomial_evaluation.EvalAdd.Read(ring).At(a.TermAs[Fun[Nat, A]]("b • p"), q, xm),
				polynomial_evaluation.EvalScalar.Read(ring).At(a.MemberOf[on.R](b, inR[1]), xm, p)))
		a.Show(
			"so b * u + v is a value of length n",
			By(value, combination))
	}),
})}

// idealValuesShift — multiplying by xˢ carries a value of length n to one
// of length n + s: the product of p with basis_vector(s) shifts its
// coefficients s places up, so it is over J and vanishes from n + s on,
// and its value is the value of p times xˢ.
var idealValuesShift = idealValuesShiftThm{family.Add(registry.ProofEntry{
	Name: "idealValuesShift",
	Key:  "prop_64a008efe8fe0642",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀B J:set(A). ∀x:A. ∀n s:num. ∀u:A.",
		Hypotheses: []string{
			"subring(R, B)",
			"ring_ideal(restrict_ring(R, B), J)",
			"x ∈ R.carrier",
			"u ∈ «values»(x, n)",
		},
		Conclusion: "monoid_pow(R.mul, R.one, x, s) * u ∈ «values»(x, n + s)",
		Abbrev: Abbrev{
			{Name: "values", Text: "λz:A. λk:num. " +
				"    {polynomial_eval(p, z):A | p:num → A | polynomial_over(J, p) ∧ vec⟨k⟩(p)}"},
		},
	}, func(
		a *Argument,
		ring comm_ring.CommRingFact[on.R],
		B, J *Expr[Set[A]],
		x *Expr[A],
		n, s *Expr[Nat],
		u *Expr[A],
		h Fact,
	) {
		given := a.Conjuncts(
			h,
			"B is a subring of R",
			"J is an ideal of B",
			"x lies in R",
			"u is a value of length n")
		p, uIs := a.UnpackAs[Fun[Nat, A]](given[3], "p")
		polynomialP := a.Conjuncts(
			uIs,
			"p is over J",
			"p vanishes from n on",
			"u is its value")
		jIn := a.Have(
			"J lies in R",
			"J ⊆ R.carrier",
			BySets(comm_ring.SubringSubset.Read(given[0]), ring_ideal.IdealSubset.Read(given[1])))
		coefficientsIn := a.Have(
			"every coefficient of p lies in R",
			"∀i:num. p(i) ∈ R.carrier",
			By(jIn, polynomialP[0], polynomial.CoefficientIn, set_basic.SubsetDef))
		shifted := a.Have(
			"the product with basis_vector(s) moves each coefficient s places up",
			"∀j:num. polynomial_mul(p, basis_vector(s), j) = COND(s ≤ j, p(j - s), R.zero)",
			By(coefficientsIn, polynomial.PolynomialMulBasisVector.Read(ring)))
		inJ := a.Have(
			"so its coefficients lie in J: coefficients of p, or zero",
			"∀i:num. polynomial_mul(p, basis_vector(s), i) ∈ J",
			By(shifted, polynomialP[0], ring_ideal.IdealZero.Read(given[1]), polynomial.CoefficientIn))
		vanishing := a.Have(
			"and vanish from n + s on, where the coefficient moved there is one of p's from n on",
			"∀i:num. n + s ≤ i ⇒ polynomial_mul(p, basis_vector(s), i) = R.zero",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				past := b.Assume()
				moved := b.Have(
					"i is at least s, and i - s at least n",
					"s ≤ i ∧ n ≤ i - s",
					ByArith(past))
				b.Show(
					"so the coefficient at i is p(i - s), which is zero",
					By(shifted.At(i), moved, polynomialP[1], vec_space.VecDef))
			}))
		product := a.Have(
			"so the product is a polynomial over J vanishing from n + s on",
			"polynomial_over(J, polynomial_mul(p, basis_vector(s))) ∧ "+
				"vec⟨n + s⟩(polynomial_mul(p, basis_vector(s)))",
			Simp(Fwd(polynomial.PolynomialOverDef), Fwd(vec_space.VecDef)),
			By(inJ, vanishing))
		overR := a.Have(
			"p is a polynomial over R",
			"polynomial_over(R.carrier, p)",
			By(jIn, polynomialP[0], polynomial.PolynomialOverMono))
		xm := a.MemberOf[on.R](x, given[2])
		value := a.Have(
			"its value is u * xˢ, evaluation being multiplicative",
			"polynomial_eval(polynomial_mul(p, basis_vector(s)), x) = monoid_pow(R.mul, R.one, x, s) * u",
			By(
				polynomialP[2],
				overR,
				polynomial.BasisVectorOver.Read(ring),
				polynomial_evaluation.EvalMul.Read(ring).At(p, a.TermAs[Fun[Nat, A]]("basis_vector(s)"), xm),
				polynomial_evaluation.EvalBasisVector.Read(ring).At(s, xm),
				polynomial_evaluation.EvalIn.Read(ring).At(p, xm),
				comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(ring)).At(xm, s),
				comm_monoid.CommOn.Read(comm_ring.MulMonoidOn.Read(ring))))
		a.Show(
			"so xˢ * u is a value of length n + s",
			By(value, product))
	}),
})}

// idealValuesLeading — a value of length n + 1 is a value of length n plus
// a member of J times xⁿ: p is its truncation t below n plus
// p(n) • basis_vector(n), and evaluation adds.
var idealValuesLeading = idealValuesLeadingThm{family.Add(registry.ProofEntry{
	Name: "idealValuesLeading",
	Key:  "prop_5b55c78894209098",

	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀B J:set(A). ∀x:A. ∀n:num. ∀u:A.",
		Hypotheses: []string{
			"subring(R, B)",
			"ring_ideal(restrict_ring(R, B), J)",
			"x ∈ R.carrier",
			"u ∈ «values»(x, n + 1)",
		},
		Conclusion: "∃a w:A. a ∈ J ∧ w ∈ «values»(x, n) ∧ u = w + a * monoid_pow(R.mul, R.one, x, n)",
		Abbrev: Abbrev{
			{Name: "values", Text: "λz:A. λk:num. " +
				"    {polynomial_eval(p, z):A | p:num → A | polynomial_over(J, p) ∧ vec⟨k⟩(p)}"},
		},
	}, func(
		a *Argument,
		ring comm_ring.CommRingFact[on.R],
		B, J *Expr[Set[A]],
		x *Expr[A],
		n *Expr[Nat],
		u *Expr[A],
		h Fact,
	) {
		given := a.Conjuncts(
			h,
			"B is a subring of R",
			"J is an ideal of B",
			"x lies in R",
			"u is a value of length n + 1")
		_, uIs := a.UnpackAs[Fun[Nat, A]](given[3], "p")
		polynomialP := a.Conjuncts(
			uIs,
			"p is over J",
			"p vanishes from n + 1 on",
			"u is its value")
		t, tDef := a.LetAs[Fun[Nat, A]]("t", "λi:num. COND(i < n, p(i), R.zero)")
		coefficients := a.Have(
			"the coefficients of t lie in J",
			"∀i:num. t(i) ∈ J",
			By(tDef, polynomialP[0], polynomial.CoefficientIn, ring_ideal.IdealZero.Read(given[1])))
		vanishing := a.Have(
			"and vanish from n on",
			"∀i:num. n ≤ i ⇒ t(i) = R.zero",
			By(tDef, nat_order.NotLessThan))
		truncation := a.Have(
			"so t is a polynomial over J vanishing from n on",
			"polynomial_over(J, t) ∧ vec⟨n⟩(t)",
			Simp(Fwd(polynomial.PolynomialOverDef), Fwd(vec_space.VecDef)),
			By(coefficients, vanishing))
		jIn := a.Have(
			"J lies in R",
			"J ⊆ R.carrier",
			BySets(comm_ring.SubringSubset.Read(given[0]), ring_ideal.IdealSubset.Read(given[1])))
		split := a.Have(
			"p is t plus its coefficient at n times basis_vector(n)",
			"p = t + p(n) • basis_vector(n)",
			Funext(),
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Do(Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef), Fwd(vec_space.BasisVectorDef)))
				coefficientsIn := b.Have(
					"p(i) and p(n) lie in R",
					"p(i) ∈ R.carrier ∧ p(n) ∈ R.carrier",
					By(jIn, polynomialP[0], polynomial.CoefficientIn, set_basic.SubsetDef))
				b.Cases(b.Term("i < n"))
				b.When(
					"below n, t(i) is p(i) and the other term is p(n) * 0",
					func(c *Argument, below Fact) {
						c.Show(
							"p(i) = p(i) + p(n) * 0",
							By(
								below,
								tDef,
								coefficientsIn,
								comm_ring.MulRightZeroOn.Read(ring),
								comm_monoid.RightIdentityOn.Read(comm_ring.AddMonoidOn.Read(ring)),
								nat_order.LessThanIrrefl))
					})
				b.Otherwise(
					"from n on, t(i) is zero",
					func(c *Argument, notBelow Fact) {
						c.Cases(c.Term("i = n"))
						c.When(
							"at n the other term is p(n) * 1",
							func(d *Argument, atN Fact) {
								d.Show(
									"p(n) = 0 + p(n) * 1",
									By(
										notBelow,
										tDef,
										atN,
										coefficientsIn,
										comm_monoid.RightIdentityOn.Read(comm_ring.MulMonoidOn.Read(ring)),
										comm_monoid.LeftIdentityOn.Read(comm_ring.AddMonoidOn.Read(ring))))
							})
						c.Otherwise(
							"past n, p(i) is zero as well",
							func(d *Argument, pastN Fact) {
								beyond := d.Have(
									"i is at least n + 1",
									"n + 1 ≤ i",
									ByArith(notBelow, pastN))
								d.Show(
									"0 = 0 + p(n) * 0",
									By(
										notBelow,
										pastN,
										beyond,
										tDef,
										coefficientsIn,
										polynomialP[1],
										vec_space.VecDef,
										comm_ring.MulRightZeroOn.Read(ring),
										comm_monoid.LeftIdentityOn.Read(comm_ring.AddMonoidOn.Read(ring)),
										comm_ring.ZeroIn.Read(ring)))
							})
					})
			}))
		overR := a.Conjuncts(
			a.Have(
				"p(n) lies in R, and t and p(n) • basis_vector(n) are polynomials over R",
				"p(n) ∈ R.carrier ∧ "+
					"polynomial_over(R.carrier, t) ∧ "+
					"polynomial_over(R.carrier, p(n) • basis_vector(n))",
				By(
					jIn,
					truncation,
					polynomialP[0],
					polynomial.CoefficientIn,
					set_basic.SubsetDef,
					polynomial.PolynomialOverMono,
					polynomial.BasisVectorOver.Read(ring),
					module.SmulIn.Read(polynomial.PolynomialModuleOn.Read(ring)))),
			"the leading coefficient lies in R",
			"t is over R",
			"and so is the leading term")
		xm := a.MemberOf[on.R](x, given[2])
		value := a.Have(
			"evaluation adds: u is the value of t plus p(n) * xⁿ",
			"u = polynomial_eval(t, x) + p(n) * monoid_pow(R.mul, R.one, x, n)",
			By(
				polynomialP[2],
				split,
				overR[1],
				overR[2],
				polynomial.BasisVectorOver.Read(ring),
				polynomial_evaluation.EvalAdd.Read(ring).At(t, a.TermAs[Fun[Nat, A]]("p(n) • basis_vector(n)"), xm),
				polynomial_evaluation.EvalScalar.Read(ring).At(
					a.MemberOf[on.R](a.TermAs[A]("p(n)"), overR[0]),
					xm,
					a.TermAs[Fun[Nat, A]]("basis_vector(n)")),
				polynomial_evaluation.EvalBasisVector.Read(ring).At(n, xm)))
		a.Take(a.TermAs[A]("p(n)"))
		a.Take(a.TermAs[A]("polynomial_eval(t, x)"))
		a.Show(
			"take the coefficient p(n) and the value of t",
			By(value, truncation, polynomialP[0], polynomial.CoefficientIn))
	}),
})}

// idealValuesIn — the values are elements of R: a polynomial over J is
// one over R, J lying in B and B in R, and its value at a point of R lies
// in R.
var idealValuesIn = idealValuesInThm{family.Add(registry.ProofEntry{
	Name: "idealValuesIn",
	Key:  "prop_22ddd593bba86d2e",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders: "∀B J:set(A). ∀x:A. ∀n:num.",
		Hypotheses: []string{
			"subring(R, B)",
			"ring_ideal(restrict_ring(R, B), J)",
			"x ∈ R.carrier",
		},
		Conclusion: "«values»(x, n) ⊆ R.carrier",
		Abbrev: Abbrev{
			{Name: "values", Text: "λz:A. λk:num. " +
				"    {polynomial_eval(p, z):A | p:num → A | polynomial_over(J, p) ∧ vec⟨k⟩(p)}"},
		},
	}, func(
		a *Argument,
		ring comm_ring.CommRingFact[on.R],
		B, J *Expr[Set[A]],
		x *Expr[A],
		n *Expr[Nat],
		h Fact,
	) {
		given := a.Conjuncts(
			h,
			"B is a subring of R",
			"J is an ideal of B",
			"x lies in R")
		jIn := a.Have(
			"J lies in R",
			"J ⊆ R.carrier",
			BySets(comm_ring.SubringSubset.Read(given[0]), ring_ideal.IdealSubset.Read(given[1])))
		xm := a.MemberOf[on.R](x, given[2])
		a.Show(
			"every value is the value at x of a polynomial over R",
			Simp(Fwd(set_basic.SubsetDef)),
			Derive(func(b *Argument) {
				b.FixAs[A]("u")
				uIn := b.Assume()
				p, uIs := b.UnpackAs[Fun[Nat, A]](uIn, "p")
				polynomialP := b.Conjuncts(
					uIs,
					"p is over J",
					"p vanishes from n on",
					"u is its value")
				b.Show(
					"which lies in R",
					By(
						polynomialP[2],
						jIn,
						polynomialP[0],
						polynomial.PolynomialOverMono,
						polynomial_evaluation.EvalIn.Read(ring).At(p, xm)))
			}))
	}),
})}

// idealValuesImage — the values at x of the polynomials over J, of any
// length, are polynomial_image(R, J, x): a polynomial is a vector, zero
// from some index on.
var idealValuesImage = idealValuesImageThm{family.Add(registry.ProofEntry{
	Name: "idealValuesImage",
	Key:  "prop_244ed7e6c86c8c46",
	Build: comm_ring.CommRingOn.Law(Statement{
		Binders:    "∀J:set(A). ∀x u:A.",
		Conclusion: "u ∈ polynomial_image(R, J, x) ⇔ (∃n:num. u ∈ «values»(x, n))",
		Abbrev: Abbrev{
			{Name: "values", Text: "λz:A. λk:num. " +
				"    {polynomial_eval(p, z):A | p:num → A | polynomial_over(J, p) ∧ vec⟨k⟩(p)}"},
		},
	}, func(a *Argument, _ comm_ring.CommRingFact[on.R], J *Expr[Set[A]], x, u *Expr[A]) {
		a.Show(
			"a polynomial over J vanishes from some n on",
			Unfold(algebraic_element.PolynomialImageDef),
			By(polynomial.PolynomialOverDef))
	}),
})}
