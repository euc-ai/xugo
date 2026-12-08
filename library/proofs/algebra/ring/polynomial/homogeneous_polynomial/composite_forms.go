// composite_forms.go — forms built from forms: a finite product of forms
// is a form whose degree is the sum of the factors' degrees, so the
// determinant of a square matrix of forms of degree d is a form of degree
// d times the size; a linear combination of coordinates is a form of
// degree one; and substituting forms of degree e for the variables of a
// form of degree d gives a form of degree e·d.

package homogeneous_polynomial

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/registry"
)

// FormFiniteProduct — the product of finitely many forms F(i) of degrees
// d(i) is a form of degree Σ d(i): by induction on the set of factors, the
// empty product being the constant one.
var FormFiniteProduct = formFiniteProductThm{family.Add(registry.ProofEntry{
	Name: "FormFiniteProduct",
	Key:  "prop_35c6c54cfedc5edf",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀n:num. ∀F:(B → (num → num) → A). ∀d:(B → num). ∀s:set(B).",
		Hypotheses: []string{
			"finite(s)",
			"∀i:B. i ∈ s ⇒ homogeneous_polynomial(R, n, d(i), F(i))",
		},
		Conclusion: "homogeneous_polynomial(R, " +
			"    n, " +
			"    nat_sum(s, d), " +
			"    module_sum(«polynomialRing».mul, «polynomialRing».one, s, F))",
		Abbrev: Abbrev{{Name: "polynomialRing", Text: "polynomial_algebra_ring(R, {i:num | i ≤ n})"}},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n *Expr[Nat],
		F *Arrow2[B, Fun[Nat, Nat], A],
		d *Arrow[B, Nat],
		s *Expr[Set[B]],
		given Fact,
	) {
		r := a.TermAs[module_record.RingOps[A]]("R")
		ring := a.Have(
			"the polynomials form a commutative ring",
			"comm_ring_on(«polynomialRing»)",
			By(R, polynomial_algebra.PolynomialAlgebraCommRingOn.At(r, a.TermAs[Set[Nat]]("{i:num | i ≤ n}"))))
		monoid := comm_ring.MulMonoidOn.Read(ring)
		products := a.Have(
			"multiplication in the ring is polynomial multiplication",
			"«polynomialRing».mul = polynomial_algebra_mul(R)",
			Simp(Fwd(polynomial_algebra.PolynomialAlgebraRingDef), Fwd(module_record.RingMulDef)),
			Basic())
		a.Show(
			"induct on the set of factors",
			ByInduction(finite_set.FiniteInductFreshOn.Inst[B](), given,
				Case(
					"the empty product is the constant one, of degree zero",
					Simp(
						Fwd(finite_sum.ModuleSumEmpty),
						Fwd(nat_sum.Clauses),
						Fwd(polynomial_algebra.PolynomialAlgebraRingDef),
						Fwd(module_record.RingOneDef),
						Fwd(polynomial_algebra.PolynomialAlgebraOneDef),
						Rev(polynomial_algebra.PolynomialAlgebraConstDef)),
					By(R, comm_ring.OneIn.Read(R), FormConstant.At(r, n, a.TermAs[A]("R.one")))),
				Case(
					"a fresh factor adds its degree",
					Derive(func(b *Argument) {
						x := b.FixAs[B]("x")
						t := b.FixAs[Set[B]]("t")
						data := b.Assume()
						polys := b.Have(
							"each factor is a polynomial in the variables up to n",
							"F(x) ∈ «polynomialRing».carrier ∧ (∀i:B. i ∈ t ⇒ F(i) ∈ «polynomialRing».carrier)",
							SplitConj(
								Case(
									"the new factor is a polynomial",
									By(data, FormPolynomial.At(r, n, d.Apply(x), b.TermAs[Fun[Fun[Nat, Nat], A]]("F(x)")))),
								Case(
									"the earlier factors are polynomials",
									Derive(func(c *Argument) {
										i := c.FixAs[B]("i")
										member := c.Assume()
										c.Show(
											"a form is a polynomial",
											By(data, member, FormPolynomial.At(r, n, d.Apply(i), c.TermAs[Fun[Fun[Nat, Nat], A]]("F(i)"))))
									}))))
						added := b.Have(
							"the enlarged product is the new factor times the earlier product",
							"module_sum(«polynomialRing».mul, «polynomialRing».one, insert(x,t), F) = "+
								"polynomial_algebra_mul(R, F(x), module_sum(«polynomialRing».mul, «polynomialRing».one, t, F))",
							By(data, polys, products, finite_sum.ModuleSumInsert.Read(monoid).At(t, x, F)))
						degree := b.Have(
							"the total degree grows by the degree of the new factor",
							"nat_sum(insert(x,t),d) = d(x) + nat_sum(t,d)",
							By(data, nat_sum.Clauses))
						b.Show(
							"multiply the new factor by the earlier product",
							By(
								data,
								added,
								degree,
								R,
								FormProduct.At(
									r, n, d.Apply(x), b.TermAs[Nat]("nat_sum(t,d)"), b.TermAs[Fun[Fun[Nat, Nat], A]]("F(x)"),
									b.TermAs[Fun[Fun[Nat, Nat], A]]("module_sum(«polynomialRing».mul, «polynomialRing».one, t, F)"))))
					}))))
	}),
})}

// FormDeterminant — the determinant of a square matrix of forms of degree
// d is a form of degree d times the size of the matrix: each signed
// permutation product is a product of m forms of degree d times a sign of
// degree zero, and the forms of one degree are closed under sums.
var FormDeterminant = formDeterminantThm{family.Add(registry.ProofEntry{
	Name: "FormDeterminant",
	Key:  "prop_6e16da1241ef73c3",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀n d m:num. ∀P:(num → num → (num → num) → A).",
		Hypotheses: []string{"∀i j:num. homogeneous_polynomial(R, n, d, P(i, j))"},
		Conclusion: "homogeneous_polynomial(R, n, d * m, determinant(«polynomialRing», m, P))",
		Abbrev: Abbrev{
			{Name: "polynomialRing", Text: "polynomial_algebra_ring(R, {i:num | i ≤ n})"},
			{Name: "indices", Text: "{i:num | i < m}"},
			{Name: "sign", Text: "λp:permutation(num). " +
				"    COND(permutation_even(m,p), " +
				"        «polynomialRing».one, " +
				"        «polynomialRing».neg(«polynomialRing».one))"},
			{Name: "entries", Text: "λp:permutation(num). λi:num. P(i,permutation_map(p,i))"},
			{Name: "product", Text: "λp:permutation(num). " +
				"    module_sum(«polynomialRing».mul, «polynomialRing».one, «indices», «entries»(p))"},
			{Name: "terms", Text: "λp:permutation(num). «polynomialRing».mul(«sign»(p), «product»(p))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n, d, m *Expr[Nat],
		P *Expr[Fun3[Nat, Nat, Fun[Nat, Nat], A]],
		given Fact,
	) {
		r := a.TermAs[module_record.RingOps[A]]("R")
		rows := a.TermAs[Set[Nat]]("«indices»")
		degree := a.TermAs[Nat]("d * m")
		zero := a.TermAs[Nat]("0")
		finite := a.Have(
			"there are m row indices",
			"finite(«indices») ∧ card(«indices») = m",
			By(At(num_segment.HasSizeBelowStrict, m), cardinality.HasSizeDef.At(rows, m)))
		signs := a.Have(
			"both signs are constants, of degree zero",
			"∀p:permutation(num). homogeneous_polynomial(R,n,0,«sign»(p))",
			StripQuant(),
			Simp(
				Fwd(polynomial_algebra.PolynomialAlgebraRingDef),
				Fwd(module_record.RingOneDef),
				Fwd(module_record.RingNegDef),
				Fwd(polynomial_algebra.PolynomialAlgebraOneDef),
				Rev(polynomial_algebra.PolynomialAlgebraConstDef)),
			By(
				R,
				comm_ring.OneIn.Read(R),
				FormConstant.At(r, n, a.TermAs[A]("R.one")),
				FormNeg.At(r, n, zero, a.TermAs[Fun[Fun[Nat, Nat], A]]("polynomial_algebra_const(R,R.one)"))))
		rowDegrees := a.Have(
			"m factors of degree d have total degree d times m",
			"nat_sum(«indices», λi:num. d) = d * m",
			By(finite, nat_sum.SumConst.At(rows, d), nat_arith.MulSym.At(m, d)))
		products := a.Have(
			"a permutation product has one factor of degree d for each row",
			"∀p:permutation(num). homogeneous_polynomial(R,n,d * m,«product»(p))",
			Derive(func(b *Argument) {
				b.FixAs[symmetric_group.Permutation[Nat]]("p")
				b.Show(
					"the finite product of the row entries",
					By(
						R,
						given,
						finite,
						rowDegrees,
						At(FormFiniteProduct, r, n,
							b.TermAs[Fun2[Nat, Fun[Nat, Nat], A]]("«entries»(p)"),
							b.TermAs[Fun[Nat, Nat]]("λi:num. d"),
							rows)))
			}))
		mul := a.Have(
			"the ring product is polynomial multiplication",
			"«polynomialRing».mul = polynomial_algebra_mul(R)",
			Simp(Fwd(polynomial_algebra.PolynomialAlgebraRingDef), Fwd(module_record.RingMulDef)),
			Basic())
		terms := a.Have(
			"a sign of degree zero keeps the degree of the product",
			"∀p:permutation(num). homogeneous_polynomial(R,n,d * m,«terms»(p))",
			Derive(func(b *Argument) {
				p := b.FixAs[symmetric_group.Permutation[Nat]]("p")
				b.Show(
					"multiply the product by its sign",
					By(
						R,
						signs.At(p),
						products.At(p),
						mul,
						nat_arith.AddLeftZeroClause.At(degree),
						FormProduct.At(r, n, zero, degree,
							b.TermAs[Fun[Fun[Nat, Nat], A]]("«sign»(p)"), b.TermAs[Fun[Fun[Nat, Nat], A]]("«product»(p)"))))
			}))
		additive := a.Have(
			"the forms of degree d times m are closed under finite sums",
			"comm_monoid_on({Q:((num → num) → A) | homogeneous_polynomial(R,n,d * m,Q)}, "+
				"    fun_add(R.add), "+
				"    fun_zero(R.zero))",
			By(R, FormsAdditive.Read(R).At(n, degree)))
		a.Show(
			"the determinant sums the signed products over all permutations",
			Simp(Fwd(determinant.DeterminantDef), Fwd(polynomial_algebra.PolynomialAlgebraRingDef)),
			BySets(
				finite,
				terms,
				additive,
				symmetric_group.SymmetricGroupFinite.At(rows),
				At(finite_sum.ModuleSumIn.Read(additive),
					a.TermAs[Set[symmetric_group.Permutation[Nat]]]("symmetric_group(«indices»)"),
					a.TermAs[Fun[symmetric_group.Permutation[Nat], Fun[Fun[Nat, Nat], A]]]("«terms»"))))
	}),
})}

// LinearForm — a finite linear combination Σ_{e∈E} x(j(e))·c(e) of
// coordinates up to n is the value of a form of degree one: the polynomial
// Σ_{e∈E} X_{j(e)}·c(e) that takes it (LinearFormPolynomial) is a sum of
// forms of degree one.
var LinearForm = linearFormThm{family.Add(registry.ProofEntry{
	Name: "LinearForm",
	Key:  "prop_3645d99aa4b2889b",
	Build: family.Theorem(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀n:num. ∀E:set(B). ∀j:(B → num). ∀c:(B → A).",
		Hypotheses: []string{"finite(E)", "∀e:B. e ∈ E ⇒ j(e) ≤ n ∧ c(e) ∈ R.carrier"},
		Conclusion: "∃P:((num → num) → A). " +
			"    homogeneous_polynomial(R, n, 1, P) ∧ " +
			"    (∀x:(num → A). " +
			"        (∀i:num. i ≤ n ⇒ x(i) ∈ R.carrier) ⇒ " +
			"        polynomial_value(R, P, x) = module_sum(R.add, R.zero, E, λe:B. x(j(e)) * c(e)))",
		Abbrev: Abbrev{
			{Name: "polynomialRing", Text: "polynomial_algebra_ring(R, {i:num | i ≤ n})"},
			{Name: "linearTerm", Text: "λe:B. " +
				"    «polynomialRing».mul(polynomial_algebra_var(R, j(e)), polynomial_algebra_const(R, c(e)))"},
			{Name: "linearForm", Text: "module_sum(«polynomialRing».add, " +
				"    «polynomialRing».zero, " +
				"    E, " +
				"    «linearTerm»)"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n *Expr[Nat],
		E *Expr[Set[B]],
		j *Arrow[B, Nat],
		c *Arrow[B, A],
		given Fact,
	) {
		type poly = Fun[Fun[Nat, Nat], A]
		r := a.TermAs[module_record.RingOps[A]]("R")
		variables := a.TermAs[Set[Nat]]("{i:num | i ≤ n}")
		one := a.TermAs[Nat]("1")
		zero := a.TermAs[Nat]("0")
		term := a.TermAs[Fun[B, poly]]("«linearTerm»")
		form := a.TermAs[poly]("«linearForm»")
		h := a.Conjuncts(
			given,
			"E is finite",
			"every addressed variable is at most n and every coefficient lies in R")
		mul := a.Have(
			"the polynomial ring has the polynomial product",
			"«polynomialRing».mul = polynomial_algebra_mul(R)",
			Simp(Fwd(polynomial_algebra.PolynomialAlgebraRingDef), Fwd(module_record.RingMulDef)),
			Basic())
		factors := a.Have(
			"the variables have degree one and the coefficients degree zero",
			Statement{
				Binders:    "∀e:B.",
				Hypotheses: []string{"e ∈ E"},
				Conclusion: "homogeneous_polynomial(R, n, 1, polynomial_algebra_var(R, j(e))) ∧ " +
					"homogeneous_polynomial(R, n, 0, polynomial_algebra_const(R, c(e)))",
			},
			Derive(func(b *Argument) {
				e := b.FixAs[B]("e")
				idx := b.Assume()
				b.Show(
					"a variable up to n and a constant of R",
					By(R, idx, h[1].At(e), FormVariable.At(r, n, j.Apply(e)), FormConstant.At(r, n, c.Apply(e))))
			}))
		terms := a.Have(
			"each term is a form of degree one",
			"∀e:B. e ∈ E ⇒ homogeneous_polynomial(R, n, 1, «linearTerm»(e))",
			Derive(func(b *Argument) {
				e := b.FixAs[B]("e")
				idx := b.Assume()
				b.Show(
					"a variable of degree one times a constant of degree zero",
					By(
						R,
						idx,
						factors.At(e),
						mul,
						nat_arith.AddZero.At(one),
						FormProduct.At(r, n, one, zero,
							b.TermAs[poly]("polynomial_algebra_var(R, j(e))"),
							b.TermAs[poly]("polynomial_algebra_const(R, c(e))"))))
			}))
		additive := a.Have(
			"the forms of degree one are closed under sums",
			"comm_monoid_on({Q:((num → num) → A) | homogeneous_polynomial(R,n,1,Q)}, "+
				"    fun_add(R.add), "+
				"    fun_zero(R.zero))",
			By(R, FormsAdditive.Read(R).At(n, one)))
		linear := a.Have(
			"the sum of the terms is a form of degree one",
			"homogeneous_polynomial(R, n, 1, «linearForm»)",
			Simp(Fwd(polynomial_algebra.PolynomialAlgebraRingDef)),
			BySets(h[0], terms, additive, At(finite_sum.ModuleSumIn.Read(additive), E, term)))
		a.Show(
			"take the sum of the terms, whose value is the linear combination",
			Witness(form),
			By(R, h[0], h[1], linear, polynomial_encoding.LinearFormPolynomial.At(r, variables, E, j, c)))
	}),
})}

// FormComposition — substituting forms F(i) of degree e, in the variables
// up to N, for the variables of a form P of degree d gives a form of degree
// e·d: each monomial of P becomes a product of powers of the F(i), of
// degree e times the monomial's degree d.
var FormComposition = formCompositionThm{family.Add(registry.ProofEntry{
	Name: "FormComposition",
	Key:  "prop_38c5b4b822d24270",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀n N d e:num. ∀P:((num → num) → A). ∀F:(num → (num → num) → A).",
		Hypotheses: []string{
			"homogeneous_polynomial(R, n, d, P)",
			"∀i:num. i ≤ n ⇒ homogeneous_polynomial(R, N, e, F(i))",
		},
		Conclusion: "homogeneous_polynomial(R, " +
			"    N, " +
			"    e * d, " +
			"    polynomial_algebra_eval(R, «substitutedRing», polynomial_algebra_const(R), F, P))",
		Abbrev: Abbrev{
			{Name: "substitutedRing", Text: "polynomial_algebra_ring(R, {i:num | i ≤ N})"},
			{Name: "substitutedTerm", Text: "λw:(num → num). " +
				"    «substitutedRing».mul(polynomial_algebra_const(R, P(w)), " +
				"        monomial_eval(«substitutedRing», F, w))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n, N, d, e *Expr[Nat],
		P *Arrow[Fun[Nat, Nat], A],
		_ *Arrow2[Nat, Fun[Nat, Nat], A],
		given Fact,
	) {
		type poly = Fun[Fun[Nat, Nat], A]
		r := a.TermAs[module_record.RingOps[A]]("R")
		variables := a.TermAs[Set[Nat]]("{i:num | i ≤ n}")
		support := a.TermAs[Set[Fun[Nat, Nat]]]("fun_support(R.zero,P)")
		polyIn := a.Have(
			"the form is a polynomial in the variables up to n",
			"P ∈ polynomial_algebra_ring(R, {i:num | i ≤ n}).carrier",
			By(given, FormPolynomial.At(r, n, d, P)))
		polyData := a.Have(
			"P has finite support, on monomials of the variables up to n, and coefficients in R",
			"finite(fun_support(R.zero,P)) ∧ "+
				"fun_support(R.zero,P) ⊆ monomials({i:num | i ≤ n}) ∧ "+
				"(∀w:(num → num). P(w) ∈ R.carrier)",
			By(
				a.Simplified(
					polyIn,
					Fwd(polynomial_algebra.PolynomialAlgebraRingDef),
					Fwd(module_record.RingCarrierDef)),
				polynomial_algebra.PolynomialAlgebraMember.At(r, variables, P)))
		data := a.Have(
			"each monomial of P uses finitely many variables up to n and has degree d",
			Statement{
				Binders:    "∀w:(num → num).",
				Hypotheses: []string{"w ∈ fun_support(R.zero,P)"},
				Conclusion: "finite(fun_support(0,w)) ∧ " +
					"fun_support(0,w) ⊆ {i:num | i ≤ n} ∧ " +
					"P(w) ∈ R.carrier ∧ " +
					"nat_sum({i:num | i ≤ n},w) = d",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[Fun[Nat, Nat]]()
				member := b.Assume()
				nonzero := b.Have(
					"a monomial of the support has a nonzero coefficient",
					"P(w) ≠ R.zero",
					BySets(b.Simplified(member, Fwd(functions.FunSupportDef))))
				b.Show(
					"read the variables and the degree of the form",
					By(
						member,
						nonzero,
						polyData,
						given,
						set_basic.SubsetDef,
						polynomial_algebra.MonomialsMember.At(variables, w),
						FormDegree.At(r, n, d, P, w)))
			}))
		monomials := a.Have(
			"each substituted monomial is a form of degree e times d",
			Statement{
				Binders:    "∀w:(num → num).",
				Hypotheses: []string{"w ∈ fun_support(R.zero,P)"},
				Conclusion: "homogeneous_polynomial(R,N,e*d,monomial_eval(«substitutedRing»,F,w))",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[Fun[Nat, Nat]]()
				member := b.Assume()
				powers := b.Have(
					"a power of a substituted form scales its degree",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i ∈ fun_support(0,w)"},
						Conclusion: "homogeneous_polynomial(R,N,e*w(i),monoid_pow( " +
							"        «substitutedRing».mul,«substitutedRing».one,F(i),w(i)))",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]()
						index := c.Assume()
						c.Show(
							"the power of a form",
							Simp(
								Fwd(polynomial_algebra.PolynomialAlgebraRingDef),
								Fwd(module_record.RingMulDef),
								Fwd(module_record.RingOneDef)),
							BySets(
								Normalized,
								R,
								given,
								member,
								index,
								data.At(w),
								set_basic.SubsetDef,
								FormPower.At(r, N, e, c.TermAs[poly]("F(i)"), c.TermAs[Nat]("w(i)"))))
					}))
				indices := b.TermAs[Set[Nat]]("fun_support(0,w)")
				zeroOutside := b.Have(
					"the exponent vanishes off its support",
					"∀i:num. i ∈ {i:num | i ≤ n} ∧ i ∉ fun_support(0, w) ⇒ w(i) = 0",
					Simp(Fwd(functions.FunSupportDef)),
					BySets(Normalized))
				degree := b.Have(
					"the degrees of the powers add to e times d",
					"(Σ_{i∈fun_support(0,w)} e*w(i)) = e*d",
					By(
						member,
						data.At(w),
						zeroOutside,
						nat_sum.Superset.At(indices, variables, w),
						nat_sum.ScalarLeft.At(e, w, indices)))
				b.Show(
					"multiply the powers and add their degrees",
					Simp(Fwd(polynomial_algebra_evaluation.MonomialEvalDef)),
					By(
						R,
						member,
						data.At(w),
						powers,
						degree,
						At(FormFiniteProduct, r, N,
							b.TermAs[Fun2[Nat, Fun[Nat, Nat], A]](
								"λi:num. monoid_pow(«substitutedRing».mul,«substitutedRing».one,F(i),w(i))"),
							b.TermAs[Fun[Nat, Nat]]("λi:num. e*w(i)"), indices)))
			}))
		terms := a.Have(
			"a coefficient of degree zero keeps the degree",
			Statement{
				Binders:    "∀w:(num → num).",
				Hypotheses: []string{"w ∈ fun_support(R.zero,P)"},
				Conclusion: "homogeneous_polynomial(R,N,e*d,«substitutedTerm»(w))",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[Fun[Nat, Nat]]()
				member := b.Assume()
				b.Show(
					"multiply the substituted monomial by its coefficient",
					Simp(Fwd(polynomial_algebra.PolynomialAlgebraRingDef), Fwd(module_record.RingMulDef)),
					By(
						Normalized,
						R,
						member,
						polyData,
						b.Simplified(
							GroupPremises(member, monomials.At(w)),
							Fwd(polynomial_algebra.PolynomialAlgebraRingDef)),
						FormConstant.At(r, N, P.Apply(w)),
						At(FormProduct, r, N, b.TermAs[Nat]("0"), b.TermAs[Nat]("e*d"),
							b.TermAs[poly]("polynomial_algebra_const(R,P(w))")),
						nat_arith.AddLeftZeroClause))
			}))
		additive := a.Have(
			"the forms of degree e times d are closed under sums",
			"comm_monoid_on({Q:(num → num) → A | homogeneous_polynomial(R,N,e*d,Q)},fun_add(R.add),fun_zero( "+
				"        R.zero))",
			By(R, FormsAdditive.At(r, N, a.TermAs[Nat]("e*d"))))
		a.Show(
			"the substitution sums terms of degree e times d",
			Simp(Fwd(polynomial_algebra_evaluation.PolynomialAlgebraEvalDef)),
			BySets(
				Normalized,
				terms,
				polyData,
				finite_sum.ModuleSumIn.Read(additive).At(
					support, a.TermAs[Fun2[Fun[Nat, Nat], Fun[Nat, Nat], A]]("«substitutedTerm»"))))
	}),
})}
