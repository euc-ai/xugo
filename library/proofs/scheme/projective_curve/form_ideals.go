// form_ideals.go — ideals of forms and the variables: subspaces of the forms
// closed under the variables in which every variable has a power hold every
// form of large degree, and the ideal of r ≤ n forms of positive degree lies
// in a prime missing one of the n + 1 variables.

package projective_curve

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/hom_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/homogeneous_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_encoding"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/peano"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// _Polynomial is a polynomial in the variables X₀, X₁, … over A: a
// coefficient at each monomial.
type _Polynomial = Fun[Fun[Nat, Nat], A]

// VariablePowersGenerate — subspaces X(d) of the forms of degree d over k,
// from degree N₀ on closed under multiplication by the variables, in which
// every variable up to n has a power, hold every form of large degree. The
// powers raise to one common exponent e, the sum of the exponents found; a
// monomial of degree at least (n + 1)·e has an exponent at least e somewhere,
// so it is a power Xᵢ^e raised by variables one at a time and lies in X; and a
// form is the sum of its coefficients times its monomials.
var VariablePowersGenerate = variablePowersGenerateThm{family.Add(registry.ProofEntry{
	Name: "VariablePowersGenerate",
	Key:  "prop_10350500c592dc61",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀k:set(A). ∀n N₀:num. ∀X:(num → set((num → num) → A)).",
		Hypotheses: []string{
			"subfield(M, k)",
			"∀d:num. N₀ ≤ d ⇒ submodule(«hilbertCoefficients», «formSpace»(d), X(d))",
			"∀d i:num. ∀P:((num → num) → A). " +
				"    N₀ ≤ d ∧ i ≤ n ∧ P ∈ X(d) ⇒ " +
				"    polynomial_algebra_mul(«hilbertCoefficients», " +
				"        polynomial_algebra_var(«hilbertCoefficients», i), " +
				"        P) ∈ " +
				"    X(d + 1)",
			"∀i:num. i ≤ n ⇒ ∃a:num. N₀ ≤ a ∧ «power»(i, a) ∈ X(a)",
		},
		Conclusion: "∃N:num. ∀d:num. N ≤ d ⇒ «forms»(d) ⊆ X(d)",
		Abbrev: Abbrev{
			{Name: "forms", Text: "λd:num. " +
				"    {P:(num → num) → A | homogeneous_polynomial(«hilbertCoefficients», n, d, P)}"},
			{Name: "formSpace", Text: "λd:num. " +
				"    mk_module(fun_add, " +
				"        fun_zero, " +
				"        fun_neg, " +
				"        λa:A. λP:((num → num) → A). λm:(num → num). a * P(m), " +
				"        «forms»(d))"},
			{Name: "power", Text: "λl:num. λs:num. " +
				"    monoid_pow(polynomial_algebra_mul(«hilbertCoefficients»), " +
				"        polynomial_algebra_one(«hilbertCoefficients»), " +
				"        polynomial_algebra_var(«hilbertCoefficients», l), " +
				"        s)"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k *Expr[Set[A]],
		n, N0 *Expr[Nat],
		X *Arrow2[Nat, _Polynomial, Bool],
		subK, subspace, closure, powers Fact,
	) {
		type monomial = Fun[Nat, Nat]
		K := a.TermAs[module_record.RingOps[A]]("«hilbertCoefficients»")
		variables := a.TermAs[Set[Nat]]("{j:num | j ≤ n}")
		scalars := a.Have(
			"k is a commutative ring",
			"comm_ring_on(«hilbertCoefficients»)",
			By(subK, field.SubfieldCommRing.Read(M).At(k)))
		unit := a.Have(
			"the exponent monomial_var(l) is zero off l",
			"∀l x:num. x = l ∨ monomial_var(l, x) = 0",
			By(polynomial_algebra.MonomialVarValues))
		shift := a.Have(
			"raising the exponent of the variable l by one multiplies the monomial by X_l",
			Statement{
				Binders:    "∀w:(num → num). ∀l:num.",
				Hypotheses: []string{"finite_support(0, w)"},
				Conclusion: "delta_at(λx:num. w(x) + monomial_var(l, x)) = " +
					"polynomial_algebra_mul(«hilbertCoefficients», " +
					"    polynomial_algebra_var(«hilbertCoefficients», l), " +
					"    delta_at(w))",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[monomial]("w")
				l := b.FixAs[Nat]("l")
				finite := b.Assume()
				variableFinite := b.Have(
					"the exponent of X_l, a monomial of the variables, is finitely supported",
					"finite_support(0, monomial_var(l))",
					BySets(
						polynomial_algebra.MonomialsDef,
						polynomial_algebra.MonomialVarIn.At(b.TermAs[Set[Nat]]("𝕌⟨A:num⟩"), l)))
				swap := b.Have(
					"exponents add in either order",
					"(λx:num. monomial_var(l, x) + w(x)) = (λx:num. w(x) + monomial_var(l, x))",
					Funext(),
					ByArith())
				b.Show(
					"X_l is the generator at the exponent of X_l, and generators multiply by adding their exponents",
					Simp(Fwd(polynomial_algebra.PolynomialAlgebraVarDef)),
					By(
						scalars,
						finite,
						variableFinite,
						swap,
						polynomial_algebra.PolynomialAlgebraGeneratorMul.At(K, b.TermAs[monomial]("monomial_var(l)"), w)))
			}))
		powerMonomial := a.Have(
			"the power X_i^t is the monomial with exponent t at i",
			"∀i t:num. «power»(i, t) = delta_at(λx:num. t * monomial_var(i, x))",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				b.Induct("t")
				b.Base(
					"X_i^0 is the polynomial one, the monomial with no exponent",
					Simp(
						Fwd(nat_arith.MulLeftZeroClause),
						Fwd(comm_monoid.MonoidPowDef),
						Fwd(polynomial_algebra.PolynomialAlgebraOneDef)),
					Refl())
				b.Step(
					"X_i^(t + 1) is X_i times X_i^t, which raises the exponent at i by one",
					func(c *Argument, ih Fact) {
						exponent := c.TermAs[monomial]("λx:num. t * monomial_var(i, x)")
						atI := c.Have(
							"t·monomial_var(i) is nonzero only at i",
							"fun_support(0, λx:num. t * monomial_var(i, x)) ⊆ {i}",
							Derive(func(d *Argument) {
								pointwise := d.Have(
									"off i the exponent is t·0",
									"∀x:num. t * monomial_var(i, x) ≠ 0 ⇒ x = i",
									Derive(func(f *Argument) {
										x := f.FixAs[Nat]("x")
										f.Show(
											"monomial_var(i, x) is zero unless x is i",
											By(unit.At(i, x), nat_arith.MulZero))
									}))
								d.Show(
									"so its support lies in {i}",
									BySets(pointwise))
							}))
						finite := c.Have(
							"so it is finitely supported",
							"finite_support(0, λx:num. t * monomial_var(i, x))",
							By(
								atI,
								function_module.FiniteSupportDef,
								finite_set.FiniteSing.At(i),
								finite_set.FiniteSubset.At(
									c.TermAs[Set[Nat]]("fun_support(0, λx:num. t * monomial_var(i, x))"), c.TermAs[Set[Nat]]("{i}"))))
						c.Show(
							"one more factor X_i raises the exponent t at i to t + 1",
							Simp(Fwd(nat_arith.Mul), Fwd(comm_monoid.MonoidPowDef)),
							By(ih, finite, shift.At(exponent, i)))
					})
			}))
		_, exponents := a.ObtainAs[monomial](
			"choose for each variable up to n an exponent p(i) with X_i^p(i) in X",
			"∃p:(num → num). ∀i:num. i ≤ n ⇒ N₀ ≤ p(i) ∧ «power»(i, p(i)) ∈ X(p(i))",
			Derive(func(b *Argument) {
				b.Take(b.TermAs[monomial]("λi:num. εa:num. N₀ ≤ a ∧ «power»(i, a) ∈ X(a)"))
				b.Show(
					"the chosen exponent has the property each variable's power has",
					By(powers))
			}))
		raise := a.Have(
			"a power of X_i in X stays in X when raised: X(c) ∋ X_i^c gives X(t) ∋ X_i^t for t ≥ c",
			"∀t i c:num. i ≤ n ∧ N₀ ≤ c ∧ c ≤ t ∧ «power»(i, c) ∈ X(c) ⇒ «power»(i, t) ∈ X(t)",
			Derive(func(b *Argument) {
				b.Induct("t")
				b.Base(
					"c ≤ 0 makes c zero",
					By(Normalized, nat_order.LessEq))
				b.Step(
					"from t to t + 1 one more factor X_i is a variable times a member of X(t)",
					func(c *Argument, ih Fact) {
						i := c.FixAs[Nat]("i")
						base := c.FixAs[Nat]("c")
						t := c.TermAs[Nat]("t")
						given := c.Assume()
						c.Cases(c.TermAs[Bool]("c ≤ t"))
						c.When(
							"with c ≤ t, X_i^t lies in X(t) and X_i^(t + 1) is X_i times it",
							func(d *Argument, below Fact) {
								d.Show(
									"a variable times a member of X(t) lies in X(t + 1)",
									By(
										below,
										given,
										ih.At(i, base),
										closure.At(t, i, d.TermAs[_Polynomial]("«power»(i, t)")),
										comm_monoid.MonoidPowDef,
										nat_arith.Add1.At(t),
										nat_order.LessEqTrans.At(N0, base, t)))
							})
						c.Otherwise(
							"otherwise c is t + 1 itself",
							func(d *Argument, notBelow Fact) {
								d.Show(
									"and X_i^(t + 1) is the power given",
									By(Normalized, notBelow, given, nat_order.LessEq))
							})
					})
			}))
		e, eDef := a.LetAs[Nat]("e", "sum({j:num | j ≤ n}, p)")
		bounded := a.Have(
			"each chosen exponent is at most their sum e",
			"∀i:num. i ≤ n ⇒ p(i) ≤ e",
			By(eDef, At(nat_sum.TermLeSum, a.TermAs[monomial]("p"), variables), num_segment.FiniteBelow.At(n)))
		zero := a.TermAs[Nat]("0")
		past := a.Have(
			"e is at least the exponent of X₀, which is at least N₀",
			"N₀ ≤ e",
			ByArith(bounded.At(zero), exponents.At(zero)))
		common := a.Have(
			"so every variable up to n has its e-th power in X",
			"∀i:num. i ≤ n ⇒ «power»(i, e) ∈ X(e)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				inRange := b.Assume()
				b.Show(
					"X_i^p(i) raises to X_i^e, p(i) being at most e",
					By(inRange, bounded.At(i), exponents.At(i), raise.At(e, i, b.TermAs[Nat]("p(i)"))))
			}))
		finitelySupported := a.Have(
			"an exponent vanishing past n is finitely supported",
			"∀u:(num → num). (∀x:num. n < x ⇒ u(x) = 0) ⇒ finite_support(0, u)",
			Derive(func(b *Argument) {
				b.FixAs[monomial]("u")
				vanishes := b.Assume()
				within := b.Have(
					"its support lies among the variables up to n",
					"fun_support(0, u) ⊆ {x:num | x ≤ n}",
					BySets(vanishes, nat_order.NotLessEq))
				b.Show(
					"which are finitely many",
					By(
						within,
						function_module.FiniteSupportDef,
						num_segment.FiniteBelow.At(n),
						finite_set.FiniteSubset.At(
							b.TermAs[Set[Nat]]("fun_support(0, u)"), b.TermAs[Set[Nat]]("{x:num | x ≤ n}"))))
			}))
		degreeShift := a.Have(
			"adding c to the exponent at l, l ≤ n, adds c to the degree",
			Statement{
				Binders:    "∀f:(num → num). ∀c l:num.",
				Hypotheses: []string{"l ≤ n"},
				Conclusion: "sum({j:num | j ≤ n}, λx:num. f(x) + c * monomial_var(l, x)) = " +
					"sum({j:num | j ≤ n}, f) + c",
			},
			Derive(func(b *Argument) {
				f := b.FixAs[monomial]("f")
				c := b.FixAs[Nat]("c")
				l := b.FixAs[Nat]("l")
				inRange := b.Assume()
				b.Show(
					"the sum splits, and c·monomial_var(l) sums to c",
					By(
						inRange,
						homogeneous_polynomial.VariableMonomialDegree.At(n, l),
						num_segment.FiniteBelow.At(n),
						nat_sum.Add.At(f, b.TermAs[monomial]("λx:num. c * monomial_var(l, x)"), variables),
						nat_sum.ScalarLeft.At(c, b.TermAs[monomial]("monomial_var(l)"), variables),
						nat_arith.MulOne.At(c)))
			}))
		raisedMonomials := a.Have(
			"a monomial of degree s times X_i^e lies in X(e + s)",
			Statement{
				Binders: "∀s:num. ∀v:(num → num). ∀i:num.",
				Hypotheses: []string{
					"∀x:num. n < x ⇒ v(x) = 0",
					"sum({j:num | j ≤ n}, v) = s",
					"i ≤ n",
				},
				Conclusion: "delta_at(λx:num. v(x) + e * monomial_var(i, x)) ∈ X(e + s)",
			},
			Derive(func(b *Argument) {
				b.Induct("s")
				b.Base(
					"in degree zero the monomial is X_i^e itself",
					func(c *Argument) {
						v := c.FixAs[monomial]("v")
						i := c.FixAs[Nat]("i")
						given := c.Assume()
						vanishing := c.Have(
							"a monomial of degree zero vanishing past n is zero",
							"∀x:num. v(x) = 0",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("x")
								d.Cases(d.TermAs[Bool]("x ≤ n"))
								d.When(
									"up to n its exponents sum to zero",
									func(f *Argument, below Fact) {
										f.Show(
											"so each is zero",
											By(below, given, num_segment.FiniteBelow.At(n), nat_sum.EqZero.At(variables, v)))
									})
								d.Otherwise(
									"past n it vanishes",
									func(f *Argument, beyond Fact) {
										f.Show(
											"by hypothesis",
											By(beyond, given, nat_order.NotLessEq))
									})
							}))
						exponent := c.Have(
							"so the exponent is e at i and zero elsewhere",
							"(λx:num. v(x) + e * monomial_var(i, x)) = (λx:num. e * monomial_var(i, x))",
							Funext(),
							By(vanishing, nat_arith.AddLeftZeroClause))
						c.Do(exponent.Rw())
						c.Show(
							"which is X_i^e, in X(e)",
							By(common, given, powerMonomial.At(i, e), nat_arith.AddZero))
					})
				b.Step(
					"a monomial of degree s + 1 is X_l times one of degree s, for some l with a positive exponent",
					func(c *Argument, ih Fact) {
						v := c.FixAs[monomial]("v")
						i := c.FixAs[Nat]("i")
						s := c.TermAs[Nat]("s")
						given := c.Assume()
						l, positive := c.ObtainAs[Nat](
							"some exponent of v up to n is positive",
							"∃l:num. l ≤ n ∧ v(l) ≠ 0",
							By(given, num_segment.FiniteBelow.At(n), nat_sum.EqZero.At(variables, v), peano.SucNotZero.At(s)))
						restore := c.Have(
							"lowering the exponent at l by one and raising it again restores v",
							"∀x:num. v(x) - monomial_var(l, x) + 1 * monomial_var(l, x) = v(x)",
							ByArith(positive, polynomial_algebra.MonomialLowerRaise.At(v, l, c.TermAs[Nat]("1"))))
						lowered := c.TermAs[monomial]("λx:num. v(x) - monomial_var(l, x)")
						loweredDegree := c.Have(
							"the lowered monomial has degree one less",
							"sum({j:num | j ≤ n}, λx:num. v(x) - monomial_var(l, x)) + 1 = sum({j:num | j ≤ n}, v)",
							By(
								positive,
								restore,
								degreeShift.At(lowered, c.TermAs[Nat]("1"), l),
								nat_sum.Congruence.At(
									variables, c.TermAs[monomial]("λx:num. v(x) - monomial_var(l, x) + 1 * monomial_var(l, x)"), v)))
						degree := c.Have(
							"which is s",
							"sum({j:num | j ≤ n}, λx:num. v(x) - monomial_var(l, x)) = s",
							ByArith(loweredDegree, given))
						loweredVanishes := c.Have(
							"the lowered monomial vanishes past n",
							"∀x:num. n < x ⇒ v(x) - monomial_var(l, x) = 0",
							ByArith(given))
						shifted := c.TermAs[monomial]("λx:num. v(x) - monomial_var(l, x) + e * monomial_var(i, x)")
						shiftedVanishes := c.Have(
							"and so does its product with X_i^e",
							"∀x:num. n < x ⇒ v(x) - monomial_var(l, x) + e * monomial_var(i, x) = 0",
							Derive(func(d *Argument) {
								x := d.FixAs[Nat]("x")
								past := d.Assume()
								d.Show(
									"past n the exponent of v is zero and x is not i",
									ByArith(past, given, unit.At(i, x), polynomial_algebra.MonomialVarValues.At(i)))
							}))
						together := c.Have(
							"raising the lowered exponent at l again gives the exponent of v times X_i^e",
							"(λx:num. v(x) - monomial_var(l, x) + e * monomial_var(i, x) + monomial_var(l, x)) = "+
								"(λx:num. v(x) + e * monomial_var(i, x))",
							Funext(),
							Derive(func(d *Argument) {
								x := d.FixAs[Nat]("x")
								d.Show(
									"the exponents add up at every variable",
									ByArith(restore.At(x)))
							}))
						lowerProduct := c.TermAs[_Polynomial](
							"delta_at(λx:num. v(x) - monomial_var(l, x) + e * monomial_var(i, x))")
						c.Do(together.RwRev())
						c.Show(
							"X_l times a member of X(e + s) lies in X(e + s + 1)",
							By(
								given,
								positive,
								past,
								degree,
								loweredVanishes,
								shiftedVanishes,
								ih.At(lowered, i),
								finitelySupported.At(shifted),
								shift.At(shifted, l),
								closure.At(c.TermAs[Nat]("e + s"), l, lowerProduct),
								nat_arith.AddSuc.At(e, s),
								nat_arith.Add1.At(c.TermAs[Nat]("e + s")),
								nat_order.LessEqAdd.At(e, s),
								nat_order.LessEqTrans.At(N0, e, c.TermAs[Nat]("e + s"))))
					})
			}))
		pigeonhole := a.Have(
			"a monomial of degree at least (n + 1)·e has an exponent at least e",
			"∀u:(num → num). (n + 1) * e ≤ sum({j:num | j ≤ n}, u) ⇒ ∃i:num. i ≤ n ∧ e ≤ u(i)",
			Derive(func(b *Argument) {
				u := b.FixAs[monomial]("u")
				large := b.Assume()
				smaller := b.SupposeNot()
				complement := b.TermAs[monomial]("λx:num. e - u(x)")
				filled := b.Have(
					"each exponent tops up to e",
					"∀x:num. x ∈ {j:num | j ≤ n} ⇒ u(x) + (e - u(x)) = e * 1",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("x")
						inRange := c.Assume()
						c.Show(
							"the exponent is below e",
							ByArith(smaller, inRange))
					}))
				count := b.Have(
					"there are n + 1 variables",
					"sum({j:num | j ≤ n}, λx:num. 1) = n + 1",
					By(num_segment.HasSizeBelow.At(n), cardinality.HasSizeDef, nat_sum.SumOfOnes.At(variables)))
				total := b.Have(
					"so the exponents and their top-ups sum to (n + 1)·e",
					"sum({j:num | j ≤ n}, u) + sum({j:num | j ≤ n}, λx:num. e - u(x)) = e * (n + 1)",
					By(
						filled,
						count,
						num_segment.FiniteBelow.At(n),
						nat_sum.Add.At(u, complement, variables),
						nat_sum.Congruence.At(
							variables, b.TermAs[monomial]("λx:num. u(x) + (e - u(x))"), b.TermAs[monomial]("λx:num. e * 1")),
						nat_sum.ScalarLeft.At(e, b.TermAs[monomial]("λx:num. 1"), variables)))
				topUp := b.Have(
					"the top-up at the variable 0 is part of their sum",
					"e - u(0) ≤ sum({j:num | j ≤ n}, λx:num. e - u(x))",
					By(
						num_segment.FiniteBelow.At(n),
						nat_order.ZeroLessEq.At(n),
						nat_sum.TermLeSum.At(complement, variables, b.TermAs[Nat]("0"))))
				b.Show(
					"and it is positive, so the degree is below (n + 1)·e",
					ByArith(smaller, large, topUp, total, nat_order.ZeroLessEq.At(n)))
			}))
		monomialsIn := a.Have(
			"every monomial of degree d ≥ (n + 1)·e lies in X(d)",
			Statement{
				Binders: "∀d:num. ∀m:(num → num).",
				Hypotheses: []string{
					"(n + 1) * e ≤ d",
					"m ∈ monomials({j:num | j ≤ n})",
					"sum({j:num | j ≤ n}, m) = d",
				},
				Conclusion: "delta_at(m) ∈ X(d)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("d")
				m := b.FixAs[monomial]("m")
				given := b.Conjuncts(
					b.Assume(),
					"the degree d is at least (n + 1)·e",
					"m is a monomial in the variables up to n",
					"of degree d")
				i, large := b.ObtainAs[Nat](
					"some exponent of m is at least e",
					"∃i:num. i ≤ n ∧ e ≤ m(i)",
					By(given[0], given[2], pigeonhole.At(m)))
				// Taking e from the exponent at i and giving it back restores m,
				// the exponent at i being at least e.
				restore := polynomial_algebra.MonomialLowerRaise.At(m, i, e)
				support := b.Unfolded(given[1], polynomial_algebra.MonomialsDef)
				vanishes := b.Have(
					"the lowered monomial vanishes past n",
					"∀x:num. n < x ⇒ m(x) - e * monomial_var(i, x) = 0",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("x")
						outside := c.Assume()
						vanishing := c.Have(
							"m vanishes past n",
							"m(x) = 0",
							BySets(outside, support, nat_order.NotLessEq))
						c.Show(
							"so does what is taken from it",
							ByArith(vanishing))
					}))
				lowered := b.TermAs[monomial]("λx:num. m(x) - e * monomial_var(i, x)")
				loweredDegree := b.Have(
					"the lowered monomial has degree d − e",
					"sum({j:num | j ≤ n}, λx:num. m(x) - e * monomial_var(i, x)) + e = d",
					By(large, given[2], restore, degreeShift.At(lowered, e, i)))
				degrees := b.Have(
					"so e + (d − e) is d",
					"e + (d - e) = d ∧ sum({j:num | j ≤ n}, λx:num. m(x) - e * monomial_var(i, x)) = d - e",
					ByArith(loweredDegree, given[0]))
				b.Show(
					"which lies in X(e + (d − e)) = X(d), m being the lowered monomial times X_i^e",
					By(vanishes, restore, large, degrees, raisedMonomials.At(b.TermAs[Nat]("d - e"), lowered, i)))
			}))
		a.Take(a.TermAs[Nat]("(n + 1) * e"))
		a.Show(
			"from degree (n + 1)·e on, a form is the sum of its coefficients times its monomials, each in X",
			Derive(func(b *Argument) {
				d := b.FixAs[Nat]("d")
				large := b.Assume()
				b.Do(Simp(Fwd(set_basic.SubsetDef)))
				P := b.FixAs[_Polynomial]("P")
				formP := b.Assume()
				facts := b.Have(
					"P is a finitely supported function on the monomials into k, nonzero only in degree d",
					"P ∈ finite_supp(M.zero, k, monomials({j:num | j ≤ n})) ∧ "+
						"(∀m:(num → num). P(m) ≠ M.zero ⇒ sum({j:num | j ≤ n}, m) = d)",
					BySets(
						formP,
						homogeneous_polynomial.FormPolynomial,
						homogeneous_polynomial.FormDegree,
						polynomial_algebra.PolynomialAlgebraDef))
				expansion := b.Have(
					"P is the sum of its coefficients times its monomials",
					"P = "+
						"module_sum(fun_add, "+
						"    fun_zero, "+
						"    fun_support(M.zero, P), "+
						"    λm:(num → num). fun_smul(P(m), delta_at(m)))",
					By(
						scalars,
						facts,
						free_module.FreeModuleExpand.At(K, b.TermAs[Set[Fun[Nat, Nat]]]("monomials({j:num | j ≤ n})"), P)))
				beyond := b.Have(
					"d is past N₀",
					"N₀ ≤ d",
					ByArith(past, large))
				space := b.Have(
					"X(d) is a subspace of the forms of degree d",
					"submodule(«hilbertCoefficients», «formSpace»(d), X(d))",
					By(beyond, subspace.At(d)))
				terms := b.Have(
					"each coefficient times its monomial lies in X(d)",
					"∀m:(num → num). m ∈ fun_support(M.zero, P) ⇒ fun_smul(P(m), delta_at(m)) ∈ X(d)",
					Derive(func(c *Argument) {
						m := c.FixAs[monomial]("m")
						nonzero := c.Assume()
						term := c.Have(
							"m is a monomial of degree d with its coefficient in k",
							"m ∈ monomials({j:num | j ≤ n}) ∧ sum({j:num | j ≤ n}, m) = d ∧ P(m) ∈ k",
							By(nonzero, facts, function_module.FiniteSuppMember, set_basic.SubsetDef))
						c.Do(Simp(Fwd(function_module.FunSmulDef)))
						c.Show(
							"a scalar multiple of a member of the subspace X(d)",
							By(
								large,
								term,
								space,
								monomialsIn.At(d, m),
								submodule.SubmoduleSmul.At(
									K,
									c.TermAs[module_record.ModuleOps[A, _Polynomial]]("«formSpace»(d)"),
									c.TermAs[Set[_Polynomial]]("X(d)"),
									c.TermAs[A]("P(m)"),
									c.TermAs[_Polynomial]("delta_at(m)"))))
					}))
				module := b.Have(
					"the forms of degree d are a vector space over k",
					"module_on(«hilbertCoefficients», «formSpace»(d))",
					By(subK, Read(FormsSubspace, M).At(k, n, d)))
				finite := b.Have(
					"P has finitely many monomials",
					"finite(fun_support(M.zero, P))",
					By(facts, function_module.FiniteSuppMember))
				b.Show(
					"so the sum lies in X(d)",
					By(
						terms,
						expansion,
						module,
						finite,
						space,
						submodule.SubmoduleModuleSum.At(
							K,
							b.TermAs[module_record.ModuleOps[A, _Polynomial]]("«formSpace»(d)"),
							b.TermAs[Set[_Polynomial]]("X(d)"),
							b.TermAs[Set[Fun[Nat, Nat]]]("fun_support(M.zero, P)"),
							b.TermAs[Fun[Fun[Nat, Nat], _Polynomial]]("λm:(num → num). fun_smul(P(m), delta_at(m))"))))
			}))
	}),
})}

// IdealVariablePowersGenerate — an ideal I of the polynomials over a
// subfield k in the variables up to n that holds a power of every variable
// holds every form of large degree: the forms of degree d in I are a
// subspace of the forms of degree d (FormsSubspace),
// closed under the variables since I is an ideal, and a power Xᵢᵃ is a form
// of degree a, so VariablePowersGenerate applies to them.
var IdealVariablePowersGenerate = idealVariablePowersGenerateThm{family.Add(registry.ProofEntry{
	Name: "IdealVariablePowersGenerate",
	Key:  "prop_4293437b38c5a308",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀k:set(A). ∀n:num. ∀I:set((num → num) → A).",
		Hypotheses: []string{
			"subfield(M, k)",
			"ring_ideal(«polynomials», I)",
			"∀i:num. i ≤ n ⇒ ∃a:num. «power»(i, a) ∈ I",
		},
		Conclusion: "∃T:num. ∀d:num. " +
			"    T ≤ d ⇒ ∀H:((num → num) → A). homogeneous_polynomial(«hilbertCoefficients», n, d, H) ⇒ H ∈ I",
		Abbrev: Abbrev{
			{Name: "forms", Text: "λd:num. " +
				"    {P:(num → num) → A | homogeneous_polynomial(«hilbertCoefficients», n, d, P)}"},
			{Name: "formSpace", Text: "λd:num. " +
				"    mk_module(fun_add, " +
				"        fun_zero, " +
				"        fun_neg, " +
				"        λa:A. λP:((num → num) → A). λm:(num → num). a * P(m), " +
				"        «forms»(d))"},
			{Name: "power", Text: "λl:num. λs:num. " +
				"    monoid_pow(polynomial_algebra_mul(«hilbertCoefficients»), " +
				"        polynomial_algebra_one(«hilbertCoefficients»), " +
				"        polynomial_algebra_var(«hilbertCoefficients», l), " +
				"        s)"},
		},
	}, func(
		a *Argument,
		M field.FieldFact[on.M],
		k *Expr[Set[A]],
		n *Expr[Nat],
		I *Expr[Set[_Polynomial]],
		subK, ideal, powers Fact,
	) {
		K := a.TermAs[module_record.RingOps[A]]("«hilbertCoefficients»")
		graded := a.TermAs[Fun2[Nat, _Polynomial, Bool]]("λd:num. «forms»(d) ∩ I")
		scalars := a.Have(
			"k is a commutative ring",
			"comm_ring_on(«hilbertCoefficients»)",
			By(subK, field.SubfieldCommRing.Read(M).At(k)))
		subspaces := a.Have(
			"the forms of each degree in I are a subspace of the forms of that degree",
			"∀d:num. 0 ≤ d ⇒ submodule(«hilbertCoefficients», «formSpace»(d), «forms»(d) ∩ I)",
			Derive(func(b *Argument) {
				d := b.FixAs[Nat]("d")
				b.Assume()
				b.Show(
					"I is an ideal",
					By(subK, ideal, FormsSubspace.Read(M).At(k, n, d)))
			}))
		closed := a.Have(
			"multiplying a form of degree d in I by a variable gives a form of degree d + 1 in I",
			Statement{
				Binders:    "∀d i:num. ∀H:((num → num) → A).",
				Hypotheses: []string{"0 ≤ d", "i ≤ n", "H ∈ «forms»(d) ∩ I"},
				Conclusion: "polynomial_algebra_mul(«hilbertCoefficients», " +
					"    polynomial_algebra_var(«hilbertCoefficients», i), " +
					"    H) ∈ " +
					"«forms»(d + 1) ∩ I",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[Nat]("d")
				i := b.FixAs[Nat]("i")
				H := b.FixAs[_Polynomial]("H")
				given := b.Assume()
				variable := b.TermAs[_Polynomial]("polynomial_algebra_var(«hilbertCoefficients», i)")
				variableForm := b.Have(
					"the variable Xᵢ is a form of degree one",
					"homogeneous_polynomial(«hilbertCoefficients», "+
						"    n, "+
						"    1, "+
						"    polynomial_algebra_var(«hilbertCoefficients», i))",
					By(scalars, given, homogeneous_polynomial.FormVariable.At(K, n, i)))
				product := b.Have(
					"so Xᵢ·H is a form of degree d + 1",
					"homogeneous_polynomial(«hilbertCoefficients», "+
						"    n, "+
						"    d + 1, "+
						"    polynomial_algebra_mul(«hilbertCoefficients», "+
						"        polynomial_algebra_var(«hilbertCoefficients», i), "+
						"        H))",
					BySets(
						scalars,
						given,
						variableForm,
						homogeneous_polynomial.FormProduct.At(K, n, b.TermAs[Nat]("1"), d, variable, H),
						nat_arith.AddSym.At(b.TermAs[Nat]("1"), d)))
				inIdeal := b.Have(
					"and it lies in the ideal I",
					"polynomial_algebra_mul(«hilbertCoefficients», "+
						"    polynomial_algebra_var(«hilbertCoefficients», i), "+
						"    H) ∈ "+
						"I",
					BySets(
						given,
						ideal,
						variableForm,
						homogeneous_polynomial.FormPolynomial.At(K, n, b.TermAs[Nat]("1"), variable),
						At(ring_ideal.IdealMul.Inst[_Polynomial](), b.Term("«polynomials»"), I, variable, H)))
				b.Show(
					"a form of degree d + 1 in I",
					BySets(inIdeal, product))
			}))
		powerForms := a.Have(
			"each variable has a power in I, a form of its exponent's degree",
			"∀i:num. i ≤ n ⇒ ∃a:num. 0 ≤ a ∧ «power»(i, a) ∈ «forms»(a) ∩ I",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				upTo := b.Assume()
				e, inI := b.ObtainAs[Nat](
					"Xᵢ has a power in I",
					"∃e:num. «power»(i, e) ∈ I",
					By(powers.At(i), upTo))
				b.Take(e)
				form := b.Have(
					"Xᵢ^e is a form of degree e",
					"homogeneous_polynomial(«hilbertCoefficients», n, e, «power»(i, e))",
					ByArith(
						scalars,
						upTo,
						homogeneous_polynomial.FormVariable.At(K, n, i),
						homogeneous_polynomial.FormPower.At(
							K,
							n,
							b.TermAs[Nat]("1"),
							b.TermAs[_Polynomial]("polynomial_algebra_var(«hilbertCoefficients», i)"),
							e),
						nat_arith.MulOne.At(e)))
				b.Show(
					"so it lies among the forms of degree e in I",
					BySets(inI, form, nat_order.ZeroLessEq.At(e)))
			}))
		T, large := a.ObtainAs[Nat](
			"the forms of each degree in I hold every form of large degree",
			"∃T:num. ∀d:num. T ≤ d ⇒ «forms»(d) ⊆ «forms»(d) ∩ I",
			By(
				M,
				closed,
				powerForms,
				subspaces,
				subK,
				VariablePowersGenerate.Read(M).At(k, n, a.TermAs[Nat]("0"), graded)))
		a.Take(T)
		a.Show(
			"so every form of degree at least T lies in I",
			Derive(func(b *Argument) {
				d := b.FixAs[Nat]("d")
				from := b.Assume()
				b.FixAs[_Polynomial]("H")
				form := b.Assume()
				b.Show(
					"H is a form of degree d",
					BySets(large.At(d), from, form))
			}))
	}),
})}

// FormsPrimeMissingVariable — over a field, the ideal that r ≤ n forms of
// positive degree generate among the polynomials in the variables up to n
// lies in a prime ideal missing one of the variables. Were there a power of
// every variable in the ideal, it would hold every form of some degree T on
// (IdealVariablePowersGenerate), and every polynomial of degree at most D
// would combine the products xᵃ·P^β with xᵃ of degree at most T, fewer than
// the monomials of degree at most D once D is large; so some variable has
// no power in the ideal, and a prime holding the ideal misses it
// (ring_ideal.PrimeAvoidingPowers).
var FormsPrimeMissingVariable = formsPrimeMissingVariableThm{family.Add(registry.ProofEntry{
	Name: "FormsPrimeMissingVariable",
	Key:  "prop_11777b40722746f1",
	Build: family.Sections(Statement{
		Binders: "∀M:field_on(A). ∀n r:num. ∀P:(num → (num → num) → A).",
		Hypotheses: []string{
			"r ≤ n",
			"∀j:num. j < r ⇒ ∃e:num. 0 < e ∧ homogeneous_polynomial(field_ring(M), n, e, P(j))",
		},
		Conclusion: "∃i:num. ∃p:set((num → num) → A). " +
			"    i ≤ n ∧ " +
			"    prime_ideal(polynomial_algebra_ring(field_ring(M), {k:num | k ≤ n}), p) ∧ " +
			"    image(P, {j:num | j < r}) ⊆ p ∧ " +
			"    polynomial_algebra_var(field_ring(M), i) ∉ p",
		Abbrev: Abbrev{
			{Name: "polynomialRing", Text: "polynomial_algebra_ring(R, {i:num | i ≤ n})"},
			{Name: "polynomialSpace", Text: "scalar_restriction(polynomial_algebra_const(R), " +
				"    regular_module(«polynomialRing»))"},
			{Name: "product", Text: "λp:prod(num → num, num → num). " +
				"    «polynomialRing».mul(delta_at(R.zero, R.one, fst(p)), " +
				"        monomial_eval(«polynomialRing», P, snd(p)))"},
			{Name: "products", Text: "λB:num. " +
				"    image(«product», set_cross(bounded_monomials(n + 1, T), bounded_monomials(r, B)))"},
			{Name: "productSpan", Text: "λB:num. module_span(R, «polynomialSpace», «products»(B))"},
			{Name: "ideal", Text: "ideal_span(«polynomialRing», image(P, {j:num | j < r}))"},
			{Name: "free", Text: "λB:num. free_module_record(R, bounded_monomials(n + 1, B))"},
			{Name: "deltas", Text: "λB:num. " +
				"    image(λm:(num → num). delta_at(R.zero, R.one, m), bounded_monomials(n + 1, B))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			type monomial = Fun[Nat, Nat]
			type pair = Prod[monomial, monomial]
			type ringOps = module_record.RingOps[A]
			type polynomialOps = module_record.RingOps[_Polynomial]
			type moduleOps = module_record.ModuleOps[A, _Polynomial]

			growth := ctx.Lemma(Statement{
				Binders: "∀n r b d:num.",
				Hypotheses: []string{
					"r ≤ n",
					"d = b * (n + 2) ^ r",
				},
				Conclusion: "b * ((n + 1) * d + 1) ^ r < (d + 1) ^ (n + 1)",
			},
				func(a *Argument, n, r, b, d *Expr[Nat], fewer, base Fact) {
					widened := a.Have(
						"(n + 1)·d + 1 is at most (n + 2)·(d + 1)",
						"(n + 1) * d + 1 ≤ (n + 2) * (d + 1)",
						ByArith(Normalized))
					powered := a.Have(
						"so its r-th power is at most (n + 2)^r·(d + 1)^r",
						"((n + 1) * d + 1) ^ r ≤ (n + 2) ^ r * (d + 1) ^ r",
						By(
							widened,
							nat_order.PowBaseMonotone.At(
								a.TermAs[Nat]("(n + 1) * d + 1"), a.TermAs[Nat]("(n + 2) * (d + 1)"), r),
							nat_arith.MulPowDistrib.At(a.TermAs[Nat]("n + 2"), a.TermAs[Nat]("d + 1"), r)))
					exponent := a.Have(
						"r < n + 1 bounds (d + 1)^(r + 1) by (d + 1)^(n + 1)",
						"(d + 1) ^ (r + 1) ≤ (d + 1) ^ (n + 1)",
						ByArith(
							Normalized,
							fewer,
							nat_order.LessEqPow.At(a.TermAs[Nat]("d + 1"), a.TermAs[Nat]("r + 1"), a.TermAs[Nat]("n + 1"))))
					a.Show(
						"b·(n + 2)^r is d, so b·((n + 1)·d + 1)^r is at most d·(d + 1)^r, below (d + 1)^(r + 1)",
						ByArith(
							Normalized,
							powered,
							exponent,
							base,
							nat_order.PowPositive.At(a.TermAs[Nat]("d + 1"), r),
							nat_arith.PowAdd.At(a.TermAs[Nat]("d + 1"), r, a.TermAs[Nat]("1")),
							nat_arith.PowOne))
				})

			productsIn := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). ∀n r T:num. ∀P:(num → (num → num) → A). ∀B:num.",
				Hypotheses: []string{
					"∀j:num. j < r ⇒ P(j) ∈ «polynomialRing».carrier",
				},
				Conclusion: "«products»(B) ⊆ «polynomialRing».carrier",
			},
				func(
					a *Argument,
					R comm_ring.CommRingFact[on.R],
					n, r, T *Expr[Nat],
					P *Arrow2[Nat, monomial, A],
					generators Fact,
					B *Expr[Nat],
				) {
					ring := a.TermAs[ringOps]("R")
					variables := a.TermAs[Set[Nat]]("{i:num | i ≤ n}")
					polynomialRing := a.TermAs[polynomialOps]("«polynomialRing»")
					low := a.TermAs[Set[monomial]]("bounded_monomials(n + 1, T)")
					exponents := a.TermAs[Set[monomial]]("bounded_monomials(r, B)")
					each := a.Have(
						"xᵃ·P^β is a polynomial for a of degree at most T and β of degree at most B",
						Statement{
							Binders: "∀a b:(num → num).",
							Hypotheses: []string{
								"a ∈ bounded_monomials(n + 1, T)",
								"b ∈ bounded_monomials(r, B)",
							},
							Conclusion: "«polynomialRing».mul(delta_at(R.zero, R.one, a), " +
								"    monomial_eval(«polynomialRing», P, b)) ∈ " +
								"«polynomialRing».carrier",
						},
						Derive(func(c *Argument) {
							x := c.FixAs[monomial]("a")
							y := c.FixAs[monomial]("b")
							bounded := c.Assume()
							sameVariables := c.Have(
								"the variables below n + 1 are those up to n",
								"{i:num | i < n + 1} = {i:num | i ≤ n}",
								BySets(Normalized, nat_order.LessThanSucIffLessEq, nat_arith.Add1))
							delta := c.Have(
								"xᵃ is a polynomial in the variables up to n",
								"delta_at(R.zero, R.one, a) ∈ «polynomialRing».carrier",
								BySets(
									Normalized,
									R,
									sameVariables,
									bounded,
									polynomial_encoding.BoundedMonomialsAreMonomials.At(c.TermAs[Nat]("n + 1"), T),
									polynomial_algebra.PolynomialAlgebraRingDef.At(ring, variables),
									polynomial_algebra.PolynomialAlgebraDef.At(ring, variables),
									free_module.DeltaAtIn.Read(R).At(c.TermAs[Set[monomial]]("monomials({i:num | i ≤ n})"), x)))
							exponent := c.Have(
								"β is a monomial of the r indices",
								"b ∈ monomials({j:num | j < r})",
								BySets(Normalized, bounded, polynomial_encoding.BoundedMonomialsAreMonomials.At(r, B)))
							indexed := c.Have(
								"P(j) is a polynomial for each index j",
								"∀j:num. j ∈ {j:num | j < r} ⇒ P(j) ∈ «polynomialRing».carrier",
								BySets(Normalized, generators))
							c.Show(
								"so P^β is a polynomial, and so is the product",
								By(
									R,
									indexed,
									delta,
									exponent,
									polynomial_algebra.PolynomialAlgebraCommRingOn.At(ring, variables),
									polynomial_algebra_evaluation.MonomialEvalIn.At(
										polynomialRing, c.TermAs[Set[Nat]]("{j:num | j < r}"), P, y),
									At(
										comm_ring.MulIn.Inst[_Polynomial](),
										polynomialRing,
										c.TermAs[_Polynomial]("delta_at(R.zero, R.one, a)"),
										c.TermAs[_Polynomial]("monomial_eval(«polynomialRing», P, b)"))))
						}))
					cross := a.TermAs[Set[pair]]("set_cross(bounded_monomials(n + 1, T), bounded_monomials(r, B))")
					atPairs := a.Have(
						"so the product at each pair of the cross product is a polynomial",
						Statement{
							Binders: "∀p:prod(num → num, num → num).",
							Hypotheses: []string{
								"p ∈ set_cross(bounded_monomials(n + 1, T), bounded_monomials(r, B))",
							},
							Conclusion: "«product»(p) ∈ «polynomialRing».carrier",
						},
						Derive(func(c *Argument) {
							p := c.FixAs[pair]("p")
							inCross := c.Assume()
							c.Show(
								"its two components are bounded",
								By(
									each.At(c.TermAs[monomial]("fst(p)"), c.TermAs[monomial]("snd(p)")),
									inCross,
									set_product.InCrossProjections.At(low, exponents, p)))
						}))
					a.Show(
						"and the products are polynomials",
						By(
							atPairs,
							set_image.ImageSubsetIff.At(
								a.TermAs[Fun[pair, _Polynomial]]("«product»"),
								cross,
								a.TermAs[Set[_Polynomial]]("«polynomialRing».carrier"))))
				})

			shiftSpan := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). ∀n r T:num. ∀P:(num → (num → num) → A). ∀B j:num.",
				Hypotheses: []string{
					"∀k:num. k < r ⇒ P(k) ∈ «polynomialRing».carrier",
					"j < r",
				},
				Conclusion: "image(λh:((num → num) → A). «polynomialRing».mul(P(j), h), «productSpan»(B)) ⊆ " +
					"«productSpan»(B + 1)",
			},
				func(
					a *Argument,
					R comm_ring.CommRingFact[on.R],
					n, r, T *Expr[Nat],
					P *Arrow2[Nat, monomial, A],
					generators Fact,
					B, j *Expr[Nat],
					below Fact,
				) {
					ring := a.TermAs[ringOps]("R")
					variables := a.TermAs[Set[Nat]]("{i:num | i ≤ n}")
					indices := a.TermAs[Set[Nat]]("{k:num | k < r}")
					polynomialRing := a.TermAs[polynomialOps]("«polynomialRing»")
					space := a.TermAs[moduleOps]("«polynomialSpace»")
					low := a.TermAs[Set[monomial]]("bounded_monomials(n + 1, T)")
					exponents := a.TermAs[Set[monomial]]("bounded_monomials(r, B)")
					raisedExponents := a.TermAs[Set[monomial]]("bounded_monomials(r, B + 1)")
					cross := a.TermAs[Set[pair]]("set_cross(bounded_monomials(n + 1, T), bounded_monomials(r, B))")
					raisedCross := a.TermAs[Set[pair]](
						"set_cross(bounded_monomials(n + 1, T), bounded_monomials(r, B + 1))")
					product := a.TermAs[Fun[pair, _Polynomial]]("«product»")
					times := a.TermAs[Fun[_Polynomial, _Polynomial]](
						"λh:((num → num) → A). «polynomialRing».mul(P(j), h)")
					generator := a.TermAs[_Polynomial]("P(j)")
					each := a.Have(
						"P(j) times xᵃ·P^β is xᵃ·P^β′, where β′ raises β at j, of degree one more",
						Statement{
							Binders: "∀a b:(num → num).",
							Hypotheses: []string{
								"a ∈ bounded_monomials(n + 1, T)",
								"b ∈ bounded_monomials(r, B)",
							},
							Conclusion: "«polynomialRing».mul(P(j), «product»((a, b))) ∈ «products»(B + 1)",
						},
						Derive(func(c *Argument) {
							x := c.FixAs[monomial]("a")
							y := c.FixAs[monomial]("b")
							bounded := c.Assume()
							raised := c.TermAs[monomial]("λi:num. b(i) + monomial_var(j, i)")
							exponent := c.Have(
								"β is a monomial of the r indices",
								"b ∈ monomials({k:num | k < r})",
								BySets(Normalized, bounded, polynomial_encoding.BoundedMonomialsAreMonomials.At(r, B)))
							indexed := c.Have(
								"P(k) is a polynomial for each index k",
								"∀k:num. k ∈ {k:num | k < r} ⇒ P(k) ∈ «polynomialRing».carrier",
								BySets(Normalized, generators))
							sameVariables := c.Have(
								"the variables below n + 1 are those up to n",
								"{i:num | i < n + 1} = {i:num | i ≤ n}",
								BySets(Normalized, nat_order.LessThanSucIffLessEq, nat_arith.Add1))
							delta := c.Have(
								"xᵃ is a polynomial in the variables up to n",
								"delta_at(R.zero, R.one, a) ∈ «polynomialRing».carrier",
								BySets(
									Normalized,
									R,
									sameVariables,
									bounded,
									polynomial_encoding.BoundedMonomialsAreMonomials.At(c.TermAs[Nat]("n + 1"), T),
									polynomial_algebra.PolynomialAlgebraRingDef.At(ring, variables),
									polynomial_algebra.PolynomialAlgebraDef.At(ring, variables),
									free_module.DeltaAtIn.Read(R).At(c.TermAs[Set[monomial]]("monomials({i:num | i ≤ n})"), x)))
							power := c.Have(
								"P^β is a polynomial",
								"monomial_eval(«polynomialRing», P, b) ∈ «polynomialRing».carrier",
								By(
									R,
									exponent,
									indexed,
									polynomial_algebra.PolynomialAlgebraCommRingOn.At(ring, variables),
									polynomial_algebra_evaluation.MonomialEvalIn.At(polynomialRing, indices, P, y)))
							shifted := c.Have(
								"raising β at j multiplies P^β by P(j)",
								"monomial_eval(«polynomialRing», P, λi:num. b(i) + monomial_var(j, i)) = "+
									"«polynomialRing».mul(P(j), monomial_eval(«polynomialRing», P, b))",
								By(
									R,
									generators.At(j),
									below,
									exponent,
									indexed,
									polynomial_algebra.PolynomialAlgebraCommRingOn.At(ring, variables),
									polynomial_algebra_evaluation.MonomialEvalShift.At(polynomialRing, indices, P, y, j)))
							equal := c.Have(
								"so P(j)·xᵃ·P^β is the product at (a, β′)",
								"«polynomialRing».mul(P(j), «product»((a, b))) = «product»((a, λi:num. b(i) + monomial_var(j, i)))",
								ByArith(
									Normalized,
									R,
									generators.At(j),
									below,
									shifted,
									delta,
									power,
									polynomial_algebra.PolynomialAlgebraCommRingOn.At(ring, variables),
									pairs.Fst,
									pairs.Snd))
							raisedIn := c.Have(
								"and β′, of degree at most B + 1, makes (a, β′) a pair of the cross product at B + 1",
								"(a, λi:num. b(i) + monomial_var(j, i)) ∈ "+
									"set_cross(bounded_monomials(n + 1, T), bounded_monomials(r, B + 1))",
								By(
									below,
									bounded,
									polynomial_encoding.BoundedMonomialsRaise.At(r, B, j, y),
									set_product.InCross.At(low, raisedExponents, x, raised)))
							c.Show(
								"so it is one of the products at B + 1",
								By(
									equal,
									raisedIn,
									set_image.FunInImage.At(
										product, raisedCross, c.TermAs[pair]("(a, λi:num. b(i) + monomial_var(j, i))"))))
						}))
					products := a.Have(
						"P(j) times a product at B is a product at B + 1",
						"image(λh:((num → num) → A). «polynomialRing».mul(P(j), h), «products»(B)) ⊆ «products»(B + 1)",
						Derive(func(c *Argument) {
							pairsIn := c.Have(
								"at each pair of the cross product at B",
								Statement{
									Binders: "∀p:prod(num → num, num → num).",
									Hypotheses: []string{
										"p ∈ set_cross(bounded_monomials(n + 1, T), bounded_monomials(r, B))",
									},
									Conclusion: "«polynomialRing».mul(P(j), «product»(p)) ∈ «products»(B + 1)",
								},
								Derive(func(e *Argument) {
									p := e.FixAs[pair]("p")
									inCross := e.Assume()
									e.Show(
										"its components are bounded",
										By(
											each.At(e.TermAs[monomial]("fst(p)"), e.TermAs[monomial]("snd(p)")),
											inCross,
											set_product.InCrossProjections.At(low, exponents, p),
											pairs.PairEta.At(p)))
								}))
							composite := c.Have(
								"multiplying the products by P(j) is one map on the pairs",
								"(λh:((num → num) → A). «polynomialRing».mul(P(j), h)) ∘ «product» = "+
									"λp:prod(num → num, num → num). «polynomialRing».mul(P(j), «product»(p))",
								Funext(),
								By(functions.ComposeApply.At(times, product)))
							c.Show(
								"so its image lies among the products at B + 1",
								By(
									pairsIn,
									composite,
									set_image.ImageCompose.At(times, product, cross),
									set_image.ImageSubsetIff.At(
										c.TermAs[Fun[pair, _Polynomial]](
											"λp:prod(num → num, num → num). «polynomialRing».mul(P(j), «product»(p))"),
										cross,
										c.TermAs[Set[_Polynomial]]("«products»(B + 1)"))))
						}))
					constants := a.Have(
						"the constants are a ring homomorphism into the polynomials",
						"ring_homomorphism(R, «polynomialRing», polynomial_algebra_const(R))",
						By(R, polynomial_algebra.PolynomialAlgebraConstHom.At(ring, variables)))
					polynomialModule := a.Have(
						"so the polynomials are an R-module, on the ring's carrier",
						"module_on(R, «polynomialSpace») ∧ «polynomialSpace».carrier = «polynomialRing».carrier",
						By(
							R,
							constants,
							hom_module.RestrictScalarsModuleOn,
							module.RegularModuleOn.At(polynomialRing),
							module_record.ScalarRestrictionDef,
							module_record.RegularModuleDef.At(polynomialRing),
							polynomial_algebra.PolynomialAlgebraCommRingOn.At(ring, variables)))
					linear := a.Have(
						"multiplication by P(j) is R-linear",
						"module_homomorphism(R, "+
							"    «polynomialSpace», "+
							"    «polynomialSpace», "+
							"    λh:((num → num) → A). «polynomialRing».mul(P(j), h))",
						By(
							generators.At(j),
							below,
							constants,
							hom_module.ScalarRestrictedProductLinear.At(
								ring, polynomialRing, a.TermAs[Fun[A, _Polynomial]]("polynomial_algebra_const(R)"), generator)))
					inside := a.Have(
						"the products at B and at B + 1 are polynomials",
						"«products»(B) ⊆ «polynomialSpace».carrier ∧ «products»(B + 1) ⊆ «polynomialSpace».carrier",
						By(R, generators, polynomialModule, At(productsIn, ring, n, r, T, P)))
					into := a.Have(
						"so P(j) times a product at B lies in the span at B + 1",
						"image(λh:((num → num) → A). «polynomialRing».mul(P(j), h), «products»(B)) ⊆ «productSpan»(B + 1)",
						By(
							products,
							submodule.SubsetSpan.At(ring, space, a.TermAs[Set[_Polynomial]]("«products»(B + 1)")),
							set_order.SubsetTrans.At(
								a.TermAs[Set[_Polynomial]](
									"image(λh:((num → num) → A). «polynomialRing».mul(P(j), h), «products»(B))"),
								a.TermAs[Set[_Polynomial]]("«products»(B + 1)"),
								a.TermAs[Set[_Polynomial]]("«productSpan»(B + 1)"))))
					span := a.Have(
						"the span at B + 1 is a submodule",
						"submodule(R, «polynomialSpace», «productSpan»(B + 1))",
						By(
							polynomialModule,
							inside,
							submodule.SpanSubmodule.At(ring, space, a.TermAs[Set[_Polynomial]]("«products»(B + 1)"))))
					a.Show(
						"and P(j) times a combination of products at B, by linearity, too",
						By(
							into,
							span,
							inside,
							linear,
							linear_independence.HomSpanInSubmodule.At(
								ring,
								space,
								space,
								times,
								a.TermAs[Set[_Polynomial]]("«products»(B)"),
								a.TermAs[Set[_Polynomial]]("«productSpan»(B + 1)"))))
				})

			lowDegree := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). ∀n r T B:num. ∀P:(num → (num → num) → A). ∀h:((num → num) → A).",
				Hypotheses: []string{
					"∀j:num. j < r ⇒ P(j) ∈ «polynomialRing».carrier",
					"polynomial_bound(R, n + 1, T, h)",
				},
				Conclusion: "h ∈ «productSpan»(B)",
			},
				func(
					a *Argument,
					R comm_ring.CommRingFact[on.R],
					n, r, T, B *Expr[Nat],
					P *Arrow2[Nat, monomial, A],
					h *Arrow[monomial, A],
					generators, bounded Fact,
				) {
					ring := a.TermAs[ringOps]("R")
					variables := a.TermAs[Set[Nat]]("{i:num | i ≤ n}")
					polynomialRing := a.TermAs[polynomialOps]("«polynomialRing»")
					space := a.TermAs[moduleOps]("«polynomialSpace»")
					free := a.TermAs[moduleOps]("«free»(T)")
					low := a.TermAs[Set[monomial]]("bounded_monomials(n + 1, T)")
					exponents := a.TermAs[Set[monomial]]("bounded_monomials(r, B)")
					cross := a.TermAs[Set[pair]]("set_cross(bounded_monomials(n + 1, T), bounded_monomials(r, B))")
					deltas := a.TermAs[Set[_Polynomial]]("«deltas»(T)")
					products := a.TermAs[Set[_Polynomial]]("«products»(B)")
					identity := a.TermAs[Fun[_Polynomial, _Polynomial]]("λf:((num → num) → A). f")
					zero := a.TermAs[monomial]("λi:num. 0")
					zeroBounded := a.Have(
						"the zero exponent has degree zero, at most B",
						"(λi:num. 0) ∈ bounded_monomials(r, B)",
						Unfold(polynomial_encoding.BoundedMonomialsDef),
						Derive(func(c *Argument) {
							zeroSum := c.Have(
								"zero exponents sum to zero",
								"Σ_{i<r} 0 = 0",
								By(
									nat_sum.SumConst.At(c.TermAs[Set[Nat]]("{j:num | j < r}"), c.TermAs[Nat]("0")),
									num_segment.FiniteBelowStrict.At(r),
									nat_arith.MulZero))
							c.Show(
								"so it is a bounded monomial",
								BySets(Normalized, zeroSum, nat_order.ZeroLessEq.At(B)))
						}))
					emptySupport := a.Have(
						"the zero exponent has empty support",
						"fun_support(0, λi:num. 0) = ∅",
						Unfold(functions.FunSupportDef),
						BySets(Normalized))
					unit := a.Have(
						"so P raised to it is the empty product, one",
						"monomial_eval(«polynomialRing», P, λi:num. 0) = «polynomialRing».one",
						Unfold(polynomial_algebra_evaluation.MonomialEvalDef),
						emptySupport.Rw(),
						By(finite_sum.ModuleSumEmpty))
					eachDelta := a.Have(
						"xᵐ for m of degree at most T is the product at (m, 0)",
						"∀m:(num → num). m ∈ bounded_monomials(n + 1, T) ⇒ delta_at(R.zero, R.one, m) ∈ «products»(B)",
						Derive(func(c *Argument) {
							m := c.FixAs[monomial]("m")
							inLow := c.Assume()
							inCross := c.Have(
								"(m, 0) is a pair of the cross product",
								"(m, λi:num. 0) ∈ set_cross(bounded_monomials(n + 1, T), bounded_monomials(r, B))",
								By(inLow, zeroBounded, set_product.InCross.At(low, exponents, m, zero)))
							sameVariables := c.Have(
								"the variables below n + 1 are those up to n",
								"{i:num | i < n + 1} = {i:num | i ≤ n}",
								BySets(Normalized, nat_order.LessThanSucIffLessEq, nat_arith.Add1))
							delta := c.Have(
								"xᵐ is a polynomial in the variables up to n",
								"delta_at(R.zero, R.one, m) ∈ «polynomialRing».carrier",
								BySets(
									Normalized,
									R,
									sameVariables,
									inLow,
									polynomial_encoding.BoundedMonomialsAreMonomials.At(c.TermAs[Nat]("n + 1"), T),
									polynomial_algebra.PolynomialAlgebraRingDef.At(ring, variables),
									polynomial_algebra.PolynomialAlgebraDef.At(ring, variables),
									free_module.DeltaAtIn.Read(R).At(c.TermAs[Set[monomial]]("monomials({i:num | i ≤ n})"), m)))
							value := c.Have(
								"the product at (m, 0) is xᵐ·1",
								"«product»((m, λi:num. 0)) = delta_at(R.zero, R.one, m)",
								ByArith(
									Normalized,
									R,
									delta,
									unit,
									polynomial_algebra.PolynomialAlgebraCommRingOn.At(ring, variables),
									pairs.Fst,
									pairs.Snd))
							c.Show(
								"so xᵐ is one of the products",
								By(
									value,
									inCross,
									set_image.FunInImage.At(
										c.TermAs[Fun[pair, _Polynomial]]("«product»"), cross, c.TermAs[pair]("(m, λi:num. 0)"))))
						}))
					deltasIn := a.Have(
						"the monomials of degree at most T are among the products",
						"«deltas»(T) ⊆ «products»(B)",
						By(
							eachDelta,
							set_image.ImageSubsetIff.At(
								a.TermAs[Fun[monomial, _Polynomial]]("λm:(num → num). delta_at(R.zero, R.one, m)"),
								low,
								products)))
					basis := a.Have(
						"they are a basis of the free module on the monomials of degree at most T",
						"module_basis(R, «free»(T), «deltas»(T))",
						By(R, free_module.DeltaAtBasis.Read(R).At(low)))
					sameVariables := a.Have(
						"the variables below n + 1 are those up to n",
						"{i:num | i < n + 1} = {i:num | i ≤ n}",
						BySets(nat_order.LessThanSucIffLessEq, nat_arith.Add1))
					inclusion := a.Have(
						"which includes linearly into the polynomials",
						"module_homomorphism(R, «free»(T), «polynomialSpace», λf:((num → num) → A). f)",
						By(
							R,
							sameVariables,
							polynomial_encoding.BoundedFreeModuleInclusion.Read(R).At(a.TermAs[Nat]("n + 1"), T)))
					spanned := a.Have(
						"h, of degree at most T, is a combination of those monomials",
						"h ∈ module_span(R, «free»(T), «deltas»(T))",
						BySets(
							Normalized,
							bounded,
							basis,
							polynomial_encoding.BoundedFreeModuleCarrier.At(ring, a.TermAs[Nat]("n + 1"), T),
							linear_independence.ModuleBasisDef.At(ring, free, deltas)))
					productsSpace := a.Have(
						"the products are polynomials",
						"«products»(B) ⊆ «polynomialSpace».carrier",
						By(
							R,
							generators,
							At(productsIn, ring, n, r, T, P),
							module_record.ScalarRestrictionDef,
							module_record.RegularModuleDef.At(polynomialRing)))
					imageIn := a.Have(
						"so the monomials of degree at most T lie in the span of the products",
						"image(λf:((num → num) → A). f, «deltas»(T)) ⊆ «productSpan»(B)",
						By(
							deltasIn,
							set_image.ImageIdentity.At(deltas),
							submodule.SubsetSpan.At(ring, space, products),
							set_order.SubsetTrans.At(deltas, products, a.TermAs[Set[_Polynomial]]("«productSpan»(B)"))))
					span := a.Have(
						"which is a submodule of the polynomials",
						"submodule(R, «polynomialSpace», «productSpan»(B))",
						By(
							productsSpace,
							module_homomorphism.HomTarget.Read(inclusion),
							submodule.SpanSubmodule.At(ring, space, products)))
					a.Show(
						"so the inclusion carries their span, h among it, into the span of the products",
						By(
							spanned,
							imageIn,
							span,
							basis,
							inclusion,
							linear_independence.HomSpanInSubmodule.At(
								ring, free, space, identity, deltas, a.TermAs[Set[_Polynomial]]("«productSpan»(B)")),
							linear_independence.ModuleBasisDef.At(ring, free, deltas),
							linear_independence.IndependentInCarrier.At(ring, free, deltas),
							set_image.ImageIdentity.At(a.TermAs[Set[_Polynomial]]("module_span(R, «free»(T), «deltas»(T))")),
							set_basic.SubsetDef))
				})

			boundedSpan := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). " +
					"∀n r T:num. " +
					"∀P:(num → (num → num) → A). " +
					"∀e:(num → num). " +
					"∀B:num. " +
					"∀h:((num → num) → A).",
				Hypotheses: []string{
					"∀j:num. j < r ⇒ 0 < e(j) ∧ homogeneous_polynomial(R, n, e(j), P(j))",
					"∀d:num. T ≤ d ⇒ ∀H:((num → num) → A). homogeneous_polynomial(R, n, d, H) ⇒ H ∈ «ideal»",
					"polynomial_bound(R, n + 1, B, h)",
				},
				Conclusion: "h ∈ «productSpan»(B)",
			},
				func(
					a *Argument,
					R comm_ring.CommRingFact[on.R],
					n, r, T *Expr[Nat],
					P *Arrow2[Nat, monomial, A],
					e *Arrow[Nat, Nat],
					degrees, large Fact,
				) {
					ring := a.TermAs[ringOps]("R")
					variables := a.TermAs[Set[Nat]]("{i:num | i ≤ n}")
					polynomialRing := a.TermAs[polynomialOps]("«polynomialRing»")
					space := a.TermAs[moduleOps]("«polynomialSpace»")
					generators := a.Have(
						"each P(j), a form, is a polynomial",
						"∀j:num. j < r ⇒ P(j) ∈ «polynomialRing».carrier",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							below := c.Assume()
							c.Show(
								"a form is a polynomial",
								By(
									degrees.At(j),
									below,
									homogeneous_polynomial.FormPolynomial.At(
										ring, n, c.TermAs[Nat]("e(j)"), c.TermAs[_Polynomial]("P(j)"))))
						}))
					a.Induct("B")
					a.Base(
						"a polynomial of degree at most 0 has degree at most T, so lies in the span",
						func(c *Argument) {
							h := c.FixAs[_Polynomial]("h")
							bounded := c.Assume()
							lowBound := c.Have(
								"h has degree at most T",
								"polynomial_bound(R, n + 1, T, h)",
								By(
									bounded,
									polynomial_encoding.PolynomialBoundMono.At(ring, c.TermAs[Nat]("n + 1"), c.TermAs[Nat]("0"), T, h),
									nat_order.ZeroLessEq.At(T)))
							c.Show(
								"so it lies in the span at 0",
								By(R, generators, lowBound, At(lowDegree, ring, n, r, T, c.TermAs[Nat]("0"), P, h)))
						})
					a.Step(
						"a polynomial of degree at most B + 1 is one of degree at most B plus a form in the ideal",
						func(c *Argument, induction Fact) {
							B := c.TermAs[Nat]("B")
							h := c.FixAs[_Polynomial]("h")
							bounded := c.Assume()
							c.Cases(c.TermAs[Bool]("suc(B) ≤ T"))
							c.When(
								"up to degree T, h lies in the span directly",
								func(d *Argument, small Fact) {
									lowBound := d.Have(
										"h has degree at most T",
										"polynomial_bound(R, n + 1, T, h)",
										By(
											small,
											bounded,
											polynomial_encoding.PolynomialBoundMono.At(
												ring, d.TermAs[Nat]("n + 1"), d.TermAs[Nat]("suc(B)"), T, h)))
									d.Show(
										"so it lies in the span at B + 1",
										By(R, generators, lowBound, At(lowDegree, ring, n, r, T, d.TermAs[Nat]("suc(B)"), P, h)))
								})
							c.Otherwise(
								"above degree T, its form of top degree lies in the ideal",
								func(d *Argument, beyond Fact) {
									step := d.Have(
										"B + 1 is positive, one more than B",
										"0 < suc(B) ∧ suc(B) - 1 = B",
										ByArith(Normalized))
									U, V, split := d.Obtain2As[_Polynomial, _Polynomial](
										"h is a polynomial U of degree at most B plus a form V of degree B + 1",
										"∃U V:((num → num) → A). "+
											"    polynomial_bound(R, n + 1, B, U) ∧ "+
											"    homogeneous_polynomial(R, n, suc(B), V) ∧ "+
											"    h = «polynomialRing».add(U, V)",
										By(
											R,
											step,
											bounded,
											homogeneous_polynomial.PolynomialBoundTopForm.Read(R).At(n, d.TermAs[Nat]("suc(B)"), h)))
									parts := d.Conjuncts(
										split,
										"U has degree at most B",
										"V is a form of degree B + 1",
										"h is U + V")
									threshold := d.Have(
										"T is at most B + 1",
										"T ≤ suc(B)",
										ByArith(Normalized, beyond))
									topDegree := d.Have(
										"V has degree at most B + 1",
										"∀w:(num → num). V(w) ≠ R.zero ⇒ sum({i:num | i ≤ n}, w) ≤ suc(B)",
										Derive(func(f *Argument) {
											w := f.FixAs[monomial]("w")
											nonzero := f.Assume()
											f.Show(
												"a monomial of V has degree B + 1",
												ByArith(
													Normalized,
													nonzero,
													parts[1],
													homogeneous_polynomial.FormDegree.At(ring, n, f.TermAs[Nat]("suc(B)"), V, w)))
										}))
									inIdeal := d.Have(
										"V, a form of degree at least T, lies in the ideal",
										"V ∈ «ideal» ∧ polynomial_bound(R, n + 1, suc(B), V)",
										By(
											topDegree,
											large.At(d.TermAs[Nat]("suc(B)"), V),
											threshold,
											parts[1],
											homogeneous_polynomial.FormPolynomial.At(ring, n, d.TermAs[Nat]("suc(B)"), V),
											homogeneous_polynomial.PolynomialBoundUpTo.At(ring, n, d.TermAs[Nat]("suc(B)"), V)))
									_, combination := d.ObtainAs[Fun[Nat, _Polynomial]](
										"V is a combination Σ P(j)·H(j) with each H(j) of degree at most B + 1 − e(j)",
										"∃H:(num → (num → num) → A). "+
											"    (∀j:num. j < r ⇒ polynomial_bound(R, n + 1, suc(B) - e(j), H(j))) ∧ "+
											"    V = "+
											"    module_sum(«polynomialRing».add, "+
											"        «polynomialRing».zero, "+
											"        {j:num | j < r}, "+
											"        λj:num. «polynomialRing».mul(P(j), H(j)))",
										By(
											R,
											degrees,
											inIdeal,
											homogeneous_polynomial.BoundedIdealMembership.At(ring, n, r, d.TermAs[Nat]("suc(B)"), P, e, V)))
									cofactors := d.Conjuncts(
										combination,
										"each H(j) has degree at most B + 1 − e(j)",
										"V is Σ P(j)·H(j)")
									cofactorBound := d.Have(
										"each e(j) is positive, so each H(j) has degree at most B",
										"∀j:num. j < r ⇒ polynomial_bound(R, n + 1, B, H(j))",
										Derive(func(f *Argument) {
											j := f.FixAs[Nat]("j")
											jBelow := f.Assume()
											positive := f.Have(
												"e(j) is positive",
												"0 < e(j)",
												By(degrees.At(j), jBelow))
											lower := f.Have(
												"so B + 1 − e(j) is at most B",
												"suc(B) - e(j) ≤ B",
												ByArith(positive))
											f.Show(
												"and a bound below B is a bound B",
												By(
													cofactors[0].At(j),
													jBelow,
													lower,
													polynomial_encoding.PolynomialBoundMono.At(
														ring,
														f.TermAs[Nat]("n + 1"),
														f.TermAs[Nat]("suc(B) - e(j)"),
														B,
														f.TermAs[_Polynomial]("H(j)"))))
										}))
									terms := d.Have(
										"each P(j)·H(j) lies in the span at B + 1, H(j) lying in the span at B",
										"∀j:num. j < r ⇒ «polynomialRing».mul(P(j), H(j)) ∈ «productSpan»(suc(B))",
										Derive(func(f *Argument) {
											j := f.FixAs[Nat]("j")
											jBelow := f.Assume()
											cofactor := f.TermAs[_Polynomial]("H(j)")
											inSpan := f.Have(
												"H(j), of degree at most B, lies in the span at B",
												"H(j) ∈ «productSpan»(B)",
												By(induction.At(cofactor), cofactorBound.At(j), jBelow))
											f.Show(
												"and P(j) times the span at B lies in the span at B + 1",
												By(
													R,
													generators,
													jBelow,
													inSpan,
													At(shiftSpan, ring, n, r, T, P, B, j),
													set_image.FunInImage.At(
														f.TermAs[Fun[_Polynomial, _Polynomial]]("λh:((num → num) → A). «polynomialRing».mul(P(j), h)"),
														f.TermAs[Set[_Polynomial]]("«productSpan»(B)"),
														cofactor),
													set_basic.SubsetDef,
													nat_arith.Add1))
										}))
									exponentsMono := d.Have(
										"an exponent of degree at most B has degree at most B + 1",
										"bounded_monomials(r, B) ⊆ bounded_monomials(r, suc(B))",
										Unfold(polynomial_encoding.BoundedMonomialsDef),
										Unfold(set_basic.SubsetDef),
										Derive(func(f *Argument) {
											f.FixAs[monomial]("x")
											inB := f.Assume()
											degree := f.Have(
												"its degree is at most B",
												"sum({j:num | j < r}, x) ≤ B",
												BySets(Normalized, inB))
											raised := f.Have(
												"so at most B + 1",
												"sum({j:num | j < r}, x) ≤ suc(B)",
												ByArith(Normalized, degree))
											f.Show(
												"hence a bounded monomial at B + 1",
												BySets(Normalized, raised, inB))
										}))
									low := d.TermAs[Set[monomial]]("bounded_monomials(n + 1, T)")
									productsMono := d.Have(
										"so the products at B are among those at B + 1",
										"«products»(B) ⊆ «products»(suc(B))",
										By(
											exponentsMono,
											set_product.CrossSubsetIff.At(
												low,
												low,
												d.TermAs[Set[monomial]]("bounded_monomials(r, B)"),
												d.TermAs[Set[monomial]]("bounded_monomials(r, suc(B))")),
											set_order.SubsetRefl.At(low),
											set_image.ImageSubset.At(
												d.TermAs[Fun[pair, _Polynomial]]("«product»"),
												d.TermAs[Set[pair]]("set_cross(bounded_monomials(n + 1, T), bounded_monomials(r, B))"),
												d.TermAs[Set[pair]]("set_cross(bounded_monomials(n + 1, T), bounded_monomials(r, suc(B)))"))))
									lowerPart := d.Have(
										"U, of degree at most B, lies in the span at B, inside that at B + 1",
										"U ∈ «productSpan»(suc(B))",
										By(
											induction.At(U),
											productsMono,
											parts[0],
											submodule.SpanMono.At(
												ring,
												space,
												d.TermAs[Set[_Polynomial]]("«products»(B)"),
												d.TermAs[Set[_Polynomial]]("«products»(suc(B))")),
											set_basic.SubsetDef))
									polynomialModule := d.Have(
										"the polynomials are an R-module whose carrier, sum and zero are the ring's",
										"module_on(R, «polynomialSpace») ∧ "+
											"«polynomialSpace».carrier = «polynomialRing».carrier ∧ "+
											"«polynomialSpace».add = «polynomialRing».add ∧ "+
											"«polynomialSpace».zero = «polynomialRing».zero",
										By(
											R,
											hom_module.RestrictScalarsModuleOn,
											module.RegularModuleOn.At(polynomialRing),
											module_record.ScalarRestrictionDef,
											module_record.RegularModuleDef.At(polynomialRing),
											polynomial_algebra.PolynomialAlgebraCommRingOn.At(ring, variables),
											polynomial_algebra.PolynomialAlgebraConstHom.At(ring, variables)))
									span := d.Have(
										"the span at B + 1 is a submodule",
										"submodule(R, «polynomialSpace», «productSpan»(suc(B)))",
										By(
											R,
											generators,
											polynomialModule,
											At(productsIn, ring, n, r, T, P),
											submodule.SpanSubmodule.At(ring, space, d.TermAs[Set[_Polynomial]]("«products»(suc(B))"))))
									indexed := d.Have(
										"each term P(j)·H(j) of V lies in it",
										"∀j:num. j ∈ {j:num | j < r} ⇒ «polynomialRing».mul(P(j), H(j)) ∈ «productSpan»(suc(B))",
										BySets(Normalized, terms))
									topPart := d.Have(
										"so V, their sum, lies in it",
										"V ∈ «productSpan»(suc(B))",
										By(
											indexed,
											cofactors[1],
											polynomialModule,
											span,
											submodule.SubmoduleModuleSum.At(
												ring,
												space,
												d.TermAs[Set[_Polynomial]]("«productSpan»(suc(B))"),
												d.TermAs[Set[Nat]]("{j:num | j < r}"),
												d.TermAs[Fun[Nat, _Polynomial]]("λj:num. «polynomialRing».mul(P(j), H(j))")),
											num_segment.FiniteBelowStrict.At(r)))
									d.Show(
										"and so does h = U + V",
										By(
											lowerPart,
											topPart,
											polynomialModule,
											parts[2],
											span,
											submodule.SubmoduleAdd.At(
												ring, space, d.TermAs[Set[_Polynomial]]("«productSpan»(suc(B))"), U, V)))
								})
						})
				})

			dimensionCount := ctx.Lemma(Statement{
				Binders: "∀R:comm_ring_on(A). " +
					"∀inv:(A → A). " +
					"∀n r T:num. " +
					"∀P:(num → (num → num) → A). " +
					"∀e:(num → num).",
				Hypotheses: []string{
					"ring_subfield(R, inv, R.carrier)",
					"R.one ≠ R.zero",
					"r ≤ n",
					"∀j:num. j < r ⇒ 0 < e(j) ∧ homogeneous_polynomial(R, n, e(j), P(j))",
					"∀d:num. T ≤ d ⇒ ∀H:((num → num) → A). homogeneous_polynomial(R, n, d, H) ⇒ H ∈ «ideal»",
				},
				Conclusion: "⊥",
			},
				func(
					a *Argument,
					R comm_ring.CommRingFact[on.R],
					inv *Arrow[A, A],
					n, r, T *Expr[Nat],
					P *Arrow2[Nat, monomial, A],
					e *Arrow[Nat, Nat],
					subfield, nontrivial, fewer, degrees, large Fact,
				) {
					ring := a.TermAs[ringOps]("R")
					variables := a.TermAs[Set[Nat]]("{i:num | i ≤ n}")
					polynomialRing := a.TermAs[polynomialOps]("«polynomialRing»")
					space := a.TermAs[moduleOps]("«polynomialSpace»")
					count, countDef := a.LetAs[Nat]("b", "card(bounded_monomials(n + 1, T))")
					base, baseDef := a.LetAs[Nat]("d", "b * (n + 2) ^ r")
					D, DDef := a.LetAs[Nat]("D", "(n + 1) * d")
					monomialsD := a.TermAs[Set[monomial]]("bounded_monomials(n + 1, D)")
					exponentsD := a.TermAs[Set[monomial]]("bounded_monomials(r, D)")
					low := a.TermAs[Set[monomial]]("bounded_monomials(n + 1, T)")
					cross := a.TermAs[Set[pair]]("set_cross(bounded_monomials(n + 1, T), bounded_monomials(r, D))")
					deltas := a.TermAs[Set[_Polynomial]]("«deltas»(D)")
					products := a.TermAs[Set[_Polynomial]]("«products»(D)")
					free := a.TermAs[moduleOps]("«free»(D)")
					identity := a.TermAs[Fun[_Polynomial, _Polynomial]]("λf:((num → num) → A). f")
					deltaMap := a.TermAs[Fun[monomial, _Polynomial]]("λm:(num → num). delta_at(R.zero, R.one, m)")
					product := a.TermAs[Fun[pair, _Polynomial]]("«product»")
					generators := a.Have(
						"each P(j), a form, is a polynomial",
						"∀j:num. j < r ⇒ P(j) ∈ «polynomialRing».carrier",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							below := c.Assume()
							c.Show(
								"a form is a polynomial",
								By(
									degrees.At(j),
									below,
									homogeneous_polynomial.FormPolynomial.At(
										ring, n, c.TermAs[Nat]("e(j)"), c.TermAs[_Polynomial]("P(j)"))))
						}))
					polynomialModule := a.Have(
						"the polynomials are an R-module through the constants",
						"module_on(R, «polynomialSpace»)",
						By(
							R,
							hom_module.RestrictScalarsModuleOn,
							module.RegularModuleOn.At(polynomialRing),
							polynomial_algebra.PolynomialAlgebraCommRingOn.At(ring, variables),
							polynomial_algebra.PolynomialAlgebraConstHom.At(ring, variables)))
					freeIndependent := a.Have(
						"the monomials of degree at most D are a basis of the free module on them",
						"module_independent(R, «free»(D), «deltas»(D))",
						By(
							R,
							free_module.DeltaAtBasis.Read(R).At(monomialsD),
							linear_independence.ModuleBasisDef.At(ring, free, deltas)))
					sameVariables := a.Have(
						"the variables below n + 1 are those up to n",
						"{i:num | i < n + 1} = {i:num | i ≤ n}",
						BySets(nat_order.LessThanSucIffLessEq, nat_arith.Add1))
					injective := a.Have(
						"the free module includes into the polynomials one-to-one",
						"injective_on(«free»(D).carrier, λf:((num → num) → A). f)",
						By(functions.InjectiveOnDef.At(a.TermAs[Set[_Polynomial]]("«free»(D).carrier"), identity)))
					inclusion := a.Have(
						"and linearly",
						"module_homomorphism(R, «free»(D), «polynomialSpace», λf:((num → num) → A). f)",
						By(
							R,
							sameVariables,
							polynomial_encoding.BoundedFreeModuleInclusion.Read(R).At(a.TermAs[Nat]("n + 1"), D)))
					independent := a.Have(
						"so the monomials of degree at most D are independent polynomials",
						"module_independent(R, «polynomialSpace», «deltas»(D))",
						By(
							freeIndependent,
							injective,
							inclusion,
							linear_independence.IndependentImage.At(ring, free, space, identity, deltas),
							set_image.ImageIdentity.At(deltas)))
					productsSpace := a.Have(
						"the products are polynomials",
						"«products»(D) ⊆ «polynomialSpace».carrier",
						By(
							R,
							generators,
							At(productsIn, ring, n, r, T, P, D),
							module_record.ScalarRestrictionDef,
							module_record.RegularModuleDef.At(polynomialRing)))
					spanned := a.Have(
						"every monomial of degree at most D lies in the span of the products",
						"«deltas»(D) ⊆ «productSpan»(D)",
						Derive(func(c *Argument) {
							each := c.Have(
								"a monomial of degree at most D is a polynomial of degree at most D",
								"∀m:(num → num). m ∈ bounded_monomials(n + 1, D) ⇒ delta_at(R.zero, R.one, m) ∈ «productSpan»(D)",
								Derive(func(f *Argument) {
									m := f.FixAs[monomial]("m")
									inBox := f.Assume()
									inFree := f.Have(
										"xᵐ is a generator of the free module on the monomials of degree at most D",
										"delta_at(R.zero, R.one, m) ∈ finite_supp(R.zero, R.carrier, bounded_monomials(n + 1, D))",
										By(R, inBox, free_module.DeltaAtIn.Read(R).At(monomialsD, m)))
									bound := f.Have(
										"so a polynomial of degree at most D",
										"polynomial_bound(R, n + 1, D, delta_at(R.zero, R.one, m))",
										BySets(
											Normalized,
											inFree,
											polynomial_encoding.BoundedFreeModuleCarrier.At(ring, f.TermAs[Nat]("n + 1"), D)))
									f.Show(
										"which lies in the span of the products at D",
										By(
											bound,
											At(boundedSpan, ring, n, r, T, P, e, D, f.TermAs[_Polynomial]("delta_at(R.zero, R.one, m)")),
											R,
											degrees,
											large))
								}))
							c.Show(
								"so all of them do",
								By(
									each,
									set_image.ImageSubsetIff.At(deltaMap, monomialsD, a.TermAs[Set[_Polynomial]]("«productSpan»(D)"))))
						}))
					crossFinite := a.Have(
						"the pairs of the cross product are finitely many",
						"finite(set_cross(bounded_monomials(n + 1, T), bounded_monomials(r, D)))",
						By(
							finite_set.FiniteProduct.At(low, exponentsD),
							polynomial_encoding.BoundedMonomialsFinite.At(a.TermAs[Nat]("n + 1"), T),
							polynomial_encoding.BoundedMonomialsFinite.At(r, D)))
					productsFinite := a.Have(
						"so are the products",
						"finite(«products»(D))",
						By(crossFinite, finite_set.FiniteImage.At(product, cross)))
					steinitz := a.Have(
						"independent polynomials in the span of the products are no more than the products",
						"card(«deltas»(D)) ≤ card(«products»(D))",
						By(
							productsFinite,
							polynomialModule,
							spanned,
							productsSpace,
							subfield,
							independent,
							linear_independence.Steinitz.At(ring, space, inv, products, deltas)))
					deltaCount := a.Have(
						"there are as many of those polynomials as monomials of degree at most D",
						"card(«deltas»(D)) = card(bounded_monomials(n + 1, D))",
						By(
							nontrivial,
							cardinality.CardImageInj.At(deltaMap, monomialsD),
							free_module.DeltaAtInjective.At(ring, monomialsD),
							polynomial_encoding.BoundedMonomialsFinite.At(a.TermAs[Nat]("n + 1"), D)))
					productCount := a.Have(
						"and at most b·card(bounded_monomials(r, D)) products",
						"card(«products»(D)) ≤ b * card(bounded_monomials(r, D))",
						By(
							crossFinite,
							countDef,
							cardinality.CardImageLe.At(product, cross),
							cardinality.CardProduct.At(low, exponentsD),
							polynomial_encoding.BoundedMonomialsFinite.At(a.TermAs[Nat]("n + 1"), T),
							polynomial_encoding.BoundedMonomialsFinite.At(r, D)))
					many := a.Have(
						"there are at least (d + 1)^(n + 1) monomials of degree at most D = (n + 1)·d in n + 1 variables",
						"(d + 1) ^ (n + 1) ≤ card(bounded_monomials(n + 1, D))",
						By(DDef, polynomial_encoding.BoundedMonomialsCardBounds.At(a.TermAs[Nat]("n + 1"), base)))
					few := a.Have(
						"and at most (D + 1)^r exponents of degree at most D in r variables",
						"card(bounded_monomials(r, D)) ≤ (D + 1) ^ r",
						By(polynomial_encoding.BoundedMonomialsCardBounds.At(r, D)))
					tooFew := a.Have(
						"b·(D + 1)^r falls short of (d + 1)^(n + 1), r being at most n",
						"b * (D + 1) ^ r < (d + 1) ^ (n + 1)",
						By(fewer, DDef, baseDef, At(growth, n, r, count, base)))
					a.Show(
						"so the independent monomials would outnumber the products spanning them",
						ByArith(Normalized, tooFew, steinitz, productCount, few, many, deltaCount))
				})

			return ctx.Theorem(headline,
				func(
					a *Argument,
					M field.FieldFact[on.M],
					n, r *Expr[Nat],
					P *Arrow2[Nat, monomial, A],
					fewer, forms Fact,
				) {
					ring := a.TermAs[ringOps]("field_ring(M)")
					variables := a.TermAs[Set[Nat]]("{k:num | k ≤ n}")
					polynomialRing := a.TermAs[polynomialOps]("polynomial_algebra_ring(field_ring(M), {k:num | k ≤ n})")
					generated := a.TermAs[Set[_Polynomial]]("image(P, {j:num | j < r})")
					ideal := a.TermAs[Set[_Polynomial]](
						"ideal_span(polynomial_algebra_ring(field_ring(M), {k:num | k ≤ n}), image(P, {j:num | j < r}))")
					e, degrees := a.ObtainAs[Fun[Nat, Nat]](
						"each P(j) is a form of positive degree e(j)",
						"∃e:(num → num). ∀j:num. j < r ⇒ 0 < e(j) ∧ homogeneous_polynomial(field_ring(M), n, e(j), P(j))",
						By(forms))
					commutative := a.Have(
						"M's ring is commutative",
						"comm_ring_on(field_ring(M))",
						By(field.RingOn.Read(M)))
					polynomials := a.Have(
						"and so are its polynomials",
						"comm_ring_on(polynomial_algebra_ring(field_ring(M), {k:num | k ≤ n}))",
						By(commutative, polynomial_algebra.PolynomialAlgebraCommRingOn.At(ring, variables)))
					inRing := a.Have(
						"the forms are polynomials",
						"image(P, {j:num | j < r}) ⊆ polynomial_algebra_ring(field_ring(M), {k:num | k ≤ n}).carrier",
						Derive(func(c *Argument) {
							each := c.Have(
								"each P(j), a form, is a polynomial",
								"∀j:num. j < r ⇒ P(j) ∈ polynomial_algebra_ring(field_ring(M), {k:num | k ≤ n}).carrier",
								Derive(func(f *Argument) {
									j := f.FixAs[Nat]("j")
									below := f.Assume()
									f.Show(
										"a form is a polynomial",
										By(
											commutative,
											degrees.At(j),
											below,
											homogeneous_polynomial.FormPolynomial.At(
												ring, n, f.TermAs[Nat]("e(j)"), f.TermAs[_Polynomial]("P(j)"))))
								}))
							c.Show(
								"so the image of P is among the polynomials",
								BySets(
									Normalized,
									each,
									set_image.ImageSubsetIff.At(
										P, c.TermAs[Set[Nat]]("{j:num | j < r}"),
										c.TermAs[Set[_Polynomial]]("polynomial_algebra_ring(field_ring(M), {k:num | k ≤ n}).carrier"))))
						}))
					isIdeal := a.Have(
						"they generate an ideal",
						"ring_ideal(polynomial_algebra_ring(field_ring(M), {k:num | k ≤ n}), "+
							"    ideal_span(polynomial_algebra_ring(field_ring(M), {k:num | k ≤ n}), "+
							"        image(P, {j:num | j < r})))",
						By(polynomials, inRing, ring_ideal.SpanIdeal.Read(polynomials).At(generated)))
					i, noPower := a.ObtainAs[Nat](
						"some variable Xᵢ has no power in the ideal",
						"∃i:num. "+
							"    i ≤ n ∧ "+
							"    (∀a:num. "+
							"        monoid_pow(polynomial_algebra_ring(field_ring(M), {k:num | k ≤ n}).mul, "+
							"            polynomial_algebra_ring(field_ring(M), {k:num | k ≤ n}).one, "+
							"            polynomial_algebra_var(field_ring(M), i), "+
							"            a) ∉ "+
							"        ideal_span(polynomial_algebra_ring(field_ring(M), {k:num | k ≤ n}), "+
							"            image(P, {j:num | j < r})))",
						Derive(func(c *Argument) {
							every := c.SupposeNot()
							whole := c.Have(
								"M, as a subring of itself, is M",
								"restrict_ring(field_ring(M), M.carrier) = field_ring(M)",
								By(module_record.RestrictRingCarrier.At(ring), field.FieldRingDef.At(c.TermAs[FieldOps[A]]("M"))))
							powers := c.Have(
								"then every variable has a power in the ideal",
								Statement{
									Binders: "∀i:num.",
									Hypotheses: []string{
										"i ≤ n",
									},
									Conclusion: "∃a:num. " +
										"    monoid_pow(polynomial_algebra_mul(field_ring(M)), " +
										"        polynomial_algebra_one(field_ring(M)), " +
										"        polynomial_algebra_var(field_ring(M), i), " +
										"        a) ∈ " +
										"    ideal_span(polynomial_algebra_ring(field_ring(M), {k:num | k ≤ n}), " +
										"        image(P, {j:num | j < r}))",
								},
								By(every, polynomial_algebra.PolynomialAlgebraRingDef.At(ring, variables)))
							T, allLarge := c.ObtainAs[Nat](
								"so it holds every form of some degree T on",
								"∃T:num. ∀d:num. "+
									"    T ≤ d ⇒ "+
									"    ∀H:((num → num) → A). "+
									"        homogeneous_polynomial(field_ring(M), n, d, H) ⇒ "+
									"        H ∈ "+
									"        ideal_span(polynomial_algebra_ring(field_ring(M), {k:num | k ≤ n}), "+
									"            image(P, {j:num | j < r}))",
								By(
									M,
									powers,
									whole,
									isIdeal,
									field.CarrierSubfield.Read(M),
									IdealVariablePowersGenerate.Read(M).At(c.TermAs[Set[A]]("M.carrier"), n, ideal)))
							isField := c.Have(
								"field_ring(M) is a field, its one not zero",
								"ring_subfield(field_ring(M), M.inv, field_ring(M).carrier) ∧ "+
									"field_ring(M).one ≠ field_ring(M).zero",
								By(
									field.FieldRingSubfield.Read(M),
									field.OneNotZeroOn.Read(M),
									field.FieldRingDef.At(c.TermAs[FieldOps[A]]("M"))))
							c.Show(
								"which the dimension count forbids",
								By(
									commutative,
									allLarge,
									fewer,
									degrees,
									isField,
									At(dimensionCount, ring, c.TermAs[Fun[A, A]]("M.inv"), n, r, T, P, e)))
						}))
					parts := a.Conjuncts(
						noPower,
						"i is at most n",
						"and no power of Xᵢ lies in the ideal")
					variable := a.Have(
						"Xᵢ is a polynomial",
						"polynomial_algebra_var(field_ring(M), i) ∈ "+
							"polynomial_algebra_ring(field_ring(M), {k:num | k ≤ n}).carrier",
						By(
							commutative,
							parts[0],
							homogeneous_polynomial.FormVariable.At(ring, n, i),
							homogeneous_polynomial.FormPolynomial.At(
								ring, n, a.TermAs[Nat]("1"), a.TermAs[_Polynomial]("polynomial_algebra_var(field_ring(M), i)"))))
					p, prime := a.ObtainAs[Set[_Polynomial]](
						"a prime ideal holds the ideal and misses Xᵢ",
						"∃p:set((num → num) → A). "+
							"    prime_ideal(polynomial_algebra_ring(field_ring(M), {k:num | k ≤ n}), p) ∧ "+
							"    ideal_span(polynomial_algebra_ring(field_ring(M), {k:num | k ≤ n}), "+
							"        image(P, {j:num | j < r})) ⊆ "+
							"    p ∧ "+
							"    polynomial_algebra_var(field_ring(M), i) ∉ p",
						By(
							polynomials,
							isIdeal,
							variable,
							parts[1],
							At(
								ring_ideal.PrimeAvoidingPowers.Inst[_Polynomial](),
								polynomialRing,
								ideal,
								a.TermAs[_Polynomial]("polynomial_algebra_var(field_ring(M), i)"))))
					a.Take(i)
					a.Take(p)
					a.Show(
						"it holds the forms, which lie in the ideal they generate",
						BySets(Normalized, parts[0], prime, ring_ideal.SpanContains.At(polynomialRing, generated)))
				})
		}),
})}
