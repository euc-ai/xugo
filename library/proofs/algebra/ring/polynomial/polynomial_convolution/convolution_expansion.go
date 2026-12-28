package polynomial_convolution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/homogeneous_polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// ConvolutionUniversalStep expresses every monomial of sufficiently
// high degree in both blocks of variables as a linear combination of the
// convolution coefficients. Working in the integer polynomial ring makes
// one threshold serve every specialization of the variables.
var ConvolutionUniversalStep = convolutionUniversalStepThm{family.Add(registry.ProofEntry{
	Name: "ConvolutionUniversalStep",
	Key:  "prop_224cd78c729ae698",
	Build: family.Theorem(Statement{
		Binders: "∀k:num.",
		Conclusion: "∃B:num. ∀a b:(num → num). " +
			"    B < Σ_{i<k} a(i) ∧ B < Σ_{i<k} b(i) ⇒ " +
			"    ∃G:(num → (num → num) → int). " +
			"        (∀m:num. m < 2 * k - 1 ⇒ G(m) ∈ «convRing».carrier) ∧ " +
			"        «convRing».mul(«monomial»(«convX», a), «monomial»(«convY», b)) = " +
			"        module_sum(«convRing».add, " +
			"            «convRing».zero, " +
			"            «convOutputs», " +
			"            λm:num. «convRing».mul(«convCoeff»(m), G(m)))",
		Abbrev: Abbrev{
			{Name: "monomial", Text: "λv:(num → (num → num) → int). λe:(num → num). " +
				"    module_sum(«convRing».mul, " +
				"        «convRing».one, " +
				"        {r:num | r < k}, " +
				"        λr:num. monoid_pow(«convRing».mul, «convRing».one, v(r), e(r)))"},
			{Name: "S", Text: "image(«convCoeff», «convOutputs»)"},
		},
	},
		func(d *Argument, k *Expr[Nat]) {
			type polynomial = Fun[Fun[Nat, Nat], Int]
			ring := d.Have(
				"The integer polynomial ring is commutative",
				"comm_ring_on(«convRing»)",
				By(polynomial_algebra.PolynomialAlgebraCommRingOn.Read(int_ring.CommRingOn)))
			data := d.Conjuncts(
				ConvolutionPolynomialCoefficients.At(k),
				"Both input blocks lie in the polynomial ring",
				"Each diagonal is finite",
				"Each diagonal term is a polynomial",
				"Every convolution coefficient belongs to the ring")
			inputs, coefficients := data[0], data[3]
			C := d.TermAs[Fun[Nat, polynomial]]("«convCoeff»")
			I := d.TermAs[Set[polynomial]]("ideal_span(«convRing», «S»)")
			ideal := d.Have(
				"The convolution coefficients generate an ideal",
				"ring_ideal(«convRing», ideal_span(«convRing», «S»))",
				BySets(coefficients, ring_ideal.SpanIdeal.Read(ring)))
			generators := d.Have(
				"The ideal contains every coefficient",
				"∀m:num. m < 2 * k - 1 ⇒ «convCoeff»(m) ∈ ideal_span(«convRing», «S»)",
				Derive(func(e *Argument) {
					e.FixAs[Nat]("m")
					index := e.Assume()
					e.Show(
						"Read the inclusion of the image at this index",
						By(
							index,
							ring_ideal.SpanContains.At(
								e.TermAs[module_record.RingOps[polynomial]]("«convRing»"), e.TermAs[Set[polynomial]]("«S»")),
							set_image.ImageSubsetIff.At(C, e.TermAs[Set[Nat]]("«convOutputs»"), I)))
				}))
			B, high := d.UnpackAs[Nat](
				GroupPremises(
					ideal,
					inputs,
					generators,
					ring_ideal.ConvolutionMonomialInIdeal.Read(ring).At(
						I, d.TermAs[Fun[Nat, polynomial]]("«convX»"), d.TermAs[Fun[Nat, polynomial]]("«convY»"), k)),
				"B")
			d.Take(B)
			a := d.FixAs[Fun[Nat, Nat]]("a")
			b := d.FixAs[Fun[Nat, Nat]]("b")
			degrees := d.Assume()
			d.Show(
				"Expand the monomial in the given family of generators",
				By(
					high.At(a, b),
					coefficients,
					degrees,
					submodule.SpanFamilyCombinations.Read(ring).At(
						C,
						d.TermAs[Nat]("2 * k - 1"),
						d.TermAs[polynomial]("«convRing».mul(«monomial»(«convX», a), «monomial»(«convY», b))"))))
		}),
})}

// ConvolutionBidegreeSum — taking the part of bidegree (a, b) commutes
// with finite sums of integer polynomials. Each coefficient is either
// retained throughout the sum or set to zero, so each projected summand
// still has finite support on the same set of monomials.
var ConvolutionBidegreeSum = convolutionBidegreeSumThm{family.Add(registry.ProofEntry{
	Name: "ConvolutionBidegreeSum",
	Key:  "prop_f59eac72dd8cd7b1",
	Build: family.Theorem(Statement{
		Binders: "∀k a b:num. ∀F:(num → (num → num) → int). ∀S:set(num).",
		Hypotheses: []string{
			"finite(S)",
			"∀i:num. i ∈ S ⇒ F(i) ∈ «convRing».carrier",
		},
		Conclusion: "«biPart»(a, b, module_sum(«convRing».add, «convRing».zero, S, F)) = " +
			"module_sum(«convRing».add, «convRing».zero, S, λi:num. «biPart»(a, b, F(i))) ∧ " +
			"(∀i:num. i ∈ S ⇒ «biPart»(a, b, F(i)) ∈ «convRing».carrier)",
	},
		func(
			arg *Argument,
			k, a, b *Expr[Nat],
			F *Arrow2[Nat, Fun[Nat, Nat], Int],
			S *Expr[Set[Nat]],

			finite, polynomials Fact,
		) {
			type polynomial = Fun[Fun[Nat, Nat], Int]
			arg.Do(SplitConj(
				Case(
					"Take the bidegree part term by term",
					Derive(func(c *Argument) {
						zero := c.Have(
							"Every coefficient of the zero polynomial stays zero",
							"«biPart»(a, b, «convRing».zero) = «convRing».zero",
							Funext(),
							Simp(Fwd(polynomial_algebra.PolynomialAlgebraRingDef), Fwd(function_module.FunZeroDef)),
							Basic())
						additive := c.Have(
							"At each monomial we keep the sum of both coefficients or replace both by zero",
							"∀P Q:((num → num) → int). "+
								"    «biPart»(a, b, «convRing».add(P, Q)) = «convRing».add(«biPart»(a, b, P), «biPart»(a, b, Q))",
							StripQuant(),
							Funext(),
							Simp(Fwd(polynomial_algebra.PolynomialAlgebraRingDef), Fwd(function_module.FunAddDef)),
							By(int_ring.AddLeftIdentity))
						ring := c.Have(
							"The integer polynomials form a commutative ring",
							"comm_ring_on(«convRing»)",
							By(int_ring.CommRingOn, polynomial_algebra.PolynomialAlgebraCommRingOn))
						c.Show(
							"The additive projection therefore preserves the finite sum",
							By(
								zero,
								additive,
								finite,
								polynomials,
								finite_sum.ModuleSumMonoidHomomorphism.Read(comm_ring.AddMonoidOn.Read(ring)).At(
									c.TermAs[Op[polynomial]]("«convRing».add"), c.TermAs[polynomial]("«convRing».zero"),
									c.TermAs[Fun[polynomial, polynomial]]("«biPart»(a, b)"), S, F)))
					})),
				Case(
					"Each projected summand is a polynomial in the same variables",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						inS := c.Assume()
						support := c.Have(
							"Projection can only remove monomials from the support",
							"fun_support(int_ring.zero, «biPart»(a, b, F(i))) ⊆ fun_support(int_ring.zero, F(i))",
							BySets())
						coefficients := c.Simplified(
							polynomials,
							Fwd(polynomial_algebra.PolynomialAlgebraRingDef),
							Fwd(polynomial_algebra.PolynomialAlgebraMember))
						c.Show(
							"The remaining support is finite and lies among the allowed monomials",
							Simp(
								Fwd(polynomial_algebra.PolynomialAlgebraRingDef),
								Fwd(polynomial_algebra.PolynomialAlgebraMember)),
							BySets(coefficients.At(i), inS, support, finite_set.FiniteSubset, set_order.SubsetTrans))
					}))))
		}),
})}

// ConvolutionBidegreeShift — multiplication by xᵢ yⱼ raises both degrees by
// one. At each monomial divisible by xᵢ yⱼ, the remaining exponents lose
// one unit in each block. At every other monomial both coefficients vanish.
var ConvolutionBidegreeShift = convolutionBidegreeShiftThm{family.Add(registry.ProofEntry{
	Name: "ConvolutionBidegreeShift",
	Key:  "prop_deb152b1565693ef",
	Build: family.Theorem(Statement{
		Binders:    "∀k i j a b:num. ∀P:((num → num) → int).",
		Hypotheses: []string{"i < k", "j < k"},
		Conclusion: "«biPart»(a + 1, b + 1, «convRing».mul(«convRing».mul(«convX»(i), «convY»(j)), P)) = " +
			"«convRing».mul(«convRing».mul(«convX»(i), «convY»(j)), «biPart»(a, b, P))",
		Abbrev: Abbrev{
			{Name: "n", Text: "λr:num. monomial_var(i, r) + monomial_var(k + j, r)"},
			{Name: "ν", Text: "λr:num. μ(r) - «n»(r)"},
		},
	}, func(arg *Argument, k, i, j, a, b *Expr[Nat], P *Arrow[Fun[Nat, Nat], Int], iIn, jIn Fact) {
		integers := arg.TermAs[RingOps[Int]]("int_ring")
		finite := arg.Have(
			"each variable gives a finitely supported exponent",
			"∀t:num. finite_support(0, monomial_var(t))",
			Derive(func(c *Argument) {
				t := c.FixAs[Nat]("t")
				c.Show(
					"the variable is a monomial on the full set of indices",
					BySets(
						polynomial_algebra.MonomialsDef,
						polynomial_algebra.MonomialVarIn.At(c.TermAs[Set[Nat]]("𝕌"), t)))
			}))
		product := arg.Have(
			"the product xᵢ yⱼ is the unit coefficient at exponent n",
			"«convRing».mul(«convX»(i), «convY»(j)) = delta_at(int_ring.zero, int_ring.one, «n»)",
			Simp(
				Fwd(polynomial_algebra.PolynomialAlgebraRingDef),
				Fwd(polynomial_algebra.PolynomialAlgebraVarDef)),
			By(
				finite,
				int_ring.CommRingOn,
				polynomial_algebra.PolynomialAlgebraGeneratorMul.At(
					integers,
					arg.TermAs[Fun[Nat, Nat]]("monomial_var(i)"),
					arg.TermAs[Fun[Nat, Nat]]("monomial_var(k + j)"))))
		shift := arg.Have(
			"multiplication shifts every integer coefficient function by n",
			"∀Q:((num → num) → int). "+
				"    «convRing».mul(«convRing».mul(«convX»(i), «convY»(j)), Q) = "+
				"    λm:(num → num). "+
				"        COND(finite_support(0, m) ∧ (∀r:num. «n»(r) ≤ m(r)), "+
				"            Q(λr:num. m(r) - «n»(r)), "+
				"            int_ring.zero)",
			Derive(func(c *Argument) {
				Q := c.FixAs[Fun[Fun[Nat, Nat], Int]]("Q")
				c.Show(
					"the single term reads the coefficient at m − n and multiplies it by one",
					Simp(Fwd(product), Fwd(polynomial_algebra.PolynomialAlgebraRingDef)),
					By(
						int_ring.CommRingOn,
						int_ring.IntegerRingCarrierUniversal,
						polynomial_algebra.PolynomialAlgebraTermMul.At(
							integers, c.TermAs[Int]("int_ring.one"), c.TermAs[Fun[Nat, Nat]]("«n»"), Q),
						int_ring.MulLeftIdentity))
			}))
		increment := arg.Have(
			"adding the exponent of one variable in a block raises its degree by one",
			Statement{
				Binders:    "∀t:num. ∀f g:(num → num).",
				Hypotheses: []string{"t < k", "∀r:num. r < k ⇒ f(r) = g(r) + monomial_var(t, r)"},
				Conclusion: "Σ_{r<k} f(r) = Σ_{r<k} g(r) + 1",
			},
			Derive(func(c *Argument) {
				t := c.FixAs[Nat]("t")
				f := c.FixAs[Fun[Nat, Nat]]("f")
				g := c.FixAs[Fun[Nat, Nat]]("g")
				h := c.Conjuncts(
					c.Assume(),
					"the index t lies in the block",
					"the difference is one unit at t")
				block := c.TermAs[Set[Nat]]("{r:num | r < k}")
				interval := c.Have(
					"the nonempty block ends at k − 1",
					"{r:num | r < k} = {r:num | r ≤ k - 1}",
					Simp(Fwd(set_basic.Extension)),
					ByArith(h[0]))
				unit := c.Have(
					"the exponent at t contributes one to the block sum",
					"sum({r:num | r < k}, monomial_var(t)) = 1",
					Simp(Fwd(interval)),
					ByArith(h[0], homogeneous_polynomial.VariableMonomialDegree.At(c.TermAs[Nat]("k - 1"), t)))
				c.Show(
					"sum the pointwise identity over the block",
					By(
						h[1],
						unit,
						num_segment.FiniteBelowStrict,
						nat_sum.Add.At(g, c.TermAs[Fun[Nat, Nat]]("monomial_var(t)"), block),
						nat_sum.Congruence.At(block, f, c.TermAs[Fun[Nat, Nat]]("λr:num. g(r) + monomial_var(t, r)"))))
			}))
		arg.Do(Funext())
		μ := arg.FixAs[Fun[Nat, Nat]]("μ")
		arg.Do(Simp(Fwd(shift)))
		above := arg.Assuming(
			arg.TermAs[Bool]("∀r:num. «n»(r) ≤ μ(r)"),
			"if μ does not contain n then both products vanish",
			Given(func(c *Argument, missing Fact) {
				c.Show(
					"the shift has no coefficient to read",
					By(missing))
			}))
		first := arg.Have(
			"only xᵢ changes the exponents in the first block",
			"∀r:num. r < k ⇒ μ(r) = «ν»(r) + monomial_var(i, r)",
			Derive(func(c *Argument) {
				r := c.FixAs[Nat]("r")
				inside := c.Assume()
				c.Show(
					"k + j is beyond r",
					ByArith(inside, above.At(r), polynomial_algebra.MonomialVarValues.At(c.TermAs[Nat]("k + j"))))
			}))
		second := arg.Have(
			"only yⱼ changes the exponents in the second block",
			"∀r:num. r < k ⇒ μ(k + r) = «ν»(k + r) + monomial_var(j, r)",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("r")
				c.Assume()
				translated := c.Have(
					"translation by k preserves the indicator at j",
					"monomial_var(k + j, k + r) = monomial_var(j, r)",
					Simp(Fwd(polynomial_algebra.MonomialVarDef), Fwd(free_module.DeltaAtDef)),
					ByArith())
				c.Show(
					"i is below k + r",
					ByArith(
						iIn,
						translated,
						above.At(c.TermAs[Nat]("k + r")),
						polynomial_algebra.MonomialVarValues.At(i)))
			}))
		xDegree := arg.Have(
			"the x-degree of μ is one more than that of ν",
			"Σ_{r<k} μ(r) = Σ_{r<k} «ν»(r) + 1",
			By(first, iIn, increment.At(i, μ, arg.TermAs[Fun[Nat, Nat]]("«ν»"))))
		yDegree := arg.Have(
			"the y-degree of μ is one more than that of ν",
			"Σ_{r<k} μ(k + r) = Σ_{r<k} «ν»(k + r) + 1",
			By(
				second,
				jIn,
				increment.At(
					j, arg.TermAs[Fun[Nat, Nat]]("λr:num. μ(k + r)"), arg.TermAs[Fun[Nat, Nat]]("λr:num. «ν»(k + r)"))))
		same := arg.Have(
			"μ passes the shifted degree test exactly when ν passes the original one",
			"Σ_{r<k} μ(r) = a + 1 ∧ Σ_{r<k} μ(k + r) = b + 1 ⇔ Σ_{r<k} «ν»(r) = a ∧ Σ_{r<k} «ν»(k + r) = b",
			ByArith(xDegree, yDegree))
		arg.Show(
			"both orders keep the same coefficients",
			By(same))
	}),
})}

// ConvolutionHomogeneousStep expands a monomial of sufficiently high
// degree in each block using bihomogeneous multipliers. Each term
// on a diagonal contributes one degree in each block. Projection
// therefore selects multipliers of degree one less in each block.
var ConvolutionHomogeneousStep = convolutionHomogeneousStepThm{family.Add(registry.ProofEntry{
	Name: "ConvolutionHomogeneousStep",
	Key:  "prop_19f6be8e079b13df",
	Build: family.Sections(Statement{
		Binders: "∀k:num.",
		Conclusion: "∃B:num. ∀μ:(num → num). ∀a b:num. " +
			"    μ ∈ monomials(«convVars») ∧ " +
			"    Σ_{i<k} μ(i) = a + 1 ∧ " +
			"    Σ_{i<k} μ(k + i) = b + 1 ∧ " +
			"    B ≤ a ∧ " +
			"    B ≤ b ⇒ " +
			"    ∃G:(num → (num → num) → int). " +
			"        (∀m:num. m < 2 * k - 1 ⇒ G(m) ∈ «convRing».carrier ∧ «biPart»(a, b, G(m)) = G(m)) ∧ " +
			"        delta_at(int_ring.zero, int_ring.one, μ) = " +
			"        module_sum(«convRing».add, " +
			"            «convRing».zero, " +
			"            «convOutputs», " +
			"            λm:num. «convRing».mul(«convCoeff»(m), G(m)))",
		Abbrev: Abbrev{
			{Name: "H", Text: "λm:num. «biPart»(a, b, G(m))"},
			{Name: "F", Text: "λm:num. λP:((num → num) → int). λi:num. «convRing».mul(«convTerm»(m, i), P)"},
			{Name: "pow", Text: "λv:(num → (num → num) → int). λe:(num → num). " +
				"    module_sum(«convRing».mul, " +
				"        «convRing».one, " +
				"        {r:num | r < k}, " +
				"        λr:num. monoid_pow(«convRing».mul, «convRing».one, v(r), e(r)))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			project := ctx.Lemma(Statement{
				Binders:    "∀k a b:num. ∀G:(num → (num → num) → int).",
				Hypotheses: []string{"∀m:num. m < 2 * k - 1 ⇒ G(m) ∈ «convRing».carrier"},
				Conclusion: "«biPart»(a + 1, " +
					"    b + 1, " +
					"    module_sum(«convRing».add, " +
					"        «convRing».zero, " +
					"        «convOutputs», " +
					"        λm:num. «convRing».mul(«convCoeff»(m), G(m)))) = " +
					"module_sum(«convRing».add, " +
					"    «convRing».zero, " +
					"    «convOutputs», " +
					"    λm:num. «convRing».mul(«convCoeff»(m), «H»(m))) ∧ " +
					"(∀m:num. m < 2 * k - 1 ⇒ «H»(m) ∈ «convRing».carrier)",
			}, func(d *Argument, k, a, b *Expr[Nat], G *Arrow2[Nat, Fun[Nat, Nat], Int], multipliers Fact) {
				algebra := d.Have(
					"The polynomial ring over the integers is commutative",
					"comm_ring_on(«convRing»)",
					By(polynomial_algebra.PolynomialAlgebraCommRingOn.Read(int_ring.CommRingOn)))
				data := d.Conjuncts(
					ConvolutionPolynomialCoefficients.At(k),
					"Both input blocks lie in the polynomial ring",
					"Each diagonal is finite",
					"Each diagonal term is a polynomial",
					"Every convolution coefficient belongs to the ring")
				finite, terms, coefficients := data[1], data[2], data[3]
				outputs := d.TermAs[Set[Nat]]("«convOutputs»")
				bounded := d.Have(
					"There are finitely many output indices",
					"finite(«convOutputs»)",
					By(num_segment.FiniteBelowStrict))
				projected := d.Have(
					"The projected multipliers are still polynomials",
					"∀m:num. m < 2 * k - 1 ⇒ «H»(m) ∈ «convRing».carrier",
					BySets(bounded, multipliers, ConvolutionBidegreeSum.At(k, a, b, G, outputs)))
				add := d.TermAs[Op[IntegerPolynomial]]("«convRing».add")
				zero := d.TermAs[IntegerPolynomial]("«convRing».zero")
				u, v := d.TermAs[Nat]("a + 1"), d.TermAs[Nat]("b + 1")
				diagonal := d.Have(
					"Multiplication by a convolution coefficient raises each degree by one",
					Statement{
						Binders: "∀m:num.",
						Hypotheses: []string{
							"m < 2 * k - 1",
						},
						Conclusion: "«biPart»(a + 1, b + 1, «convRing».mul(«convCoeff»(m), G(m))) = " +
							"«convRing».mul(«convCoeff»(m), «H»(m))",
					},
					Derive(func(e *Argument) {
						m := e.FixAs[Nat]("m")
						index := e.Assume()
						distribute := e.Have(
							"Distribute a multiplier over the diagonal",
							Statement{
								Binders:    "∀P:((num → num) → int).",
								Hypotheses: []string{"P ∈ «convRing».carrier"},
								Conclusion: "«convRing».mul(«convCoeff»(m), P) = " +
									"module_sum(«convRing».add, «convRing».zero, «convDiag»(m), «F»(m, P))",
							},
							By(finite.At(m), terms.At(m), ring.RightDistribSumOn.Read(comm_ring.RingOn.Read(algebra))))
						products := e.Have(
							"The weighted products are polynomials",
							"∀i:num. i ∈ «convDiag»(m) ⇒ «F»(m, G(m), i) ∈ «convRing».carrier",
							By(terms.At(m), multipliers.At(m), index, comm_ring.MulIn.Read(algebra)))
						P := e.TermAs[IntegerPolynomial]("G(m)")
						Q := e.TermAs[IntegerPolynomial]("«H»(m)")
						shift := e.Have(
							"Each product contributes one variable from each block",
							"∀i:num. i ∈ «convDiag»(m) ⇒ «biPart»(a + 1, b + 1, «F»(m, G(m), i)) = «F»(m, «H»(m), i)",
							Derive(func(c *Argument) {
								i := c.FixAs[Nat]("i")
								c.Show(
									"Read the shift at the complementary indices",
									BySets(ConvolutionBidegreeShift.At(k, i, c.TermAs[Nat]("m - i"), a, b, P)))
							}))
						D := e.TermAs[Set[Nat]]("«convDiag»(m)")
						sum := e.Have(
							"Project the distributed sum term by term",
							"«biPart»(a + 1, "+
								"    b + 1, "+
								"    module_sum(«convRing».add, «convRing».zero, «convDiag»(m), «F»(m, G(m)))) = "+
								"module_sum(«convRing».add, «convRing».zero, «convDiag»(m), «F»(m, «H»(m)))",
							By(
								finite.At(m),
								shift,
								products,
								ConvolutionBidegreeSum.At(k, u, v, e.TermAs[Fun[Nat, IntegerPolynomial]]("«F»(m, G(m))"), D),
								finite_sum.ModuleSumCongruence.At(
									add,
									zero,
									D,
									e.TermAs[Fun[Nat, IntegerPolynomial]]("λi:num. «biPart»(a + 1, b + 1, «F»(m, G(m), i))"),
									e.TermAs[Fun[Nat, IntegerPolynomial]]("«F»(m, «H»(m))"))))
						e.Show(
							"Factor the projected multiplier out of the diagonal",
							By(index, multipliers.At(m), projected.At(m), distribute.At(P), distribute.At(Q), sum))
					}))
				summands := d.Have(
					"Each output contributes a polynomial",
					"∀m:num. m ∈ «convOutputs» ⇒ «convRing».mul(«convCoeff»(m), G(m)) ∈ «convRing».carrier",
					BySets(coefficients, multipliers, comm_ring.MulIn.Read(algebra)))
				d.Do(SplitConj(Case(
					"Project the expansion over all outputs",
					CalcEq(
						Leg(
							d.TermAs[IntegerPolynomial](
								"module_sum(«convRing».add, "+
									"    «convRing».zero, "+
									"    «convOutputs», "+
									"    λm:num. «biPart»(a + 1, b + 1, «convRing».mul(«convCoeff»(m), G(m))))"),
							"Project each summand",
							By(
								bounded,
								summands,
								ConvolutionBidegreeSum.At(
									k,
									u,
									v,
									d.TermAs[Fun[Nat, IntegerPolynomial]]("λm:num. «convRing».mul(«convCoeff»(m), G(m))"),
									outputs))),
						FinalLeg(
							"Apply the diagonal identity at each output",
							BySets(
								diagonal,
								finite_sum.ModuleSumCongruence.At(
									add,
									zero,
									outputs,
									d.TermAs[Fun[Nat, IntegerPolynomial]](
										"λm:num. «biPart»(a + 1, b + 1, «convRing».mul(«convCoeff»(m), G(m)))"),
									d.TermAs[Fun[Nat, IntegerPolynomial]]("λm:num. «convRing».mul(«convCoeff»(m), «H»(m))")))))),
					Case(
						"Keep the projected multipliers in the ring",
						By(projected))))
			})
			monomial := ctx.Lemma(Statement{
				Binders:    "∀k:num. ∀m:(num → num).",
				Hypotheses: []string{"m ∈ monomials(«convVars»)"},
				Conclusion: "«convRing».mul(«pow»(«convX», m), «pow»(«convY», λi:num. m(k + i))) = " +
					"delta_at(int_ring.zero, int_ring.one, m)",
			}, func(d *Argument, k *Expr[Nat], m *Arrow[Nat, Nat], allowed Fact) {
				variables := d.Have(
					"Every variable in the two blocks lies in the polynomial ring",
					"∀i:num. i < 2 * k ⇒ «convX»(i) ∈ «convRing».carrier",
					Simp(Fwd(polynomial_algebra.PolynomialAlgebraRingDef)),
					BySets(polynomial_algebra.PolynomialAlgebraVarIn.Read(int_ring.CommRingOn)))
				algebra := d.Have(
					"The integer polynomial ring is commutative",
					"comm_ring_on(«convRing»)",
					By(polynomial_algebra.PolynomialAlgebraCommRingOn.Read(int_ring.CommRingOn)))
				d.Show(
					"Write the monomial as a product and split its factors into the two blocks",
					By(
						algebra,
						variables,
						allowed,
						int_ring.CommRingOn,
						polynomial_algebra_evaluation.MonomialAsProduct.At(
							d.TermAs[RingOps[Int]]("int_ring"), d.TermAs[Set[Nat]]("«convVars»"), m),
						ConvolutionMonomialBlocks.At(
							d.TermAs[RingOps[IntegerPolynomial]]("«convRing»"),
							k,
							d.TermAs[Fun[Nat, IntegerPolynomial]]("«convX»"),
							m)))
			})
			return ctx.Theorem(headline, func(d *Argument, k *Expr[Nat]) {
				B, expand := d.UnpackAs[Nat](ConvolutionUniversalStep.At(k), "B")
				d.Take(B)
				μ := d.FixAs[Fun[Nat, Nat]]("μ")
				a := d.FixAs[Nat]("a")
				b := d.FixAs[Nat]("b")
				degrees := d.Assume()
				high := d.Have(
					"Both block degrees exceed the universal threshold",
					"B < Σ_{i<k} μ(i) ∧ B < Σ_{i<k} μ(k + i)",
					ByArith(degrees))
				G, expansion := d.ObtainAs[Fun[Nat, IntegerPolynomial]](
					"Expand the monomial with unrestricted multipliers",
					"∃G:(num → (num → num) → int). "+
						"    (∀m:num. m < 2 * k - 1 ⇒ G(m) ∈ «convRing».carrier) ∧ "+
						"    delta_at(int_ring.zero, int_ring.one, μ) = "+
						"    module_sum(«convRing».add, "+
						"        «convRing».zero, "+
						"        «convOutputs», "+
						"        λm:num. «convRing».mul(«convCoeff»(m), G(m)))",
					By(expand.At(μ, d.TermAs[Fun[Nat, Nat]]("λi:num. μ(k + i)")), high, degrees, At(monomial, k, μ)))
				fixed := d.Have(
					"The only nonzero coefficient is already in the requested bidegree",
					"«biPart»(a + 1, b + 1, delta_at(int_ring.zero, int_ring.one, μ)) = "+
						"delta_at(int_ring.zero, int_ring.one, μ)",
					Funext(),
					Simp(Fwd(free_module.DeltaAtDef)),
					By(degrees))
				d.Take(d.TermAs[Fun[Nat, IntegerPolynomial]]("«H»"))
				idempotent := d.Have(
					"A second projection keeps exactly the same coefficients",
					"∀P:((num → num) → int). «biPart»(a, b, «biPart»(a, b, P)) = «biPart»(a, b, P)",
					StripQuant(),
					Funext(),
					Basic())
				d.Show(
					"Project the entire expansion and retain the homogeneous multipliers",
					By(idempotent, fixed, expansion, At(project, k, a, b, G)))
			})
		}),
})}
