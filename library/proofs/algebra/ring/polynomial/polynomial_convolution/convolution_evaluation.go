package polynomial_convolution

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_algebra_evaluation"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/weak_compositions"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// ConvolutionEvaluationTable specializes a single integer expansion to
// every commutative ring. Evaluation carries each diagonal sum to the
// corresponding convolution coefficient, and hence preserves their powers.
var ConvolutionEvaluationTable = convolutionEvaluationTableThm{family.Add(registry.ProofEntry{
	Name: "ConvolutionEvaluationTable",
	Key:  "prop_8b6b6a0c66f07521",
	Build: family.Theorem(Statement{
		Binders: "∀k:num.",
		Conclusion: "∃B:num. ∀a b d:num. ∀μ:(num → num). " +
			"    (d = 0 ∨ (B ≤ a ∧ B ≤ b)) ∧ μ ∈ «bigrade»(a + d, b + d) ⇒ " +
			"    ∃Λ:(prod(num → num, num → num) → int). ∀R:ring_ops(A). ∀v:(num → A). " +
			"        comm_ring_on(R) ∧ (∀i:num. i < 2 * k ⇒ v(i) ∈ R.carrier) ⇒ " +
			"        monomial_eval(R, v, μ) = module_sum(R.add, R.zero, «G»(a, b, d), «value»(R, v, Λ))",
		Abbrev: Abbrev{
			{Name: "G", Text: "λa b d:num. set_cross(weak_compositions(2 * k - 1, d), «bigrade»(a, b))"},
			{Name: "c", Text: "λR:ring_ops(A). λv:(num → A). λj:num. " +
				"    module_sum(R.add, R.zero, «convDiag»(j), λi:num. R.mul(v(i), v(k + (j - i))))"},
			{Name: "value", Text: "λR:ring_ops(A). " +
				"λv:(num → A). " +
				"λL:(prod(num → num, num → num) → int). " +
				"λq:prod(num → num, num → num). " +
				"    R.mul(integer_map(R, L(q)), " +
				"        R.mul(monomial_eval(R, «c»(R, v), fst(q)), monomial_eval(R, v, snd(q))))"},
			{Name: "H", Text: "λL:(prod(num → num, num → num) → int). λq:prod(num → num, num → num). " +
				"    «convRing».mul(polynomial_algebra_const(int_ring, L(q)), «convProd»(fst(q), snd(q)))"},
			{Name: "E", Text: "polynomial_algebra_eval(int_ring, R, integer_map(R), v)"},
		},
	}, func(arg *Argument, k *Expr[Nat]) {
		type exponent = Fun[Nat, Nat]
		type index = Prod[exponent, exponent]
		type polynomial = IntegerPolynomial
		B, expand := arg.UnpackAs[Nat](ConvolutionMonomialExpansion.At(k), "B")
		arg.Take(B)
		a := arg.FixAs[Nat]("a")
		b := arg.FixAs[Nat]("b")
		d := arg.FixAs[Nat]("d")
		μ := arg.FixAs[exponent]("μ")
		degrees := arg.Assume()
		Λ, identity := arg.ObtainAs[Fun[index, Int]](
			"Choose the coefficients over the integers before fixing the target ring",
			"∃Λ:(prod(num → num, num → num) → int). "+
				"    «convBasis»(μ) = module_sum(«convRing».add, «convRing».zero, «G»(a, b, d), «H»(Λ))",
			By(expand.At(a, b, d, μ), degrees))
		arg.Take(Λ)
		R := arg.FixAs[RingOps[A]]("R")
		v := arg.FixAs[Fun[Nat, A]]("v")
		data := arg.Conjuncts(
			arg.Assume(),
			"The target ring is commutative",
			"The two blocks take values in its carrier")
		ring, values := data[0], data[1]
		Z := arg.TermAs[RingOps[Int]]("int_ring")
		φ := arg.TermAs[Fun[Int, A]]("integer_map(R)")
		P := arg.TermAs[RingOps[polynomial]]("«convRing»")
		variables := arg.TermAs[Set[Nat]]("«convVars»")
		algebra := arg.Have(
			"The integer polynomial ring is commutative",
			"comm_ring_on(«convRing»)",
			By(polynomial_algebra.PolynomialAlgebraCommRingOn.Read(int_ring.CommRingOn)))
		integers := arg.Have(
			"Map the integers into the target ring",
			"ring_homomorphism(int_ring, R, integer_map(R))",
			By(characteristic_zero.IntegerMapHomomorphism.Read(ring)))
		evaluation := arg.Have(
			"Extend the integer map by sending each variable to its prescribed value",
			"ring_homomorphism(«convRing», R, «E»)",
			By(integers, values, polynomial_algebra_evaluation.PolynomialAlgebraEvalHom))
		distinct := arg.Have(
			"The unit coefficient is nonzero over the integers",
			"int_ring.one ≠ int_ring.zero",
			ByArith(int_ring.IntRingDef, module_record.RingZeroDef, module_record.RingOneDef))
		basis := arg.Have(
			"Each basis polynomial evaluates to its input monomial",
			"∀ν:(num → num). ν ∈ monomials(«convVars») ⇒ «E»(«convBasis»(ν)) = monomial_eval(R, v, ν)",
			Derive(func(c *Argument) {
				ν := c.FixAs[exponent]("ν")
				supported := c.Assume()
				c.Show(
					"The integer map preserves one, which acts as the identity on the monomial value",
					By(
						ring,
						values,
						supported,
						distinct,
						integers,
						polynomial_algebra_evaluation.MonomialEvalIn.At(R, variables, v, ν),
						polynomial_algebra_evaluation.PolynomialAlgebraEvalMonomial))
			}))
		coefficients := ConvolutionPolynomialCoefficients.At(k)
		diagonal := arg.Have(
			"Evaluation sends every coefficient to the corresponding convolution sum",
			"∀m:num. «E»(«convCoeff»(m)) = «c»(R, v, m)",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("m")
				terms := c.Have(
					"Each diagonal term uses one variable from each block",
					"∀i:num. i ∈ «convDiag»(m) ⇒ «E»(«convTerm»(m, i)) = R.mul(v(i), v(k + (m - i)))",
					Derive(func(e *Argument) {
						i := e.FixAs[Nat]("i")
						inside := e.Assume()
						bounds := e.Have(
							"Both positions lie in their blocks and in the full input range",
							"i < k ∧ m - i < k ∧ i < 2 * k ∧ k + (m - i) < 2 * k",
							ByArith(inside))
						j := e.TermAs[Nat]("k + (m - i)")
						e.Show(
							"Evaluate the product at its two positions",
							By(
								bounds,
								integers,
								values.At(i),
								values.At(j),
								coefficients,
								ring_homomorphism.MapMul.Read(evaluation).AsFact().At(
									e.TermAs[polynomial]("«convX»(i)"), e.TermAs[polynomial]("«convY»(m - i)")),
								polynomial_algebra_evaluation.PolynomialAlgebraEvalVar.At(Z, R, φ, v, i),
								polynomial_algebra_evaluation.PolynomialAlgebraEvalVar.At(Z, R, φ, v, j)))
					}))
				c.Show(
					"Sum over the finite diagonal",
					CalcEq(
						Leg(
							c.TermAs[A]("module_sum(R.add, R.zero, «convDiag»(m), λi:num. «E»(«convTerm»(m, i)))"),
							"Evaluation preserves the sum of polynomial terms",
							By(
								coefficients,
								ring_homomorphism.MapSum.Read(evaluation).At(
									c.TermAs[Set[Nat]]("«convDiag»(m)"), c.TermAs[Fun[Nat, polynomial]]("«convTerm»(m)")))),
						FinalLeg(
							"Replace each term by its value",
							By(terms, finite_sum.ModuleSumCongruence))))
			}))
		specialized := arg.Have(
			"The evaluated coefficient sequence is the convolution",
			"(λm:num. «E»(«convCoeff»(m))) = «c»(R, v)",
			Funext(),
			By(diagonal))
		outputs := arg.TermAs[Set[Nat]]("«convOutputs»")
		C := arg.TermAs[Fun[Nat, polynomial]]("«convCoeff»")
		powers := arg.Have(
			"Evaluation preserves the output monomial of every weak composition",
			Statement{
				Binders:    "∀w:(num → num).",
				Hypotheses: []string{"w ∈ weak_compositions(2 * k - 1, d)"},
				Conclusion: "«convPowers»(w) ∈ «convRing».carrier ∧ " +
					"«E»(«convPowers»(w)) = monomial_eval(R, «c»(R, v), w)",
			},
			Derive(func(c *Argument) {
				w := c.FixAs[exponent]("w")
				composition := c.Assume()
				monomial := c.Have(
					"The composition is supported on the output indices",
					"w ∈ monomials(«convOutputs»)",
					By(composition, WeakCompositionMonomial.At(c.TermAs[Nat]("2 * k - 1"), d, w)))
				c.Do(SplitConj(
					Case(
						"The powers form a polynomial",
						By(
							algebra,
							monomial,
							coefficients,
							polynomial_algebra_evaluation.MonomialEvalIn.At(P, outputs, C, w))),
					Case(
						"Apply naturality to the coefficient sequence",
						specialized.RwRev(),
						By(
							evaluation,
							monomial,
							coefficients,
							polynomial_algebra_evaluation.MonomialEvalNatural.At(
								P, R, c.TermAs[Fun[polynomial, A]]("«E»"), outputs, C, w)))))
			}))
		summands := arg.Have(
			"Each polynomial summand specializes with its integer coefficient intact",
			Statement{
				Binders:    "∀q:prod(num → num, num → num).",
				Hypotheses: []string{"q ∈ «G»(a, b, d)"},
				Conclusion: "«H»(Λ, q) ∈ «convRing».carrier ∧ «E»(«H»(Λ, q)) = «value»(R, v, Λ, q)",
			},
			Derive(func(c *Argument) {
				c.FixAs[index]("q")
				inTable := c.Assume()
				parts := c.Have(
					"Separate the output composition and the residual bidegree",
					"fst(q) ∈ weak_compositions(2 * k - 1, d) ∧ snd(q) ∈ «bigrade»(a, b)",
					By(inTable, set_product.InCrossProjections))
				residual := c.Have(
					"The residual exponent indexes a basis polynomial",
					"«convBasis»(snd(q)) ∈ «convRing».carrier",
					Simp(
						Fwd(polynomial_algebra.PolynomialAlgebraRingDef),
						Fwd(polynomial_algebra.PolynomialAlgebraDef)),
					By(parts, free_module.DeltaAtIn.Read(int_ring.CommRingOn)))
				weight := c.TermAs[Int]("Λ(q)")
				constant := c.Have(
					"The table entry gives a constant polynomial",
					"polynomial_algebra_const(int_ring, Λ(q)) ∈ «convRing».carrier",
					Simp(Fwd(polynomial_algebra.PolynomialAlgebraRingDef)),
					By(
						int_ring.IntegerRingCarrierUniversal,
						int_ring.CommRingOn,
						polynomial_algebra.PolynomialAlgebraConstIn.At(Z, variables, weight)))
				w := c.TermAs[exponent]("fst(q)")
				ν := c.TermAs[exponent]("snd(q)")
				product := c.Have(
					"Multiply the output powers by the residual monomial",
					"«convProd»(fst(q), snd(q)) ∈ «convRing».carrier",
					By(residual, parts, powers.At(w), comm_ring.MulIn.Read(algebra)))
				image := c.Have(
					"The two factors specialize to the output and input monomials",
					"«E»(«convProd»(fst(q), snd(q))) = "+
						"R.mul(monomial_eval(R, «c»(R, v), fst(q)), monomial_eval(R, v, snd(q)))",
					By(
						residual,
						parts,
						powers.At(w),
						basis.At(ν),
						ring_homomorphism.MapMul.Read(evaluation).AsFact().At(
							c.TermAs[polynomial]("«convPowers»(fst(q))"), c.TermAs[polynomial]("«convBasis»(snd(q))"))))
				c.Do(SplitConj(
					Case(
						"The integer multiple is a polynomial",
						By(constant, product, comm_ring.MulIn.Read(algebra))),
					Case(
						"Its scalar becomes the image of the integer in the target ring",
						By(
							constant,
							product,
							image,
							integers,
							int_ring.IntegerRingCarrierUniversal,
							ring_homomorphism.MapMul.Read(evaluation).AsFact().At(
								c.TermAs[polynomial]("polynomial_algebra_const(int_ring, Λ(q))"),
								c.TermAs[polynomial]("«convProd»(fst(q), snd(q))")),
							polynomial_algebra_evaluation.PolynomialAlgebraEvalConst.At(Z, R, φ, v, weight)))))
			}))
		finite := arg.Have(
			"There are finitely many choices for both exponents",
			"finite(«G»(a, b, d))",
			By(
				ConvolutionBidegreeFinite.At(k, a, b),
				weak_compositions.WeakCompositionsFinite.At(arg.TermAs[Nat]("2 * k - 1"), d),
				finite_set.FiniteProduct))
		arg.Show(
			"Evaluate the integer expansion term by term",
			CalcEq(
				Leg(
					arg.TermAs[A]("«E»(module_sum(«convRing».add, «convRing».zero, «G»(a, b, d), «H»(Λ)))"),
					"The integer expansion equals the input basis polynomial",
					identity.RwRev(),
					By(basis.At(μ), degrees)),
				Leg(
					arg.TermAs[A](
						"module_sum(R.add, R.zero, «G»(a, b, d), λq:prod(num → num, num → num). «E»(«H»(Λ, q)))"),
					"Move evaluation through the finite sum",
					By(
						finite,
						summands,
						ring_homomorphism.MapSum.Read(evaluation).At(
							arg.TermAs[Set[index]]("«G»(a, b, d)"), arg.TermAs[Fun[index, polynomial]]("«H»(Λ)")))),
				FinalLeg(
					"Substitute the weighted products of monomials",
					By(summands, finite_sum.ModuleSumCongruence))))
	}),
})}
