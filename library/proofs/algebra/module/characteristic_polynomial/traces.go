package characteristic_polynomial

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/formal_series"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ReciprocalPolynomialTraces — Newton's identities: det(I − X·P) satisfies the series recurrence whose m-th term is minus the trace of the m-th power of P.
var ReciprocalPolynomialTraces = reciprocalPolynomialTracesThm{family.Add(registry.ProofEntry{
	Name: "ReciprocalPolynomialTraces",
	Key:  "prop_58112ee4497f13e4",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀n:num. ∀P:(num → num → A).",
		Hypotheses: []string{
			"matrix_over(R, n, P)",
		},
		Conclusion: "series_recurrence(R, " +
			"    matrix_reciprocal_polynomial(R, n, P), " +
			"    λm:num. COND(m = 0, R.zero, -«powerTraces»(R, n, P, m)))",
		Abbrev: Abbrev{
			{Name: "S", Text: "{r:num | r < n}"},
			{Name: "adjugate", Text: "matrix_adjugate(polynomial_ring(R), " +
				"    n, " +
				"    matrix_reciprocal_pencil(R, n, P))"},
			{Name: "der", Text: "polynomial_derivative(R.add, R.zero, R.mul, R.one)"},
			{Name: "constantPoly", Text: "λz:A. vec_scalar_mul(R.mul, z, basis_vector(R.zero, R.one, 0))"},
			{Name: "Ak", Text: "λk:num. λi:num. λj:num. «adjugate»(i, j, k)"},
			{Name: "PA", Text: "λk:num. matrix_product(R, n, P, «Ak»(k))"},
			{Name: "PATerm", Text: "λk:num. λi:num. λj:num. λl:num. R.mul(P(i, l), «Ak»(k, l, j))"},
			{Name: "upTo", Text: "λk:num. {h:num | h≤k}"},
			{Name: "partialPA", Text: "λk:num. λi:num. λj:num. " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        «upTo»(k), " +
				"        λh:num. " +
				"            R.mul(matrix_reciprocal_polynomial(R, n, P, h), " +
				"                matrix_pow(R, n, P, suc(k-h), i, j)))"},
			{Name: "weightedTrace", Text: "λk:num. λh:num. " +
				"    R.mul(matrix_reciprocal_polynomial(R, n, P, h), «powerTraces»(R, n, P, suc(k-h)))"},
		},
	}, reciprocalPolynomialTraces),
	Reading: "The recurrence is series_recurrence's: a(0) is one, and k·a(k) is the sum of " +
		"m(i)·a(k − i) over 0 < i ≤ k, with m(0) set to zero. It holds at every k, beyond the " +
		"size n as well, where a(k) is zero. No division is made, so the ring is any " +
		"commutative ring; that the recurrence determines the coefficients needs characteristic " +
		"zero and no zero divisors, and is formal_series.RecurrenceDeterminesCoefficients.",
})}

// pencilEntryDerivative — Differentiate an entry of the pencil: its derivative is the constant −P(i, j).
func pencilEntryDerivative(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀n:num. ∀P:(num→num→A).",
		Hypotheses: []string{"matrix_over(R, n, P)"},
		Conclusion: "∀i j:num. " +
			"    i < n ∧ j < n ⇒ «der»(matrix_reciprocal_pencil(R, n, P, i, j)) = «constantPoly»(-P(i, j))",
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n *Expr[Nat],
		P *Arrow2[Nat, Nat, A],
		over Fact,
	) {
		additive := comm_ring.AddMonoidOn.Read(R)
		a.FixAs[Nat]("i")
		a.FixAs[Nat]("j")
		a.Assume()
		a.Do(Funext())
		a.Do(Simp(
			Fwd(polynomial.PolynomialDerivativeDef),
			Fwd(matrixReciprocalPencilDef),
			Fwd(vec_space.VecScalarMulDef),
			Fwd(vec_space.BasisVectorDef)))
		a.FixAs[Nat]("degree")
		degree := a.Have(
			"the linear term contributes only at degree zero",
			"suc(degree) ≠ 0 ∧ (suc(degree) = 1 ⇔ degree = 0)",
			Arith(),
			TrivialNormalized())
		multipleIn := a.Have(
			"the natural multiple of one belongs to the ring",
			"monoid_pow(R.add, R.zero, R.one, suc(degree)) ∈ R.carrier",
			By(
				comm_ring.OneIn.Read(R),
				At(comm_monoid.PowIn.Read(additive), a.TermAs[A]("R.one"), a.TermAs[Nat]("suc(degree)"))))
		negativeIn := a.Have(
			"the negated matrix entry belongs to the ring",
			"-P(i, j) ∈ R.carrier",
			By(
				over,
				matrix.MatrixOverEntries.Read(R).At(n, P),
				At(comm_ring.NegIn.Read(R), a.TermAs[A]("P(i, j)"))))
		a.Cases(a.Term("degree = 0"))
		a.When(
			"read the constant coefficient",
			func(c *Argument, degreeCase Fact) {
				units := c.Have(
					"unit factors leave the negated entry unchanged",
					"R.one * -P(i, j) = -P(i, j) ∧ -P(i, j) * R.one = -P(i, j)",
					Derive(func(d *Argument) {
						multiplicative := comm_ring.MulMonoidOn.Read(R)
						d.Show(
							"one is the identity on either side",
							By(
								negativeIn,
								At(comm_monoid.LeftIdentityOn.Read(multiplicative), d.TermAs[A]("-P(i, j)")),
								At(comm_monoid.RightIdentityOn.Read(multiplicative), d.TermAs[A]("-P(i, j)"))))
					}))
				c.Show(
					"at degree zero one copy of the linear coefficient is the negated entry",
					By(
						units,
						degree,
						degreeCase,
						comm_ring.OneIn.Read(R),
						At(comm_monoid.PowOneOn.Read(additive), c.TermAs[A]("R.one"))))
			})
		a.Otherwise(
			"read a positive coefficient",
			func(c *Argument, degreeCase Fact) {
				c.Show(
					"above degree zero both sides are zero, the pencil having no coefficient past degree one",
					By(comm_ring.MulRightZeroOn.Read(R), degree, negativeIn, multipleIn, degreeCase))
			})
	})
}

// pencilDerivativeTrace — Differentiate the pencil determinant by its cofactors.
func pencilDerivativeTrace(ctx *Script, pencilEntryDerivativeRule *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀n:num. ∀P:(num→num→A).",
		Hypotheses: []string{"matrix_over(R, n, P)"},
		Conclusion: "∀k:num. " +
			"    «der»(matrix_reciprocal_polynomial(R, n, P), k) = R.neg(matrix_trace(R, n, «PA»(k)))",
		Abbrev: Abbrev{
			{Name: "derivativeCofactor", Text: "λj:num. λi:num. " +
				"    polynomial_ring(R).mul(«der»(matrix_reciprocal_pencil(R, n, P, j, i)), «adjugate»(i, j))"},
			{Name: "adjDerivativeDiagonal", Text: "λi:num. " +
				"    module_sum(polynomial_ring(R).add, " +
				"        polynomial_ring(R).zero, " +
				"        «S», " +
				"        λj:num. «derivativeCofactor»(j, i))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n *Expr[Nat],
		P *Arrow2[Nat, Nat, A],
		over Fact,
	) {
		polyRing := polynomial.PolynomialRingOn.Read(R)
		derivativeIn := a.Have(
			"derivatives of polynomials remain in the polynomial ring",
			"∀p:(num → A). p ∈ polynomial_ring(R).carrier ⇒ «der»(p) ∈ polynomial_ring(R).carrier",
			Simp(Fwd(polynomial.PolynomialRingDef)),
			BySets(polynomial.DerivativeOverCarrier.Read(R)))
		derivation := a.Have(
			"the polynomial derivative satisfies additivity and the product rule",
			Statement{
				Binders:    "∀u v:(num → A).",
				Hypotheses: []string{"u ∈ polynomial_ring(R).carrier ∧ v ∈ polynomial_ring(R).carrier"},
				Conclusion: "«der»(polynomial_ring(R).add(u, v)) = polynomial_ring(R).add(«der»(u), «der»(v)) ∧ " +
					"«der»(polynomial_ring(R).mul(u, v)) = " +
					"polynomial_ring(R).add(polynomial_ring(R).mul(«der»(u), v), polynomial_ring(R).mul(u, «der»(v)))",
			},
			Simp(Fwd(polynomial.PolynomialRingDef)),
			BySets(
				polynomial.DerivativeAdd.Read(R),
				polynomial.DerivativeMul.Read(R),
				polynomial.PolynomialOverDef))
		jacobi := a.Have(
			"the determinant derivative is the sum of its differentiated entries times their cofactors",
			"«der»(matrix_reciprocal_polynomial(R, n, P)) = "+
				"module_sum(polynomial_ring(R).add, polynomial_ring(R).zero, «S», «adjDerivativeDiagonal»)",
			Simp(Fwd(MatrixReciprocalPolynomialDef)),
			By(
				over,
				ReciprocalPencilOver.Read(R).At(n, P),
				derivativeIn,
				derivation,
				determinant.DeterminantCofactorDerivative.Read(polyRing).At(
					a.TermAs[Fun2[Fun[Nat, A], Nat, A]]("«der»"),
					n,
					a.TermAs[Fun3[Nat, Nat, Nat, A]]("matrix_reciprocal_pencil(R, n, P)"))))
		adjEntries := a.Have(
			"each adjugate entry is a polynomial",
			"∀i j:num. «adjugate»(i, j) ∈ polynomial_ring(R).carrier",
			By(
				over,
				ReciprocalPencilOver.Read(R).At(n, P),
				determinant.AdjugateOver.Read(polyRing).At(
					n,
					a.TermAs[Fun3[Nat, Nat, Nat, A]]("matrix_reciprocal_pencil(R, n, P)")),
				matrix.MatrixOverEntries.Read(polyRing).At(
					n,
					a.TermAs[Fun3[Nat, Nat, Nat, A]]("«adjugate»"))))
		coefficients := a.Have(
			"all adjugate coefficients belong to the base ring",
			"∀i j k:num. «Ak»(k, i, j) ∈ R.carrier",
			BySets(adjEntries, polynomial.PolynomialRingDef, polynomial.PolynomialOverDef))
		additive := comm_ring.AddMonoidOn.Read(R)
		productsIn := a.Have(
			"the differentiated entries times their cofactors are polynomials",
			"∀i j:num. «derivativeCofactor»(j, i) ∈ polynomial_ring(R).carrier",
			By(
				comm_ring.MulIn.Read(polyRing),
				over,
				ReciprocalPencilOver.Read(R).At(n, P),
				matrix.MatrixOverEntries.Read(polyRing).At(
					n,
					a.TermAs[Fun3[Nat, Nat, Nat, A]]("matrix_reciprocal_pencil(R, n, P)")),
				adjEntries,
				derivativeIn))
		polyAdd := comm_ring.AddMonoidOn.Read(polyRing)
		columnsIn := a.Have(
			"each sum down a column is a polynomial",
			"∀i:num. «adjDerivativeDiagonal»(i) ∈ polynomial_ring(R).carrier",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Show(
					"a finite sum of polynomials is a polynomial",
					By(
						productsIn,
						num_segment.FiniteBelowStrict.At(n),
						At(
							finite_sum.ModuleSumIn.Read(polyAdd),
							b.TermAs[Set[Nat]]("«S»"),
							b.TermAs[Fun2[Nat, Nat, A]]("λj:num. «derivativeCofactor»(j, i)"))))
			}))
		polyMul := comm_ring.MulMonoidOn.Read(polyRing)
		productCoefficient := a.Have(
			"a constant derivative scales every cofactor coefficient",
			"∀i j k:num. i < n ∧ j < n ⇒ «derivativeCofactor»(j, i, k) = -«PATerm»(k, j, j, i)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				b.FixAs[Nat]("k")
				active := b.Assume()
				negativeIn := b.Have(
					"the negated matrix entry belongs to the ring",
					"-P(j, i) ∈ R.carrier",
					By(comm_ring.NegIn.Read(R), over, matrix.MatrixOverEntries.Read(R).At(n, P)))
				commute := b.Have(
					"move the constant derivative to the right of its cofactor",
					"«derivativeCofactor»(j, i) = polynomial_ring(R).mul(«adjugate»(i, j), «constantPoly»(-P(j, i)))",
					By(
						At(adjEntries, b.TermAs[Nat]("i"), b.TermAs[Nat]("j")),
						over,
						ReciprocalPencilOver.Read(R).At(n, P),
						matrix.MatrixOverEntries.Read(polyRing).At(
							n,
							b.TermAs[Fun3[Nat, Nat, Nat, A]]("matrix_reciprocal_pencil(R, n, P)")),
						derivativeIn,
						Read(pencilEntryDerivativeRule, R).At(n, P, b.TermAs[Nat]("j"), b.TermAs[Nat]("i")),
						active,
						At(
							comm_monoid.CommOn.Read(polyMul),
							b.TermAs[Fun[Nat, A]]("«der»(matrix_reciprocal_pencil(R, n, P, j, i))"),
							b.TermAs[Fun[Nat, A]]("«adjugate»(i, j)"))))
				cofactorPoly := b.Have(
					"the cofactor satisfies polynomial closure and finite support",
					"polynomial_over(R.zero, R.carrier, «adjugate»(i, j))",
					BySets(At(adjEntries, b.TermAs[Nat]("i"), b.TermAs[Nat]("j"))))
				scaleCofactor := b.Have(
					"multiplication by the constant polynomial scales the cofactor",
					"polynomial_ring(R).mul(«adjugate»(i, j), «constantPoly»(-P(j, i))) = "+
						"vec_scalar_mul(R.mul, -P(j, i), «adjugate»(i, j))",
					Simp(Fwd(polynomial.PolynomialRingDef)),
					By(
						cofactorPoly,
						negativeIn,
						polynomial.PolynomialRingDef.At(b.TermAs[RingOps[A]]("R")),
						At(
							polynomial.PolynomialMulConstant.Read(R),
							b.TermAs[A]("-P(j, i)"),
							b.TermAs[Fun[Nat, A]]("«adjugate»(i, j)"))))
				scaleAt := b.Have(
					"take the coefficient of the scaled cofactor",
					"vec_scalar_mul(R.mul, -P(j, i), «adjugate»(i, j), k) = -P(j, i) * «Ak»(k, i, j)",
					Simp(Fwd(vec_space.VecScalarMulDef)),
					Arith(),
					TrivialNormalized())
				b.Show(
					"commute the factors, scale the cofactor, read its coefficient and take the sign out",
					By(
						commute,
						scaleCofactor,
						scaleAt,
						over,
						matrix.MatrixOverEntries.Read(R).At(n, P),
						At(coefficients, b.TermAs[Nat]("i"), b.TermAs[Nat]("j"), b.TermAs[Nat]("k")),
						At(comm_ring.MulLeftNegOn.Read(R), b.TermAs[A]("P(j, i)"), b.TermAs[A]("«Ak»(k, i, j)"))))
			}))
		a.FixAs[Nat]("k")
		outerCoefficient := a.Have(
			"take the coefficient of the outer column sum",
			"«der»(matrix_reciprocal_polynomial(R, n, P), k) = "+
				"module_sum(R.add, R.zero, «S», λi:num. «adjDerivativeDiagonal»(i, k))",
			By(
				jacobi,
				columnsIn,
				num_segment.FiniteBelowStrict.At(n),
				polynomial.PolynomialSumCoefficient.Read(R).At(
					a.TermAs[Set[Nat]]("«S»"),
					a.TermAs[Fun2[Nat, Nat, A]]("«adjDerivativeDiagonal»"),
					a.TermAs[Nat]("k"))))
		innerCoefficient := a.Have(
			"take the coefficient of each inner row sum",
			"∀i:num. "+
				"    «adjDerivativeDiagonal»(i, k) = "+
				"    module_sum(R.add, R.zero, «S», λj:num. «derivativeCofactor»(j, i, k))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Show(
					"coefficients pass through a finite sum of polynomials",
					By(
						productsIn,
						num_segment.FiniteBelowStrict.At(n),
						polynomial.PolynomialSumCoefficient.Read(R).At(
							b.TermAs[Set[Nat]]("«S»"),
							b.TermAs[Fun2[Nat, Nat, A]]("λj:num. «derivativeCofactor»(j, i)"),
							b.TermAs[Nat]("k"))))
			}))
		summandsIn := a.Have(
			"entrywise matrix products belong to the ring",
			"∀i j:num. «PATerm»(k, j, j, i) ∈ R.carrier",
			By(comm_ring.MulIn.Read(R), over, matrix.MatrixOverEntries.Read(R).At(n, P), coefficients))
		negativeColumn := a.Have(
			"pull the minus sign outside each column sum",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ «S»"},
				Conclusion: "«adjDerivativeDiagonal»(i, k) = " +
					"-module_sum(R.add, R.zero, «S», λj:num. «PATerm»(k, j, j, i))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				member := b.Assume()
				equalEntries := b.Have(
					"the active column entries are the negative product entries",
					"∀j:num. j ∈ «S» ⇒ «derivativeCofactor»(j, i, k) = -«PATerm»(k, j, j, i)",
					BySets(productCoefficient, member))
				replaceEntries := b.Have(
					"replace the summands by their signed matrix products",
					"module_sum(R.add, R.zero, «S», λj:num. «derivativeCofactor»(j, i, k)) = "+
						"module_sum(R.add, R.zero, «S», λj:num. -«PATerm»(k, j, j, i))",
					By(
						equalEntries,
						finite_sum.ModuleSumCongruence.At(
							b.TermAs[Op[A]]("R.add"),
							b.TermAs[A]("R.zero"),
							b.TermAs[Set[Nat]]("«S»"),
							b.TermAs[Fun[Nat, A]]("λj:num. «derivativeCofactor»(j, i, k)"),
							b.TermAs[Fun[Nat, A]]("λj:num. -«PATerm»(k, j, j, i)"))))
				b.Show(
					"the minus sign comes out of the finite sum",
					By(
						At(innerCoefficient, b.TermAs[Nat]("i")),
						replaceEntries,
						num_segment.FiniteBelowStrict.At(n),
						summandsIn,
						At(
							finite_sum.ModuleSumNeg.Read(comm_ring.AddGroupOn.Read(R)),
							b.TermAs[Set[Nat]]("«S»"),
							b.TermAs[Fun[Nat, A]]("λj:num. «PATerm»(k, j, j, i)"))))
			}))
		columnSumIn := a.Have(
			"each unsigned column sum belongs to the ring",
			"∀i:num. module_sum(R.add, R.zero, «S», λj:num. «PATerm»(k, j, j, i)) ∈ R.carrier",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Show(
					"a finite sum of ring elements is in the ring",
					By(
						num_segment.FiniteBelowStrict.At(n),
						summandsIn,
						At(
							finite_sum.ModuleSumIn.Read(additive),
							b.TermAs[Set[Nat]]("«S»"),
							b.TermAs[Fun[Nat, A]]("λj:num. «PATerm»(k, j, j, i)"))))
			}))
		outerSigns := a.Have(
			"sum the negated column sums",
			"module_sum(R.add, R.zero, «S», λi:num. «adjDerivativeDiagonal»(i, k)) = "+
				"module_sum(R.add, "+
				"    R.zero, "+
				"    «S», "+
				"    λi:num. -module_sum(R.add, R.zero, «S», λj:num. «PATerm»(k, j, j, i)))",
			By(
				negativeColumn,
				finite_sum.ModuleSumCongruence.At(
					a.TermAs[Op[A]]("R.add"),
					a.TermAs[A]("R.zero"),
					a.TermAs[Set[Nat]]("«S»"),
					a.TermAs[Fun[Nat, A]]("λi:num. «adjDerivativeDiagonal»(i, k)"),
					a.TermAs[Fun[Nat, A]]("λi:num. -module_sum(R.add, R.zero, «S», λj:num. «PATerm»(k, j, j, i))"))))
		exchange := a.Have(
			"exchange the row and column sums to read the matrix trace",
			"module_sum(R.add, "+
				"    R.zero, "+
				"    «S», "+
				"    λi:num. module_sum(R.add, R.zero, «S», λj:num. «PATerm»(k, j, j, i))) = "+
				"matrix_trace(R, n, «PA»(k))",
			Simp(Fwd(matrix.MatrixTraceDef), Fwd(matrix.MatrixProductDef)),
			By(
				num_segment.FiniteBelowStrict.At(n),
				summandsIn,
				At(
					finite_sum.ModuleSumSwap.Read(comm_ring.AddMonoidOn.Read(R)),
					a.TermAs[Set[Nat]]("«S»"),
					a.TermAs[Set[Nat]]("«S»"),
					a.TermAs[Fun2[Nat, Nat, A]]("λi:num. λj:num. «PATerm»(k, j, j, i)"))))
		a.Show(
			"Jacobi's coefficient is minus the sum of the column sums, which the exchange reads as the trace",
			By(
				outerCoefficient,
				outerSigns,
				exchange,
				columnSumIn,
				num_segment.FiniteBelowStrict.At(n),
				At(
					finite_sum.ModuleSumNeg.Read(comm_ring.AddGroupOn.Read(R)),
					a.TermAs[Set[Nat]]("«S»"),
					a.TermAs[Fun[Nat, A]]("λi:num. module_sum(R.add, R.zero, «S», λj:num. «PATerm»(k, j, j, i))"))))
	})
}

// pencilEntryProduct — Read the two pencil coefficients in a convolution.
func pencilEntryProduct(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀n i j:num. ∀P:(num→num→A). ∀g:(num→A).",
		Hypotheses: []string{"matrix_over(R, n, P) ∧ (∀h:num. g(h)∈R.carrier) ∧ i<n ∧ j<n"},
		Conclusion: "polynomial_ring(R).mul(matrix_reciprocal_pencil(R, n, P, i, j), g, 0)=COND(i=j, " +
			"    g(0), " +
			"    R.zero) ∧ " +
			"(∀k:num. " +
			"    polynomial_ring(R).mul(matrix_reciprocal_pencil(R, n, P, i, j), g, suc(k))=R.add( " +
			"        COND(i=j, g(suc(k)), R.zero), R.neg(R.mul(P(i, j), g(k)))))",
		Abbrev: Abbrev{
			{Name: "convolutionTerm", Text: "λk:num. λh:num. " +
				"    R.mul(matrix_reciprocal_pencil(R, n, P, i, j, h), g(suc(k)-h))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n, i, j *Expr[Nat],
		P *Arrow2[Nat, Nat, A],
		g *Arrow[Nat, A],
		overActive Fact,
	) {
		additive := comm_ring.AddMonoidOn.Read(R)
		multiplicative := comm_ring.MulMonoidOn.Read(R)
		pencil := a.Have(
			"the pencil has only a constant and a linear coefficient",
			"∀h:num. "+
				"    matrix_reciprocal_pencil(R, n, P, i, j, h) = "+
				"    COND(h = 0, COND(i = j, R.one, R.zero), COND(h = 1, -P(i, j), R.zero))",
			Simp(Fwd(matrixReciprocalPencilDef), Fwd(matrix.MatrixIdentityDef)),
			By(overActive))
		coefficients := a.Have(
			"the pencil coefficients belong to the base ring",
			"∀h:num. matrix_reciprocal_pencil(R, n, P, i, j, h) ∈ R.carrier",
			By(
				comm_ring.OneIn.Read(R),
				comm_ring.ZeroIn.Read(R),
				pencil,
				overActive,
				matrix.MatrixOverEntries.Read(R).At(n, P),
				At(comm_ring.NegIn.Read(R), a.TermAs[A]("P(i, j)"))))
		constantProduct := a.Have(
			"multiplication by the constant coefficient selects the diagonal",
			"∀x:A. x ∈ R.carrier ⇒ matrix_reciprocal_pencil(R, n, P, i, j, 0) * x = COND(i = j, x, R.zero)",
			By(
				comm_monoid.LeftIdentityOn.Read(multiplicative),
				comm_ring.MulLeftZeroOn.Read(R),
				At(pencil, a.TermAs[Nat]("0"))))
		convolution := a.Have(
			"polynomial multiplication is coefficient convolution",
			"∀f h:(num → A). polynomial_ring(R).mul(f, h) = polynomial_mul(R.add, R.zero, R.mul, f, h)",
			Simp(Fwd(polynomial.PolynomialRingDef)),
			Arith(),
			TrivialNormalized())
		degreeZero := a.Have(
			"degree zero uses only the constant pencil coefficient",
			"polynomial_ring(R).mul(matrix_reciprocal_pencil(R, n, P, i, j), g, 0) = COND(i = j, g(0), R.zero)",
			By(
				At(convolution, a.TermAs[Fun[Nat, A]]("matrix_reciprocal_pencil(R, n, P, i, j)"), g),
				At(constantProduct, a.TermAs[A]("g(0)")),
				coefficients,
				overActive,
				At(
					polynomial.PolynomialMulAtZero.Read(R),
					a.TermAs[Fun[Nat, A]]("matrix_reciprocal_pencil(R, n, P, i, j)"),
					g)))
		successor := a.Have(
			"a positive coefficient receives precisely the constant and linear contributions",
			"∀k:num. "+
				"    polynomial_ring(R).mul(matrix_reciprocal_pencil(R, n, P, i, j), g, suc(k)) = "+
				"    COND(i = j, g(suc(k)), R.zero) + -(P(i, j) * g(k))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				finite := b.Have(
					"the coefficient indices form a finite segment",
					"finite(«upTo»(suc(k)))",
					By(num_segment.FiniteBelow.At(b.TermAs[Nat]("suc(k)"))))
				finiteRest := b.Have(
					"deleting the constant index preserves finiteness",
					"finite(delete(«upTo»(suc(k)), 0))",
					By(finite, finite_set.FiniteDelete))
				indices := b.Have(
					"the constant and linear indices are distinct and in range",
					"0 ≤ suc(k) ∧ 1 ≤ suc(k) ∧ suc(k) - 0 = suc(k) ∧ suc(k) - 1 = k ∧ 1 ≠ 0",
					Arith(),
					TrivialNormalized())
				members := b.Have(
					"the linear index remains after removing the constant index",
					"0 ∈ «upTo»(suc(k)) ∧ 1 ∈ delete(«upTo»(suc(k)), 0)",
					BySets(indices))
				termsIn := b.Have(
					"every convolution term belongs to the ring",
					"∀h:num. «convolutionTerm»(k, h) ∈ R.carrier",
					By(comm_ring.MulIn.Read(R), coefficients, overActive))
				higher := b.Have(
					"terms of order at least two vanish",
					"∀h:num. h ∈ delete(«upTo»(suc(k)), 0) ∧ h ≠ 1 ⇒ «convolutionTerm»(k, h) = R.zero",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("h")
						member := c.Assume()
						beyondLinear := c.Have(
							"neither the constant nor the linear index occurs",
							"h ≠ 0 ∧ h ≠ 1",
							By(member, set_basic.InDelete))
						c.Show(
							"the pencil has no coefficient there, and zero times a ring element is zero",
							By(
								Normalized,
								At(pencil, c.TermAs[Nat]("h")),
								beyondLinear,
								overActive,
								At(comm_ring.MulLeftZeroOn.Read(R), c.TermAs[A]("g(suc(k) - h)"))))
					}))
				linearTerm := b.Have(
					"only the linear term survives after deleting the constant term",
					"module_sum(R.add, R.zero, delete(«upTo»(suc(k)), 0), λh:num. «convolutionTerm»(k, h)) = "+
						"«convolutionTerm»(k, 1)",
					By(
						finiteRest,
						members,
						termsIn,
						higher,
						At(
							finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(R)),
							b.TermAs[Set[Nat]]("delete(«upTo»(suc(k)), 0)"),
							b.TermAs[Nat]("1"),
							b.TermAs[Fun[Nat, A]]("λh:num. «convolutionTerm»(k, h)"))))
				separate := b.Have(
					"separate the constant term of the convolution",
					"module_sum(R.add, R.zero, «upTo»(suc(k)), λh:num. «convolutionTerm»(k, h)) = "+
						"«convolutionTerm»(k, 0) + "+
						"module_sum(R.add, R.zero, delete(«upTo»(suc(k)), 0), λh:num. «convolutionTerm»(k, h))",
					By(
						finite,
						members,
						termsIn,
						At(
							finite_sum.ModuleSumDelete.Read(additive),
							b.TermAs[Set[Nat]]("«upTo»(suc(k))"),
							b.TermAs[Nat]("0"),
							b.TermAs[Fun[Nat, A]]("λh:num. «convolutionTerm»(k, h)"))))
				twoTerms := b.Have(
					"evaluate the constant and linear contributions",
					"«convolutionTerm»(k, 0) = COND(i = j, g(suc(k)), R.zero) ∧ "+
						"«convolutionTerm»(k, 1) = -(P(i, j) * g(k))",
					By(
						indices,
						At(constantProduct, b.TermAs[A]("g(suc(k))")),
						At(pencil, b.TermAs[Nat]("1")),
						overActive,
						matrix.MatrixOverEntries.Read(R).At(n, P),
						At(comm_ring.MulLeftNegOn.Read(R), b.TermAs[A]("P(i, j)"), b.TermAs[A]("g(k)"))))
				b.Show(
					"separate the constant term, keep only the linear one, and evaluate both",
					By(
						separate,
						twoTerms,
						linearTerm,
						At(convolution, b.TermAs[Fun[Nat, A]]("matrix_reciprocal_pencil(R, n, P, i, j)"), g),
						polynomial.PolynomialMulDef.At(
							b.TermAs[Op[A]]("R.add"),
							b.TermAs[A]("R.zero"),
							b.TermAs[Op[A]]("R.mul"),
							b.TermAs[Fun[Nat, A]]("matrix_reciprocal_pencil(R, n, P, i, j)"),
							g,
							b.TermAs[Nat]("suc(k)"))))
			}))
		a.Show(
			"degree zero and every successor degree",
			By(degreeZero, successor))
	})
}

// adjugateCoefficientRecurrence — Compare coefficients in the adjugate identity.
func adjugateCoefficientRecurrence(
	ctx *Script,
	pencilEntryProductRule *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀n:num. ∀P:(num→num→A).",
		Hypotheses: []string{"matrix_over(R, n, P)"},
		Conclusion: "∀i j:num. " +
			"    i<n ∧ j<n ⇒ " +
			"    «Ak»(0, i, j)=COND(i=j, matrix_reciprocal_polynomial(R, n, P, 0), R.zero) ∧ " +
			"    (∀k:num. " +
			"        «Ak»(suc(k), i, j)=R.add( " +
			"            COND(i=j, matrix_reciprocal_polynomial(R, n, P, suc(k)), R.zero), «PA»(k, i, j)))",
		Abbrev: Abbrev{
			{Name: "diagA", Text: "λi:num. λj:num. λh:num. λl:num. COND(i=l, «Ak»(h, l, j), R.zero)"},
			{Name: "pencilAdjugateTerm", Text: "λi:num. λj:num. λl:num. " +
				"    polynomial_ring(R).mul(matrix_reciprocal_pencil(R, n, P, i, l), «adjugate»(l, j))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n *Expr[Nat],
		P *Arrow2[Nat, Nat, A],
		over Fact,
		i, j *Expr[Nat],
		active Fact,
	) {
		polyRing := polynomial.PolynomialRingOn.Read(R)
		polyEntries := a.Have(
			"the pencil and adjugate have polynomial entries",
			"∀r l:num. "+
				"    matrix_reciprocal_pencil(R, n, P, r, l) ∈ polynomial_ring(R).carrier ∧ "+
				"    «adjugate»(r, l) ∈ polynomial_ring(R).carrier",
			By(
				over,
				ReciprocalPencilOver.Read(R).At(n, P),
				determinant.AdjugateOver.Read(polyRing).At(
					n,
					a.TermAs[Fun3[Nat, Nat, Nat, A]]("matrix_reciprocal_pencil(R, n, P)")),
				matrix.MatrixOverEntries.Read(polyRing).At(
					n,
					a.TermAs[Fun3[Nat, Nat, Nat, A]]("matrix_reciprocal_pencil(R, n, P)")),
				matrix.MatrixOverEntries.Read(polyRing).At(
					n,
					a.TermAs[Fun3[Nat, Nat, Nat, A]]("«adjugate»"))))
		coefficients := a.Have(
			"all adjugate coefficients belong to the base ring",
			"∀h r l:num. «Ak»(h, r, l) ∈ R.carrier",
			BySets(polyEntries, polynomial.PolynomialRingDef, polynomial.PolynomialOverDef))
		detIn := a.Have(
			"the reciprocal determinant belongs to the polynomial ring",
			"matrix_reciprocal_polynomial(R, n, P) ∈ polynomial_ring(R).carrier",
			Simp(Fwd(MatrixReciprocalPolynomialDef)),
			By(
				over,
				ReciprocalPencilOver.Read(R).At(n, P),
				determinant.DeterminantInCarrier.Read(polyRing).At(
					n,
					a.TermAs[Fun3[Nat, Nat, Nat, A]]("matrix_reciprocal_pencil(R, n, P)"))))
		polyMul := comm_ring.MulMonoidOn.Read(polyRing)
		productsIn := a.Have(
			"the base matrix times an adjugate coefficient gives a ring value",
			"∀h l:num. «PATerm»(h, i, j, l) ∈ R.carrier",
			By(comm_ring.MulIn.Read(R), coefficients, over, matrix.MatrixOverEntries.Read(R).At(n, P)))
		polyProductsIn := a.Have(
			"the entry products in the adjugate identity are polynomials",
			"∀l:num. «pencilAdjugateTerm»(i, j, l) ∈ polynomial_ring(R).carrier",
			By(comm_ring.MulIn.Read(polyRing), polyEntries))
		adjugateIdentity := a.Have(
			"multiply the pencil by its adjugate to get its determinant times the identity",
			"matrix_product(polynomial_ring(R), n, matrix_reciprocal_pencil(R, n, P), «adjugate») = "+
				"λx:num. λy:num. "+
				"    polynomial_ring(R).mul(matrix_reciprocal_polynomial(R, n, P), "+
				"        matrix_identity(polynomial_ring(R), n, x, y))",
			Simp(Fwd(MatrixReciprocalPolynomialDef)),
			By(
				over,
				ReciprocalPencilOver.Read(R).At(n, P),
				determinant.AdjugateIdentity.Read(polyRing).At(
					n,
					a.TermAs[Fun3[Nat, Nat, Nat, A]]("matrix_reciprocal_pencil(R, n, P)"))))
		identityEntry := a.Have(
			"the right side equals the determinant on the diagonal and zero elsewhere",
			"polynomial_ring(R).mul(matrix_reciprocal_polynomial(R, n, P), "+
				"    matrix_identity(polynomial_ring(R), n, i, j)) = "+
				"COND(i = j, matrix_reciprocal_polynomial(R, n, P), polynomial_ring(R).zero)",
			Simp(Fwd(matrix.MatrixIdentityDef)),
			By(
				active,
				detIn,
				At(
					comm_monoid.RightIdentityOn.Read(polyMul),
					a.TermAs[Fun[Nat, A]]("matrix_reciprocal_polynomial(R, n, P)")),
				At(
					comm_ring.MulRightZeroOn.Read(polyRing),
					a.TermAs[Fun[Nat, A]]("matrix_reciprocal_polynomial(R, n, P)"))))
		zeroAt := a.Have(
			"every zero polynomial coefficient vanishes",
			"∀h:num. polynomial_ring(R).zero(h) = R.zero",
			Simp(Fwd(polynomial.PolynomialRingDef), Fwd(vec_space.VecZeroDef)),
			Arith(),
			TrivialNormalized())
		productAt := a.Have(
			"equate the coefficients in the adjugate identity",
			"∀h:num. "+
				"    module_sum(R.add, R.zero, «S», λl:num. «pencilAdjugateTerm»(i, j, l, h)) = "+
				"    COND(i = j, matrix_reciprocal_polynomial(R, n, P, h), R.zero)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("h")
				productSum := b.Have(
					"the product entries sum to the scalar diagonal",
					"module_sum(polynomial_ring(R).add, "+
						"    polynomial_ring(R).zero, "+
						"    «S», "+
						"    λl:num. «pencilAdjugateTerm»(i, j, l)) = "+
						"COND(i = j, matrix_reciprocal_polynomial(R, n, P), polynomial_ring(R).zero)",
					By(
						adjugateIdentity,
						identityEntry,
						matrix.MatrixProductDef.At(
							b.TermAs[RingOps[Fun[Nat, A]]]("polynomial_ring(R)"),
							n,
							b.TermAs[Fun3[Nat, Nat, Nat, A]]("matrix_reciprocal_pencil(R, n, P)"),
							b.TermAs[Fun3[Nat, Nat, Nat, A]]("«adjugate»"),
							i,
							j)))
				b.Show(
					"coefficients pass through the finite sum of polynomial products",
					By(
						productSum,
						At(zeroAt, b.TermAs[Nat]("h")),
						num_segment.FiniteBelowStrict.At(n),
						polyProductsIn,
						polynomial.PolynomialSumCoefficient.Read(R).At(
							b.TermAs[Set[Nat]]("«S»"),
							b.TermAs[Fun2[Nat, Nat, A]]("λl:num. «pencilAdjugateTerm»(i, j, l)"),
							b.TermAs[Nat]("h"))))
			}))
		diagonalSum := a.Have(
			"the diagonal factor selects the indicated adjugate coefficient",
			"∀h:num. module_sum(R.add, R.zero, «S», λl:num. «diagA»(i, j, h, l)) = «Ak»(h, i, j)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("h")
				b.Show(
					"only the term at the row index survives",
					By(
						comm_ring.ZeroIn.Read(R),
						num_segment.FiniteBelowStrict.At(n),
						active,
						coefficients,
						At(
							finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(R)),
							b.TermAs[Set[Nat]]("«S»"),
							i,
							b.TermAs[Fun[Nat, A]]("λl:num. «diagA»(i, j, h, l)"))))
			}))
		entryProduct := a.Have(
			"read each pencil times cofactor product coefficient",
			Statement{
				Binders:    "∀l:num.",
				Hypotheses: []string{"l ∈ «S»"},
				Conclusion: "«pencilAdjugateTerm»(i, j, l, 0) = «diagA»(i, j, 0, l) ∧ " +
					"(∀k:num. " +
					"    «pencilAdjugateTerm»(i, j, l, suc(k)) = «diagA»(i, j, suc(k), l) + -«PATerm»(k, i, j, l))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("l")
				member := b.Assume()
				inRange := b.Have(
					"the row and summation index lie in the active square",
					"i < n ∧ l < n",
					BySets(member, active))
				b.Show(
					"the pencil entry product at row i and column l, against the adjugate entry",
					By(
						over,
						inRange,
						coefficients,
						Read(pencilEntryProductRule, R).At(
							n,
							i,
							b.TermAs[Nat]("l"),
							P,
							b.TermAs[Fun[Nat, A]]("«adjugate»(l, j)"))))
			}))
		constant := a.Have(
			"the constant adjugate coefficient is the scalar diagonal",
			"«Ak»(0, i, j) = COND(i = j, matrix_reciprocal_polynomial(R, n, P, 0), R.zero)",
			By(
				At(productAt, a.TermAs[Nat]("0")),
				At(diagonalSum, a.TermAs[Nat]("0")),
				entryProduct,
				finite_sum.ModuleSumCongruence.At(
					a.TermAs[Op[A]]("R.add"),
					a.TermAs[A]("R.zero"),
					a.TermAs[Set[Nat]]("«S»"),
					a.TermAs[Fun[Nat, A]]("λl:num. «pencilAdjugateTerm»(i, j, l, 0)"),
					a.TermAs[Fun[Nat, A]]("λl:num. «diagA»(i, j, 0, l)"))))
		successor := a.Have(
			"the next adjugate coefficient is the scalar diagonal plus the preceding product",
			"∀k:num. "+
				"    «Ak»(suc(k), i, j) = "+
				"    COND(i = j, matrix_reciprocal_polynomial(R, n, P, suc(k)), R.zero) + «PA»(k, i, j)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				expand := b.Have(
					"expand each contribution to the successor coefficient",
					"module_sum(R.add, R.zero, «S», λl:num. «pencilAdjugateTerm»(i, j, l, suc(k))) = "+
						"module_sum(R.add, R.zero, «S», λl:num. «diagA»(i, j, suc(k), l) + -«PATerm»(k, i, j, l))",
					Derive(func(c *Argument) {
						coefficient := c.Have(
							"take the successor coefficient of each product",
							Statement{
								Binders:    "∀l:num.",
								Hypotheses: []string{"l ∈ «S»"},
								Conclusion: "«pencilAdjugateTerm»(i, j, l, suc(k)) = " +
									"«diagA»(i, j, suc(k), l) + -«PATerm»(k, i, j, l)",
							},
							Derive(func(d *Argument) {
								d.FixAs[Nat]("l")
								member := d.Assume()
								d.Show(
									"the successor clause of the entry product at l",
									By(At(entryProduct, d.TermAs[Nat]("l")), member))
							}))
						c.Show(
							"sum the termwise equation over the index set",
							By(
								coefficient,
								finite_sum.ModuleSumCongruence.At(
									c.TermAs[Op[A]]("R.add"),
									c.TermAs[A]("R.zero"),
									c.TermAs[Set[Nat]]("«S»"),
									c.TermAs[Fun[Nat, A]]("λl:num. «pencilAdjugateTerm»(i, j, l, suc(k))"),
									c.TermAs[Fun[Nat, A]]("λl:num. «diagA»(i, j, suc(k), l) + -«PATerm»(k, i, j, l)"))))
					}))
				summandsIn := b.Have(
					"both summands in the expansion belong to the ring",
					"∀l:num. «diagA»(i, j, suc(k), l) ∈ R.carrier ∧ -«PATerm»(k, i, j, l) ∈ R.carrier",
					By(comm_ring.ZeroIn.Read(R), comm_ring.NegIn.Read(R), coefficients, productsIn))
				sumNeg := b.Have(
					"sum the negative product entries",
					"module_sum(R.add, R.zero, «S», λl:num. -«PATerm»(k, i, j, l)) = -«PA»(k, i, j)",
					Simp(Fwd(matrix.MatrixProductDef)),
					By(
						productsIn,
						num_segment.FiniteBelowStrict.At(n),
						At(
							finite_sum.ModuleSumNeg.Read(comm_ring.AddGroupOn.Read(R)),
							b.TermAs[Set[Nat]]("«S»"),
							b.TermAs[Fun[Nat, A]]("λl:num. «PATerm»(k, i, j, l)"))))
				difference := b.Have(
					"the next coefficient minus the previous product is the scalar diagonal",
					"«Ak»(suc(k), i, j) + -«PA»(k, i, j) = "+
						"COND(i = j, matrix_reciprocal_polynomial(R, n, P, suc(k)), R.zero)",
					By(
						At(diagonalSum, b.TermAs[Nat]("suc(k)")),
						expand,
						At(productAt, b.TermAs[Nat]("suc(k)")),
						sumNeg,
						summandsIn,
						num_segment.FiniteBelowStrict.At(n),
						At(
							finite_sum.ModuleSumAdd.Read(comm_ring.AddMonoidOn.Read(R)),
							b.TermAs[Set[Nat]]("«S»"),
							b.TermAs[Fun[Nat, A]]("λl:num. «diagA»(i, j, suc(k), l)"),
							b.TermAs[Fun[Nat, A]]("λl:num. -«PATerm»(k, i, j, l)"))))
				productIn := b.Have(
					"the matrix product entry belongs to the ring",
					"«PA»(k, i, j) ∈ R.carrier",
					Simp(Fwd(matrix.MatrixProductDef)),
					By(
						productsIn,
						num_segment.FiniteBelowStrict.At(n),
						At(
							finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(R)),
							b.TermAs[Set[Nat]]("«S»"),
							b.TermAs[Fun[Nat, A]]("λl:num. «PATerm»(k, i, j, l)"))))
				diagonalIn := b.Have(
					"the scalar diagonal belongs to the ring",
					"COND(i = j, matrix_reciprocal_polynomial(R, n, P, suc(k)), R.zero) ∈ R.carrier",
					BySets(comm_ring.ZeroIn.Read(R), detIn, polynomial.PolynomialRingDef, polynomial.PolynomialOverDef))
				b.Show(
					"move the preceding product across the difference",
					ByArith(difference, At(coefficients, b.TermAs[Nat]("suc(k)"), i, j), productIn, diagonalIn, R))
			}))
		a.Show(
			"the constant coefficient and every successor coefficient",
			By(constant, successor))
	})
}

// adjugatePowerExpansion — Expand the adjugate coefficients as weighted powers.
func adjugatePowerExpansion(
	ctx *Script,
	adjugateCoefficientRecurrenceRule *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀n:num. ∀P:(num→num→A).",
		Hypotheses: []string{"matrix_over(R, n, P)"},
		Conclusion: "∀k i j:num. i<n ∧ j<n ⇒ «PA»(k, i, j)=«partialPA»(k, i, j)",
		Abbrev: Abbrev{
			{Name: "partialA", Text: "λk:num. λi:num. λj:num. " +
				"    module_sum(R.add, " +
				"        R.zero, " +
				"        «upTo»(k), " +
				"        λh:num. R.mul(matrix_reciprocal_polynomial(R, n, P, h), matrix_pow(R, n, P, k-h, i, j)))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n *Expr[Nat],
		P *Arrow2[Nat, Nat, A],
		over Fact,
	) {
		additive := comm_ring.AddMonoidOn.Read(R)
		multiplicative := comm_ring.MulMonoidOn.Read(R)
		powerEntries := a.Have(
			"all entries of every matrix power belong to the ring",
			"∀m i j:num. matrix_pow(R, n, P, m, i, j) ∈ R.carrier",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				b.Show(
					"each power is a matrix over the ring",
					By(
						over,
						matrix.MatrixPowerOver.Read(R).At(n, P, m),
						matrix.MatrixOverEntries.Read(R).At(
							n, b.TermAs[Fun2[Nat, Nat, A]]("matrix_pow(R, n, P, m)"))))
			}))
		detIn := a.Have(
			"the reciprocal determinant belongs to the polynomial ring",
			"matrix_reciprocal_polynomial(R, n, P) ∈ polynomial_ring(R).carrier",
			Simp(Fwd(MatrixReciprocalPolynomialDef)),
			By(
				over,
				ReciprocalPencilOver.Read(R).At(n, P),
				determinant.DeterminantInCarrier.Read(polynomial.PolynomialRingOn.Read(R)).At(
					n, a.TermAs[Fun3[Nat, Nat, Nat, A]]("matrix_reciprocal_pencil(R, n, P)"))))
		coefficients := a.Have(
			"every coefficient of the reciprocal determinant belongs to the ring",
			"∀m:num. matrix_reciprocal_polynomial(R, n, P, m) ∈ R.carrier",
			BySets(detIn, polynomial.PolynomialOverDef))
		termsIn := a.Have(
			"products of determinant coefficients and power entries belong to the ring",
			"∀k h i j:num. matrix_reciprocal_polynomial(R, n, P, h) * matrix_pow(R, n, P, k, i, j) ∈ R.carrier",
			By(comm_ring.MulIn.Read(R), coefficients, powerEntries))
		powers := matrix.MatrixPowerEquations.At(a.TermAs[RingOps[A]]("R"), n, P)
		recursion := a.Have(
			"the adjugate coefficients satisfy the pencil recursion",
			Statement{
				Binders:    "∀i j:num.",
				Hypotheses: []string{"i < n ∧ j < n"},
				Conclusion: "«Ak»(0, i, j) = COND(i = j, matrix_reciprocal_polynomial(R, n, P, 0), R.zero) ∧ " +
					"(∀h:num. " +
					"    «Ak»(suc(h), i, j) = " +
					"    COND(i = j, matrix_reciprocal_polynomial(R, n, P, suc(h)), R.zero) + «PA»(h, i, j))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				active := b.Assume()
				b.Show(
					"the coefficient recurrence at row i and column j",
					By(
						over,
						active,
						Read(adjugateCoefficientRecurrenceRule, R).At(
							n,
							P,
							b.TermAs[Nat]("i"),
							b.TermAs[Nat]("j"))))
			}))
		advance := a.Have(
			"left multiplication carries a partial sum to the partial sum of successor powers",
			Statement{
				Binders:    "∀k:num.",
				Hypotheses: []string{"(∀i j:num. i < n ∧ j < n ⇒ «Ak»(k, i, j) = «partialA»(k, i, j))"},
				Conclusion: "∀i j:num. i < n ∧ j < n ⇒ «PA»(k, i, j) = «partialPA»(k, i, j)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				coefficientFormula := b.Assume()
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				active := b.Assume()
				replace := b.Have(
					"replace each coefficient of the adjugate by its partial sum",
					"«PA»(k, i, j) = matrix_product(R, n, P, «partialA»(k), i, j)",
					Simp(Fwd(matrix.MatrixProductDef)),
					BySets(
						coefficientFormula,
						active,
						finite_sum.ModuleSumCongruence.At(
							b.TermAs[Op[A]]("R.add"),
							b.TermAs[A]("R.zero"),
							b.TermAs[Set[Nat]]("«S»"),
							b.TermAs[Fun[Nat, A]]("λl:num. P(i, l)*«Ak»(k, l, j)"),
							b.TermAs[Fun[Nat, A]]("λl:num. P(i, l)*«partialA»(k, l, j)"))))
				distribute := b.Have(
					"distribute the left matrix factor over the weighted power sum",
					"matrix_product(R, n, P, «partialA»(k), i, j) = "+
						"module_sum(R.add, "+
						"    R.zero, "+
						"    «upTo»(k), "+
						"    λh:num. "+
						"        matrix_reciprocal_polynomial(R, n, P, h) * "+
						"        matrix_product(R, n, P, matrix_pow(R, n, P, k - h), i, j))",
					By(
						coefficients,
						over,
						matrix.MatrixOverEntries.Read(R).At(n, P),
						powerEntries,
						num_segment.FiniteBelow.At(b.TermAs[Nat]("k")),
						matrix.MatrixProductWeightedSum.Read(R).At(
							n,
							b.TermAs[Set[Nat]]("«upTo»(k)"),
							b.TermAs[Fun[Nat, A]]("matrix_reciprocal_polynomial(R, n, P)"),
							P,
							b.TermAs[Fun3[Nat, Nat, Nat, A]]("λh:num. matrix_pow(R, n, P, k - h)"),
							b.TermAs[Nat]("i"),
							b.TermAs[Nat]("j"))))
				successorPower := b.Have(
					"each term gains one matrix power",
					"∀h:num. "+
						"    matrix_product(R, n, P, matrix_pow(R, n, P, k - h), i, j) = "+
						"    matrix_pow(R, n, P, suc(k - h), i, j)",
					By(powers))
				b.Show(
					"substitute the partial sums, distribute P over them, and raise each power by one",
					By(
						replace,
						distribute,
						successorPower,
						finite_sum.ModuleSumCongruence.At(
							b.TermAs[Op[A]]("R.add"),
							b.TermAs[A]("R.zero"),
							b.TermAs[Set[Nat]]("«upTo»(k)"),
							b.TermAs[Fun[Nat, A]](
								"λh:num. "+
									"    matrix_reciprocal_polynomial(R, n, P, h)*matrix_product(R, "+
									"        n, "+
									"        P, "+
									"        matrix_pow(R, n, P, k-h), "+
									"        i, "+
									"        j)"),
							b.TermAs[Fun[Nat, A]](
								"λh:num. matrix_reciprocal_polynomial(R, n, P, h)*matrix_pow(R, n, P, suc(k-h), i, j)"))))
			}))
		expansion := a.Have(
			"each adjugate coefficient is the weighted finite sum of powers",
			"∀k i j:num. i < n ∧ j < n ⇒ «Ak»(k, i, j) = «partialA»(k, i, j)",
			Derive(func(b *Argument) {
				b.Induct("k")
				b.Base(
					"start with degree zero",
					func(c *Argument) {
						c.FixAs[Nat]("i")
						c.FixAs[Nat]("j")
						active := c.Assume()
						single := c.Have(
							"the initial segment has only its zeroth term",
							"«partialA»(0, i, j) = matrix_reciprocal_polynomial(R, n, P, 0) * matrix_pow(R, n, P, 0 - 0, i, j)",
							BySets(
								coefficients,
								termsIn,
								num_segment.FiniteBelow.At(c.TermAs[Nat]("0")),
								At(
									finite_sum.ModuleSumAtOneIndex.Read(comm_ring.AddMonoidOn.Read(R)),
									c.TermAs[Set[Nat]]("«upTo»(0)"),
									c.TermAs[Nat]("0"),
									c.TermAs[Fun[Nat, A]](
										"λh:num. matrix_reciprocal_polynomial(R, n, P, h)*matrix_pow(R, n, P, 0-h, i, j)")),
								nat_order.LessEqZeroClause))
						diagonal := c.Have(
							"the identity selects the scalar determinant coefficient",
							"matrix_reciprocal_polynomial(R, n, P, 0) * matrix_identity(R, n, i, j) = "+
								"COND(i = j, matrix_reciprocal_polynomial(R, n, P, 0), R.zero)",
							Simp(Fwd(matrix.MatrixIdentityDef)),
							By(
								active,
								coefficients,
								At(
									comm_monoid.RightIdentityOn.Read(multiplicative),
									c.TermAs[A]("matrix_reciprocal_polynomial(R, n, P, 0)")),
								At(comm_ring.MulRightZeroOn.Read(R), c.TermAs[A]("matrix_reciprocal_polynomial(R, n, P, 0)"))))
						c.Show(
							"the single term at zero is the constant coefficient the recursion gives",
							By(
								single,
								nat_monus.SubRefl,
								powers,
								diagonal,
								active,
								At(recursion, c.TermAs[Nat]("i"), c.TermAs[Nat]("j"))))
					})
				b.Step(
					"advance the power by one",
					func(c *Argument, inductive Fact) {
						c.FixAs[Nat]("i")
						c.FixAs[Nat]("j")
						active := c.Assume()
						previous := c.Have(
							"use the partial sum for the previous matrix product",
							"«PA»(k, i, j) = «partialPA»(k, i, j)",
							By(inductive, At(advance, c.TermAs[Nat]("k")), active))
						next := c.Have(
							"apply the adjugate recursion at the next degree",
							"«Ak»(suc(k), i, j) = "+
								"COND(i = j, matrix_reciprocal_polynomial(R, n, P, suc(k)), R.zero) + «PA»(k, i, j)",
							By(Normalized, At(recursion, c.TermAs[Nat]("i"), c.TermAs[Nat]("j")), active))
						fresh := c.Have(
							"the successor is outside the previous segment",
							"suc(k) ∉ «upTo»(k)",
							Derive(func(d *Argument) {
								above := d.Have(
									"the successor is above the old endpoint",
									"¬(suc(k) ≤ k)",
									Arith(),
									TrivialNormalized())
								d.Show(
									"the segment holds only numbers at most k",
									BySets(above))
							}))
						summandsIn := c.Have(
							"every term in the extended sum belongs to the ring",
							"∀h:num. "+
								"    matrix_reciprocal_polynomial(R, n, P, h) * matrix_pow(R, n, P, suc(k) - h, i, j) ∈ R.carrier",
							By(termsIn))
						separate := c.Have(
							"split off the fresh index from the extended sum",
							"«partialA»(suc(k), i, j) = "+
								"matrix_reciprocal_polynomial(R, n, P, suc(k)) * matrix_pow(R, n, P, suc(k) - suc(k), i, j) + "+
								"module_sum(R.add, "+
								"    R.zero, "+
								"    «upTo»(k), "+
								"    λh:num. matrix_reciprocal_polynomial(R, n, P, h) * matrix_pow(R, n, P, suc(k) - h, i, j))",
							Derive(func(d *Argument) {
								insert := d.Have(
									"the next segment adjoins its successor",
									"«upTo»(suc(k)) = insert(suc(k), «upTo»(k))",
									Cite(num_segment.BelowClauses))
								d.Show(
									"insert the fresh index into the finite sum",
									Simp(Fwd(insert)),
									By(
										fresh,
										summandsIn,
										num_segment.FiniteBelow.At(d.TermAs[Nat]("k")),
										At(
											finite_sum.ModuleSumInsert.Read(additive),
											d.TermAs[Set[Nat]]("«upTo»(k)"),
											d.TermAs[Nat]("suc(k)"),
											d.TermAs[Fun[Nat, A]](
												"λh:num. matrix_reciprocal_polynomial(R, n, P, h)*matrix_pow(R, n, P, suc(k)-h, i, j)"))))
							}))
						shift := c.Have(
							"the exponent advances by one throughout the old segment",
							"∀h:num. h ∈ «upTo»(k) ⇒ suc(k) - h = suc(k - h)",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("h")
								member := d.Assume()
								bounded := d.Have(
									"membership gives the index bound",
									"h ≤ k",
									BySets(member))
								d.Show(
									"below the endpoint the successor passes through the subtraction",
									ByArith(bounded))
							}))
						oldTerms := c.Have(
							"the old indices sum to the previous product expansion",
							"module_sum(R.add, "+
								"    R.zero, "+
								"    «upTo»(k), "+
								"    λh:num. matrix_reciprocal_polynomial(R, n, P, h) * matrix_pow(R, n, P, suc(k) - h, i, j)) = "+
								"«partialPA»(k, i, j)",
							By(
								shift,
								finite_sum.ModuleSumCongruence.At(
									c.TermAs[Op[A]]("R.add"),
									c.TermAs[A]("R.zero"),
									c.TermAs[Set[Nat]]("«upTo»(k)"),
									c.TermAs[Fun[Nat, A]](
										"λh:num. matrix_reciprocal_polynomial(R, n, P, h)*matrix_pow(R, n, P, suc(k)-h, i, j)"),
									c.TermAs[Fun[Nat, A]](
										"λh:num. matrix_reciprocal_polynomial(R, n, P, h)*matrix_pow(R, n, P, suc(k-h), i, j)"))))
						lastTerm := c.Have(
							"the fresh index contributes a scalar identity entry",
							"matrix_reciprocal_polynomial(R, n, P, suc(k)) * matrix_identity(R, n, i, j) = "+
								"COND(i = j, matrix_reciprocal_polynomial(R, n, P, suc(k)), R.zero)",
							Simp(Fwd(matrix.MatrixIdentityDef)),
							By(
								active,
								coefficients,
								At(
									comm_monoid.RightIdentityOn.Read(multiplicative),
									c.TermAs[A]("matrix_reciprocal_polynomial(R, n, P, suc(k))")),
								At(
									comm_ring.MulRightZeroOn.Read(R), c.TermAs[A]("matrix_reciprocal_polynomial(R, n, P, suc(k))"))))
						c.Show(
							"the recursion at the next degree, the previous expansion and the split of the extended sum",
							By(previous, next, separate, oldTerms, nat_monus.SubRefl, powers, lastTerm))
					})
			}))
		a.FixAs[Nat]("k")
		a.FixAs[Nat]("i")
		a.FixAs[Nat]("j")
		active := a.Assume()
		a.Show(
			"multiply the expansion of the k-th coefficient by P",
			By(At(advance, a.TermAs[Nat]("k")), At(expansion, a.TermAs[Nat]("k")), active))
	})
}

// reciprocalTraceCoefficients — Sum diagonal coefficients and take the trace.
func reciprocalTraceCoefficients(
	ctx *Script,
	pencilDerivativeTraceRule *GoalStackNode,
	adjugatePowerExpansionRule *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀R:comm_ring_on(A). ∀n:num. ∀P:(num→num→A).",
		Hypotheses: []string{"matrix_over(R, n, P)"},
		Conclusion: "∀k:num. " +
			"    «der»(matrix_reciprocal_polynomial(R, n, P), k)=R.neg( " +
			"        module_sum(R.add, R.zero, «upTo»(k), «weightedTrace»(k)))",
		Abbrev: Abbrev{
			{Name: "traceTerm", Text: "λk:num. λi:num. λh:num. " +
				"    R.mul(matrix_reciprocal_polynomial(R, n, P, h), matrix_pow(R, n, P, suc(k-h), i, i))"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n *Expr[Nat],
		P *Arrow2[Nat, Nat, A],
		over Fact,
		k *Expr[Nat],
	) {
		powerEntries := a.Have(
			"all entries of matrix powers belong to the ring",
			"∀m i j:num. matrix_pow(R, n, P, m, i, j) ∈ R.carrier",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				b.Show(
					"each power is a matrix over the ring",
					By(
						over,
						matrix.MatrixPowerOver.Read(R).At(n, P, m),
						matrix.MatrixOverEntries.Read(R).At(
							n, b.TermAs[Fun2[Nat, Nat, A]]("matrix_pow(R, n, P, m)"))))
			}))
		detIn := a.Have(
			"the reciprocal determinant belongs to the polynomial ring",
			"matrix_reciprocal_polynomial(R, n, P) ∈ polynomial_ring(R).carrier",
			Simp(Fwd(MatrixReciprocalPolynomialDef)),
			By(
				over,
				ReciprocalPencilOver.Read(R).At(n, P),
				determinant.DeterminantInCarrier.Read(polynomial.PolynomialRingOn.Read(R)).At(
					n, a.TermAs[Fun3[Nat, Nat, Nat, A]]("matrix_reciprocal_pencil(R, n, P)"))))
		coefficients := a.Have(
			"every coefficient of the reciprocal determinant belongs to the ring",
			"∀m:num. matrix_reciprocal_polynomial(R, n, P, m) ∈ R.carrier",
			BySets(detIn, polynomial.PolynomialOverDef))
		summandsIn := a.Have(
			"each weighted diagonal term belongs to the ring",
			"∀i h:num. «traceTerm»(k, i, h) ∈ R.carrier",
			By(comm_ring.MulIn.Read(R), powerEntries, coefficients))
		jacobi := a.Have(
			"the determinant derivative coefficient is minus the trace of the adjugate product",
			"«der»(matrix_reciprocal_polynomial(R, n, P), k) = -matrix_trace(R, n, «PA»(k))",
			By(over, Read(pencilDerivativeTraceRule, R).At(n, P, k)))
		diagonal := a.Have(
			"the diagonal product entries are finite weighted sums of powers",
			"∀i:num. i ∈ «S» ⇒ «PA»(k, i, i) = «partialPA»(k, i, i)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				member := b.Assume()
				inRange := b.Have(
					"the diagonal entry lies in the active square",
					"i < n",
					BySets(member))
				b.Show(
					"the power expansion at the diagonal entry",
					By(
						over,
						inRange,
						Read(adjugatePowerExpansionRule, R).At(
							n,
							P,
							k,
							b.TermAs[Nat]("i"),
							b.TermAs[Nat]("i"))))
			}))
		trace := a.Have(
			"sum the diagonal expansions to compute the trace",
			"matrix_trace(R, n, «PA»(k)) = module_sum(R.add, R.zero, «S», λi:num. «partialPA»(k, i, i))",
			Simp(Fwd(matrix.MatrixTraceDef)),
			By(
				diagonal,
				finite_sum.ModuleSumCongruence.At(
					a.TermAs[Op[A]]("R.add"),
					a.TermAs[A]("R.zero"),
					a.TermAs[Set[Nat]]("«S»"),
					a.TermAs[Fun[Nat, A]]("λi:num. «PA»(k, i, i)"),
					a.TermAs[Fun[Nat, A]]("λi:num. «partialPA»(k, i, i)"))))
		exchange := a.Have(
			"exchange the diagonal sum and the coefficient sum",
			"module_sum(R.add, R.zero, «S», λi:num. «partialPA»(k, i, i)) = "+
				"module_sum(R.add, "+
				"    R.zero, "+
				"    «upTo»(k), "+
				"    λh:num. module_sum(R.add, R.zero, «S», λi:num. «traceTerm»(k, i, h)))",
			By(
				num_segment.FiniteBelowStrict.At(n),
				num_segment.FiniteBelow.At(k),
				summandsIn,
				At(
					finite_sum.ModuleSumSwap.Read(comm_ring.AddMonoidOn.Read(R)),
					a.TermAs[Set[Nat]]("«S»"),
					a.TermAs[Set[Nat]]("«upTo»(k)"),
					a.TermAs[Fun2[Nat, Nat, A]]("λi:num. λh:num. «traceTerm»(k, i, h)"))))
		factor := a.Have(
			"factor each determinant coefficient out of the trace",
			"∀h:num. module_sum(R.add, R.zero, «S», λi:num. «traceTerm»(k, i, h)) = «weightedTrace»(k, h)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("h")
				b.Show(
					"a scalar factor comes out of the finite diagonal sum",
					Simp(Fwd(matrix.MatrixTraceDef)),
					By(
						num_segment.FiniteBelowStrict.At(n),
						coefficients,
						powerEntries,
						At(
							ring.LeftDistribSumOn.Read(comm_ring.RingOn.Read(R)),
							b.TermAs[Set[Nat]]("«S»"),
							b.TermAs[A]("matrix_reciprocal_polynomial(R, n, P, h)"),
							b.TermAs[Fun[Nat, A]]("λi:num. matrix_pow(R, n, P, suc(k - h), i, i)"))))
			}))
		a.Show(
			"expand the trace in Jacobi's coefficient, exchange the sums and factor each coefficient out",
			By(
				jacobi,
				trace,
				exchange,
				factor,
				finite_sum.ModuleSumCongruence.At(
					a.TermAs[Op[A]]("R.add"),
					a.TermAs[A]("R.zero"),
					a.TermAs[Set[Nat]]("«upTo»(k)"),
					a.TermAs[Fun[Nat, A]]("λh:num. module_sum(R.add, R.zero, «S», λi:num. «traceTerm»(k, i, h))"),
					a.TermAs[Fun[Nat, A]]("λh:num. «weightedTrace»(k, h)"))))
	})
}

// reciprocalPolynomialTraces — Apply the Euler recurrence to the reciprocal determinant.
func reciprocalPolynomialTraces(ctx *Script, headline string) *GoalStackNode {
	pencilEntryDerivativeRule := pencilEntryDerivative(ctx)
	pencilDerivativeTraceRule := pencilDerivativeTrace(ctx, pencilEntryDerivativeRule)
	pencilEntryProductRule := pencilEntryProduct(ctx)
	adjugateCoefficientRecurrenceRule := adjugateCoefficientRecurrence(ctx, pencilEntryProductRule)
	adjugatePowerExpansionRule := adjugatePowerExpansion(ctx, adjugateCoefficientRecurrenceRule)
	reciprocalTraceCoefficientsRule := reciprocalTraceCoefficients(
		ctx, pencilDerivativeTraceRule, adjugatePowerExpansionRule)
	return ctx.Theorem(headline, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		n *Expr[Nat],
		P *Arrow2[Nat, Nat, A],
		over Fact,
	) {
		polyRing := polynomial.PolynomialRingOn.Read(R)
		additive := comm_ring.AddMonoidOn.Read(R)
		tracesIn := a.Have(
			"each trace is a finite sum of ring entries",
			"∀k:num. «powerTraces»(R, n, P, k) ∈ R.carrier",
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				b.Show(
					"the power is a matrix over the ring, and a finite sum of its entries is in the ring",
					Simp(Fwd(matrix.MatrixTraceDef)),
					By(
						over,
						matrix.MatrixPowerOver.Read(R).At(n, P, k),
						matrix.MatrixOverEntries.Read(R).At(
							n, b.TermAs[Fun2[Nat, Nat, A]]("matrix_pow(R, n, P, k)")),
						num_segment.FiniteBelowStrict.At(n),
						At(
							finite_sum.ModuleSumIn.Read(additive),
							b.TermAs[Set[Nat]]("«S»"),
							b.TermAs[Fun[Nat, A]]("λi:num. matrix_pow(R, n, P, k, i, i)"))))
			}))
		detIn := a.Have(
			"its determinant belongs to the polynomial ring",
			"matrix_reciprocal_polynomial(R, n, P) ∈ polynomial_ring(R).carrier",
			Simp(Fwd(MatrixReciprocalPolynomialDef)),
			By(
				over,
				ReciprocalPencilOver.Read(R).At(n, P),
				determinant.DeterminantInCarrier.Read(polyRing).At(
					n,
					a.TermAs[Fun3[Nat, Nat, Nat, A]]("matrix_reciprocal_pencil(R, n, P)"))))
		coefficients := a.Have(
			"all coefficients of the determinant belong to the base ring",
			"∀k:num. matrix_reciprocal_polynomial(R, n, P, k) ∈ R.carrier",
			BySets(detIn, polynomial.PolynomialOverDef))
		derivative := a.Have(
			"every derivative coefficient is the negative weighted trace sum",
			"∀k:num. "+
				"    «der»(matrix_reciprocal_polynomial(R, n, P), k) = "+
				"    -module_sum(R.add, R.zero, «upTo»(k), λh:num. «weightedTrace»(k, h))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				b.Show(
					"the trace form of the derivative's coefficient at k",
					By(over, Read(reciprocalTraceCoefficientsRule, R).At(n, P, b.TermAs[Nat]("k"))))
			}))
		a.Show(
			"constant term one, coefficients and traces in the "+
				"ring, and the derivative as a weighted trace sum",
			By(
				over,
				ReciprocalPolynomialAtZero.Read(R).At(n, P),
				coefficients,
				tracesIn,
				derivative,
				formal_series.RecurrenceDerivative.Read(R).At(
					a.TermAs[Fun[Nat, A]]("matrix_reciprocal_polynomial(R, n, P)"),
					a.TermAs[Fun[Nat, A]]("«powerTraces»(R, n, P)"))))
	})
}

// ReciprocalDeterminedByTraces — In characteristic zero the traces of the positive powers
// determine the reciprocal polynomial: both reciprocal polynomials satisfy the recurrence of
// ReciprocalPolynomialTraces with the same terms, and over an integral domain of
// characteristic zero that recurrence has one solution.
var ReciprocalDeterminedByTraces = reciprocalDeterminedByTracesThm{family.Add(registry.ProofEntry{
	Name: "ReciprocalDeterminedByTraces",
	Key:  "prop_f6f53a9bad9020fb",
	Build: family.Theorem(Statement{
		Binders: "∀R:integral_domain_on(A). ∀n d:num. ∀P Q:(num → num → A).",
		Hypotheses: []string{
			"characteristic_zero(R)",
			"matrix_over(R, n, P)",
			"matrix_over(R, d, Q)",
			"∀m:num. 0 < m ⇒ «powerTraces»(R, n, P, m) = «powerTraces»(R, d, Q, m)",
		},
		Conclusion: "matrix_reciprocal_polynomial(R, n, P) = matrix_reciprocal_polynomial(R, d, Q)",
		Abbrev: Abbrev{
			{Name: "traceSeries", Text: "λd:num. λU:(num → num → A). λm:num. " +
				"    COND(m = 0, R.zero, -«powerTraces»(R, d, U, m))"},
		},
	}, func(
		a *Argument,
		R integral_domain.IntegralDomainFact[on.R],
		n, d *Expr[Nat],
		P, Q *Arrow2[Nat, Nat, A],
		h Fact,
	) {
		ring := integral_domain.Ring.Read(R)
		first := a.Have(
			"the first reciprocal polynomial obeys its trace recurrence",
			"series_recurrence(R,matrix_reciprocal_polynomial(R,n,P),«traceSeries»(n,P))",
			By(h, ReciprocalPolynomialTraces.Read(ring).At(n, P)))
		second := a.Have(
			"the second reciprocal polynomial obeys its trace recurrence",
			"series_recurrence(R,matrix_reciprocal_polynomial(R,d,Q),«traceSeries»(d,Q))",
			By(h, ReciprocalPolynomialTraces.Read(ring).At(d, Q)))
		same := a.Have(
			"the zero terms and every positive trace term agree",
			"«traceSeries»(n,P)=«traceSeries»(d,Q)",
			Derive(func(b *Argument) {
				b.Do(Funext())
				b.FixAs[Nat]("m")
				cases := b.Have(
					"every power index is zero or positive",
					"m=0 ∨ 0<m",
					Arith(),
					TrivialNormalized())
				b.Show(
					"the zero case is prescribed and the other traces agree by hypothesis",
					By(h, cases))
			}))
		a.Show(
			"uniqueness of the recurrence identifies the coefficients",
			By(
				same,
				h,
				second,
				first,
				formal_series.RecurrenceDeterminesCoefficients.Read(R).At(
					a.TermAs[Fun[Nat, A]]("matrix_reciprocal_polynomial(R,n,P)"),
					a.TermAs[Fun[Nat, A]]("matrix_reciprocal_polynomial(R,d,Q)"),
					a.TermAs[Fun[Nat, A]]("«traceSeries»(n,P)"))))
	}),
	Reading: "P is n by n and Q is d by d, and the sizes may differ: what is compared is the " +
		"reciprocal polynomial det(I − X·P), not the matrices. The traces are compared at the " +
		"positive powers only, since the zeroth power is the identity, whose trace is the size, n for " +
		"P and d for Q. The ring is an integral domain of characteristic zero so that k·x = k·y gives " +
		"x = y for every positive k, which lets the recurrence's k·a(k) determine each coefficient.",
})}
