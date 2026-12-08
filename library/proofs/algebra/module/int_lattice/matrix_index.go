package int_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_determinant"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_divides"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegerMatrixImageIndex — the columns of a square integer matrix with
// nonzero determinant span a sublattice of ℤⁿ of finite index, and the index
// is the absolute value of the determinant. The columns are a basis of the
// column lattice, which also has a triangular basis. The standard coordinates
// of the triangular basis form an upper triangular matrix whose diagonal
// product counts the cosets. Those of the columns form the matrix itself, and
// the changes between the two bases are integer matrices, so the two
// determinants divide one another.
var IntegerMatrixImageIndex = integerMatrixImageIndexThm{family.Add(registry.ProofEntry{
	Name: "IntegerMatrixImageIndex",
	Key:  "prop_21444080378f9653",
	Build: family.Sections(Statement{
		Binders:    "∀n:num. ∀B:(num → num → int).",
		Hypotheses: []string{"matrix_over(int_ring, n, B)", "determinant(int_ring, n, B) ≠ 0"},
		Conclusion: "finite(«Q») ∧ int_of_num(card(«Q»)) = int_abs(determinant(int_ring, n, B))",
		Abbrev: Abbrev{
			{Name: "F", Text: "λw:(num → int). λr:num. " +
				"    module_sum(int_ring.add, " +
				"        int_ring.zero, " +
				"        {j:num | j < n}, " +
				"        λj:num. int_ring.mul(B(r, j), w(j)))"},
			{Name: "Q", Text: "left_cosets(«ℤⁿ».add, «ℤⁿ».carrier, image(«F», «ℤⁿ».carrier))"},
		},
	}, integerMatrixImageIndex),
})}

func integerMatrixImageIndex(ctx *Script, headline string) *GoalStackNode {
	standardBasis := coordinateStandardBasis(ctx)
	standardCoordinate := coordinateEvaluation(ctx, standardBasis)
	coordinateMatrix := standardCoordinateMatrix(ctx, standardCoordinate)
	imageBasis := standardImageBasis(ctx, standardBasis)
	sameDeterminant := basisDeterminantsAgree(ctx, standardBasis, mutualMatrixDeterminants(ctx))
	triangularDeterminant := triangularBasisDeterminant(ctx, standardBasis, coordinateMatrix)
	return ctx.Theorem(headline, func(a *Argument, n *Expr[Nat], B *Arrow2[Nat, Nat, Int], given Fact) {
		R := a.TermAs[RingOps[Int]]("int_ring")
		V := a.TermAs[ModuleOps[Int, Fun[Nat, Int]]]("«ℤⁿ»")
		F := a.TermAs[Fun[Fun[Nat, Int], Fun[Nat, Int]]]("«F»")
		d := a.TermAs[Fun2[Nat, Nat, Int]]("delta_at⟨D:num⟩(int_ring.zero, int_ring.one)")
		K, kDef := a.LetAs[Set[Fun[Nat, Int]]]("K", "image(«F», «ℤⁿ».carrier)")
		linear := a.Have(
			"the integer matrix acts linearly",
			"module_homomorphism(int_ring, «ℤⁿ», «ℤⁿ», «F»)",
			By(given, matrix.MatrixColumnMapLinear.Read(int_real_lift.CommRingOn).At(n, B)))
		ambient := a.Have(
			"the coordinate lattice is an integer module",
			"module_on(int_ring, «ℤⁿ»)",
			By(module_homomorphism.HomSource.Read(linear)))
		sub := a.Have(
			"the column lattice is a submodule",
			"submodule(int_ring, «ℤⁿ», K)",
			By(
				kDef,
				linear,
				submodule.CarrierSubmodule.Read(ambient),
				module_homomorphism.HomImageSubmodule.At(R, V, V, F, a.TermAs[Set[Fun[Nat, Int]]]("«ℤⁿ».carrier"))))
		zero := a.Have(
			"the integer ring has native zero",
			"int_ring.zero = 0",
			By(int_real_lift.IntRingDef, module_record.RingZeroDef))
		injective := a.Have(
			"a nonzero determinant makes the matrix one-to-one on the coordinate lattice",
			"injective_on(«ℤⁿ».carrier, «F»)",
			By(given, zero, determinant.MatrixColumnMapInjective.Read(int_real_lift.IntegralDomainOn).At(n, B)))
		y, yDef := a.LetAs[Fun2[Nat, Nat, Int]]("y", "«F» ∘ delta_at⟨D:num⟩(int_ring.zero, int_ring.one)")
		T, tDef := a.LetAs[ModuleOps[Int, Fun[Nat, Int]]]("T", "restrict_module(«ℤⁿ», K)")
		L, lDef := a.LetAs[Set[Fun[Nat, Int]]]("L", "{y(j):num → int | j:num | j < n}")
		columns := a.Have(
			"the images of the standard vectors, the columns, are a basis of the column lattice",
			"indexed_module_basis(int_ring, T, n, y)",
			By(yDef, kDef, tDef, injective, linear, At(imageBasis, n, F)))
		columnBasis := a.Have(
			"so the column lattice has a basis of n vectors",
			"finite(L) ∧ module_basis(int_ring, T, L) ∧ card(L) = n",
			By(columns, lDef, linear_independence.IndexedBasisImage.At(R, T, n, y)))
		b, triangular := a.ObtainAs[Fun2[Nat, Nat, Int]](
			"a full-rank lattice has a triangular basis whose pivots are the diagonal",
			"∃b:(num → num → int). integer_triangular_basis(n, K, n, b, λi:num. i)",
			By(tDef, columnBasis, sub, FullRankTriangularBasis.At(n, K, L)),
			Named("b"))
		triangularBasis := a.Have(
			"the triangular family is a basis of the column lattice",
			"indexed_module_basis(int_ring, T, n, b)",
			By(
				tDef,
				triangular,
				IntegerTriangularBasisDef.At(n, n, K, b, a.TermAs[Fun[Nat, Nat]]("λi:num. i"))))
		carriers := a.Have(
			"the column lattice is the carrier of T and lies in the coordinate lattice",
			"T.carrier = K ∧ K ⊆ «ℤⁿ».carrier",
			By(
				Normalized,
				tDef,
				sub,
				module_record.RestrictModuleDef,
				module_record.ModCarrierDef,
				submodule.SubmoduleSubset.At(R, V, K)))
		columnsIn := a.Have(
			"the columns lie in the coordinate lattice",
			"∀j:num. j < n ⇒ y(j) ∈ «ℤⁿ».carrier",
			BySets(carriers, columns, At(linear_independence.IndexedBasisInCarrier, R, T, n, y)))
		columnsOfB := a.Have(
			"the matrix sends each standard vector to its column",
			"∀j:num. j < n ⇒ y(j) = transpose(B, j)",
			Derive(func(c *Argument) {
				j := c.FixAs[Nat]("j")
				inside := c.Assume()
				c.Show(
					"the column map at a standard vector reads off a column",
					By(
						yDef,
						inside,
						given,
						matrix.MatrixColumnMapOnDelta.Read(int_real_lift.CommRingOn).At(n, B, j),
						functions.ComposeApply.At(F, d)))
			}))
		originalMatrix := a.Have(
			"the standard coordinates of the columns form B",
			"basis_change_matrix(int_ring, «ℤⁿ», n, delta_at(int_ring.zero, int_ring.one), y) = B",
			Derive(func(c *Argument) {
				c.Do(Funext())
				row := c.FixAs[Nat]("row")
				column := c.FixAs[Nat]("column")
				inBlock := c.Assuming(
					c.TermAs[Bool]("row < n ∧ column < n"),
					"outside the n × n block both matrices vanish",
					Given(func(e *Argument, outside Fact) {
						e.Show(
							"B is zero outside its block",
							By(
								outside,
								columnsIn,
								At(coordinateMatrix, n, y, row, column),
								given,
								matrix.MatrixOverEntries.Read(int_real_lift.CommRingOn).At(n, B),
								nat_order.NotLessThan.At(row, n),
								nat_order.NotLessThan.At(column, n)))
					}))
				c.Show(
					"in the block the coordinates of a column are its entries",
					By(
						inBlock,
						columnsIn,
						At(coordinateMatrix, n, y, row, column),
						columnsOfB.At(column),
						matrix.TransposeDef.At(B, column, row)))
			}))
		equalDet := a.Have(
			"the columns and the triangular basis give determinants of one absolute value",
			"|determinant(int_ring, n, B)| = "+
				"|determinant(int_ring, n, basis_change_matrix(int_ring, «ℤⁿ», n, delta_at(int_ring.zero, int_ring.one), b))|",
			By(given, originalMatrix, sub, tDef, columns, triangularBasis, At(sameDeterminant, n, K, y, b)))
		a.Show(
			"the triangular determinant counts the cosets, so "+
				"the quotient order is the absolute determinant of B",
			By(
				kDef,
				sub,
				triangular,
				equalDet,
				TriangularIndexProduct.At(n, K, b),
				At(triangularDeterminant, n, K, b),
				int_embed.OfNumAbs.At(a.TermAs[Nat]("card(left_cosets(«ℤⁿ».add, «ℤⁿ».carrier, K))"))))
	})
}

// standardCoordinateMatrix — the standard coordinates of a family w of
// vectors of the coordinate lattice are its entries: the change matrix from
// the standard basis to w holds w(j, i) at (i, j) inside the n × n block, and
// zero outside it.
func standardCoordinateMatrix(ctx *Script, standardCoordinate *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀w:(num → num → int). ∀i j:num.",
		Hypotheses: []string{"∀k:num. k < n ⇒ w(k) ∈ «ℤⁿ».carrier"},
		Conclusion: "basis_change_matrix(int_ring, " +
			"    «ℤⁿ», " +
			"    n, " +
			"    delta_at(int_ring.zero, int_ring.one), " +
			"    w, " +
			"    i, " +
			"    j) = " +
			"COND(i < n ∧ j < n, w(j, i), int_ring.zero)",
	}, func(a *Argument, n *Expr[Nat], w *Arrow2[Nat, Nat, Int], i, j *Expr[Nat], inLattice Fact) {
		entry := linear_determinant.BasisChangeMatrixDef.At(
			a.TermAs[RingOps[Int]]("int_ring"),
			a.TermAs[ModuleOps[Int, Fun[Nat, Int]]]("«ℤⁿ»"),
			n,
			a.TermAs[Fun2[Nat, Nat, Int]]("delta_at⟨D:num⟩(int_ring.zero, int_ring.one)"),
			w,
			i,
			j)
		inBlock := a.Assuming(
			a.TermAs[Bool]("i < n ∧ j < n"),
			"outside the n × n block both sides are zero",
			Given(func(b *Argument, outside Fact) {
				b.Show(
					"the change matrix is zero padded",
					By(outside, entry))
			}))
		coordinate := a.Have(
			"the i-th standard coordinate of w(j) is its i-th entry",
			"module_basis_coordinates(int_ring, "+
				"    «ℤⁿ», "+
				"    {delta_at(int_ring.zero, int_ring.one, k):num → int | k:num | k < n}, "+
				"    w(j), "+
				"    delta_at(int_ring.zero, int_ring.one, i)) = "+
				"w(j, i)",
			By(inBlock, inLattice.At(j), At(standardCoordinate, n, i, a.TermAs[Fun[Nat, Int]]("w(j)"))))
		a.Show(
			"so the change matrix holds the entries of w",
			By(inBlock, coordinate, entry))
	})
}

// basisDeterminantsAgree — two bases y and b of one sublattice K of ℤⁿ have
// standard coordinate matrices whose determinants agree up to sign: each basis
// change is an integer matrix, so each determinant is an integer multiple of
// the other.
func basisDeterminantsAgree(
	ctx *Script,
	standardBasis, mutualDeterminants *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀n:num. ∀K:set(num → int). ∀y b:(num → num → int).",
		Hypotheses: []string{
			"submodule(int_ring, «ℤⁿ», K)",
			"indexed_module_basis(int_ring, restrict_module(«ℤⁿ», K), n, y)",
			"indexed_module_basis(int_ring, restrict_module(«ℤⁿ», K), n, b)",
			"determinant(int_ring, " +
				"    n, " +
				"    basis_change_matrix(int_ring, «ℤⁿ», n, delta_at(int_ring.zero, int_ring.one), y)) ≠ " +
				"0",
		},
		Conclusion: "|determinant(int_ring, n, basis_change_matrix(int_ring, «ℤⁿ», n, delta_at(int_ring.zero, int_ring.one), y))| = " +
			"|determinant(int_ring, n, basis_change_matrix(int_ring, «ℤⁿ», n, delta_at(int_ring.zero, int_ring.one), b))|",
	}, func(
		a *Argument,
		n *Expr[Nat],
		K *Expr[Set[Fun[Nat, Int]]],
		y, b *Arrow2[Nat, Nat, Int],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"K is a submodule of the coordinate lattice",
			"y is a basis of K",
			"b is a basis of K",
			"the coordinates of y have nonzero determinant")
		R := a.TermAs[RingOps[Int]]("int_ring")
		V := a.TermAs[ModuleOps[Int, Fun[Nat, Int]]]("«ℤⁿ»")
		T := a.TermAs[ModuleOps[Int, Fun[Nat, Int]]]("restrict_module(«ℤⁿ», K)")
		d := a.TermAs[Fun2[Nat, Nat, Int]]("delta_at⟨D:num⟩(int_ring.zero, int_ring.one)")
		Y, yDef := a.LetAs[Fun2[Nat, Nat, Int]](
			"Y", "basis_change_matrix(int_ring, «ℤⁿ», n, delta_at⟨D:num⟩(int_ring.zero, int_ring.one), y)")
		P, pDef := a.LetAs[Fun2[Nat, Nat, Int]](
			"P", "basis_change_matrix(int_ring, «ℤⁿ», n, delta_at⟨D:num⟩(int_ring.zero, int_ring.one), b)")
		U, uDef := a.LetAs[Fun2[Nat, Nat, Int]](
			"U", "basis_change_matrix(int_ring, restrict_module(«ℤⁿ», K), n, y, b)")
		W, wDef := a.LetAs[Fun2[Nat, Nat, Int]](
			"W", "basis_change_matrix(int_ring, restrict_module(«ℤⁿ», K), n, b, y)")
		ambient := a.Have(
			"the coordinate lattice is an integer module",
			"module_on(int_ring, «ℤⁿ»)",
			By(free_module.FreeModuleOn.Read(int_real_lift.CommRingOn).At(
				a.TermAs[Set[Nat]]("{k:num | k < n}"))))
		restricted := a.Have(
			"the sublattice is an integer module",
			"module_on(int_ring, restrict_module(«ℤⁿ», K))",
			By(ambient, parts[0], submodule.SubmoduleModuleOn.At(R, V, K)))
		carriers := a.Have(
			"K is the carrier of the sublattice and lies in the coordinate lattice",
			"restrict_module(«ℤⁿ», K).carrier = K ∧ K ⊆ «ℤⁿ».carrier",
			By(
				parts[0],
				module_record.RestrictModuleDef,
				module_record.ModCarrierDef,
				submodule.SubmoduleSubset.At(R, V, K)))
		yIn := a.Have(
			"the vectors of y lie in K",
			"∀j:num. j < n ⇒ y(j) ∈ K",
			By(carriers, parts[1], At(linear_independence.IndexedBasisInCarrier, R, T, n, y)))
		bIn := a.Have(
			"the vectors of b lie in K",
			"∀j:num. j < n ⇒ b(j) ∈ K",
			By(carriers, parts[2], At(linear_independence.IndexedBasisInCarrier, R, T, n, b)))
		standard := At(standardBasis, n)
		integral := a.Have(
			"both coordinate matrices have integer entries",
			"matrix_over(int_ring, n, Y) ∧ matrix_over(int_ring, n, P)",
			BySets(
				yDef,
				pDef,
				ambient,
				standard,
				yIn,
				bIn,
				carriers,
				linear_determinant.BasisChangeMatrixOver.At(R, V, n, d, y),
				linear_determinant.BasisChangeMatrixOver.At(R, V, n, d, b)))
		changes := a.Have(
			"the changes between the two bases are integer matrices",
			"matrix_over(int_ring, n, U) ∧ matrix_over(int_ring, n, W)",
			By(
				uDef,
				wDef,
				restricted,
				parts[1],
				parts[2],
				linear_determinant.BasisChangeInverse.At(R, T, n, y, b)))
		products := a.Have(
			"changing basis factors each coordinate matrix through the other",
			"matrix_product(int_ring, n, Y, U) = P ∧ matrix_product(int_ring, n, P, W) = Y",
			By(
				yDef,
				pDef,
				uDef,
				wDef,
				ambient,
				parts[0],
				standard,
				parts[1],
				parts[2],
				yIn,
				bIn,
				linear_determinant.BasisChangeCompose.At(R, V, K, n, d, y, b),
				linear_determinant.BasisChangeCompose.At(R, V, K, n, d, b, y)))
		a.Show(
			"mutual integer factors give equal absolute determinants",
			By(parts[3], integral, changes, products, At(mutualDeterminants, n, Y, P, U, W)))
	})
}

// triangularBasisDeterminant — the standard coordinates of a full triangular
// basis b of a sublattice K form an upper triangular matrix, the transpose of
// b, whose determinant, the product of the positive pivots, is the index of K.
func triangularBasisDeterminant(
	ctx *Script,
	standardBasis, coordinateMatrix *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀n:num. ∀K:set(num → int). ∀b:(num → num → int).",
		Hypotheses: []string{
			"submodule(int_ring, «ℤⁿ», K)",
			"integer_triangular_basis(n, K, n, b, λi:num. i)",
		},
		Conclusion: "determinant(int_ring, " +
			"    n, " +
			"    basis_change_matrix(int_ring, «ℤⁿ», n, delta_at(int_ring.zero, int_ring.one), b)) = " +
			"int_of_num(card(left_cosets(«ℤⁿ».add, «ℤⁿ».carrier, K)))",
	}, func(
		a *Argument,
		n *Expr[Nat],
		K *Expr[Set[Fun[Nat, Int]]],
		b *Arrow2[Nat, Nat, Int],
		given Fact,
	) {
		parts := a.Conjuncts(
			given,
			"K is a submodule of the coordinate lattice",
			"b is a full triangular basis of K")
		R := a.TermAs[RingOps[Int]]("int_ring")
		V := a.TermAs[ModuleOps[Int, Fun[Nat, Int]]]("«ℤⁿ»")
		I := a.TermAs[Set[Nat]]("{i:num | i < n}")
		T := a.TermAs[ModuleOps[Int, Fun[Nat, Int]]]("restrict_module(«ℤⁿ», K)")
		P, pDef := a.LetAs[Fun2[Nat, Nat, Int]](
			"P", "basis_change_matrix(int_ring, «ℤⁿ», n, delta_at⟨D:num⟩(int_ring.zero, int_ring.one), b)")
		rows := a.Conjuncts(
			a.Have(
				"b is a basis of K with positive diagonal and zero right tails",
				"indexed_module_basis(int_ring, restrict_module(«ℤⁿ», K), n, b) ∧ "+
					"(∀j:num. j < n ⇒ 0 < b(j, j) ∧ (∀k:num. j < k ⇒ b(j, k) = 0))",
				By(parts[1], IntegerTriangularBasisDef.At(n, n, K, b, a.TermAs[Fun[Nat, Nat]]("λi:num. i")))),
			"b is a basis of K",
			"its diagonal is positive and each row vanishes right of it")
		inLattice := a.Have(
			"the vectors of b lie in the coordinate lattice",
			"∀j:num. j < n ⇒ b(j) ∈ «ℤⁿ».carrier",
			BySets(
				parts[0],
				rows[0],
				submodule.SubmoduleSubset.At(R, V, K),
				At(linear_independence.IndexedBasisInCarrier, R, T, n, b)))
		entries := a.Have(
			"P holds the entries of b, transposed",
			"∀i j:num. P(i, j) = COND(i < n ∧ j < n, b(j, i), int_ring.zero)",
			By(pDef, inLattice, At(coordinateMatrix, n, b)))
		zero := a.Have(
			"the integer ring has native zero",
			"int_ring.zero = 0",
			By(int_real_lift.IntRingDef, module_record.RingZeroDef))
		integral := a.Have(
			"P has integer entries",
			"matrix_over(int_ring, n, P)",
			By(
				pDef,
				inLattice,
				At(standardBasis, n),
				free_module.FreeModuleOn.Read(int_real_lift.CommRingOn).At(I),
				linear_determinant.BasisChangeMatrixOver.At(
					R,
					V,
					n,
					a.TermAs[Fun2[Nat, Nat, Int]]("delta_at⟨D:num⟩(int_ring.zero, int_ring.one)"),
					b)))
		upper := a.Have(
			"entries below the diagonal vanish",
			"∀i j:num. j < i ∧ i < n ⇒ P(i, j) = int_ring.zero",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				j := c.FixAs[Nat]("j")
				inside := c.Assume()
				c.Show(
					"row j of b vanishes right of its pivot",
					ByArith(zero, inside, entries.At(i, j), rows[1].At(j)))
			}))
		pivots := a.Have(
			"the diagonal of P holds the integer lifts of the natural pivots",
			"∀i:num. i < n ⇒ P(i, i) = int_of_num(num_of_int(b(i, i)))",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				inside := c.Assume()
				nonnegative := c.Have(
					"the positive pivot is nonnegative",
					"0 ≤ b(i, i)",
					ByArith(inside, rows[1].At(i)))
				c.Show(
					"num_of_int inverts the nonnegative pivot",
					By(
						Normalized,
						nonnegative,
						inside,
						entries.At(i, i),
						int_embed.NumOfIntSection.At(c.TermAs[Int]("b(i, i)"))))
			}))
		a.Show(
			"the determinant is the diagonal product, which counts the cosets",
			CalcEq(
				Leg(
					a.TermAs[Int]("module_sum(int_ring.mul, int_ring.one, {i:num | i < n}, λi:num. P(i, i))"),
					"P is upper triangular",
					By(integral, upper, determinant.DeterminantTriangular.Read(int_real_lift.CommRingOn).At(n, P))),
				Leg(
					a.TermAs[Int](
						"module_sum(int_ring.mul, int_ring.one, {i:num | i < n}, λi:num. int_of_num(num_of_int(b(i, i))))"),
					"its diagonal holds the lifted pivots",
					By(
						pivots,
						finite_sum.ModuleSumCongruence.At(
							a.TermAs[Op[Int]]("int_ring.mul"),
							a.TermAs[Int]("int_ring.one"),
							I,
							a.TermAs[Fun[Nat, Int]]("λi:num. P(i, i)"),
							a.TermAs[Fun[Nat, Int]]("λi:num. int_of_num(num_of_int(b(i, i)))")))),
				Leg(
					a.TermAs[Int]("int_of_num(Π_{i<n} num_of_int(b(i, i)))"),
					"the lift from ℕ passes through the product",
					Simp(Fwd(int_real_lift.IntRingDef), Fwd(module_record.RingMulDef), Fwd(module_record.RingOneDef)),
					By(
						num_segment.FiniteBelowStrict.At(n),
						finite_sum.ModuleSumIteratedOp.Read(int_real_lift.MulMonoid).At(
							I, a.TermAs[Fun[Nat, Int]]("λi:num. int_of_num(num_of_int(b(i, i)))")),
						int_product.IntOfNatProduct.At(I, a.TermAs[Fun[Nat, Nat]]("λi:num. num_of_int(b(i, i))")),
						int_product.IntProductDef)),
				FinalLeg(
					"the pivot product counts the cosets",
					By(parts[0], parts[1], TriangularIndexProduct.At(n, K, b)))))
	})
}

func coordinateStandardBasis(ctx *Script) *GoalStackNode {
	return ctx.Lemma("∀n:num. "+
		"    indexed_module_basis(int_ring, «ℤⁿ», n, delta_at(int_ring.zero, int_ring.one))", func(
		a *Argument,
		n *Expr[Nat],
	) {
		R := a.TermAs[RingOps[Int]]("int_ring")
		I := a.TermAs[Set[Nat]]("{i:num | i < n}")
		distinct := a.Have(
			"zero and one are distinct integers",
			"int_ring.one ≠ int_ring.zero",
			ByArith(int_real_lift.IntRingDef, module_record.RingZeroDef, module_record.RingOneDef))
		injective := a.Have(
			"the standard vectors have distinct coordinates",
			"injective_on({i:num | i < n}, delta_at(int_ring.zero, int_ring.one))",
			By(distinct, free_module.DeltaAtInjective.At(R, I)))
		basis := a.Have(
			"the standard vectors form a basis",
			"module_basis(int_ring, «ℤⁿ», image(delta_at(int_ring.zero, int_ring.one), {i:num | i < n}))",
			By(free_module.DeltaAtBasis.Read(int_real_lift.CommRingOn).At(I)))
		image := a.Have(
			"the indexed family is the image of the generators",
			"{delta_at(int_ring.zero, int_ring.one, j):num → int | j:num | j < n} = "+
				"image(delta_at(int_ring.zero, int_ring.one), {i:num | i < n})",
			BySets())
		a.Show(
			"the indexed standard vectors form a basis",
			By(
				injective,
				basis,
				image,
				linear_independence.IndexedModuleBasisDef.At(
					R,
					a.TermAs[ModuleOps[Int, Fun[Nat, Int]]]("«ℤⁿ»"),
					n,
					a.TermAs[Fun2[Nat, Nat, Int]]("delta_at⟨D:num⟩(int_ring.zero, int_ring.one)"))))
	})
}

func coordinateEvaluation(ctx *Script, standardBasis *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀n i:num. ∀v:(num → int).",
		Hypotheses: []string{
			"i < n",
			"v ∈ «ℤⁿ».carrier",
		},
		Conclusion: "module_basis_coordinates(int_ring, " +
			"    «ℤⁿ», " +
			"    {delta_at(int_ring.zero, int_ring.one, k):num → int | k:num | k < n}, " +
			"    v, " +
			"    delta_at(int_ring.zero, int_ring.one, i)) = " +
			"v(i)",
	}, func(a *Argument, n, i *Expr[Nat], v *Arrow[Nat, Int], given Fact) {
		R := a.TermAs[RingOps[Int]]("int_ring")
		V := a.TermAs[ModuleOps[Int, Fun[Nat, Int]]]("«ℤⁿ»")
		I := a.TermAs[Set[Nat]]("{k:num | k < n}")
		d := a.TermAs[Fun2[Nat, Nat, Int]]("delta_at⟨D:num⟩(int_ring.zero, int_ring.one)")
		E, eDef := a.LetAs[Set[Fun[Nat, Int]]](
			"E", "{delta_at(int_ring.zero, int_ring.one, k):num → int | k:num | k < n}")
		ambient := a.Have(
			"the coordinate lattice is an integer module",
			"module_on(int_ring, «ℤⁿ»)",
			By(free_module.FreeModuleOn.Read(int_real_lift.CommRingOn).At(I)))
		basis := a.Have(
			"the standard basis is finite and injectively indexed",
			"finite(E) ∧ "+
				"module_basis(int_ring, «ℤⁿ», E) ∧ "+
				"injective_on({k:num | k < n}, delta_at(int_ring.zero, int_ring.one))",
			By(eDef, At(standardBasis, n), linear_independence.IndexedBasisImage.At(R, V, n, d)))
		generators := a.Have(
			"every standard vector in range belongs to the basis",
			"∀j:num. j < n ⇒ delta_at(int_ring.zero, int_ring.one, j) ∈ E",
			BySets(eDef))
		C, cDef := a.LetAs[Fun[Fun[Nat, Int], Int]](
			"C",
			"λx:(num → int). "+
				"    module_basis_coordinates(int_ring, «ℤⁿ», E, x, delta_at(int_ring.zero, int_ring.one, i))")
		H, hDef := a.LetAs[Fun[Fun[Nat, Int], Int]]("H", "λx:(num → int). x(i)")
		linearCoordinate := a.Have(
			"the basis coordinate is linear",
			"module_homomorphism(int_ring, «ℤⁿ», regular_module(int_ring), C)",
			By(
				cDef,
				given,
				generators.At(i),
				basis,
				ambient,
				module_dimension.BasisCoordinateLinear.At(
					R, V, E, a.TermAs[Fun[Nat, Int]]("delta_at(int_ring.zero, int_ring.one, i)"))))
		linearEvaluation := a.Have(
			"coordinate evaluation is linear",
			"module_homomorphism(int_ring, «ℤⁿ», regular_module(int_ring), H)",
			By(hDef, int_real_lift.CommRingOn, free_module.CoordinateProjectionLinear.At(R, I, i)))
		agree := a.Have(
			"the two linear functionals agree on each standard vector",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < n"},
				Conclusion: "C(delta_at(int_ring.zero, int_ring.one, j)) = " +
					"H(delta_at(int_ring.zero, int_ring.one, j))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				inside := b.Assume()
				separate := b.Have(
					"distinct indices give distinct standard vectors",
					"delta_at(int_ring.zero, int_ring.one, i) = delta_at(int_ring.zero, int_ring.one, j) ⇔ i = j",
					BySets(basis, inside, given, functions.InjectiveOnDef.At(I, d)))
				kronecker := b.Have(
					"the coordinates of the standard vector form its indicator",
					"module_basis_coordinates(int_ring, «ℤⁿ», E, delta_at(int_ring.zero, int_ring.one, j)) = "+
						"λx:(num → int). COND(x = delta_at(int_ring.zero, int_ring.one, j), int_ring.one, int_ring.zero)",
					By(
						basis,
						inside,
						generators.At(j),
						ambient,
						module_dimension.BasisCoordinateDelta.At(
							R, V, E, b.TermAs[Fun[Nat, Int]]("delta_at(int_ring.zero, int_ring.one, j)"))))
				b.Show(
					"both read the i-th entry of the j-th standard vector",
					By(
						cDef,
						hDef,
						separate,
						kronecker,
						free_module.DeltaAtDef.At(b.TermAs[Int]("int_ring.zero"), b.TermAs[Int]("int_ring.one"), j, i)))
			}))
		supported := a.Have(
			"the vector has finite support in the coordinate segment",
			"v ∈ finite_supp(int_ring.zero, int_ring.carrier, {k:num | k < n})",
			By(given, free_module.FreeModuleRecordDef, module_record.ModCarrierDef))
		a.Show(
			"two linear functionals that agree on the standard vectors agree at v",
			By(
				linearCoordinate,
				linearEvaluation,
				agree,
				supported,
				free_module.FreeLiftUnique.Read(characteristic_zero.IntegerRingRegularModule).At(I, C, H, v)))
	})
}

func standardImageBasis(ctx *Script, standardBasis *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀n:num. ∀f:((num → int) → num → int).",
		Hypotheses: []string{
			"module_homomorphism(int_ring, «ℤⁿ», «ℤⁿ», f)",
			"injective_on(«ℤⁿ».carrier, f)",
		},
		Conclusion: "indexed_module_basis(int_ring, " +
			"    restrict_module(«ℤⁿ», image(f, «ℤⁿ».carrier)), " +
			"    n, " +
			"    o(f, delta_at(int_ring.zero, int_ring.one)))",
	}, func(a *Argument, n *Expr[Nat], f *Arrow[Fun[Nat, Int], Fun[Nat, Int]], given Fact) {
		R := a.TermAs[RingOps[Int]]("int_ring")
		V := a.TermAs[ModuleOps[Int, Fun[Nat, Int]]]("«ℤⁿ»")
		I := a.TermAs[Set[Nat]]("{k:num | k < n}")
		d := a.TermAs[Fun2[Nat, Nat, Int]]("delta_at⟨D:num⟩(int_ring.zero, int_ring.one)")
		E, eDef := a.LetAs[Set[Fun[Nat, Int]]](
			"E", "{delta_at(int_ring.zero, int_ring.one, j):num → int | j:num | j < n}")
		y, yDef := a.LetAs[Fun2[Nat, Nat, Int]]("y", "f ∘ delta_at⟨D:num⟩(int_ring.zero, int_ring.one)")
		basis := a.Have(
			"the standard basis is finite and its indexing is injective",
			"finite(E) ∧ "+
				"module_basis(int_ring, «ℤⁿ», E) ∧ "+
				"injective_on({k:num | k < n}, delta_at(int_ring.zero, int_ring.one))",
			By(eDef, At(standardBasis, n), linear_independence.IndexedBasisImage.At(R, V, n, d)))
		members := a.Have(
			"the standard vectors lie in the coordinate lattice",
			"∀j:num. j < n ⇒ delta_at(int_ring.zero, int_ring.one, j) ∈ «ℤⁿ».carrier",
			BySets(At(standardBasis, n), At(linear_independence.IndexedBasisInCarrier, R, V, n, d)))
		injective := a.Have(
			"the composite indexes the image vectors injectively",
			"injective_on({k:num | k < n}, y)",
			By(
				yDef,
				given,
				basis,
				members,
				functions.InjectiveOnCompose.At(f, d, I, a.TermAs[Set[Fun[Nat, Int]]]("«ℤⁿ».carrier"))))
		imageSet := a.Have(
			"the indexed image family is the image of the standard basis",
			"image(f, E) = {y(j):num → int | j:num | j < n}",
			Derive(func(b *Argument) {
				generators := b.Have(
					"the standard basis is the image of its indexing",
					"E = image(delta_at(int_ring.zero, int_ring.one), {k:num | k < n})",
					BySets(eDef))
				composites := b.Have(
					"the composite has the indexed column family as its image",
					"{y(j):num → int | j:num | j < n} = image(y, {k:num | k < n})",
					BySets())
				b.Show(
					"the indexed image family is the image of the standard basis",
					By(generators, yDef, composites, set_image.ImageCompose.At(f, d, I)))
			}))
		transported := a.Have(
			"the injective linear map carries the basis to a basis of its image",
			"module_basis(int_ring, restrict_module(«ℤⁿ», image(f, «ℤⁿ».carrier)), image(f, E))",
			By(given, basis, linear_independence.InjectiveImageBasis.At(R, V, V, f, E)))
		a.Show(
			"the composite indexes an image basis",
			By(
				yDef,
				transported,
				injective,
				imageSet,
				linear_independence.IndexedModuleBasisDef.At(
					R,
					a.TermAs[ModuleOps[Int, Fun[Nat, Int]]]("restrict_module(«ℤⁿ», image(f, «ℤⁿ».carrier))"),
					n,
					y)))
	})
}

func mutualMatrixDeterminants(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀n:num. ∀B P Q T:(num → num → int).",
		Hypotheses: []string{
			"matrix_over(int_ring, n, B)",
			"matrix_over(int_ring, n, P)",
			"matrix_over(int_ring, n, Q)",
			"matrix_over(int_ring, n, T)",
			"matrix_product(int_ring, n, B, Q) = P",
			"matrix_product(int_ring, n, P, T) = B",
			"determinant(int_ring, n, B) ≠ 0",
		},
		Conclusion: "|determinant(int_ring, n, B)| = |determinant(int_ring, n, P)|",
	}, func(a *Argument, n *Expr[Nat], B, P, Q, T *Arrow2[Nat, Nat, Int], given Fact) {
		d, dDef := a.LetAs[Int]("d", "determinant(int_ring, n, B)")
		e, eDef := a.LetAs[Int]("e", "determinant(int_ring, n, P)")
		_, qDef := a.LetAs[Int]("q", "determinant(int_ring, n, Q)")
		_, tDef := a.LetAs[Int]("t", "determinant(int_ring, n, T)")
		multiply := a.Have(
			"integer ring multiplication is native multiplication",
			"ring_mul(int_ring) = int_mul",
			By(int_real_lift.IntRingDef, module_record.RingMulDef))
		factors := a.Have(
			"each determinant is an integer multiple of the other",
			"e = d * q ∧ d = e * t",
			By(
				Normalized,
				dDef,
				eDef,
				qDef,
				tDef,
				given,
				multiply,
				determinant.DeterminantMultiplicative.Read(int_real_lift.CommRingOn).At(n, B, Q),
				determinant.DeterminantMultiplicative.Read(int_real_lift.CommRingOn).At(n, P, T)))
		divides := a.Have(
			"the determinants divide one another",
			"d ∣ e ∧ e ∣ d",
			By(Normalized, factors, int_divides.IntDividesDef.At(d, e), int_divides.IntDividesDef.At(e, d)))
		nonzero := a.Have(
			"both determinants are nonzero",
			"d ≠ 0 ∧ e ≠ 0",
			ByArith(dDef, given, factors))
		a.Show(
			"the two divisibility bounds give equality",
			ByArith(
				dDef,
				eDef,
				divides,
				nonzero,
				int_divides.DivisorBoundedByDividend.At(d, e),
				int_divides.DivisorBoundedByDividend.At(e, d)))
	})
}
