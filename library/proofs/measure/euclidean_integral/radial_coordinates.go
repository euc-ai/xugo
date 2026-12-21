package euclidean_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/linear_change"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// FirstRowMatrixDeterminant — the n × n real matrix whose first row is m and
// whose other rows are those of the identity has determinant m(0), and so has
// its transpose: it is upper triangular with diagonal m(0), 1, …, 1.
var FirstRowMatrixDeterminant = firstRowMatrixDeterminantThm{family.Add(registry.ProofEntry{
	Name: "FirstRowMatrixDeterminant",
	Key:  "prop_e180be6dfbd8e25c",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀m:(num → real).",
		Hypotheses: []string{"0 < n"},
		Conclusion: "matrix_over(real_ring, n, «firstRow») ∧ " +
			"matrix_over(real_ring, n, transpose(«firstRow»)) ∧ " +
			"determinant(real_ring, n, «firstRow») = m(0) ∧ " +
			"determinant(real_ring, n, transpose(«firstRow»)) = m(0)",
		Abbrev: Abbrev{
			{Name: "firstRow", Text: "λi j:num. " +
				"    COND(i < n ∧ j < n, COND(i = 0, m(j), COND(i = j, &1, &0)), &0)"},
		},
	}, func(a *Argument, n *Expr[Nat], m *Arrow[Nat, Real], positive Fact) {
		ring := a.Term("real_ring")
		firstRow := a.TermAs[Fun2[Nat, Nat, Real]]("«firstRow»")
		rows := a.TermAs[Set[Nat]]("{j:num | j < n}")
		diagonal := a.TermAs[Fun[Nat, Real]]("λj:num. «firstRow»(j, j)")
		unitDiagonal := a.TermAs[Fun[Nat, Real]]("λj:num. COND(j = 0, m(0), &1)")
		realRing := a.Have(
			"ℝ is a commutative ring",
			"comm_ring_on(real_ring)",
			By(real_ring.CommRingOn))
		indices := a.Have(
			"the indices below n are finitely many and include 0",
			"finite({j:num | j < n}) ∧ 0 ∈ {j:num | j < n}",
			BySets(positive, num_segment.FiniteBelowStrict))
		entries := a.Have(
			"the entries are real numbers",
			"∀i j:num. «firstRow»(i, j) ∈ real_ring.carrier",
			BySets())
		vanishing := a.Have(
			"and vanish outside the first n rows and columns",
			"∀i j:num. n ≤ i ∨ n ≤ j ⇒ «firstRow»(i, j) = &0",
			By(nat_order.NotLessThan))
		over := a.Have(
			"so the matrix is a real matrix",
			"matrix_over(real_ring, n, «firstRow»)",
			By(
				realRing,
				entries,
				vanishing,
				At(matrix.MatrixOverEntries.Inst[Real](), ring, n, firstRow),
				real_ring.RealRingDef))
		transposeEntries := a.Have(
			"the entries of its transpose are real numbers",
			"∀i j:num. transpose(«firstRow», i, j) ∈ real_ring.carrier",
			BySets())
		transposeVanishing := a.Have(
			"and vanish outside the first n rows and columns",
			"∀i j:num. n ≤ i ∨ n ≤ j ⇒ transpose(«firstRow», i, j) = &0",
			By(nat_order.NotLessThan, matrix.TransposeDef))
		transposeOver := a.Have(
			"so the transpose is a real matrix",
			"matrix_over(real_ring, n, transpose(«firstRow»))",
			By(
				realRing,
				entries,
				transposeEntries,
				vanishing,
				transposeVanishing,
				At(
					matrix.MatrixOverEntries.Inst[Real](),
					ring,
					n,
					a.TermAs[Fun2[Nat, Nat, Real]]("transpose(«firstRow»)")),
				real_ring.RealRingDef))
		upperTriangular := a.Have(
			"below the diagonal the entries vanish: rows past the first are unit rows",
			"∀i j:num. j < i ∧ i < n ⇒ «firstRow»(i, j) = &0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				b.Show(
					"an entry (i, j) with j < i lies in a unit row off its diagonal",
					ByArith(b.Assume()))
			}))
		triangular := a.Have(
			"so the determinant is the product of the diagonal",
			"determinant(real_ring, n, «firstRow») = "+
				"module_sum(real_mul, &1, {j:num | j < n}, λj:num. «firstRow»(j, j))",
			By(
				realRing,
				upperTriangular,
				over,
				At(determinant.DeterminantTriangular.Inst[Real](), ring, n, firstRow),
				real_ring.RealRingDef))
		product := a.Have(
			"the product of the diagonal as a real product",
			"module_sum(real_mul, &1, {j:num | j < n}, λj:num. «firstRow»(j, j)) = Π_{j<n} «firstRow»(j, j)",
			By(
				indices,
				At(finite_sum.ModuleSumIteratedOp.Read(real_ring.MulMonoid), rows, diagonal),
				real_product.RealProductDef))
		diagonalEntries := a.Have(
			"the diagonal is m(0) at 0 and 1 elsewhere",
			"∀j:num. j ∈ {j:num | j < n} ⇒ (λj:num. «firstRow»(j, j))(j) = (λj:num. COND(j = 0, m(0), &1))(j)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				below := b.Have(
					"j is below n",
					"j < n",
					BySets(b.Assume()))
				b.Show(
					"so the entry (j, j) is m(0) at 0 and 1 elsewhere",
					By(below))
			}))
		diagonalProduct := a.Have(
			"so the product of the diagonal is that of m(0) at 0 and 1 elsewhere",
			"Π_{j<n} «firstRow»(j, j) = Π_{j<n} COND(j = 0, m(0), &1)",
			By(diagonalEntries, At(real_product.Congruence.Inst[Nat](), rows, unitDiagonal, diagonal)))
		ones := a.Have(
			"off 0 the factors are 1",
			"∀j:num. j ∈ delete({j:num | j < n}, 0) ⇒ (λj:num. COND(j = 0, m(0), &1))(j) = &1",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.Show(
					"an index other than 0 has factor 1",
					BySets(Normalized, b.Assume()))
			}))
		restProduct := a.Have(
			"so their product is 1",
			"Π_{j∈delete({j:num | j < n}, 0)} COND(j = 0, m(0), &1) = &1",
			By(
				ones,
				At(
					real_product.EqOne.Inst[Nat](),
					a.TermAs[Set[Nat]]("delete({j:num | j < n}, 0)"),
					unitDiagonal)))
		value := a.Have(
			"and the product is m(0)",
			"Π_{j<n} COND(j = 0, m(0), &1) = m(0)",
			ByArith(
				Normalized,
				restProduct,
				indices,
				At(real_product.Delete.Inst[Nat](), rows, unitDiagonal, a.TermAs[Nat]("0"))))
		transposed := a.Have(
			"transposing keeps the determinant",
			"determinant(real_ring, n, transpose(«firstRow»)) = determinant(real_ring, n, «firstRow»)",
			By(realRing, over, At(determinant.DeterminantTranspose.Inst[Real](), ring, n, firstRow)))
		a.Show(
			"both matrices are real with determinant m(0)",
			By(value, diagonalProduct, restProduct, transposed, triangular, product, transposeOver, over))
	}),
})}

// FirstRowMatrixAction — the n × n matrix whose first row is m and whose other
// rows are those of the identity sends x to the vector with Σ_{j<n} m(j)·x(j)
// in coordinate 0 and x(i) in every other coordinate i < n; its transpose sends
// x to m(0)·x(0) in coordinate 0 and m(i)·x(0) + x(i) in every other one.
var FirstRowMatrixAction = firstRowMatrixActionThm{family.Add(registry.ProofEntry{
	Name: "FirstRowMatrixAction",
	Key:  "prop_82e704f5b9013421",
	Build: family.Sections(Statement{
		Binders:    "∀n:num. ∀m x:(num → real). ∀i:num.",
		Hypotheses: []string{"0 < n"},
		Conclusion: "matrix_act⟨n⟩(real_add, real_mul, «firstRow», x, i) = " +
			"COND(i < n, COND(i = 0, Σ_{j<n} m(j) * x(j), x(i)), &0) ∧ " +
			"matrix_act⟨n⟩(real_add, real_mul, transpose(«firstRow»), x, i) = " +
			"COND(i < n, COND(i = 0, m(0) * x(0), m(i) * x(0) + x(i)), &0)",
		Abbrev: Abbrev{
			{Name: "firstRow", Text: "λi j:num. " +
				"    COND(i < n ∧ j < n, COND(i = 0, m(j), COND(i = j, &1, &0)), &0)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Row 0 of the matrix is m, and every other row below n is a unit row.
		rowAction := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀m x:(num → real). ∀i:num.",
			Hypotheses: []string{"0 < n"},
			Conclusion: "matrix_act⟨n⟩(real_add, real_mul, «firstRow», x, i) = " +
				"COND(i < n, COND(i = 0, Σ_{j<n} m(j) * x(j), x(i)), &0)",
		}, func(a *Argument, n *Expr[Nat], m, x *Arrow[Nat, Real], i *Expr[Nat], positive Fact) {
			add := a.TermAs[Op[Real]]("real_add")
			mul := a.TermAs[Op[Real]]("real_mul")
			rows := a.TermAs[Set[Nat]]("{j:num | j < n}")
			firstRow := a.TermAs[Fun2[Nat, Nat, Real]]("«firstRow»")
			sum := a.Have(
				"each coordinate of the image is a sum over the columns",
				"matrix_act⟨n⟩(real_add, real_mul, «firstRow», x, i) = Σ_{j<n} «firstRow»(i, j) * x(j)",
				By(
					At(matrix.MatrixActDef.Inst[Real](), add, mul, n, firstRow, x, i),
					At(dot.DotDef.Inst[Real](), add, mul, n, a.TermAs[Fun[Nat, Real]]("λj:num. «firstRow»(i, j)"), x),
					real_sum.RealSumDef))
			a.Cases(a.Term("i < n"))
			a.When(
				"for a row below n",
				func(c *Argument, iBelow Fact) {
					c.Cases(c.Term("i = 0"))
					c.When(
						"row 0 is m, so the sum is the weighted sum",
						func(d *Argument, iZero Fact) {
							termwise := d.Have(
								"in row 0 the j-th term is m(j)·x(j)",
								"∀j:num. j ∈ {j:num | j < n} ⇒ (λj:num. «firstRow»(i, j) * x(j))(j) = (λj:num. m(j) * x(j))(j)",
								Derive(func(e *Argument) {
									e.FixAs[Nat]("j")
									jBelow := e.Have(
										"j is below n",
										"j < n",
										BySets(e.Assume()))
									e.Show(
										"the entry (0, j) is m(j)",
										ByArith(Normalized, iBelow, jBelow, iZero))
								}))
							weighted := d.Have(
								"so the sum is the weighted sum",
								"Σ_{j<n} «firstRow»(i, j) * x(j) = Σ_{j<n} m(j) * x(j)",
								By(
									termwise,
									At(
										real_sum.Congruence.Inst[Nat](),
										rows,
										d.TermAs[Fun[Nat, Real]]("λj:num. m(j) * x(j)"),
										d.TermAs[Fun[Nat, Real]]("λj:num. «firstRow»(i, j) * x(j)"))))
							d.Show(
								"which is coordinate 0 of the image",
								By(iBelow, iZero, weighted, sum))
						})
					c.Otherwise(
						"a row i other than 0 is the i-th unit row, so the sum is x(i)",
						func(d *Argument, iNonzero Fact) {
							termwise := d.Have(
								"in row i the j-th term is x(i) at j = i and 0 elsewhere",
								Statement{
									Binders:    "∀j:num.",
									Hypotheses: []string{"j ∈ {j:num | j < n}"},
									Conclusion: "(λj:num. «firstRow»(i, j) * x(j))(j) = (λk:num. COND(k = i, x(i), &0))(j)",
								},
								Derive(func(e *Argument) {
									e.FixAs[Nat]("j")
									jBelow := e.Have(
										"j is below n",
										"j < n",
										BySets(e.Assume()))
									e.Cases(e.Term("j = i"))
									e.When(
										"on the diagonal the entry is 1",
										func(g *Argument, onDiagonal Fact) {
											g.Show(
												"so the term is x(i)",
												ByArith(Normalized, iNonzero, iBelow, jBelow, onDiagonal))
										})
									e.Otherwise(
										"off the diagonal the entry is 0",
										func(g *Argument, offDiagonal Fact) {
											g.Show(
												"so the term is 0",
												ByArith(Normalized, iNonzero, offDiagonal, iBelow, jBelow))
										})
								}))
							selected := d.Have(
								"so the sum is the sum selecting x(i)",
								"Σ_{j<n} «firstRow»(i, j) * x(j) = Σ_{k<n} COND(k = i, x(i), &0)",
								By(
									termwise,
									At(
										real_sum.Congruence.Inst[Nat](),
										rows,
										d.TermAs[Fun[Nat, Real]]("λk:num. COND(k = i, x(i), &0)"),
										d.TermAs[Fun[Nat, Real]]("λj:num. «firstRow»(i, j) * x(j)"))))
							indices := d.Have(
								"the indices below n are finitely many and include 0 and i",
								"finite({j:num | j < n}) ∧ 0 ∈ {j:num | j < n} ∧ i ∈ {j:num | j < n}",
								BySets(iBelow, positive, num_segment.FiniteBelowStrict))
							single := d.Have(
								"which is x(i)",
								"Σ_{k<n} COND(k = i, x(i), &0) = x(i)",
								By(indices, At(real_sum.Delta.Inst[Nat](), d.TermAs[Real]("x(i)"), rows, i)))
							d.Show(
								"which is coordinate i of the image",
								By(iNonzero, iBelow, selected, single, sum))
						})
				})
			a.Otherwise(
				"beyond n the row is zero",
				func(c *Argument, iBeyond Fact) {
					termwise := c.Have(
						"every term of the row vanishes",
						"∀j:num. j ∈ {j:num | j < n} ⇒ (λj:num. «firstRow»(i, j) * x(j))(j) = &0",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("j")
							d.Assume()
							d.Show(
								"the entries of row i are 0",
								ByArith(Normalized, iBeyond))
						}))
					zero := c.Have(
						"so the sum is 0",
						"Σ_{j<n} «firstRow»(i, j) * x(j) = &0",
						By(
							termwise,
							At(
								real_sum.EqZero.Inst[Nat](),
								rows,
								c.TermAs[Fun[Nat, Real]]("λj:num. «firstRow»(i, j) * x(j)"))))
					c.Show(
						"which is coordinate i of the image",
						By(iBeyond, zero, sum))
				})
		})

		// Row 0 of the transpose is m(0) at column 0, and row i > 0 has m(i) at column 0 and 1 at column i.
		transposeAction := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀m x:(num → real). ∀i:num.",
			Hypotheses: []string{"0 < n"},
			Conclusion: "matrix_act⟨n⟩(real_add, real_mul, transpose(«firstRow»), x, i) = " +
				"COND(i < n, COND(i = 0, m(0) * x(0), m(i) * x(0) + x(i)), &0)",
		}, func(a *Argument, n *Expr[Nat], m, x *Arrow[Nat, Real], i *Expr[Nat], positive Fact) {
			add := a.TermAs[Op[Real]]("real_add")
			mul := a.TermAs[Op[Real]]("real_mul")
			rows := a.TermAs[Set[Nat]]("{j:num | j < n}")
			firstRow := a.TermAs[Fun2[Nat, Nat, Real]]("«firstRow»")
			transposed := a.TermAs[Fun2[Nat, Nat, Real]]("transpose(«firstRow»)")
			sum := a.Have(
				"each coordinate of the image is a sum over the columns",
				"matrix_act⟨n⟩(real_add, real_mul, transpose(«firstRow»), x, i) = "+
					"Σ_{j<n} transpose(«firstRow», i, j) * x(j)",
				By(
					At(matrix.MatrixActDef.Inst[Real](), add, mul, n, transposed, x, i),
					At(
						dot.DotDef.Inst[Real](),
						add,
						mul,
						n,
						a.TermAs[Fun[Nat, Real]]("λj:num. transpose(«firstRow», i, j)"),
						x),
					real_sum.RealSumDef))
			a.Cases(a.Term("i < n"))
			a.When(
				"for a row below n",
				func(c *Argument, iBelow Fact) {
					c.Cases(c.Term("i = 0"))
					c.When(
						"row 0 of the transpose is m(0) at 0 and 0 elsewhere",
						func(d *Argument, iZero Fact) {
							termwise := d.Have(
								"in row 0 the only nonzero term is m(0)·x(0)",
								Statement{
									Binders:    "∀j:num.",
									Hypotheses: []string{"j ∈ {j:num | j < n}"},
									Conclusion: "(λj:num. transpose(«firstRow», i, j) * x(j))(j) = " +
										"(λk:num. COND(k = 0, m(0) * x(0), &0))(j)",
								},
								Derive(func(e *Argument) {
									e.FixAs[Nat]("j")
									jBelow := e.Have(
										"j is below n",
										"j < n",
										BySets(e.Assume()))
									e.Cases(e.Term("j = 0"))
									e.When(
										"at column 0 the entry is m(0)",
										func(g *Argument, jZero Fact) {
											g.Show(
												"so the term is m(0)·x(0)",
												ByArith(Normalized, iBelow, jBelow, iZero, jZero, At(matrix.TransposeDef.Inst[Real](), firstRow)))
										})
									e.Otherwise(
										"at any other column the entry is 0",
										func(g *Argument, jNonzero Fact) {
											g.Show(
												"so the term is 0",
												ByArith(
													Normalized,
													jNonzero,
													iBelow,
													jBelow,
													iZero,
													At(matrix.TransposeDef.Inst[Real](), firstRow)))
										})
								}))
							selected := d.Have(
								"so the sum selects m(0)·x(0)",
								"Σ_{j<n} transpose(«firstRow», i, j) * x(j) = Σ_{k<n} COND(k = 0, m(0) * x(0), &0)",
								By(
									termwise,
									At(
										real_sum.Congruence.Inst[Nat](),
										rows,
										d.TermAs[Fun[Nat, Real]]("λk:num. COND(k = 0, m(0) * x(0), &0)"),
										d.TermAs[Fun[Nat, Real]]("λj:num. transpose(«firstRow», i, j) * x(j)"))))
							indices := d.Have(
								"the indices below n are finitely many and include 0 and i",
								"finite({j:num | j < n}) ∧ 0 ∈ {j:num | j < n} ∧ i ∈ {j:num | j < n}",
								BySets(iBelow, positive, num_segment.FiniteBelowStrict))
							single := d.Have(
								"which is m(0)·x(0)",
								"Σ_{k<n} COND(k = 0, m(0) * x(0), &0) = m(0) * x(0)",
								By(
									indices,
									At(
										real_sum.Delta.Inst[Nat](),
										d.TermAs[Real]("m(0) * x(0)"),
										rows,
										d.TermAs[Nat]("0"))))
							d.Show(
								"which is coordinate 0 of the image",
								By(iBelow, iZero, selected, single, sum))
						})
					c.Otherwise(
						"row i ≠ 0 of the transpose is m(i) at 0 and 1 at i",
						func(d *Argument, iNonzero Fact) {
							termwise := d.Have(
								"in row i the terms are m(i)·x(0) at 0 and x(i) at i",
								Statement{
									Binders:    "∀j:num.",
									Hypotheses: []string{"j ∈ {j:num | j < n}"},
									Conclusion: "(λj:num. transpose(«firstRow», i, j) * x(j))(j) = " +
										"(λj:num. (λk:num. COND(k = 0, m(i) * x(0), &0))(j) + (λk:num. COND(k = i, x(i), &0))(j))(j)",
								},
								Derive(func(e *Argument) {
									e.FixAs[Nat]("j")
									jBelow := e.Have(
										"j is below n",
										"j < n",
										BySets(e.Assume()))
									e.Cases(e.Term("j = 0"))
									e.When(
										"at column 0",
										func(g *Argument, jZero Fact) {
											g.Cases(g.Term("j = i"))
											g.When(
												"column 0 cannot be column i ≠ 0",
												func(h *Argument, onDiagonal Fact) {
													h.Show(
														"so this case is void",
														ByArith(
															Normalized,
															iNonzero,
															iBelow,
															jBelow,
															onDiagonal,
															jZero,
															At(matrix.TransposeDef.Inst[Real](), firstRow)))
												})
											g.Otherwise(
												"the entry is m(i), so the term is m(i)·x(0)",
												func(h *Argument, offDiagonal Fact) {
													h.Show(
														"and the other selection is 0",
														ByArith(
															Normalized,
															iNonzero,
															offDiagonal,
															iBelow,
															jBelow,
															jZero,
															At(matrix.TransposeDef.Inst[Real](), firstRow)))
												})
										})
									e.Otherwise(
										"at a column other than 0",
										func(g *Argument, jNonzero Fact) {
											g.Cases(g.Term("j = i"))
											g.When(
												"on the diagonal the entry is 1, so the term is x(i)",
												func(h *Argument, onDiagonal Fact) {
													h.Show(
														"and the selection at 0 is 0",
														ByArith(
															Normalized,
															iNonzero,
															jNonzero,
															iBelow,
															jBelow,
															onDiagonal,
															At(matrix.TransposeDef.Inst[Real](), firstRow)))
												})
											g.Otherwise(
												"off the diagonal the entry is 0",
												func(h *Argument, offDiagonal Fact) {
													h.Show(
														"and both selections are 0",
														ByArith(
															Normalized,
															iNonzero,
															offDiagonal,
															jNonzero,
															iBelow,
															jBelow,
															At(matrix.TransposeDef.Inst[Real](), firstRow)))
												})
										})
								}))
							split := d.Have(
								"so the sum is a sum of the two selections",
								"Σ_{j<n} transpose(«firstRow», i, j) * x(j) = "+
									"Σ_{j<n} ((λk:num. COND(k = 0, m(i) * x(0), &0))(j) + (λk:num. COND(k = i, x(i), &0))(j))",
								By(
									termwise,
									At(
										real_sum.Congruence.Inst[Nat](),
										rows,
										d.TermAs[Fun[Nat, Real]](
											"λj:num. (λk:num. COND(k = 0, m(i) * x(0), &0))(j) + (λk:num. COND(k = i, x(i), &0))(j)"),
										d.TermAs[Fun[Nat, Real]]("λj:num. transpose(«firstRow», i, j) * x(j)"))))
							indices := d.Have(
								"the indices below n are finitely many and include 0 and i",
								"finite({j:num | j < n}) ∧ 0 ∈ {j:num | j < n} ∧ i ∈ {j:num | j < n}",
								BySets(iBelow, positive, num_segment.FiniteBelowStrict))
							atZero := d.Have(
								"the selection at 0 sums to m(i)·x(0)",
								"Σ_{k<n} COND(k = 0, m(i) * x(0), &0) = m(i) * x(0)",
								By(
									indices,
									At(
										real_sum.Delta.Inst[Nat](),
										d.TermAs[Real]("m(i) * x(0)"),
										rows,
										d.TermAs[Nat]("0"))))
							atI := d.Have(
								"and the selection at i to x(i)",
								"Σ_{k<n} COND(k = i, x(i), &0) = x(i)",
								By(indices, At(real_sum.Delta.Inst[Nat](), d.TermAs[Real]("x(i)"), rows, i)))
							total := d.Have(
								"so the sum is m(i)·x(0) + x(i)",
								"Σ_{j<n} ((λk:num. COND(k = 0, m(i) * x(0), &0))(j) + (λk:num. COND(k = i, x(i), &0))(j)) = "+
									"m(i) * x(0) + x(i)",
								ByArith(
									Normalized,
									split,
									atI,
									atZero,
									indices,
									At(
										real_sum.Add.Inst[Nat](),
										d.TermAs[Fun[Nat, Real]]("λk:num. COND(k = 0, m(i) * x(0), &0)"),
										d.TermAs[Fun[Nat, Real]]("λk:num. COND(k = i, x(i), &0)"),
										rows)))
							d.Show(
								"which is coordinate i of the image",
								By(iNonzero, iBelow, total, split, atI, atZero, sum))
						})
				})
			a.Otherwise(
				"beyond n the row of the transpose is zero",
				func(c *Argument, iBeyond Fact) {
					termwise := c.Have(
						"every term of the row vanishes",
						"∀j:num. j ∈ {j:num | j < n} ⇒ (λj:num. transpose(«firstRow», i, j) * x(j))(j) = &0",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("j")
							d.Assume()
							d.Show(
								"the entries of row i of the transpose are 0",
								ByArith(Normalized, iBeyond, At(matrix.TransposeDef.Inst[Real](), firstRow)))
						}))
					zero := c.Have(
						"so the sum is 0",
						"Σ_{j<n} transpose(«firstRow», i, j) * x(j) = &0",
						By(
							termwise,
							At(
								real_sum.EqZero.Inst[Nat](),
								rows,
								c.TermAs[Fun[Nat, Real]]("λj:num. transpose(«firstRow», i, j) * x(j)"))))
					c.Show(
						"which is coordinate i of the image",
						By(iBeyond, zero, sum))
				})
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			n *Expr[Nat],
			m, x *Arrow[Nat, Real],
			i *Expr[Nat],
			positive Fact,
		) {
			a.Show(
				"both actions",
				By(positive, At(rowAction, n, m, x, i), At(transposeAction, n, m, x, i)))
		})
	}),
})}

// RadialProductIntegral — integrating, over ℝ^{k+1}, g at the radial coordinate
// b + Σ_{j≤k} m(j)·x(j) times h at the transverse coordinates x(i + 1) − x(0)
// gives ∫g·∫h divided by the total weight Σ m. The radial and transverse
// coordinates are the affine image of x under the first-row matrix of the weights
// composed with the transposed first-row matrix of (1, −1, …, −1); the two have
// determinants Σ m and 1, and in the coordinates they give, the integrand splits
// as a product over ℝ¹ × ℝᵏ.
var RadialProductIntegral = radialProductIntegralThm{family.Add(registry.ProofEntry{
	Name: "RadialProductIntegral",
	Key:  "prop_31d13707a4a688e0",
	Build: family.Sections(Statement{
		Binders: "∀k:num. ∀m:(num → real). ∀b:real. ∀g h:((num → real) → complex).",
		Hypotheses: []string{
			"&0 < sum({j:num | j < suc(k)}, m)",
			"complex_integrable({x:num → real | vec⟨1⟩(&0, x)}, " +
				"    borel_sets(euclidean_topology(1)), " +
				"    product_lebesgue(1), " +
				"    g)",
			"complex_integrable({x:num → real | vec⟨k⟩(&0, x)}, " +
				"    borel_sets(euclidean_topology(k)), " +
				"    product_lebesgue(k), " +
				"    h)",
		},
		Conclusion: "complex_integrable({x:num → real | vec⟨suc(k)⟩(&0, x)}, " +
			"    borel_sets(euclidean_topology(suc(k))), " +
			"    product_lebesgue(suc(k)), " +
			"    «radialProductPull») ∧ " +
			"&sum({j:num | j < suc(k)}, m) * " +
			"complex_measure_integral({x:num → real | vec⟨suc(k)⟩(&0, x)}, " +
			"    borel_sets(euclidean_topology(suc(k))), " +
			"    product_lebesgue(suc(k)), " +
			"    «radialProductPull») = " +
			"complex_measure_integral({x:num → real | vec⟨1⟩(&0, x)}, " +
			"    borel_sets(euclidean_topology(1)), " +
			"    product_lebesgue(1), " +
			"    g) * " +
			"complex_measure_integral({x:num → real | vec⟨k⟩(&0, x)}, " +
			"    borel_sets(euclidean_topology(k)), " +
			"    product_lebesgue(k), " +
			"    h)",
		Abbrev: Abbrev{
			{Name: "plusShift", Text: "λd x:(num → real). vec_add(real_add, x, d)"},
			{Name: "transverseProject", Text: "λx:(num → real). λi:num. COND(i < k, x(suc(i)) - x(0), &0)"},
			{Name: "firstRowMatrix", Text: "λn:num. λm:(num → real). λi j:num. " +
				"    COND(i < n ∧ j < n, COND(i = 0, m(j), COND(i = j, &1, &0)), &0)"},
			{Name: "radialWeights", Text: "λi:num. COND(i = 0, real_sum({j:num | j < n}, m), m(i))"},
			{Name: "radialOrigin", Text: "λi:num. COND(i = 0, b, &0)"},
			{Name: "radialLower", Text: "transpose(«firstRowMatrix»(n, λi:num. COND(i = 0, &1, - &1)))"},
			{Name: "radialUpper", Text: "«firstRowMatrix»(n, «radialWeights»)"},
			{Name: "radialCoordinates", Text: "λi:num. " +
				"    COND(i < n, " +
				"        COND(i = 0, (b + real_sum({j:num | j < n}, λj:num. m(j) * x(j))), x(i) - x(0)), " +
				"        &0)"},
			{Name: "radialWeightsSuc", Text: "λi:num. COND(i = 0, real_sum({j:num | j < suc(k)}, m), m(i))"},
			{Name: "radialLowerSuc", Text: "transpose( " +
				"    «firstRowMatrix»(suc(k), λi:num. COND(i = 0, &1, - &1)))"},
			{Name: "radialUpperSuc", Text: "«firstRowMatrix»(suc(k), «radialWeightsSuc»)"},
			{Name: "radialProductSplit", Text: "λx:(num → real). " +
				"    g(λi:num. COND(i < 1, x(i), &0)) * h(λi:num. x(1+i))"},
			{Name: "radialProductPull", Text: "λx:(num → real). " +
				"    g(λi:num. COND(i = 0, (b + real_sum({j:num | j < suc(k)}, λj:num. m(j) * x(j))), &0)) * " +
				"    h(«transverseProject»(x))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The upper first-row matrix of the weights after the lower one of (1, −1, …, −1),
		// shifted by b in coordinate 0, sends x to its radial coordinate b + Σ m(j)·x(j)
		// and its transverse coordinates x(i) − x(0).
		radialAffineCoordinates := ctx.Lemma(Statement{
			Binders:    "∀n:num. ∀m x:(num → real). ∀b:real.",
			Hypotheses: []string{"0 < n"},
			Conclusion: "vec⟨n⟩(&0, «radialOrigin») ∧ " +
				"«plusShift»(«radialOrigin», " +
				"    matrix_act⟨n⟩(real_add, " +
				"        real_mul, " +
				"        «radialUpper», " +
				"        matrix_act⟨n⟩(real_add, real_mul, «radialLower», x))) = " +
				"«radialCoordinates»",
		}, func(a *Argument, n *Expr[Nat], m, x *Arrow[Nat, Real], b *Expr[Real], positive Fact) {
			rows := a.TermAs[Set[Nat]]("{j:num | j < n}")
			others := a.TermAs[Set[Nat]]("delete({j:num | j < n}, 0)")
			zero := a.TermAs[Nat]("0")
			origin := a.Have(
				"the origin shift vanishes beyond n",
				"vec⟨n⟩(&0, «radialOrigin»)",
				ByArith(Normalized, positive, vec_space.VecDef))
			lower := a.Have(
				"the lower matrix keeps x(0) and subtracts it from the other coordinates below n",
				"∀i:num. "+
					"    matrix_act⟨n⟩(real_add, real_mul, «radialLower», x, i) = "+
					"    (λi:num. COND(i < n, COND(i = 0, x(0), x(i) - x(0)), &0))(i)",
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					transposeAction := c.Have(
						"the transposed first-row matrix of (1, −1, …, −1) adds the signed x(0)",
						"matrix_act⟨n⟩(real_add, "+
							"    real_mul, "+
							"    transpose(λi:num. λj:num. "+
							"            COND(i < n ∧ j < n, COND(i = 0, COND(j = 0, &1, -&1), COND(i = j, &1, &0)), &0)), "+
							"    x, "+
							"    i) = "+
							"COND(i < n, "+
							"    COND(i = 0, "+
							"        (λi:num. COND(i = 0, &1, -&1))(0) * x(0), "+
							"        (λi:num. COND(i = 0, &1, -&1))(i) * x(0) + x(i)), "+
							"    &0)",
						By(
							positive,
							At(FirstRowMatrixAction, n, c.TermAs[Fun[Nat, Real]]("λi:num. COND(i = 0, &1, -&1)"), x, i)))
					c.Show(
						"which is x(0) at 0 and x(i) − x(0) elsewhere",
						ByArith(Normalized, transposeAction))
				}))
			upper := a.Have(
				"the upper matrix puts the weighted sum of its argument first and keeps the rest",
				"∀i:num. "+
					"    matrix_act⟨n⟩(real_add, "+
					"        real_mul, "+
					"        «radialUpper», "+
					"        matrix_act⟨n⟩(real_add, real_mul, «radialLower», x), "+
					"        i) = "+
					"    COND(i < n, "+
					"        COND(i = 0, "+
					"            Σ_{j<n} «radialWeights»(j) * "+
					"            matrix_act⟨n⟩(real_add, real_mul, «radialLower», x, j), "+
					"            matrix_act⟨n⟩(real_add, real_mul, «radialLower», x, i)), "+
					"        &0)",
				By(
					positive,
					At(
						FirstRowMatrixAction,
						n,
						a.TermAs[Fun[Nat, Real]]("«radialWeights»"),
						a.TermAs[Fun[Nat, Real]]("matrix_act⟨n⟩(real_add, real_mul, «radialLower», x)"))))
			indices := a.Have(
				"the indices below n are finitely many and include 0",
				"finite({j:num | j < n}) ∧ 0 ∈ {j:num | j < n}",
				BySets(positive, num_segment.FiniteBelowStrict))
			finiteOthers := a.Have(
				"and the indices other than 0 are finitely many",
				"finite({j:num | j < n}) ∧ 0 ∈ {j:num | j < n} ∧ finite(delete({j:num | j < n}, 0))",
				By(indices, At(finite_set.FiniteDelete.Inst[Nat](), rows, zero)))
			othersTermwise := a.Have(
				"off coordinate 0 the weighted terms are m(j)·x(j) − x(0)·m(j)",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j ∈ delete({j:num | j < n}, 0)"},
					Conclusion: "(λj:num. " +
						"    «radialWeights»(j) * matrix_act⟨n⟩(real_add, real_mul, «radialLower», x, j))(j) = " +
						"(λj:num. (λj:num. m(j) * x(j))(j) - (λj:num. x(0) * m(j))(j))(j)",
				},
				Derive(func(c *Argument) {
					c.FixAs[Nat]("j")
					inside := c.Have(
						"j is below n and not 0",
						"j < n ∧ j ≠ 0",
						BySets(c.Assume()))
					difference := c.Have(
						"so the lower matrix gives x(j) − x(0) there",
						"matrix_act⟨n⟩(real_add, real_mul, «radialLower», x, j) = x(j) - x(0)",
						By(Normalized, lower, upper, inside))
					c.Show(
						"and the weight there is m(j)",
						ByArith(Normalized, difference, inside))
				}))
			othersSum := a.Have(
				"so the weighted sum off 0 is that of the differences",
				"Σ_{j∈delete({j:num | j < n}, 0)} «radialWeights»(j) * "+
					"matrix_act⟨n⟩(real_add, real_mul, «radialLower», x, j) = "+
					"Σ_{j∈delete({j:num | j < n}, 0)} ((λj:num. m(j) * x(j))(j) - (λj:num. x(0) * m(j))(j))",
				By(
					othersTermwise,
					At(
						real_sum.Congruence.Inst[Nat](),
						others,
						a.TermAs[Fun[Nat, Real]]("λj:num. (λj:num. m(j) * x(j))(j) - (λj:num. x(0) * m(j))(j)"),
						a.TermAs[Fun[Nat, Real]](
							"λj:num. «radialWeights»(j) * matrix_act⟨n⟩(real_add, real_mul, «radialLower», x, j)"))))
			separated := a.Have(
				"which separates into two sums",
				"Σ_{j∈delete({j:num | j < n}, 0)} ((λj:num. m(j) * x(j))(j) - (λj:num. x(0) * m(j))(j)) = "+
					"Σ_{j∈delete({j:num | j < n}, 0)} m(j) * x(j) - Σ_{j∈delete({j:num | j < n}, 0)} x(0) * m(j)",
				By(
					finiteOthers,
					At(
						real_sum.Sub.Inst[Nat](),
						others,
						a.TermAs[Fun[Nat, Real]]("λj:num. m(j) * x(j)"),
						a.TermAs[Fun[Nat, Real]]("λj:num. x(0) * m(j)"))))
			factored := a.Have(
				"x(0) factors out of the second",
				"Σ_{j∈delete({j:num | j < n}, 0)} x(0) * m(j) = x(0) * sum(delete({j:num | j < n}, 0), m)",
				By(At(real_sum.ScalarLeft.Inst[Nat](), a.TermAs[Real]("x(0)"), m, others)))
			weightedWithout := a.Have(
				"the weighted sum of the lower image is its term at 0 plus the sum off 0",
				"Σ_{j∈delete({j:num | j < n}, 0)} «radialWeights»(j) * "+
					"matrix_act⟨n⟩(real_add, real_mul, «radialLower», x, j) = "+
					"Σ_{j<n} «radialWeights»(j) * matrix_act⟨n⟩(real_add, real_mul, «radialLower», x, j) - "+
					"(λj:num. «radialWeights»(j) * matrix_act⟨n⟩(real_add, real_mul, «radialLower», x, j))(0)",
				By(
					finiteOthers,
					At(
						real_sum.Delete.Inst[Nat](),
						rows,
						a.TermAs[Fun[Nat, Real]](
							"λj:num. «radialWeights»(j) * matrix_act⟨n⟩(real_add, real_mul, «radialLower», x, j)"),
						zero)))
			chartWithout := a.Have(
				"likewise for the weighted sum of x",
				"Σ_{j∈delete({j:num | j < n}, 0)} m(j) * x(j) = Σ_{j<n} m(j) * x(j) - (λj:num. m(j) * x(j))(0)",
				By(
					finiteOthers,
					At(real_sum.Delete.Inst[Nat](), rows, a.TermAs[Fun[Nat, Real]]("λj:num. m(j) * x(j)"), zero)))
			weightsWithout := a.Have(
				"and for the total weight",
				"sum(delete({j:num | j < n}, 0), m) = sum({j:num | j < n}, m) - m(0)",
				By(finiteOthers, At(real_sum.Delete.Inst[Nat](), rows, m, zero)))
			lowerAtZero := a.Have(
				"the lower image keeps x(0)",
				"matrix_act⟨n⟩(real_add, real_mul, «radialLower», x, 0) = x(0)",
				By(lower, upper, positive))
			scaledWithout := a.Have(
				"so x(0) times the weight off 0 is x(0) times the total weight less m(0)",
				"x(0) * sum(delete({j:num | j < n}, 0), m) = x(0) * (sum({j:num | j < n}, m) - m(0))",
				By(weightsWithout))
			radial := a.Have(
				"so the weighted sum of the lower image is the weighted sum of x",
				"Σ_{j<n} «radialWeights»(j) * matrix_act⟨n⟩(real_add, real_mul, «radialLower», x, j) = "+
					"Σ_{j<n} m(j) * x(j)",
				ByArith(
					Normalized,
					scaledWithout,
					chartWithout,
					factored,
					weightedWithout,
					othersSum,
					separated,
					lowerAtZero))
			image := a.Have(
				"coordinate by coordinate the image is the radial coordinate followed by the differences",
				"«plusShift»(«radialOrigin», "+
					"    matrix_act⟨n⟩(real_add, "+
					"        real_mul, "+
					"        «radialUpper», "+
					"        matrix_act⟨n⟩(real_add, real_mul, «radialLower», x))) = "+
					"«radialCoordinates»",
				Funext(),
				Derive(func(c *Argument) {
					c.FixAs[Nat]("i")
					c.Cases(c.Term("i < n"))
					c.When(
						"below n",
						func(d *Argument, iBelow Fact) {
							d.Cases(d.Term("i = 0"))
							d.When(
								"coordinate 0 is b plus the weighted sum of x",
								func(e *Argument, iZero Fact) {
									e.Show(
										"by the upper action and the radial sum",
										ByArith(Normalized, lower, upper, iBelow, positive, iZero, radial, vec_space.VecAddDef))
								})
							d.Otherwise(
								"any other coordinate below n is x(i) − x(0)",
								func(e *Argument, iNonzero Fact) {
									e.Show(
										"by the two actions",
										ByArith(Normalized, iNonzero, lower, upper, iBelow, positive, radial, vec_space.VecAddDef))
								})
						})
					c.Otherwise(
						"beyond n",
						func(d *Argument, iBeyond Fact) {
							d.Cases(d.Term("i = 0"))
							d.When(
								"0 is not beyond n, so this case is void",
								func(e *Argument, iZero Fact) {
									e.Show(
										"as 0 < n",
										ByArith(Normalized, iBeyond, lower, upper, positive, iZero, radial, vec_space.VecAddDef))
								})
							d.Otherwise(
								"both sides vanish",
								func(e *Argument, iNonzero Fact) {
									e.Show(
										"the actions and the shift are 0 beyond n",
										ByArith(Normalized, iBeyond, iNonzero, lower, upper, positive, radial, vec_space.VecAddDef))
								})
						})
				}))
			a.Show(
				"the shift is a vector and the image is the radial coordinates",
				By(image, origin))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			k *Expr[Nat],
			m *Arrow[Nat, Real],
			b *Expr[Real],
			g, h *Arrow[Fun[Nat, Real], Complex],
			weightPositive, gIntegrable, hIntegrable Fact,
		) {
			type point = Fun[Nat, Real]
			size := a.TermAs[Nat]("suc(k)")
			upperMatrix := a.TermAs[Fun2[Nat, Nat, Real]]("«radialUpperSuc»")
			lowerMatrix := a.TermAs[Fun2[Nat, Nat, Real]]("«radialLowerSuc»")
			origin := a.TermAs[point]("«radialOrigin»")
			signs := a.TermAs[point]("λi:num. COND(i = 0, &1, -&1)")
			zeroVector := a.TermAs[point]("λi:num. &0")
			split := a.TermAs[Fun[point, Complex]]("«radialProductSplit»")
			pulled := a.TermAs[Fun[point, Complex]](
				"λx:(num → real). " +
					"    «radialProductSplit»( " +
					"        «plusShift»(«radialOrigin», matrix_act⟨suc(k)⟩(real_add, real_mul, «radialUpperSuc», x)))")
			sizes := a.Have(
				"1 + k is suc(k), which is positive",
				"1 + k = suc(k) ∧ 0 < suc(k)",
				ByArith(Normalized))
			splitOnePlusK := a.Have(
				"on ℝ^{1+k} the integrand g(x(0))·h(x(1), …, x(k)) is integrable with integral ∫g·∫h",
				"complex_integrable({x:num → real | vec⟨1 + k⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(1 + k)), "+
					"    product_lebesgue(1 + k), "+
					"    λx:(num → real). g(λi:num. COND(i < 1, x(i), &0)) * h(λi:num. x(1 + i))) ∧ "+
					"complex_measure_integral({x:num → real | vec⟨1 + k⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(1 + k)), "+
					"    product_lebesgue(1 + k), "+
					"    λx:(num → real). g(λi:num. COND(i < 1, x(i), &0)) * h(λi:num. x(1 + i))) = "+
					"complex_measure_integral({x:num → real | vec⟨1⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(1)), "+
					"    product_lebesgue(1), "+
					"    g) * "+
					"complex_measure_integral({x:num → real | vec⟨k⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(k)), "+
					"    product_lebesgue(k), "+
					"    h)",
				By(
					gIntegrable,
					hIntegrable,
					At(product_coordinates.ProductLebesgueSplit, a.TermAs[Nat]("1"), k, g, h)))
			productSplit := a.Have(
				"that is, on ℝ^{k+1}",
				"complex_integrable({x:num → real | vec⟨suc(k)⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(suc(k))), "+
					"    product_lebesgue(suc(k)), "+
					"    «radialProductSplit») ∧ "+
					"complex_measure_integral({x:num → real | vec⟨suc(k)⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(suc(k))), "+
					"    product_lebesgue(suc(k)), "+
					"    «radialProductSplit») = "+
					"complex_measure_integral({x:num → real | vec⟨1⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(1)), "+
					"    product_lebesgue(1), "+
					"    g) * "+
					"complex_measure_integral({x:num → real | vec⟨k⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(k)), "+
					"    product_lebesgue(k), "+
					"    h)",
				By(sizes, splitOnePlusK))
			upperDeterminant := a.Have(
				"the upper matrix is real with determinant the total weight",
				"matrix_over(real_ring, suc(k), «radialUpperSuc») ∧ "+
					"determinant(real_ring, suc(k), «radialUpperSuc») = sum({j:num | j < suc(k)}, m)",
				By(sizes, At(FirstRowMatrixDeterminant, size, a.TermAs[point]("«radialWeightsSuc»"))))
			lowerDeterminant := a.Have(
				"the lower matrix is real with determinant 1",
				"matrix_over(real_ring, suc(k), «radialLowerSuc») ∧ "+
					"determinant(real_ring, suc(k), «radialLowerSuc») = &1",
				By(sizes, At(FirstRowMatrixDeterminant, size, signs)))
			shifts := a.Have(
				"the origin shift and the zero shift are vectors of ℝ^{k+1}",
				"vec⟨suc(k)⟩(&0, «radialOrigin») ∧ vec⟨suc(k)⟩(&0, λi:num. &0)",
				By(sizes, vec_space.VecDef, At(radialAffineCoordinates, size, m, zeroVector, b)))
			upperUnimodular := a.Have(
				"the total weight is a nonzero determinant of absolute value the weight",
				"determinant(real_ring, suc(k), «radialUpperSuc») ≠ &0 ∧ "+
					"|determinant(real_ring, suc(k), «radialUpperSuc»)| = sum({j:num | j < suc(k)}, m)",
				ByArith(Normalized, weightPositive, upperDeterminant, real_sgn_abs.AbsFixedIffNonneg))
			lowerUnimodular := a.Have(
				"the lower determinant 1 is nonzero of absolute value 1",
				"determinant(real_ring, suc(k), «radialLowerSuc») ≠ &0 ∧ "+
					"|determinant(real_ring, suc(k), «radialLowerSuc»)| = &1",
				ByArith(Normalized, lowerDeterminant, real_sgn_abs.AbsOfOne))
			upperChange := a.Have(
				"pulling the split integrand back by the upper affine map divides its integral by the total weight",
				"complex_integrable({x:num → real | vec⟨suc(k)⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(suc(k))), "+
					"    product_lebesgue(suc(k)), "+
					"    λx:(num → real). "+
					"        «radialProductSplit»(«plusShift»(«radialOrigin», "+
					"                matrix_act⟨suc(k)⟩(real_add, real_mul, «radialUpperSuc», x)))) ∧ "+
					"&sum({j:num | j < suc(k)}, m) * "+
					"complex_measure_integral({x:num → real | vec⟨suc(k)⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(suc(k))), "+
					"    product_lebesgue(suc(k)), "+
					"    λx:(num → real). "+
					"        «radialProductSplit»(«plusShift»(«radialOrigin», "+
					"                matrix_act⟨suc(k)⟩(real_add, real_mul, «radialUpperSuc», x)))) = "+
					"complex_measure_integral({x:num → real | vec⟨suc(k)⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(suc(k))), "+
					"    product_lebesgue(suc(k)), "+
					"    «radialProductSplit»)",
				By(
					upperUnimodular,
					upperDeterminant,
					shifts,
					productSplit,
					At(linear_change.ComplexLinearChange, size, upperMatrix, origin, split)))
			lowerChange := a.Have(
				"pulling back further by the lower matrix keeps the integral",
				"complex_integrable({x:num → real | vec⟨suc(k)⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(suc(k))), "+
					"    product_lebesgue(suc(k)), "+
					"    λx:(num → real). "+
					"        (λx:(num → real). "+
					"            «radialProductSplit»(«plusShift»(«radialOrigin», "+
					"                    matrix_act⟨suc(k)⟩(real_add, real_mul, «radialUpperSuc», x))))(«plusShift»( "+
					"                λi:num. &0, matrix_act⟨suc(k)⟩(real_add, real_mul, «radialLowerSuc», x)))) ∧ "+
					"&1 * "+
					"complex_measure_integral({x:num → real | vec⟨suc(k)⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(suc(k))), "+
					"    product_lebesgue(suc(k)), "+
					"    λx:(num → real). "+
					"        (λx:(num → real). "+
					"            «radialProductSplit»(«plusShift»(«radialOrigin», "+
					"                    matrix_act⟨suc(k)⟩(real_add, real_mul, «radialUpperSuc», x))))(«plusShift»( "+
					"                λi:num. &0, matrix_act⟨suc(k)⟩(real_add, real_mul, «radialLowerSuc», x)))) = "+
					"complex_measure_integral({x:num → real | vec⟨suc(k)⟩(&0, x)}, "+
					"    borel_sets(euclidean_topology(suc(k))), "+
					"    product_lebesgue(suc(k)), "+
					"    λx:(num → real). "+
					"        «radialProductSplit»(«plusShift»(«radialOrigin», "+
					"                matrix_act⟨suc(k)⟩(real_add, real_mul, «radialUpperSuc», x))))",
				By(
					lowerUnimodular,
					lowerDeterminant,
					shifts,
					productSplit,
					upperChange,
					At(linear_change.ComplexLinearChange, size, lowerMatrix, zeroVector, pulled)))
			pulledBack := a.Have(
				"the doubly pulled-back integrand is g at the radial coordinate times h at the transverse ones",
				"(λx:(num → real). "+
					"    (λx:(num → real). "+
					"        «radialProductSplit»(«plusShift»(«radialOrigin», "+
					"                matrix_act⟨suc(k)⟩(real_add, real_mul, «radialUpperSuc», x))))(«plusShift»( "+
					"            λi:num. &0, matrix_act⟨suc(k)⟩(real_add, real_mul, «radialLowerSuc», x)))) = "+
					"«radialProductPull»",
				Funext(),
				Derive(func(c *Argument) {
					x := c.FixAs[point]("x")
					unshifted := c.Have(
						"the zero shift changes nothing",
						"«plusShift»(λi:num. &0, matrix_act⟨suc(k)⟩(real_add, real_mul, «radialLowerSuc», x)) = "+
							"matrix_act⟨suc(k)⟩(real_add, real_mul, «radialLowerSuc», x)",
						Funext(),
						c.ForEach(func(i *Expr[Nat]) Action { return ByArith(Normalized, vec_space.VecAddDef) }))
					coordinates := c.Have(
						"the affine image of x is its radial coordinate followed by the differences",
						"«plusShift»(«radialOrigin», "+
							"    matrix_act⟨suc(k)⟩(real_add, "+
							"        real_mul, "+
							"        «radialUpperSuc», "+
							"        «plusShift»(λi:num. &0, "+
							"            matrix_act⟨suc(k)⟩(real_add, real_mul, «radialLowerSuc», x)))) = "+
							"λi:num. COND(i < suc(k), COND(i = 0, b + Σ_{j<suc(k)} m(j) * x(j), x(i) - x(0)), &0)",
						By(unshifted, sizes, At(radialAffineCoordinates, size, m, x, b)))
					radialPart := c.Have(
						"its first coordinate alone is the radial coordinate",
						"(λi:num. "+
							"    COND(i < 1, "+
							"        COND(i < suc(k), COND(i = 0, b + Σ_{j<suc(k)} m(j) * x(j), x(i) - x(0)), &0), "+
							"        &0)) = "+
							"λi:num. COND(i = 0, b + Σ_{j<suc(k)} m(j) * x(j), &0)",
						Funext(),
						Derive(func(d *Argument) {
							d.FixAs[Nat]("i")
							d.Cases(d.Term("i = 0"))
							d.When(
								"at 0 it is kept",
								func(e *Argument, iZero Fact) {
									sizePositive := e.Have(
										"suc(k) is positive",
										"0 < suc(k)",
										ByArith())
									e.Show(
										"as 0 < 1 and 0 < suc(k)",
										ByArith(Normalized, sizePositive, iZero))
								})
							d.Otherwise(
								"elsewhere it is cut",
								func(e *Argument, iNonzero Fact) {
									notFirst := e.Have(
										"i is not below 1",
										"¬(i < 1)",
										ByArith(iNonzero))
									e.Show(
										"so both sides are 0",
										By(notFirst, iNonzero))
								})
						}))
					transversePart := c.Have(
						"its remaining coordinates are the transverse ones",
						"(λi:num. "+
							"    COND(1 + i < suc(k), COND(1 + i = 0, b + Σ_{j<suc(k)} m(j) * x(j), x(1 + i) - x(0)), &0)) = "+
							"λi:num. «transverseProject»(x, i)",
						Funext(),
						Derive(func(d *Argument) {
							d.FixAs[Nat]("i")
							shifted := d.Have(
								"1 + i is suc(i), which is not 0",
								"1 + i = suc(i) ∧ 1 + i ≠ 0",
								ByArith(Normalized))
							d.Cases(d.Term("i < k"))
							d.When(
								"for i below k",
								func(e *Argument, iBelow Fact) {
									inside := e.Have(
										"1 + i is below suc(k)",
										"1 + i < suc(k)",
										ByArith(Normalized, iBelow))
									e.Show(
										"both sides are x(i + 1) − x(0)",
										By(iBelow, inside, shifted))
								})
							d.Otherwise(
								"for i beyond k",
								func(e *Argument, iBeyond Fact) {
									outside := e.Have(
										"1 + i is not below suc(k)",
										"¬(1 + i < suc(k))",
										ByArith(Normalized, iBeyond))
									e.Show(
										"both sides are 0",
										By(iBeyond, outside, shifted))
								})
						}))
					c.Show(
						"so the split integrand there is g at the radial coordinate times h at the transverse ones",
						By(Normalized, unshifted, coordinates, radialPart, transversePart))
				}))
			a.Show(
				"so the integral of the product, times the total weight, is ∫g·∫h",
				ByArith(Normalized, pulledBack, productSplit, upperChange, lowerChange))
		})
	}),
})}
