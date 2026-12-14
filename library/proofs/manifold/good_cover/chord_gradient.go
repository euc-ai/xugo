package good_cover

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_derivative"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// PackedGradientJacobianKernel — the packed gradient map has trivial Jacobian
// kernel when the Hessian in the last variables is positive definite. The
// identity rows force the first block to vanish and the Hessian then forces
// the last block to vanish.
var PackedGradientJacobianKernel = packedGradientJacobianKernelThm{family.Add(registry.ProofEntry{
	Name: "PackedGradientJacobianKernel",
	Key:  "prop_32ffee78d962d3bb",
	Build: family.Sections(Statement{
		Binders: "∀m n:num. ∀a b v:(num → real). ∀F:((num → real) → real). ∀H:(num → num → real).",
		Hypotheses: []string{
			"∀i j:num. " +
				"    i < n ∧ j < n ⇒ " +
				"    partial_derivative(partial_derivative(«last-variable slice»(m, n, F, a), i), j, b) = H(i, j)",
			"∀u:(num → real). vec⟨n⟩(u) ∧ u ≠ vec_zero ⇒ &0 < ⟪u, matrix_act⟨n⟩(H, u)⟫_n",
			"vec⟨m + n⟩(v)",
			"matrix_act⟨m + n⟩(«packed Jacobian»(m, n, F, «join vectors»(m, n, a, b)), v) = vec_zero",
		},
		Conclusion: "v = vec_zero",
		Abbrev: Abbrev{
			{Name: "join vectors", Text: "λm n:num. λx y:(num → real). λi:num. " +
				"    COND(i < m, x(i), COND(i < m + n, y(i - m), &0))"},
			{Name: "first vector block", Text: "λm:num. λx:(num → real). λi:num. COND(i < m, x(i), &0)"},
			{Name: "coordinate block", Text: "λk m:num. λw:(num → real). λi:num. COND(i < m, w(k + i), &0)"},
			{Name: "last partial vector", Text: "λm n:num. " +
				"λF:((num → real) → real). " +
				"λw:(num → real). " +
				"λi:num. " +
				"    COND(i < n, partial_derivative(F, m + i, w), &0)"},
			{Name: "gradient chart map", Text: "λm n:num. λF:((num → real) → real). λw:(num → real). " +
				"    «join vectors»(m, n, «first vector block»(m, w), «last partial vector»(m, n, F, w))"},
			{Name: "last-variable slice", Text: "λm n:num. λF:((num → real) → real). λx z:(num → real). " +
				"    F(«join vectors»(m, n, x, z))"},
			{Name: "packed Jacobian", Text: "λm n:num. λF:((num → real) → real). λw:(num → real). " +
				"    vec_jacobian_matrix⟨m + n, m + n⟩(«gradient chart map»(m, n, F), w)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			joinDisplacement := ctx.Lemma(Statement{
				Binders:    "∀m n j:num. ∀u v:(num → real). ∀t:real.",
				Hypotheses: []string{"j < n"},
				Conclusion: "«join vectors»(m, n, u, v + t • basis_vector(j)) = " +
					"«join vectors»(m, n, u, v) + t • basis_vector(m + j)",
			}, func(a *Argument, m, n, j *Expr[Nat], u, v *Arrow[Nat, Real], t *Expr[Real], index Fact) {
				a.Show(
					"a last-block coordinate displacement survives the join",
					Funext(),
					Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef), Fwd(vec_space.BasisVectorDef)),
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						b.Cases(b.Term("i < m"))
						b.When(
							"the first block is unaffected by the displacement",
							func(c *Argument, before Fact) {
								unequal := c.Have(
									"i is distinct from the displaced coordinate",
									"i ≠ m + j",
									ByArith(before))
								c.Show(
									"both sides read u at i",
									ByArith(before, unequal))
							})
						b.Otherwise(
							"the index is at or beyond the last block",
							func(c *Argument, afterFirst Fact) {
								c.Cases(c.Term("i < m + n"))
								c.When(
									"the index lies in the last block",
									func(d *Argument, inside Fact) {
										d.Cases(d.Term("i = m + j"))
										d.When(
											"the index is the displaced coordinate",
											func(e *Argument, same Fact) {
												shift := e.Have(
													"i unshifts to j",
													"i - m = j",
													ByArith(afterFirst, same))
												e.Show(
													"both sides add t at this coordinate",
													ByArith(afterFirst, inside, same, shift))
											})
										d.Otherwise(
											"the index is a different last-block coordinate",
											func(e *Argument, distinct Fact) {
												shift := e.Have(
													"i does not unshift to j",
													"i - m ≠ j",
													ByArith(afterFirst, distinct))
												e.Show(
													"both sides leave this coordinate fixed",
													ByArith(afterFirst, inside, distinct, shift))
											})
									})
								c.Otherwise(
									"the index lies beyond both blocks",
									func(d *Argument, past Fact) {
										unequal := d.Have(
											"the displaced coordinate is inside the last block",
											"i ≠ m + j",
											ByArith(index, past))
										d.Show(
											"both sides vanish",
											ByArith(afterFirst, past, unequal))
									})
							})
					}))
			})
			slicePartial := ctx.Lemma(Statement{
				Binders:    "∀m n j:num. ∀u v:(num → real). ∀F:((num → real) → real).",
				Hypotheses: []string{"j < n"},
				Conclusion: "partial_derivative(«last-variable slice»(m, n, F, u), j, v) = " +
					"partial_derivative(F, m + j, «join vectors»(m, n, u, v))",
			}, func(
				a *Argument,
				m, n, j *Expr[Nat],
				u, v *Arrow[Nat, Real],
				F *Arrow[Fun[Nat, Real], Real],
				index Fact,
			) {
				line := a.Have(
					"the two coordinate lines give the same scalar function",
					"(λt:real. F(«join vectors»(m, n, u, v + t • basis_vector(j)))) = "+
						"λt:real. F(«join vectors»(m, n, u, v) + t • basis_vector(m + j))",
					Funext(),
					Derive(func(b *Argument) {
						t := b.FixAs[Real]("t")
						b.Show(
							"joining takes a displacement along j to one along m + j",
							By(index, At(joinDisplacement, m, n, j, u, v, t)))
					}))
				a.Show(
					"equal real functions along the lines have the same derivative",
					Simp(Fwd(vec_smooth.PartialDerivativeDef), Fwd(vec_derivative.PartialDerivativeAtDef)),
					line.Rw(),
					Basic())
			})
			splitSum := ctx.Lemma(
				"∀m:num. ∀f:(num → real). ∀n:num. Σ_{i<m + n} f(i) = Σ_{i<m} f(i) + Σ_{i<n} f(m + i)",
				func(a *Argument, m *Expr[Nat], f *Arrow[Nat, Real], n *Expr[Nat]) {
					a.Induct(n)
					a.Base(
						"an empty last block contributes zero",
						Simp(Fwd(nat_arith.AddZero), Fwd(real_sum.BelowClauses)),
						ByArith())
					a.Step(
						"the full sum and the last-block sum gain the same term",
						func(b *Argument, shorter Fact) {
							b.Show(
								"apply the sum recursion to both blocks ending at the new index",
								Simp(Fwd(nat_arith.AddSuc), Fwd(real_sum.BelowClauses)),
								ByArith(shorter))
						})
				})
			rowFormula := ctx.Lemma(
				"∀d:num. ∀A:(num → num → real). ∀v:(num → real). ∀i:num. "+
					"    matrix_act⟨d⟩(A, v, i) = Σ_{j<d} A(i, j) * v(j)",
				func(a *Argument, d *Expr[Nat], A *Arrow2[Nat, Nat, Real], v *Arrow[Nat, Real], i *Expr[Nat]) {
					a.Show(
						"matrix action pairs the row with the vector",
						Simp(Fwd(matrix.MatrixActDef), Rev(real_sum.RealSumDef), Fwd(dot.DotDef)),
						Basic())
				})
			blockKernel := ctx.Lemma(Statement{
				Binders: "∀m n:num. ∀A H:(num → num → real). ∀v:(num → real).",
				Hypotheses: []string{
					"∀i j:num. i < m ∧ j < m + n ⇒ A(i, j) = COND(j = i, &1, &0)",
					"∀i j:num. i < n ∧ j < n ⇒ A(m + i, m + j) = H(i, j)",
					"∀u:(num → real). vec⟨n⟩(u) ∧ u ≠ vec_zero ⇒ &0 < ⟪u, matrix_act⟨n⟩(H, u)⟫_n",
					"vec⟨m + n⟩(v)",
					"matrix_act⟨m + n⟩(A, v) = vec_zero",
				},
				Conclusion: "v = vec_zero",
			}, func(a *Argument, m, n *Expr[Nat], A, H *Arrow2[Nat, Nat, Real], blocks Fact) {
				blockFacts := a.Conjuncts(
					blocks,
					"the first rows are identity rows",
					"the last square block is H",
					"H is positive definite")
				v := a.FixAs[Fun[Nat, Real]]("v")
				kernel := a.Assume()
				kernelFacts := a.Conjuncts(
					kernel,
					"v vanishes past both blocks",
					"A annihilates v")
				d := a.TermAs[Nat]("m + n")
				tail := a.TermAs[Fun[Nat, Real]]("«coordinate block»(m, n, v)")
				fullIndices := a.TermAs[Set[Nat]]("{j:num | j < m + n}")
				firstIndices := a.TermAs[Set[Nat]]("{j:num | j < m}")
				lastIndices := a.TermAs[Set[Nat]]("{j:num | j < n}")
				zero := a.TermAs[Real]("&0")
				rowSums := a.Have(
					"every row pairs with v to give zero",
					"∀i:num. Σ_{j<m + n} A(i, j) * v(j) = &0",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						b.Show(
							"expand the vanishing matrix action in row i",
							By(kernelFacts[1], vec_space.VecZeroDef.Inst[Real]().At(zero, i), At(rowFormula, d, A, v, i)))
					}))
				firstZero := a.Have(
					"the identity rows force the first block of v to vanish",
					"∀i:num. i < m ⇒ v(i) = &0",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						row := b.Assume()
						deltaTerms := b.Have(
							"row i retains only its diagonal term",
							"∀j:num. j < m + n ⇒ A(i, j) * v(j) = COND(j = i, v(i), &0)",
							Derive(func(c *Argument) {
								j := c.FixAs[Nat]("j")
								column := c.Assume()
								entry := blockFacts[0].At(i, j)
								c.Cases(c.Term("j = i"))
								c.When(
									"the diagonal entry is one",
									func(e *Argument, diagonal Fact) {
										e.Show(
											"the summand is v(i)",
											ByArith(entry, row, column, diagonal))
									})
								c.Otherwise(
									"each off-diagonal entry is zero",
									func(e *Argument, offDiagonal Fact) {
										e.Show(
											"the summand vanishes",
											ByArith(entry, row, column, offDiagonal))
									})
							}))
						deltaSum := b.Have(
							"the sum in row i is a single-coordinate sum",
							"Σ_{j<m + n} A(i, j) * v(j) = Σ_{j<m + n} COND(j = i, v(i), &0)",
							By(
								deltaTerms,
								real_sum.Congruence.Inst[Nat]().At(
									fullIndices,
									b.TermAs[Fun[Nat, Real]]("λj:num. A(i, j) * v(j)"),
									b.TermAs[Fun[Nat, Real]]("λj:num. COND(j = i, v(i), &0)"))))
						inBounds := b.Have(
							"the row index is a full vector index",
							"i < m + n",
							ByArith(row))
						inSet := b.Have(
							"the diagonal index occurs in the sum",
							"i ∈ {j:num | j < m + n}",
							BySets(inBounds))
						b.Show(
							"the zero row sum equals v(i)",
							By(
								deltaSum,
								inSet,
								rowSums.At(i),
								real_sum.Delta.Inst[Nat]().At(b.TermAs[Real]("v(i)"), fullIndices, i)))
					}))
				lastAction := a.Have(
					"H annihilates every coordinate of the last block",
					"∀i:num. i < n ⇒ matrix_act⟨n⟩(H, «coordinate block»(m, n, v), i) = &0",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						row := b.Assume()
						firstTerms := b.Have(
							"the first-block terms are zero even in a last-block row",
							"∀j:num. j < m ⇒ A(m + i, j) * v(j) = &0",
							Derive(func(c *Argument) {
								j := c.FixAs[Nat]("j")
								column := c.Assume()
								c.Show(
									"multiply the matrix entry by a zero coordinate",
									ByArith(firstZero.At(j), column))
							}))
						firstSum := b.Have(
							"the first-block contribution is zero",
							"Σ_{j<m} A(m + i, j) * v(j) = &0",
							By(
								firstTerms,
								real_sum.EqZero.Inst[Nat]().At(
									firstIndices, b.TermAs[Fun[Nat, Real]]("λj:num. A(m + i, j) * v(j)"))))
						lastTerms := b.Have(
							"the remaining terms are those of the row of H on the last block",
							"∀j:num. j < n ⇒ A(m + i, m + j) * v(m + j) = H(i, j) * «coordinate block»(m, n, v, j)",
							Derive(func(c *Argument) {
								j := c.FixAs[Nat]("j")
								column := c.Assume()
								c.Show(
									"read the matrix and vector entries in their last blocks",
									ByArith(row, column, blockFacts[1].At(i, j)))
							}))
						lastSum := b.Have(
							"the sum over last-block columns is the corresponding sum for H",
							"Σ_{j<n} A(m + i, m + j) * v(m + j) = Σ_{j<n} H(i, j) * «coordinate block»(m, n, v, j)",
							By(
								lastTerms,
								real_sum.Congruence.Inst[Nat]().At(
									lastIndices,
									b.TermAs[Fun[Nat, Real]]("λj:num. A(m + i, m + j) * v(m + j)"),
									b.TermAs[Fun[Nat, Real]]("λj:num. H(i, j) * «coordinate block»(m, n, v, j)"))))
						b.Show(
							"split the zero row sum and retain the contribution from H",
							ByArith(
								rowSums.At(b.TermAs[Nat]("m + i")),
								firstSum,
								lastSum,
								At(splitSum, m, b.TermAs[Fun[Nat, Real]]("λj:num. A(m + i, j) * v(j)"), n),
								At(rowFormula, n, H, tail, i)))
					}))
				tailTerms := a.Have(
					"every term in the quadratic form of the last block is zero",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i < n"},
						Conclusion: "«coordinate block»(m, n, v, i) * matrix_act⟨n⟩(H, «coordinate block»(m, n, v), i) = " +
							"&0",
					},
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						within := b.Assume()
						b.Show(
							"the matrix-action factor is zero",
							ByArith(lastAction.At(i), within))
					}))
				quadraticZero := a.Have(
					"the quadratic form of the last block is zero",
					"⟪«coordinate block»(m, n, v), matrix_act⟨n⟩(H, «coordinate block»(m, n, v))⟫_n = &0",
					Simp(Fwd(dot.DotDef), Rev(real_sum.RealSumDef)),
					By(
						tailTerms,
						real_sum.EqZero.Inst[Nat]().At(
							lastIndices,
							a.TermAs[Fun[Nat, Real]](
								"λi:num. «coordinate block»(m, n, v, i) * matrix_act⟨n⟩(H, «coordinate block»(m, n, v), i)"))))
				tailVector := a.Have(
					"the clipped last block is an n-vector",
					"vec⟨n⟩(«coordinate block»(m, n, v))",
					Simp(Fwd(vec_space.VecDef)),
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						past := b.Assume()
						b.Show(
							"clipping sets the coordinates from n onward to zero",
							ByArith(past))
					}))
				lastZero := a.Have(
					"positive definiteness forces the last block to vanish",
					"«coordinate block»(m, n, v) = vec_zero",
					Derive(func(b *Argument) {
						nonzero := b.SupposeNot()
						positive := b.Have(
							"a nonzero last block would have positive quadratic form",
							"&0 < ⟪«coordinate block»(m, n, v), matrix_act⟨n⟩(H, «coordinate block»(m, n, v))⟫_n",
							By(tailVector, nonzero, blockFacts[2].At(tail)))
						b.Show(
							"positivity contradicts the computed value of zero",
							ByArith(quadraticZero, positive))
					}))
				a.Show(
					"v is zero in each block and in the padding",
					Funext(),
					Simp(Fwd(vec_space.VecZeroDef)),
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						b.Cases(b.Term("i < m"))
						b.When(
							"the index is in the first block",
							func(c *Argument, first Fact) {
								c.Show(
									"the identity rows give v(i) = 0",
									By(first, firstZero.At(i)))
							})
						b.Otherwise(
							"the index is at or beyond the last block",
							func(c *Argument, afterFirst Fact) {
								c.Cases(c.Term("i < m + n"))
								c.When(
									"the index is in the last block",
									func(e *Argument, within Fact) {
										shift := e.Have(
											"subtracting m gives the corresponding last-block index",
											"i - m < n ∧ m + (i - m) = i",
											ByArith(afterFirst, within))
										lastCoordinate := e.Have(
											"the clipped block vanishes at i - m",
											"«coordinate block»(m, n, v, i - m) = &0",
											By(Normalized, lastZero, vec_space.VecZeroDef.Inst[Real]().At(zero, e.TermAs[Nat]("i - m"))))
										e.Show(
											"this clipped coordinate is v(i)",
											ByArith(shift, lastCoordinate))
									})
								c.Otherwise(
									"the index is outside the joined vector",
									func(e *Argument, outside Fact) {
										e.Show(
											"the padding of v is zero",
											ByArith(outside, e.Unfolded(kernelFacts[0], vec_space.VecDef).At(i)))
									})
							})
					}))
			})
			firstRows := ctx.Lemma(Statement{
				Binders:    "∀m n:num. ∀F:((num → real) → real). ∀w:(num → real). ∀i j:num.",
				Hypotheses: []string{"i < m", "j < m + n"},
				Conclusion: "«packed Jacobian»(m, n, F, w, i, j) = COND(j = i, &1, &0)",
			}, func(
				a *Argument,
				m, n *Expr[Nat],
				F *Arrow[Fun[Nat, Real], Real],
				w *Arrow[Nat, Real],
				i, j *Expr[Nat],
				indices Fact,
			) {
				within := a.Conjuncts(
					indices,
					"the row is in the first block",
					"the column is within the joined space")
				linear := a.Have(
					"the identity vector map is linear",
					"vec_linear(λz:(num → real). z)",
					By(vec_space.VecLinearDef))
				partial := a.Have(
					"the partial of the coordinate projection is the basis-vector coordinate",
					"partial_derivative(λz:(num → real). z(i), j, w) = basis_vector(j, i)",
					By(
						linear,
						vec_smooth.LinearCoordinatePartial.At(
							a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("λz:(num → real). z"), i, j, w),
						vec_smooth.PartialDerivativeValue.At(
							a.TermAs[Fun[Fun[Nat, Real], Real]]("λz:(num → real). z(i)"),
							j,
							w,
							a.TermAs[Real]("basis_vector(j, i)"))))
				a.Show(
					"the basis-vector coordinate is the identity matrix entry",
					Simp(Fwd(vec_smooth.JacobianMatrixDef)),
					ByArith(
						within[0],
						within[1],
						partial,
						vec_space.BasisVectorDef.Inst[Real]().At(a.TermAs[Real]("&0"), a.TermAs[Real]("&1"), j, i)))
			})
			lastRows := ctx.Lemma(Statement{
				Binders:    "∀m n:num. ∀F:((num → real) → real). ∀w:(num → real). ∀i j:num.",
				Hypotheses: []string{"i < n", "j < n"},
				Conclusion: "«packed Jacobian»(m, n, F, w, m + i, m + j) = " +
					"partial_derivative(partial_derivative(F, m + i), m + j, w)",
			}, func(
				a *Argument,
				m, n *Expr[Nat],
				F *Arrow[Fun[Nat, Real], Real],
				w *Arrow[Nat, Real],
				i, j *Expr[Nat],
				indices Fact,
			) {
				within := a.Conjuncts(
					indices,
					"the row index is within the last block",
					"the column index is within the last block")
				shift := a.Have(
					"the shifted row belongs to the last block and unshifts to i",
					"¬(m + i < m) ∧ m + i < m + n ∧ m + i - m = i",
					ByArith(within[0]))
				component := a.Have(
					"the shifted component is the corresponding first partial of F",
					"(λz:(num → real). «gradient chart map»(m, n, F, z, m + i)) = partial_derivative(F, m + i)",
					Funext(),
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Real]]("z")
						b.Show(
							"the join reads the partial at index m + i",
							By(Normalized, within[0], shift))
					}))
				a.Show(
					"the entry differentiates that component at index m + j",
					Simp(Fwd(vec_smooth.JacobianMatrixDef)),
					component.Rw(),
					ByArith(within[0], within[1]))
			})
			sliceSecondPartial := ctx.Lemma(Statement{
				Binders:    "∀m n i j:num. ∀x y:(num → real). ∀F:((num → real) → real).",
				Hypotheses: []string{"i < n", "j < n"},
				Conclusion: "partial_derivative(partial_derivative(F, m + i), " +
					"    m + j, " +
					"    «join vectors»(m, n, x, y)) = " +
					"partial_derivative(partial_derivative(«last-variable slice»(m, n, F, x), i), j, y)",
			}, func(
				a *Argument,
				m, n, i, j *Expr[Nat],
				x, y *Arrow[Nat, Real],
				F *Arrow[Fun[Nat, Real], Real],
				indices Fact,
			) {
				within := a.Conjuncts(
					indices,
					"the first partial is in the last block",
					"the second partial is in the last block")
				first := a.Have(
					"the slice's first partial is the slice of the shifted partial",
					"partial_derivative(«last-variable slice»(m, n, F, x), i) = "+
						"λz:(num → real). partial_derivative(F, m + i, «join vectors»(m, n, x, z))",
					Funext(),
					Derive(func(b *Argument) {
						z := b.FixAs[Fun[Nat, Real]]("z")
						b.Show(
							"the first coordinate line shifts by m",
							By(within[0], At(slicePartial, m, n, i, x, z, F)))
					}))
				a.Show(
					"apply the same line identity to the first partial",
					first.Rw(),
					By(
						within[1],
						At(
							slicePartial, m, n, j, x, y, a.TermAs[Fun[Fun[Nat, Real], Real]]("partial_derivative(F, m + i)"))))
			})
			return ctx.Theorem(headline, func(
				arg *Argument,
				m, n *Expr[Nat],
				a, b, v *Arrow[Nat, Real],
				F *Arrow[Fun[Nat, Real], Real],
				H *Arrow2[Nat, Nat, Real],
				given Fact,
			) {
				data := arg.Conjuncts(
					given,
					"H gives the second partials of the slice",
					"H is positive definite",
					"v is an m + n vector",
					"the packed Jacobian annihilates v")
				point := arg.TermAs[Fun[Nat, Real]]("«join vectors»(m, n, a, b)")
				jacobian := arg.TermAs[Fun2[Nat, Nat, Real]](
					"«packed Jacobian»(m, n, F, «join vectors»(m, n, a, b))")
				identityRows := arg.Have(
					"the first rows are identity rows",
					Statement{
						Binders:    "∀i j:num.",
						Hypotheses: []string{"i < m", "j < m + n"},
						Conclusion: "«packed Jacobian»(m, n, F, «join vectors»(m, n, a, b), i, j) = COND(j = i, &1, &0)",
					},
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						j := c.FixAs[Nat]("j")
						within := c.Assume()
						c.Show(
							"evaluate the first-row formula at the joined pair",
							By(within, At(firstRows, m, n, F, point, i, j)))
					}))
				hessianBlock := arg.Have(
					"the last square block is H",
					Statement{
						Binders:    "∀i j:num.",
						Hypotheses: []string{"i < n", "j < n"},
						Conclusion: "«packed Jacobian»(m, n, F, «join vectors»(m, n, a, b), m + i, m + j) = H(i, j)",
					},
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						j := c.FixAs[Nat]("j")
						within := c.Assume()
						second := c.Have(
							"the full second partial equals the corresponding entry of H",
							"partial_derivative(partial_derivative(F, m + i), m + j, «join vectors»(m, n, a, b)) = H(i, j)",
							By(within, data[0].At(i, j), At(sliceSecondPartial, m, n, i, j, a, b, F)))
						c.Show(
							"the last-block Jacobian entry is that full second partial",
							By(within, second, At(lastRows, m, n, F, point, i, j)))
					}))
				arg.Show(
					"the block kernel argument forces v to vanish",
					By(identityRows, hessianBlock, data[1], data[2], data[3], At(blockKernel, m, n, jacobian, H)))
			})
		}),
})}
