package vec_critical_point

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/integral_domain"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// ScalarSubmersionChart — a smooth scalar g whose j-th partial at a is
// nonzero is the last coordinate of a smooth chart near a. The chart H sets
// g(x) in the last slot and moves x(n) into slot j; its Jacobian at a has
// basis vectors for its first n rows and a last row nonzero at column j, so
// it acts onto and its determinant is nonzero, and the inverse function
// theorem inverts H near a by a smooth K.
var ScalarSubmersionChart = scalarSubmersionChartThm{family.Add(registry.ProofEntry{
	Name: "ScalarSubmersionChart",
	Key:  "prop_c8815351a5d9bf1c",
	Build: family.Sections(Statement{
		Binders: "∀n j:num. ∀U:set(num → real). ∀g:((num → real) → real). ∀a:(num → real).",
		Hypotheses: []string{
			"j < n + 1",
			"U ∈ euclidean_topology(n + 1)",
			"vec_smooth_on⟨n + 1⟩(U, g)",
			"a ∈ U",
			"partial_derivative(g, j, a) ≠ &0",
		},
		Conclusion: "∃V W:set(num → real). ∃H K:((num → real) → num → real). " +
			"    V ∈ euclidean_topology(n + 1) ∧ " +
			"    W ∈ euclidean_topology(n + 1) ∧ " +
			"    a ∈ V ∧ " +
			"    V ⊆ U ∧ " +
			"    vec_smooth_map_on⟨n + 1, n + 1⟩(W, K) ∧ " +
			"    (∀x:(num → real). x ∈ V ⇒ H(x) ∈ W ∧ K(H(x)) = x) ∧ " +
			"    (∀y:(num → real). y ∈ W ⇒ K(y) ∈ V ∧ g(K(y)) = y(n))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			chartOnto := chartMatrixSurjective(ctx)
			return ctx.Theorem(headline, func(
				arg *Argument,
				n, j *Expr[Nat],
				column Fact,
				U *Expr[Set[Fun[Nat, Real]]],
				open Fact,
				g *Arrow[Fun[Nat, Real], Real],
				smooth Fact,
				a *Arrow[Nat, Real],
				inU, pivot Fact,
			) {
				type point = Fun[Nat, Real]
				size := arg.TermAs[Nat]("n + 1")
				zero, one := arg.TermAs[Real]("&0"), arg.TermAs[Real]("&1")
				H, hDef := arg.LetAs[Fun2[point, Nat, Real]](
					"H", "λx:(num → real). λi:num. COND(i < n, x(COND(i = j, n, i)), COND(i = n, g(x), &0))")
				lastCoordinate := arg.Have(
					"H's last coordinate function is g",
					"(λx:(num → real). H(x, n)) = g",
					Funext(),
					arg.ForEach(func(x *Expr[point]) Action { return ByArith(hDef) }))
				lowerCoordinates := arg.Have(
					"below n, H's i-th coordinate function is x's coordinate at COND(i = j, n, i)",
					"∀i:num. i < n ⇒ (λx:(num → real). H(x, i)) = λx:(num → real). x(COND(i = j, n, i))",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						below := b.Assume()
						b.Show(
							"below n, H(x, i) takes its first branch",
							Funext(),
							b.ForEach(func(x *Expr[point]) Action { return ByArith(below, hDef) }))
					}))
				smoothH := arg.Have(
					"H is smooth on U, its coordinates being g and coordinates of x",
					"vec_smooth_map_on⟨n + 1, n + 1⟩(U, H)",
					Unfold(vec_smooth.SmoothMapOnDef),
					SplitConj(
						Case(
							"H(x) vanishes past n, where neither guard of H holds",
							Unfold(vec_space.VecDef),
							ByArith(hDef)),
						Case(
							"each coordinate function of H is smooth on U",
							Derive(func(b *Argument) {
								i := b.FixAs[Nat]("i")
								inside := b.Assume()
								b.Cases(b.Term("i = n"))
								b.When(
									"slot n holds g",
									func(c *Argument, last Fact) {
										c.Show(
											"g is smooth on U",
											By(lastCoordinate, last, smooth))
									})
								b.Otherwise(
									"below n, slot i holds a coordinate function",
									func(c *Argument, notLast Fact) {
										below := c.Have(
											"i is below n",
											"i < n",
											ByArith(notLast, inside))
										c.Show(
											"a coordinate function is smooth on the open set U",
											By(
												lowerCoordinates.At(i),
												below,
												open,
												euclidean_topology.OpenSubsetSpace.At(size, U),
												vec_smooth.SmoothCoordinate.At(size, U, c.TermAs[Nat]("COND(i = j, n, i)"))))
									})
							}))))
				J, jDef := arg.LetAs[Fun2[Nat, Nat, Real]]("J", "vec_jacobian_matrix⟨n + 1, n + 1⟩(H, a)")
				hMap := arg.VecFunAt[Real](size, size, "H")
				aVector := arg.VecAt[Real](size, "a")
				square := arg.Have(
					"J is a square matrix",
					"matrix⟨n + 1, n + 1⟩(J)",
					By(Normalized, jDef, vec_smooth.JacobianIsMatrix.At(hMap, aVector)))
				lastRow := arg.Have(
					"the last row of J reads g's partials, so it is nonzero at column j",
					"J(n, j) ≠ &0",
					Simp(Fwd(jDef), Fwd(vec_smooth.JacobianMatrixDef), Fwd(lastCoordinate)),
					ByArith(column, pivot))
				rows := arg.Have(
					"below n, row i of J is the basis vector at COND(i = j, n, i)",
					"∀i:num. i < n ⇒ J(i) = basis_vector(COND(i = j, n, i))",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						below := b.Assume()
						r, rDef := b.LetAs[Nat]("r", "COND(i = j, n, i)")
						b.Show(
							"J(i) and e_r agree entry by entry",
							Funext(),
							Derive(func(c *Argument) {
								k := c.FixAs[Nat]("k")
								c.Cases(c.Term("k < n + 1"))
								c.When(
									"inside the matrix, entry k is the k-th partial of x's coordinate at r",
									func(d *Argument, inside Fact) {
										d.Show(
											"which is e_r's entry at k",
											Simp(Fwd(jDef), Fwd(vec_smooth.JacobianMatrixDef)),
											GroupPremises(below, lowerCoordinates.At(i)).Rw(),
											ByArith(
												inside,
												below,
												rDef,
												coordinatePartial.At(r, k, a),
												// the partial reads e_k at r, the row e_r at k: both are 1 exactly where k = r
												vec_space.BasisVectorDef.At(zero, one, r, k),
												vec_space.BasisVectorDef.At(zero, one, k, r)))
									})
								c.Otherwise(
									"past the matrix both entries vanish",
									func(d *Argument, outside Fact) {
										d.Show(
											"r lies inside the matrix",
											Simp(Fwd(jDef), Fwd(vec_smooth.JacobianMatrixDef), Fwd(vec_space.BasisVectorDef)),
											ByArith(outside, below, rDef))
									})
							}))
					}))
				onto := arg.Have(
					"J acts onto the (n + 1)-vectors",
					"«onto»(n + 1, n + 1, J)",
					By(column, square, lastRow, rows, At(chartOnto, n, j, J)))
				Q, rightInverse := arg.UnpackAs[Fun2[Nat, Nat, Real]](
					GroupPremises(
						onto,
						matrix.SurjectiveMatrixRightInverse.Read(real_ring.CommRing).At(
							proof.InhabitMatFrom(J, square))),
					"Q")
				over := arg.Have(
					"J and its right inverse Q are square matrices over the reals",
					"matrix_over(real_ring, n + 1, J) ∧ matrix_over(real_ring, n + 1, Q)",
					Simp(Fwd(real_ring.RealRingDef), Fwd(matrix.MatrixOverDef)),
					By(square, rightInverse, set_basic.InUniv))
				nonzeroDet := arg.Have(
					"so det J, H's Jacobian determinant at a, is nonzero, J having a right inverse",
					"vec_jacobian_determinant⟨n + 1⟩(H, a) ≠ &0",
					Simp(Fwd(vec_smooth.JacobianDeterminantDef), Rev(jDef)),
					By(
						over,
						rightInverse,
						matrix.MatrixProductAgrees.Read(real_ring.CommRingOn).At(size, J, Q),
						determinant.RightInverseDeterminantNonzero.Read(
							integral_domain.FieldIntegralDomain.Read(real_field.FieldOn)).At(size, J, Q),
						real_field.RealFieldRing))
				// The inverse function theorem: H carries an open V ∋ a inside U
				// diffeomorphically onto an open W.
				V, W, near := arg.Unpack2As[Set[point], Set[point]](
					GroupPremises(
						open, smoothH, inU, nonzeroDet, vec_smooth.SmoothInverseFunction.At(U, hMap, aVector)),
					"V",
					"W")
				parts := arg.Conjuncts(
					arg.Unfolded(near, vec_smooth.DiffeomorphicMapDef),
					"V is open",
					"W is open",
					"V contains a",
					"V lies in U",
					"H is smooth on V",
					"H maps V into W",
					"H has a smooth inverse on W")
				vOpen, wOpen, aInV, vInU, into := parts[0], parts[1], parts[2], parts[3], parts[5]
				K, inverse := arg.UnpackAs[Fun2[point, Nat, Real]](parts[6], "K")
				halves := arg.Conjuncts(
					inverse,
					"K is smooth on W",
					"K maps W into V, and H ∘ K is the identity there",
					"K ∘ H is the identity on V")
				smoothK, rightInverse, leftInverse := halves[0], halves[1], halves[2]
				lastThroughK := arg.Have(
					"through K, g reads as the last coordinate",
					"∀y:(num → real). y ∈ W ⇒ K(y) ∈ V ∧ g(K(y)) = y(n)",
					Derive(func(b *Argument) {
						y := b.FixAs[point]("y")
						inW := b.Assume()
						b.Show(
							"H(K(y)) = y, whose last coordinate is g(K(y))",
							By(inW, rightInverse.At(y), lastCoordinate))
					}))
				arg.Take(V)
				arg.Take(W)
				arg.Take(H)
				arg.Take(K)
				arg.Show(
					"V and W are open, a ∈ V ⊆ U, and K is a smooth "+
						"inverse of H through which g is the last coordinate",
					By(vOpen, wOpen, aInV, vInU, smoothK, into, leftInverse, lastThroughK))
			})
		}),
})}

// chartMatrixSurjective — a square matrix whose first n rows are basis
// vectors, row i the basis vector at r(i) = COND(i = j, n, i), and whose last
// row is nonzero at column j, acts onto the (n + 1)-vectors. No first row
// reads coordinate j, so to reach y put y's entries where the first rows read
// them into a vector w that vanishes at j, y(i) at the coordinate row i reads
// and y(j) at n, which row j reads; then add the multiple d of e_j that makes
// the last row read y(n), which no other row sees.
func chartMatrixSurjective(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀n j:num. ∀P:(num → num → real). ∀y:(num → real).",
		Hypotheses: []string{
			"j < n + 1",
			"matrix⟨n + 1, n + 1⟩(P)",
			"P(n, j) ≠ &0",
			"∀i:num. i < n ⇒ P(i) = basis_vector(COND(i = j, n, i))",
			"vec⟨n + 1⟩(y)",
		},
		Conclusion: "∃v:(num → real). vec⟨n + 1⟩(v) ∧ matrix_act⟨n + 1⟩(P, v) = y",
	},
		func(
			a *Argument,
			n, j *Expr[Nat],
			P *Arrow2[Nat, Nat, Real],
			shape Fact,
			y *Arrow[Nat, Real],
			target Fact,
		) {
			type point = Fun[Nat, Real]
			parts := a.Conjuncts(
				shape,
				"j is a column of P",
				"P is a square matrix",
				"the last row of P is nonzero at column j",
				"the first n rows of P are basis vectors")
			column, square, pivot, rows := parts[0], parts[1], parts[2], parts[3]
			size := a.TermAs[Nat]("n + 1")
			zero, one := a.TermAs[Real]("&0"), a.TermAs[Real]("&1")
			w, wDef := a.LetAs[point](
				"w", "λk:num. COND(k < n + 1, COND(k = j, &0, COND(k = n, y(j), y(k))), &0)")
			d, dDef := a.LetAs[Real]("d", "(y(n) - matrix_act⟨n + 1⟩(P, w, n)) * real_inv(P(n, j))")
			v, vDef := a.LetAs[point]("v", "w + d • basis_vector(j)")
			wVector := a.Have(
				"w vanishes from n + 1 on",
				"vec⟨n + 1⟩(w)",
				Unfold(vec_space.VecDef),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					past := b.Assume()
					b.Show(
						"the guard k < n + 1 fails there",
						ByArith(Normalized, past, wDef))
				}))
			vVector := a.Have(
				"v is w plus a multiple of e_j, both (n + 1)-vectors",
				"vec⟨n + 1⟩(v)",
				By(
					vDef,
					column,
					wVector,
					vec_space.VecBasisVector.At(zero, one, size, j),
					At(vec_space.VecSmul.Read(real_ring.CommRing), size, d, a.TermAs[point]("basis_vector(j)")),
					At(vec_space.VecAdd.Read(real_ring.CommRing), size, w, a.TermAs[point]("d • basis_vector(j)"))))
			shift := a.Have(
				"adding d·e_j to w adds d times column j to P's action",
				"∀i:num. matrix_act⟨n + 1⟩(P, v, i) = matrix_act⟨n + 1⟩(P, w, i) + d * P(i, j)",
				Simp(Fwd(matrix.MatrixActDef)),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					row := b.VecAt[Real](size, "P(i)")
					basis := b.VecAt[Real](size, "basis_vector(j)")
					b.Show(
						"row i of P against e_j is its entry at j",
						By(
							vDef,
							column,
							dot.AddRight.Read(real_ring.CommRing).At(
								row, b.VecAt[Real](size, "w"), b.VecAt[Real](size, "d • basis_vector(j)")),
							dot.SmulRight.Read(real_ring.CommRing).At(d, row, basis),
							dot.Sym.Read(real_ring.CommRing).At(row, basis),
							dot.BasisVectorLeft.Read(real_ring.CommRing).At(j, row)))
				}))
			lastRow := a.Have(
				"the last row reads y(n), d being chosen for it",
				"matrix_act⟨n + 1⟩(P, v, n) = y(n)",
				ByArith(shift.At(n), dDef, pivot))
			agrees := a.Have(
				"P·v agrees with y below n + 1",
				"∀i:num. i < n + 1 ⇒ matrix_act⟨n + 1⟩(P, v, i) = y(i)",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					below := b.Assume()
					b.Cases(b.Term("i = n"))
					b.When(
						"at n it is the last row",
						func(c *Argument, last Fact) {
							c.Show(
								"the last row reads y(n)",
								By(Normalized, last, lastRow))
						})
					b.Otherwise(
						"below n row i is the basis vector at r = COND(i = j, n, i)",
						func(c *Argument, notLast Fact) {
							earlier := c.Have(
								"i is one of the first n rows",
								"i < n",
								ByArith(notLast, below))
							r, rDef := c.LetAs[Nat]("r", "COND(i = j, n, i)")
							place := c.Have(
								"r is a coordinate other than j, where w holds y(i)",
								"r < n + 1 ∧ r ≠ j ∧ w(r) = y(i)",
								Derive(func(e *Argument) {
									e.Cases(e.Term("i = j"))
									e.When(
										"row j reads coordinate n, where w holds y(j)",
										func(f *Argument, atJ Fact) {
											f.Show(
												"n is not j, since j = i < n",
												ByArith(Normalized, notLast, earlier, wDef, atJ, rDef))
										})
									e.Otherwise(
										"any other row i reads coordinate i itself, where w holds y(i)",
										func(f *Argument, offJ Fact) {
											f.Show(
												"i is neither j nor n",
												ByArith(Normalized, offJ, notLast, below, wDef, rDef))
										})
								}))
							c.Show(
								"row i reads v(r), which is y(i)",
								CalcEq(
									Leg(
										c.TermAs[Real]("v(r)"),
										"row i is the basis vector at r",
										Simp(Fwd(matrix.MatrixActDef)),
										By(
											Normalized,
											earlier,
											rows.At(i),
											rDef,
											place,
											dot.BasisVectorLeft.Read(real_ring.CommRing).At(r, c.VecAt[Real](size, "v")))),
									FinalLeg(
										"d·e_j vanishes at r ≠ j, leaving w(r)",
										Simp(
											Fwd(vDef),
											Fwd(vec_space.VecAddDef),
											Fwd(vec_space.VecScalarMulDef),
											Fwd(vec_space.BasisVectorDef)),
										ByArith(Normalized, place))))
						})
				}))
			a.Take(v)
			a.Show(
				"v is a (n + 1)-vector, and P·v and y are (n + 1)-vectors agreeing below n + 1",
				By(
					agrees,
					square,
					vVector,
					target,
					At(matrix.MatrixActVec.Read(real_ring.CommRing), size, size, P, v),
					At(
						vec_space.Extensionality.Inst[Real](),
						zero,
						size,
						a.TermAs[point]("matrix_act⟨n + 1⟩(P, v)"),
						y)))
		})
}
