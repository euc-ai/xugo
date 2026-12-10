package vec_critical_point

import (
	. "github.com/euc-ai/xugo/library/authoring"

	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"

	"github.com/euc-ai/xugo/library/proofs/real/real_ring"

	"github.com/euc-ai/xugo/library/proofs/sets/cardinal"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"

	"github.com/euc-ai/xugo/library/proofs/vector/dot"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_derivative"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_null"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// criticalPrecomposition — precomposing with a smooth map keeps a critical
// point: where F's Jacobian P at K(y) misses an m-vector z, the chain rule
// makes the Jacobian of F ∘ K at y the product P Q with K's Jacobian Q, and
// P Q v = P (Q v) misses z too.
var criticalPrecomposition = criticalPrecompositionThm{family.Add(registry.ProofEntry{
	Name: "criticalPrecomposition",
	Key:  "prop_66531205dc10e449",
	Build: family.Theorem(Statement{
		Binders: "∀n d m:num. ∀W U:set(num → real). ∀K F:((num → real) → num → real). ∀y:(num → real).",
		Hypotheses: []string{
			"W ∈ euclidean_topology(n)",
			"U ∈ euclidean_topology(d)",
			"vec_smooth_map_on⟨n, d⟩(W, K)",
			"vec_smooth_map_on⟨d, m⟩(U, F)",
			"∀z:(num → real). z ∈ W ⇒ K(z) ∈ U",
			"y ∈ W",
			"vec_critical_point⟨d, m⟩(F, K(y))",
		},
		Conclusion: "vec_critical_point⟨n, m⟩(F ∘ K, y)",
	}, func(
		a *Argument,
		n, d, m *Expr[Nat],
		W, U *Expr[Set[Fun[Nat, Real]]],
		K, F *Arrow2[Fun[Nat, Real], Nat, Real],
		openW, openU, smoothK, smoothF, mapsInto Fact,
		y *Arrow[Nat, Real],
		inW, critical Fact,
	) {
		P, jacobianF := a.LetAs[Fun2[Nat, Nat, Real]]("P", "vec_jacobian_matrix⟨d, m⟩(F, K(y))")
		Q, jacobianK := a.LetAs[Fun2[Nat, Nat, Real]]("Q", "vec_jacobian_matrix⟨n, d⟩(K, y)")
		chain := a.Have(
			"by the chain rule the Jacobian of F ∘ K at y is P Q, K and F being continuously differentiable",
			"vec_jacobian_matrix⟨n, m⟩(F ∘ K, y) = matrix_mul(d, P, Q)",
			By(
				Normalized,
				jacobianF,
				jacobianK,
				openW,
				openU,
				mapsInto,
				inW,
				smoothK,
				smoothF,
				At(vec_smooth.VecSmoothMapClassOne, n, d, W, K),
				At(vec_smooth.VecSmoothMapClassOne, d, m, U, F),
				At(vec_smooth.JacobianChain, n, d, m, W, U, K, F, y)))
		z, missed := a.ObtainAs[Fun[Nat, Real]](
			"K(y) is critical for F: P misses some m-vector z on the d-vectors",
			"∃z:(num → real). vec⟨m⟩(z) ∧ ∀w:(num → real). vec⟨d⟩(w) ⇒ matrix_act⟨d⟩(P, w) ≠ z",
			By(
				Normalized,
				jacobianF,
				critical,
				At(CriticalPointDef, d, m, F, a.TermAs[Fun[Nat, Real]]("K(y)"))),
			Named("z"))
		missedThrough := a.Have(
			"P Q misses z at every v: P Q v = P (Q v), and Q v is a d-vector, Q being a d × n matrix",
			"∀v:(num → real). matrix_act⟨n⟩(vec_jacobian_matrix⟨n, m⟩(F ∘ K, y), v) ≠ z",
			a.ForEach(func(v *Expr[Fun[Nat, Real]]) Action {
				return By(
					chain,
					missed,
					jacobianK,
					At(vec_smooth.JacobianIsMatrix, n, d, K, y),
					At(matrix.MatrixActVec.Read(real_ring.CommRing), d, n, Q, v),
					At(matrix.MatrixActAssoc.Read(real_ring.CommRing), d, n, P, Q, v))
			}))
		a.Show(
			"y is an n-vector at which the Jacobian of F ∘ K misses the m-vector z",
			Simp(Fwd(CriticalPointDef)),
			SplitConj(
				Case(
					"y is an n-vector, W being open in ℝⁿ",
					BySets(inW, openW, euclidean_topology.OpenSubsetSpace.At(n, W))),
				Case(
					"z is an m-vector that the Jacobian of F ∘ K at y misses",
					Witness(z),
					By(missed, missedThrough))))
	}),
})}

// NonzeroPartialCriticalImageLocalNull — where a first partial ∂ⱼFᵢ is
// nonzero at a, Sard's theorem one dimension down, in source and target,
// makes the critical image of F null near a. A scalar chart straightens Fᵢ
// onto the last input coordinate, an exchange of the outputs i and m moves
// it to the last place, and the critical image of the straightened map is
// null slice by slice; the chart and the exchange carry it back to F.
var NonzeroPartialCriticalImageLocalNull = nonzeroPartialCriticalImageLocalNullThm{family.Add(registry.ProofEntry{
	Name: "NonzeroPartialCriticalImageLocalNull",
	Key:  "prop_8dd1908b03c09e05",
	Build: family.Sections(Statement{
		Binders: "∀n m:num. " +
			"∀U:set(num → real). " +
			"∀F:((num → real) → num → real). " +
			"∀a:(num → real). " +
			"∀i j:num.",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n + 1)",
			"vec_smooth_map_on⟨n + 1, m + 1⟩(U, F)",
			"a ∈ U",
			"i < m + 1",
			"j < n + 1",
			"vec_jacobian_matrix⟨n + 1, m + 1⟩(F, a, i, j) ≠ &0",
			"«sardAt»(n, m)",
		},
		Conclusion: "∃V:set(num → real). " +
			"    V ∈ euclidean_topology(n + 1) ∧ " +
			"    a ∈ V ∧ " +
			"    V ⊆ U ∧ " +
			"    vec_null_set⟨m + 1⟩(«criticalValues»(n + 1, m + 1, V, F))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// Appending t at n commutes with a step s·e_j along an axis j below n.
			appendDisplacement := ctx.Lemma(Statement{
				Binders: "∀n j:num. ∀t s:real. ∀x:(num → real).",
				Hypotheses: []string{
					"j < n",
				},
				Conclusion: "«append»(x + s • basis_vector(j), t) = «append»(x, t) + s • basis_vector(j)",
			},
				func(a *Argument, n, j *Expr[Nat], t, s *Expr[Real], x *Arrow[Nat, Real], below Fact) {
					a.Show(
						"the two sides agree at every coordinate",
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							b.Do(Simp(Fwd(vec_space.VecAddDef), Fwd(vec_space.VecScalarMulDef), Fwd(vec_space.BasisVectorDef)))
							b.Cases(b.Term("i = n"))
							b.When(
								"at n both sides are t",
								func(c *Argument, atN Fact) {
									c.Show(
										"e_j(n) vanishes because j is below n",
										ByArith(below, atN))
								})
							b.Otherwise(
								"off n the appended coordinate drops out",
								func(c *Argument, offN Fact) {
									c.Show(
										"both sides are x(i) + s·e_j(i)",
										ByArith(offN))
								})
						}))
				})

			// Fixing the last coordinate at t commutes with a partial derivative along
			// an axis j below n: both are the derivative at 0 along one line.
			slicePartial := ctx.Lemma(Statement{
				Binders: "∀n j:num. ∀t:real. ∀x:(num → real). ∀g:((num → real) → real).",
				Hypotheses: []string{
					"j < n",
				},
				Conclusion: "partial_derivative(λy:(num → real). g(«append»(y, t)), j, x) = " +
					"partial_derivative(g, j, «append»(x, t))",
			},
				func(
					a *Argument,
					n, j *Expr[Nat],
					t *Expr[Real],
					x *Arrow[Nat, Real],
					g *Arrow[Fun[Nat, Real], Real],
					below Fact,
				) {
					sameLine := a.Have(
						"stepping x along e_j and appending t walks the line through the extended x along e_j",
						"(λs:real. g(«append»(x + s • basis_vector(j), t))) = "+
							"λs:real. g(«append»(x, t) + s • basis_vector(j))",
						Funext(),
						a.ForEach(func(s *Expr[Real]) Action {
							return By(below, At(appendDisplacement, n, j, t, s, x))
						}))
					a.Show(
						"both partial derivatives are the derivative at 0 along that line",
						Simp(
							Fwd(vec_smooth.PartialDerivativeDef),
							Fwd(vec_derivative.PartialDerivativeAtDef),
							Fwd(sameLine)),
						Refl())
				})

			// Fixing the last coordinate of U at t cuts out an open slice W of ℝⁿ; on
			// it the first k coordinates of F, read at the appended point, form a
			// smooth map G. Below k and n the Jacobian of G at any point is F's at the
			// appended point.
			sliceJacobian := ctx.Lemma(Statement{
				Binders: "∀n m k:num. ∀U:set(num → real). ∀F:((num → real) → num → real). ∀t:real.",
				Hypotheses: []string{
					"k ≤ m",
					"U ∈ euclidean_topology(n + 1)",
					"vec_smooth_map_on⟨n + 1, m⟩(U, F)",
				},
				Conclusion: "{u:num → real | vec⟨n⟩(u) ∧ «append»(u, t) ∈ U} ∈ euclidean_topology(n) ∧ " +
					"vec_smooth_map_on⟨n, k⟩({u:num → real | vec⟨n⟩(u) ∧ «append»(u, t) ∈ U}, " +
					"    λu:(num → real). λl:num. COND(l < k, F(«append»(u, t), l), &0)) ∧ " +
					"(∀x:(num → real). ∀i j:num. " +
					"    i < k ∧ j < n ⇒ " +
					"    vec_jacobian_matrix⟨n, k⟩(λu:(num → real). λl:num. COND(l < k, F(«append»(u, t), l), &0), " +
					"        x, " +
					"        i, " +
					"        j) = " +
					"    vec_jacobian_matrix⟨n + 1, m⟩(F, «append»(x, t), i, j))",
			},
				func(
					a *Argument,
					n, m, k *Expr[Nat],
					U *Expr[Set[Fun[Nat, Real]]],
					F *Arrow2[Fun[Nat, Real], Nat, Real],
					t *Expr[Real],
					fewer, open, smoothF Fact,
				) {
					_, appending := a.LetAs[Fun2[Fun[Nat, Real], Nat, Real]]("E", "λu:(num → real). «append»(u, t)")
					W, slice := a.LetAs[Set[Fun[Nat, Real]]]("W", "{u:num → real | vec⟨n⟩(u) ∧ (λl:num. E(u, l)) ∈ U}")
					_, truncating := a.LetAs[Fun2[Fun[Nat, Real], Nat, Real]](
						"G",
						"λu:(num → real). λl:num. COND(l < k, F(λj:num. E(u, j), l), &0)")
					sliced := a.Conjuncts(
						a.Have(
							"W is open and E smooth on it, W being the slice of U at t",
							"W ∈ euclidean_topology(n) ∧ vec_smooth_map_on⟨n, n + 1⟩(W, E)",
							By(slice, appending, open, coordinateSliceDomain.At(n, t, U))),
						"W is open",
						"E is smooth on W")
					openW, smoothE := sliced[0], sliced[1]
					mapsInto := a.Have(
						"E maps W into U",
						"∀x:(num → real). x ∈ W ⇒ E(x) ∈ U",
						BySets(slice))
					coordinates := a.Have(
						"below k the coordinates of G are those of F after E",
						"∀i:num. i < k ⇒ (λu:(num → real). G(u, i)) = λu:(num → real). F(E(u), i)",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							belowK := b.Assume()
							b.Show(
								"below k the test in G passes at every point",
								Funext(),
								b.ForEach(func(*Expr[Fun[Nat, Real]]) Action { return By(belowK, truncating) }))
						}))
					partsF := a.Conjuncts(
						a.Unfolded(smoothF, vec_smooth.SmoothMapOnDef),
						"F takes U into the m-vectors",
						"each coordinate of F is smooth on U")
					smoothG := a.Have(
						"G is smooth on W",
						"vec_smooth_map_on⟨n, k⟩(W, G)",
						Derive(func(b *Argument) {
							values := b.Have(
								"G takes W to k-vectors, its coordinates from k on being 0",
								"∀x:(num → real). x ∈ W ⇒ vec⟨k⟩(G(x))",
								Unfold(vec_space.VecDef),
								Derive(func(c *Argument) {
									c.FixAs[Fun[Nat, Real]]("x")
									c.Assume()
									c.FixAs[Nat]("l")
									past := c.Assume()
									c.Show(
										"from k on the test in G fails",
										ByArith(past, truncating))
								}))
							smoothCoordinates := b.Have(
								"below k each coordinate of G is F's after E, a smooth function of a smooth map",
								"∀i:num. i < k ⇒ vec_smooth_on⟨n⟩(W, λx:(num → real). G(x, i))",
								Derive(func(c *Argument) {
									i := c.FixAs[Nat]("i")
									belowK := c.Assume()
									belowM := c.Have(
										"i < m, as k ≤ m",
										"i < m",
										ByArith(belowK, fewer))
									c.Show(
										"F's i-th coordinate is smooth on U, and E is smooth from W into U",
										By(
											Normalized,
											mapsInto,
											coordinates.At(i),
											partsF[1].At(i),
											belowK,
											belowM,
											open,
											openW,
											smoothE,
											vec_smooth.SmoothCompose.At(
												W,
												U,
												c.VecFunAt[Real](n, c.TermAs[Nat]("n + 1"), "E"),
												c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). F(x, i)"))))
								}))
							b.Show(
								"a map with vector values and smooth coordinates is smooth",
								Unfold(vec_smooth.SmoothMapOnDef),
								By(values, smoothCoordinates))
						}))
					jacobians := a.Have(
						"below k and n the Jacobian of G at x is that of F at E(x)",
						Statement{
							Binders: "∀x:(num → real). ∀i j:num.",
							Hypotheses: []string{
								"i < k",
								"j < n",
							},
							Conclusion: "vec_jacobian_matrix⟨n, k⟩(G, x, i, j) = vec_jacobian_matrix⟨n + 1, m⟩(F, E(x), i, j)",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Real]]("x")
							i := b.FixAs[Nat]("i")
							j := b.FixAs[Nat]("j")
							inRange := b.Assume()
							widened := b.Have(
								"i < m and j < n + 1, as k ≤ m",
								"i < m ∧ j < n + 1",
								ByArith(inRange, fewer))
							b.Show(
								"the partial along e_j commutes with fixing the last coordinate, j being below n",
								Simp(Fwd(vec_smooth.JacobianMatrixDef)),
								By(
									coordinates.At(i),
									appending,
									inRange,
									widened,
									At(slicePartial, n, j, t, x, b.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). F(y, i)"))))
						}))
					a.Show(
						"W is open, G is smooth on it, and its Jacobian is F's at the appended point",
						By(openW, smoothG, jacobians))
				})

			// Where P and Q agree on row i below n, the i-th entry of P acting on w
			// with t appended is Q's i-th entry on w plus P(i, n)·t: the entries are
			// sums along row i, and the last term of the sum splits off.
			blockAction := ctx.Lemma(Statement{
				Binders: "∀n i:num. ∀P Q:(num → num → real). ∀w:(num → real). ∀t:real.",
				Hypotheses: []string{
					"∀j:num. j < n ⇒ P(i, j) = Q(i, j)",
				},
				Conclusion: "matrix_act⟨n + 1⟩(P, «append»(w, t), i) = matrix_act⟨n⟩(Q, w, i) + P(i, n) * t",
			},
				func(
					a *Argument,
					n, i *Expr[Nat],
					P, Q *Arrow2[Nat, Nat, Real],
					w *Arrow[Nat, Real],
					t *Expr[Real],
					agree Fact,
				) {
					s, terms := a.LetAs[Fun[Nat, Real]]("s", "λj:num. P(i, j) * «append»(w, t, j)")
					peel := a.Have(
						"a sum below suc(k) is the sum below k plus its last term s(k)",
						"∀k:num. sum({j:num | j < suc(k)}, s) = sum({j:num | j < k}, s) + s(k)",
						By(real_sum.BelowClauses.At(s)))
					successor := a.Have(
						"n + 1 is the successor of n",
						"n + 1 = suc(n)",
						ByArith())
					earlierTerms := a.Have(
						"below n the terms are Q(i, j)·w(j), P and Q agreeing on row i there",
						"∀j:num. j ∈ {l:num | l < n} ⇒ s(j) = Q(i, j) * w(j)",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							inRange := b.Assume()
							b.Show(
								"below n the appended t is not reached",
								ByArith(agree.At(j), inRange, terms))
						}))
					rest := a.Have(
						"the sum below n is Q's i-th entry on w",
						"sum({j:num | j < n}, s) = Σ_{j<n} Q(i, j) * w(j)",
						By(
							earlierTerms,
							real_sum.Congruence.At(
								a.TermAs[Set[Nat]]("{j:num | j < n}"),
								s,
								a.TermAs[Fun[Nat, Real]]("λj:num. Q(i, j) * w(j)"))))
					a.Show(
						"the i-th entries are sums along row i, and the sum to "+
							"n + 1 is the sum below n plus its last term P(i, n)·t",
						Simp(Fwd(euclidean.DotIsSum), Fwd(matrix.MatrixActDef)),
						By(peel.At(n), terms, successor, rest))
				})

			// A matrix P whose last row is e_n, and which agrees above m and left of n
			// with an onto Q, is onto: to reach y, Q reaches the top of y less the last
			// column's share y(m)·P(·, n), and y(m) is appended to the solution.
			blockSurjective := ctx.Lemma(Statement{
				Binders: "∀n m:num. ∀P Q:(num → num → real). ∀y:(num → real).",
				Hypotheses: []string{
					"matrix⟨m + 1, n + 1⟩(P)",
					"P(m) = basis_vector(n)",
					"∀i j:num. i < m ∧ j < n ⇒ P(i, j) = Q(i, j)",
					"«onto»(n, m, Q)",
					"vec⟨m + 1⟩(y)",
				},
				Conclusion: "∃v:(num → real). vec⟨n + 1⟩(v) ∧ matrix_act⟨n + 1⟩(P, v) = y",
			},
				func(
					a *Argument,
					n, m *Expr[Nat],
					P, Q *Arrow2[Nat, Nat, Real],
					isMatrix, lastRow, agree, onto Fact,
					y *Arrow[Nat, Real],
					inTarget Fact,
				) {
					_, corrected := a.LetAs[Fun[Nat, Real]]("z", "λi:num. COND(i < m, y(i) - P(i, n) * y(m), &0)")
					truncated := a.Have(
						"z, the top of y less the last column's share, is an m-vector",
						"vec⟨m⟩(z)",
						Unfold(vec_space.VecDef),
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							past := b.Assume()
							b.Show(
								"from m on z vanishes",
								ByArith(past, corrected))
						}))
					w, solved := a.ObtainAs[Fun[Nat, Real]](
						"Q reaches the m-vector z",
						"∃w:(num → real). vec⟨n⟩(w) ∧ matrix_act⟨n⟩(Q, w) = z",
						By(onto, truncated))
					v, appended := a.LetAs[Fun[Nat, Real]]("v", "«append»(w, y(m))")
					a.Take(v)
					isVector := a.Have(
						"v, w with y(m) appended, is an (n + 1)-vector",
						"vec⟨n + 1⟩(v)",
						By(appended, solved, At(euclidean_topology.AppendCoordinateVec, n, w, a.TermAs[Real]("y(m)"))))
					entries := a.Have(
						"P v agrees with y in each row below m + 1",
						"∀i:num. i < m + 1 ⇒ matrix_act⟨n + 1⟩(P, v, i) = y(i)",
						Derive(func(b *Argument) {
							i := b.FixAs[Nat]("i")
							inRange := b.Assume()
							b.Cases(b.Term("i = m"))
							b.When(
								"the last row e_n reads off v(n) = y(m)",
								func(c *Argument, last Fact) {
									c.Show(
										"the entry is ⟪e_n, v⟫ = v(n) = y(m)",
										Simp(Fwd(matrix.MatrixActDef)),
										ByArith(
											last,
											lastRow,
											appended,
											At(dot.BasisVectorLeft.Read(real_ring.CommRing), c.TermAs[Nat]("n + 1"), n, v)))
								})
							b.Otherwise(
								"above the last row P v is Q w plus the last column's share, and Q w = z",
								func(c *Argument, other Fact) {
									below := c.Have(
										"i is below m",
										"i < m",
										ByArith(other, inRange))
									split := c.Have(
										"P v at row i is Q w there plus P(i, n)·y(m), row i of P agreeing with Q left of n",
										"matrix_act⟨n + 1⟩(P, v, i) = matrix_act⟨n⟩(Q, w, i) + P(i, n) * y(m)",
										By(below, agree, appended, At(blockAction, n, i, P, Q, w, c.TermAs[Real]("y(m)"))))
									reached := c.Have(
										"Q w at row i is z(i) = y(i) - P(i, n)·y(m)",
										"matrix_act⟨n⟩(Q, w, i) = y(i) - P(i, n) * y(m)",
										By(Normalized, below, corrected, solved))
									c.Show(
										"the last column's share cancels",
										ByArith(reached, split))
								})
						}))
					a.Show(
						"P v and y are (m + 1)-vectors agreeing in every row",
						By(
							entries,
							isMatrix,
							inTarget,
							isVector,
							At(
								matrix.MatrixActVec.Read(real_ring.CommRing), a.TermAs[Nat]("m + 1"), a.TermAs[Nat]("n + 1"), P, v),
							At(
								vec_space.Extensionality.Inst[Real](),
								a.TermAs[Real]("&0"),
								a.TermAs[Nat]("m + 1"),
								a.TermAs[Fun[Nat, Real]]("matrix_act⟨n + 1⟩(P, v)"),
								y)))
				})

			// Where the e-th coordinate of F is the d-th coordinate function on an
			// open U, row e of F's Jacobian at a point a of U is e_d: on a ball about
			// a the two functions agree, so their partials at a do.
			coordinateJacobianRow := ctx.Lemma(Statement{
				Binders: "∀n m d e:num. ∀U:set(num → real). ∀F:((num → real) → num → real). ∀a:(num → real).",
				Hypotheses: []string{
					"d < n",
					"e < m",
					"U ∈ euclidean_topology(n)",
					"∀x:(num → real). x ∈ U ⇒ F(x, e) = x(d)",
					"a ∈ U",
				},
				Conclusion: "vec_jacobian_matrix⟨n, m⟩(F, a, e) = basis_vector(d)",
			},
				func(
					arg *Argument,
					n, m, d, e *Expr[Nat],
					U *Expr[Set[Fun[Nat, Real]]],
					F *Arrow2[Fun[Nat, Real], Nat, Real],
					belowN, belowM, open, agree Fact,
					a *Arrow[Nat, Real],
					inU Fact,
				) {
					near := arg.Conjuncts(
						arg.Have(
							"a is an n-vector, and on a ball about it, inside the open U, F's e-th coordinate is the d-th",
							"vec⟨n⟩(a) ∧ ∃r:real. &0 < r ∧ ∀x:(num → real). vec⟨n⟩(x) ∧ ‖x - a‖_n < r ⇒ F(x, e) = x(d)",
							By(inU, open, agree, euclidean_topology.OpenIffNorm.At(n, U))),
						"a is an n-vector",
						"on a ball about a the e-th coordinate of F is the d-th")
					isVector := near[0]
					r, ball := arg.UnpackAs[Real](near[1], "r")
					arg.Show(
						"row e of the Jacobian and e_d agree in every column",
						Funext(),
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							b.Do(Simp(Fwd(vec_smooth.JacobianMatrixDef)))
							b.Cases(b.Term("j < n"))
							b.When(
								"in a column j below n the entry is the partial along e_j",
								func(c *Argument, column Fact) {
									partial := c.Have(
										"F's e-th coordinate agrees with the d-th near a, so its partial along e_j is e_j(d)",
										"partial_derivative(λx:(num → real). F(x, e), j, a) = basis_vector(j, d)",
										By(
											column,
											ball,
											isVector,
											At(
												vec_smooth.PartialDerivativeLocal,
												n,
												c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). F(x, e)"),
												c.TermAs[Fun[Fun[Nat, Real], Real]]("λx:(num → real). x(d)"),
												j,
												a,
												r),
											coordinatePartial.At(d, j, a)))
									c.Show(
										"e_j(d) = e_d(j), both being 1 exactly when j = d",
										By(
											column,
											belowM,
											partial,
											vec_space.BasisVectorDef.At(c.TermAs[Real]("&0"), c.TermAs[Real]("&1"), d, j),
											vec_space.BasisVectorDef.At(c.TermAs[Real]("&0"), c.TermAs[Real]("&1"), j, d)))
								})
							b.Otherwise(
								"past column n both entries vanish, d being below n",
								func(c *Argument, beyond Fact) {
									c.Show(
										"the entry is 0 off the Jacobian, and e_d(j) = 0 as j ≠ d",
										Simp(Fwd(vec_space.BasisVectorDef)),
										ByArith(beyond, belowN))
								})
						}))
				})

			// A smooth map on an open U is continuous on U in its subspace topology R.
			// At each point x of U its coordinates are continuous, so F is, and
			// continuity at x passes to the subspace.
			continuousOnDomain := ctx.Lemma(Statement{
				Binders: "∀n m:num. ∀U:set(num → real). ∀F:((num → real) → num → real).",
				Hypotheses: []string{
					"U ∈ euclidean_topology(n)",
					"vec_smooth_map_on⟨n, m⟩(U, F)",
				},
				Conclusion: "continuous_map(subtopology(euclidean_topology(n), U), euclidean_topology(m), F)",
			},
				func(
					a *Argument,
					n, m *Expr[Nat],
					U *Expr[Set[Fun[Nat, Real]]],
					F *Arrow2[Fun[Nat, Real], Nat, Real],
					open, smooth Fact,
				) {
					ambient := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
					target := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(m)")
					partsF := a.Conjuncts(
						a.Unfolded(smooth, vec_smooth.SmoothMapOnDef),
						"F takes U into the m-vectors",
						"each coordinate of F is smooth on U")
					values, smoothCoordinates := partsF[0], partsF[1]
					atEachPoint := a.Have(
						"F is continuous at each point of U in ℝⁿ",
						"∀x:(num → real). x ∈ U ⇒ continuous_map_at(euclidean_topology(n), euclidean_topology(m), F, x)",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Real]]("x")
							inU := b.Assume()
							coordinatesAt := b.Have(
								"each coordinate of F is continuous at x",
								Statement{
									Binders: "∀i:num.",
									Hypotheses: []string{
										"i < m",
									},
									Conclusion: "continuous_map_at(euclidean_topology(n), real_topology, λy:(num → real). F(y, i), x)",
								},
								Derive(func(c *Argument) {
									c.FixAs[Nat]("i")
									below := c.Assume()
									orderZero := c.Have(
										"the i-th coordinate, being smooth, is continuously differentiable of order 0 on U",
										"vec_continuously_differentiable_on⟨n⟩(U, 0, λy:(num → real). F(y, i))",
										By(
											below,
											smoothCoordinates,
											vec_smooth.SmoothOnDef.At(n, U, c.TermAs[Fun[Fun[Nat, Real], Real]]("λy:(num → real). F(y, i)"))))
									continuousOnU := c.Simplified(orderZero, Fwd(vec_smooth.ContinuouslyDifferentiableOnDef))
									c.Show(
										"order 0 is continuity at each point of U",
										By(inU, continuousOnU.At(x)))
								}))
							b.Show(
								"a map with m-vector values and continuous coordinates is continuous",
								By(
									open,
									inU,
									values,
									coordinatesAt,
									euclidean_topology.EuclideanTopology.At(n),
									euclidean_topology.ContinuousAtCoordinates.At(m, ambient, F, U, x)))
						}))
					R, subspace := a.LetAs[Set[Set[Fun[Nat, Real]]]]("R", "subtopology(euclidean_topology(n), U)")
					points := a.Have(
						"the points of R are those of U, U being open in ℝⁿ",
						"⋃R = U",
						By(
							Normalized,
							subspace,
							open,
							set_order.MemberSubsetUnions.At(ambient, U),
							topological_space.SubtopologySpaceOfSubset.At(ambient, U)))
					atEachPointR := a.Have(
						"F is continuous at each point of R",
						"∀x:(num → real). x ∈ ⋃R ⇒ continuous_map_at(R, euclidean_topology(m), F, x)",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Real]]("x")
							inR := b.Assume()
							inU := b.Have(
								"x is a point of U",
								"x ∈ U",
								BySets(inR, points))
							b.Show(
								"F, continuous at x in ℝⁿ, is continuous at x on the subspace U",
								By(
									Normalized,
									subspace,
									inU,
									atEachPoint.At(x),
									continuous.FromSubtopologyAt.At(ambient, target, F, U, x)))
						}))
					a.Show(
						"F is continuous on the topology R, being continuous at each of its points",
						By(
							Normalized,
							subspace,
							atEachPointR,
							euclidean_topology.EuclideanTopology.At(n),
							topological_space.SubtopologyTopology.At(ambient, U),
							continuous.ContinuousIffAt.At(R, target, F)))
				})

			// The critical image of a smooth F on an open U is a countable union of
			// compact sets. Exhaust U by compact sets J(j); the critical points C are
			// closed in U, so J(j) ∩ C is compact and so is its image K(j) under the
			// continuous F, and every critical point lies in some J(j).
			compactCriticalImages := ctx.Lemma(Statement{
				Binders: "∀n m:num. ∀U:set(num → real). ∀F:((num → real) → num → real).",
				Hypotheses: []string{
					"U ∈ euclidean_topology(n)",
					"vec_smooth_map_on⟨n, m⟩(U, F)",
				},
				Conclusion: "∃K:(num → set(num → real)). " +
					"    (∀j:num. compact_in(euclidean_topology(m), K(j)) ∧ K(j) ⊆ «criticalValues»(n, m, U, F)) ∧ " +
					"    «criticalValues»(n, m, U, F) = ⋃image(K, 𝕌)",
			},
				func(
					a *Argument,
					n, m *Expr[Nat],
					U *Expr[Set[Fun[Nat, Real]]],
					F *Arrow2[Fun[Nat, Real], Nat, Real],
					open, smooth Fact,
				) {
					ambient := a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)")
					C, critical := a.LetAs[Set[Fun[Nat, Real]]](
						"C", "{x:num → real | x ∈ U ∧ vec_critical_point⟨n, m⟩(F, x)}")
					R, subspace := a.LetAs[Set[Set[Fun[Nat, Real]]]]("R", "subtopology(euclidean_topology(n), U)")
					_, exhaustion := a.UnpackAs[Fun[Nat, Set[Fun[Nat, Real]]]](
						GroupPremises(open, euclidean_topology.CompactExhaustion.At(n, U)),
						"J")
					exhausting := a.Conjuncts(
						exhaustion,
						"each J(j) is compact, inside U and inside the interior of J(j + 1)",
						"every point of U lies in some J(j)")
					compactPieces, covering := exhausting[0], exhausting[1]
					closedC := a.Have(
						"the critical points are closed in R",
						"closed_in(R, C)",
						By(critical, subspace, open, smooth, At(CriticalPointsClosed, n, m, U, F)))
					continuity := a.Have(
						"F is continuous on R",
						"continuous_map(R, euclidean_topology(m), F)",
						By(Normalized, subspace, open, smooth, At(continuousOnDomain, n, m, U, F)))
					K, images := a.LetAs[Fun[Nat, Set[Fun[Nat, Real]]]]("K", "λj:num. image(F, J(j) ∩ C)")
					a.Take(K)
					a.Show(
						"each K(j) is a compact part of image(F, C), and together they cover it",
						SplitConj(
							Case(
								"each K(j) is compact and lies in image(F, C)",
								Derive(func(b *Argument) {
									j := b.FixAs[Nat]("j")
									piece := b.TermAs[Set[Fun[Nat, Real]]]("J(j)")
									compactK := b.Have(
										"J(j) is compact in R, lying in U, so is J(j) ∩ C, and so is its image K(j) under F",
										"compact_in(euclidean_topology(m), K(j))",
										By(
											Normalized,
											images,
											subspace,
											closedC,
											compactPieces.At(j),
											compact.CompactInSubtopology.At(ambient, U, piece),
											compact.CompactInterClosed.At(R, piece, C),
											continuous.ImageCompact.Read(continuity).At(b.TermAs[Set[Fun[Nat, Real]]]("J(j) ∩ C"))))
									b.Show(
										"K(j) is compact, and lies in image(F, C), being the image of a part of C",
										BySets(Normalized, images, compactK))
								})),
							Case(
								"every critical point lies in some J(j), so the K(j) cover image(F, C)",
								BySets(Normalized, critical, covering, images))))
				})

			// A countable family of compact sets K(j) in ℝᵐ⁺¹ whose union has null
			// slices has a null union: each slice of K(j) lies in the union's slice, so
			// K(j) is a compact set with null slices, hence null, and the family is
			// countable, an image of ℕ.
			countableCompactSlices := ctx.Lemma(Statement{
				Binders: "∀m:num. ∀K:(num → set(num → real)).",
				Hypotheses: []string{
					"∀j:num. compact_in(euclidean_topology(m + 1), K(j))",
					"∀t:real. " +
						"    vec_null_set⟨m⟩({y:num → real | vec⟨m⟩(y) ∧ (λi:num. COND(i = m, t, y(i))) ∈ ⋃image(K, 𝕌)})",
				},
				Conclusion: "vec_null_set⟨m + 1⟩(⋃image(K, 𝕌))",
			},
				func(
					a *Argument,
					m *Expr[Nat],
					K *Arrow[Nat, Set[Fun[Nat, Real]]],
					compactK, unionSlices Fact,
				) {
					compacts := a.TermAs[Set[Set[Fun[Nat, Real]]]]("image(K, 𝕌)")
					eachNull := a.Have(
						"each K(j) is null, a compact set with null slices",
						"∀j:num. vec_null_set⟨m + 1⟩(K(j))",
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							slices := b.Have(
								"each slice of K(j) is null, lying in the union's slice",
								"∀t:real. vec_null_set⟨m⟩({y:num → real | vec⟨m⟩(y) ∧ (λi:num. COND(i = m, t, y(i))) ∈ K(j)})",
								Derive(func(c *Argument) {
									t := c.FixAs[Real]("t")
									inside := c.Have(
										"K(j) lies in the union, so its slice at t lies in the union's",
										"{y:num → real | vec⟨m⟩(y) ∧ (λi:num. COND(i = m, t, y(i))) ∈ K(j)} ⊆ "+
											"{y:num → real | vec⟨m⟩(y) ∧ (λi:num. COND(i = m, t, y(i))) ∈ ⋃image(K, 𝕌)}",
										BySets())
									c.Show(
										"a subset of a null set is null",
										By(
											inside,
											unionSlices.At(t),
											vec_null.NullSubset.At(
												m,
												c.TermAs[Set[Fun[Nat, Real]]](
													"{y:num → real | vec⟨m⟩(y) ∧ (λi:num. COND(i = m, t, y(i))) ∈ K(j)}"),
												c.TermAs[Set[Fun[Nat, Real]]](
													"{y:num → real | vec⟨m⟩(y) ∧ (λi:num. COND(i = m, t, y(i))) ∈ ⋃image(K, 𝕌)}"))))
								}))
							b.Show(
								"a compact set with null slices is null",
								By(compactK.At(j), slices, vec_null.CompactNullSlices.At(m, K.Apply(j))))
						}))
					members := a.Have(
						"every member of the family is some K(j), so null",
						"∀S:set(num → real). S ∈ image(K, 𝕌) ⇒ vec_null_set⟨m + 1⟩(S)",
						BySets(eachNull))
					countable := a.Have(
						"the family is countable, an image of ℕ",
						"countable(image(K, 𝕌))",
						By(cardinal.NumCountable, cardinal.CountableImage.At(K, a.TermAs[Set[Nat]]("𝕌"))))
					a.Show(
						"a countable union of null sets is null",
						By(countable, members, vec_null.NullCountableUnion.At(a.TermAs[Nat]("m + 1"), compacts)))
				})

			// A point u is critical for a slice map G when F is critical at a, row m of
			// F's Jacobian P at a is e_n, and P agrees with G's Jacobian Q at u above m
			// and left of n: were Q onto ℝᵐ, P would be onto ℝᵐ⁺¹ by blockSurjective,
			// and a would not be critical for F.
			sliceCriticalPoint := ctx.Lemma(Statement{
				Binders: "∀n m:num. ∀F G:((num → real) → num → real). ∀a u:(num → real).",
				Hypotheses: []string{
					"vec⟨n⟩(u)",
					"vec_critical_point⟨n + 1, m + 1⟩(F, a)",
					"vec_jacobian_matrix⟨n + 1, m + 1⟩(F, a, m) = basis_vector(n)",
					"∀i j:num. " +
						"    i < m ∧ j < n ⇒ " +
						"    vec_jacobian_matrix⟨n + 1, m + 1⟩(F, a, i, j) = vec_jacobian_matrix⟨n, m⟩(G, u, i, j)",
				},
				Conclusion: "vec_critical_point⟨n, m⟩(G, u)",
			},
				func(
					arg *Argument,
					n, m *Expr[Nat],
					F, G *Arrow2[Fun[Nat, Real], Nat, Real],
					a, u *Arrow[Nat, Real],
					isVector, critical, lastRow, agree Fact,
				) {
					criticalParts := arg.Conjuncts(
						arg.Unfolded(critical, CriticalPointDef),
						"a is an (n + 1)-vector",
						"F's Jacobian at a misses some (m + 1)-vector on the (n + 1)-vectors")
					z, missed := arg.UnpackAs[Fun[Nat, Real]](criticalParts[1], "z")
					P, jacobianF := arg.LetAs[Fun2[Nat, Nat, Real]]("P", "vec_jacobian_matrix⟨n + 1, m + 1⟩(F, a)")
					Q, jacobianG := arg.LetAs[Fun2[Nat, Nat, Real]]("Q", "vec_jacobian_matrix⟨n, m⟩(G, u)")
					notCritical := arg.SupposeNot()
					onto := arg.Have(
						"u is an n-vector at which G is not critical, so Q maps the n-vectors onto the m-vectors",
						"«onto»(n, m, Q)",
						By(Normalized, notCritical, jacobianG, isVector, At(CriticalPointDef, n, m, G, u)))
					reached := arg.Have(
						"then P, an (m + 1) × (n + 1) matrix with last row "+
							"e_n agreeing with Q elsewhere, is onto, and reaches z",
						"∃v:(num → real). vec⟨n + 1⟩(v) ∧ matrix_act⟨n + 1⟩(P, v) = z",
						By(
							onto,
							lastRow,
							agree,
							missed,
							jacobianF,
							At(vec_smooth.JacobianIsMatrix, arg.TermAs[Nat]("n + 1"), arg.TermAs[Nat]("m + 1"), F, a),
							At(blockSurjective, n, m, P, Q, z)))
					arg.Show(
						"P both reaches and misses z",
						By(reached, missed))
				})

			// Where F's last coordinate is the last coordinate of the point, each slice
			// of its critical image at a height t is null. Fixing the last coordinate
			// at t cuts out of U an open W ⊆ ℝⁿ on which the first m coordinates of F
			// at the appended point form a smooth G. A point x of the slice, with t
			// appended, is F(p) for a critical point p with p(n) = t; its truncation u
			// lies in W, is critical for G, and G(u) = x. So the slice lies in G's
			// critical image, null by the lower-dimensional hypothesis.
			criticalValueSlice := ctx.Lemma(Statement{
				Binders: "∀n m:num. ∀U:set(num → real). ∀F:((num → real) → num → real). ∀t:real.",
				Hypotheses: []string{
					"U ∈ euclidean_topology(n + 1)",
					"vec_smooth_map_on⟨n + 1, m + 1⟩(U, F)",
					"∀a:(num → real). a ∈ U ⇒ F(a, m) = a(n)",
					"«sardAt»(n, m)",
				},
				Conclusion: "vec_null_set⟨m⟩({y:num → real | " +
					"        vec⟨m⟩(y) ∧ (λi:num. COND(i = m, t, y(i))) ∈ «criticalValues»(n + 1, m + 1, U, F)})",
			},
				func(
					a *Argument,
					n, m *Expr[Nat],
					U *Expr[Set[Fun[Nat, Real]]],
					F *Arrow2[Fun[Nat, Real], Nat, Real],
					open, smooth, lastCoordinate, sard Fact,
					t *Expr[Real],
				) {
					_, appending := a.LetAs[Fun2[Fun[Nat, Real], Nat, Real]]("E", "λu:(num → real). «append»(u, t)")
					W, slice := a.LetAs[Set[Fun[Nat, Real]]]("W", "{u:num → real | vec⟨n⟩(u) ∧ (λi:num. E(u, i)) ∈ U}")
					G, truncating := a.LetAs[Fun2[Fun[Nat, Real], Nat, Real]](
						"G",
						"λu:(num → real). λi:num. COND(i < m, F(λj:num. E(u, j), i), &0)")
					_, criticalF := a.LetAs[Set[Fun[Nat, Real]]](
						"C",
						"{a:num → real | a ∈ U ∧ vec_critical_point⟨n + 1, m + 1⟩(F, a)}")
					S, sliceDef := a.LetAs[Set[Fun[Nat, Real]]](
						"S",
						"{y:num → real | vec⟨m⟩(y) ∧ (λi:num. COND(i = m, t, y(i))) ∈ image(F, C)}")
					_, criticalG := a.LetAs[Set[Fun[Nat, Real]]](
						"B",
						"{u:num → real | u ∈ W ∧ vec_critical_point⟨n, m⟩(G, u)}")
					fewer := a.Have(
						"G keeps m of F's m + 1 coordinates",
						"m ≤ m + 1",
						ByArith())
					sliced := a.Conjuncts(
						a.Have(
							"W is open, G is smooth on it, and below m and n its Jacobian at u is F's at E(u)",
							"W ∈ euclidean_topology(n) ∧ "+
								"vec_smooth_map_on⟨n, m⟩(W, G) ∧ "+
								"(∀u:(num → real). ∀i j:num. "+
								"    i < m ∧ j < n ⇒ "+
								"    vec_jacobian_matrix⟨n, m⟩(G, u, i, j) = vec_jacobian_matrix⟨n + 1, m + 1⟩(F, E(u), i, j))",
							Simp(Fwd(slice), Fwd(appending), Fwd(truncating)),
							By(fewer, open, smooth, At(sliceJacobian, n, a.TermAs[Nat]("m + 1"), m, U, F, t))),
						"W is open",
						"G is smooth on W",
						"below m and n the Jacobian of G at u is F's at E(u)")
					openW, smoothG, jacobians := sliced[0], sliced[1], sliced[2]
					nullImage := a.Have(
						"the critical image of G is null, by the lower-dimensional hypothesis",
						"vec_null_set⟨m⟩(image(G, B))",
						By(criticalG, openW, smoothG, sard.At(W, G)))
					inside := a.Have(
						"every point of the slice S is a critical value of G",
						"S ⊆ image(G, B)",
						Unfold(set_basic.SubsetDef),
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Real]]()
							inS := b.Assume()
							parts := b.Conjuncts(
								b.Simplified(inS, Fwd(sliceDef)),
								"x is an m-vector",
								"x with t appended at m is a critical value of F")
							vectorX, criticalValue := parts[0], parts[1]
							_, extended := b.LetAs[Fun[Nat, Real]]("z", "λi:num. COND(i = m, t, x(i))")
							p, preimage := b.ObtainAs[Fun[Nat, Real]](
								"z is F(p) for a critical point p of F in U",
								"∃p:(num → real). p ∈ U ∧ vec_critical_point⟨n + 1, m + 1⟩(F, p) ∧ F(p) = z",
								BySets(criticalF, criticalValue),
								Named("p"))
							atP := b.Conjuncts(
								preimage,
								"p lies in U",
								"p is critical for F",
								"F(p) = z")
							inU, criticalP, imageP := atP[0], atP[1], atP[2]
							vectorP := b.Have(
								"p is an (n + 1)-vector, U being open in ℝⁿ⁺¹",
								"vec⟨n + 1⟩(p)",
								BySets(open, inU, euclidean_topology.OpenSubsetSpace.At(b.TermAs[Nat]("n + 1"), U)))
							height := b.Have(
								"p lies at height t: p(n) = F(p, m) = z(m) = t",
								"p(n) = t",
								By(Normalized, inU, imageP, extended, lastCoordinate.At(p)))
							u, truncation := b.LetAs[Fun[Nat, Real]]("u", "λi:num. COND(i < n, p(i), &0)")
							restored := b.Have(
								"the truncation u of p is an n-vector, and appending t to it gives p back",
								"vec⟨n⟩(u) ∧ E(u) = p",
								Simp(Fwd(appending), Fwd(truncation)),
								By(vectorP, height, euclidean_topology.AppendTruncation.At(n, p, t)))
							inW := b.Have(
								"E(u) = p lies in U, so u lies in the slice W",
								"u ∈ W",
								BySets(slice, inU, restored))
							lastRow := b.Have(
								"row m of F's Jacobian at p is e_n, F's m-th coordinate being the n-th near p",
								"vec_jacobian_matrix⟨n + 1, m + 1⟩(F, p, m) = basis_vector(n)",
								ByArith(
									open,
									lastCoordinate,
									inU,
									At(coordinateJacobianRow, b.TermAs[Nat]("n + 1"), b.TermAs[Nat]("m + 1"), n, m, U, F, p)))
							criticalU := b.Have(
								"u is critical for G, the Jacobians of F at p and of G at u agreeing below m and n",
								"vec_critical_point⟨n, m⟩(G, u)",
								By(restored, criticalP, lastRow, jacobians.At(u), At(sliceCriticalPoint, n, m, F, G, p, u)))
							coordinates := b.Have(
								"below m the coordinates of G(u) are those of F(E(u)) = F(p) = z, that is of x",
								"∀i:num. i < m ⇒ G(u, i) = x(i)",
								Derive(func(c *Argument) {
									c.FixAs[Nat]("i")
									below := c.Assume()
									kept := c.Have(
										"below m the appended t is not reached",
										"z(i) = x(i)",
										ByArith(below, extended))
									c.Show(
										"G(u, i) = F(E(u), i) = F(p, i) = z(i)",
										By(below, truncating, restored, imageP, kept))
								}))
							valueU := b.Have(
								"G(u) and x are m-vectors with the same coordinates below m",
								"G(u) = x",
								By(
									coordinates,
									vectorX,
									inW,
									smoothG,
									At(vec_smooth.SmoothMapOnDef, n, m, W, G),
									At(
										vec_space.Extensionality.Inst[Real](),
										b.TermAs[Real]("&0"),
										m,
										b.TermAs[Fun[Nat, Real]]("G(u)"),
										x)))
							b.Show(
								"x is the value of G at the critical point u of W",
								BySets(criticalG, valueU, inW, criticalU))
						}))
					a.Show(
						"S lies in the null set image(G, B)",
						By(inside, nullImage, vec_null.NullSubset.At(m, S, a.TermAs[Set[Fun[Nat, Real]]]("image(G, B)"))))
				})

			// Where F's last coordinate is the last coordinate of the point, its
			// critical image is null. It is the union of countably many compact sets
			// K(j) (compactCriticalImages); each slice of that union is a slice of the
			// critical image, null by criticalValueSlice; and a countable union of
			// compact sets whose slices are null is null (countableCompactSlices).
			straightenedCriticalImageNull := ctx.Lemma(Statement{
				Binders: "∀n m:num. ∀U:set(num → real). ∀F:((num → real) → num → real).",
				Hypotheses: []string{
					"U ∈ euclidean_topology(n + 1)",
					"vec_smooth_map_on⟨n + 1, m + 1⟩(U, F)",
					"∀a:(num → real). a ∈ U ⇒ F(a, m) = a(n)",
					"«sardAt»(n, m)",
				},
				Conclusion: "vec_null_set⟨m + 1⟩(«criticalValues»(n + 1, m + 1, U, F))",
			},
				func(
					a *Argument,
					n, m *Expr[Nat],
					U *Expr[Set[Fun[Nat, Real]]],
					F *Arrow2[Fun[Nat, Real], Nat, Real],
					open, smooth, lastCoordinate, sard Fact,
				) {
					K, cover := a.UnpackAs[Fun[Nat, Set[Fun[Nat, Real]]]](
						GroupPremises(
							open, smooth, At(compactCriticalImages, a.TermAs[Nat]("n + 1"), a.TermAs[Nat]("m + 1"), U, F)),
						"K")
					parts := a.Conjuncts(
						cover,
						"each K(j) is compact and lies in the critical image",
						"the critical image is the union of the K(j)")
					compactPieces, union := parts[0], parts[1]
					slices := a.Have(
						"each slice of the union is a slice of the critical image, null by Sard one dimension down",
						"∀t:real. "+
							"    vec_null_set⟨m⟩({y:num → real | vec⟨m⟩(y) ∧ (λi:num. COND(i = m, t, y(i))) ∈ ⋃image(K, 𝕌)})",
						a.ForEach(func(t *Expr[Real]) Action {
							return By(union, open, smooth, lastCoordinate, sard, At(criticalValueSlice, n, m, U, F, t))
						}))
					nullUnion := a.Have(
						"a countable union of compact sets with null slices is null",
						"vec_null_set⟨m + 1⟩(⋃image(K, 𝕌))",
						By(compactPieces, slices, At(countableCompactSlices, m, K)))
					a.Show(
						"the critical image is that union",
						By(nullUnion, union))
				})

			// Postcomposing with a smooth linear map L of ℝᵐ, one-to-one there, keeps a
			// critical point. L is its own derivative, so by the chain rule the Jacobian
			// of L ∘ F at x sends v to L(P v), P being F's Jacobian at x; where P misses
			// an m-vector z, it misses L(z), since L(P v) = L(z) gives P v = z.
			criticalPostcomposition := ctx.Lemma(Statement{
				Binders: "∀n m:num. ∀U:set(num → real). ∀F L:((num → real) → num → real). ∀x:(num → real).",
				Hypotheses: []string{
					"U ∈ euclidean_topology(n)",
					"vec_smooth_map_on⟨n, m⟩(U, F)",
					"vec_smooth_map_on⟨m, m⟩({y:num → real | vec⟨m⟩(y)}, L)",
					"vec_linear(L)",
					"injective_on({y:num → real | vec⟨m⟩(y)}, L)",
					"x ∈ U",
					"vec_critical_point⟨n, m⟩(F, x)",
				},
				Conclusion: "vec_critical_point⟨n, m⟩(L ∘ F, x)",
			},
				func(
					a *Argument,
					n, m *Expr[Nat],
					U *Expr[Set[Fun[Nat, Real]]],
					F, L *Arrow2[Fun[Nat, Real], Nat, Real],
					open, smoothF, smoothL, linear, oneToOne Fact,
					x *Arrow[Nat, Real],
					inU, critical Fact,
				) {
					criticalParts := a.Conjuncts(
						a.Unfolded(critical, CriticalPointDef),
						"x is an n-vector",
						"F's Jacobian at x misses some m-vector on the n-vectors")
					vectorX := criticalParts[0]
					z, missed := a.UnpackAs[Fun[Nat, Real]](criticalParts[1], "z")
					V, space := a.LetAs[Set[Fun[Nat, Real]]]("V", "{y:num → real | vec⟨m⟩(y)}")
					P, jacobianF := a.LetAs[Fun2[Nat, Nat, Real]]("P", "vec_jacobian_matrix⟨n, m⟩(F, x)")
					Q, jacobianL := a.LetAs[Fun2[Nat, Nat, Real]]("Q", "vec_jacobian_matrix⟨m, m⟩(L, F(x))")
					partsF := a.Conjuncts(
						a.Unfolded(smoothF, vec_smooth.SmoothMapOnDef),
						"F takes U into the m-vectors",
						"each coordinate of F is smooth on U")
					partsL := a.Conjuncts(
						a.Unfolded(smoothL, vec_smooth.SmoothMapOnDef),
						"L takes V into the m-vectors",
						"each coordinate of L is smooth on V")
					intoV := a.Have(
						"F takes U into V",
						"∀y:(num → real). y ∈ U ⇒ F(y) ∈ V",
						BySets(space, partsF[0]))
					mapsSpace := a.Have(
						"L takes m-vectors to m-vectors",
						"∀w:(num → real). vec⟨m⟩(w) ⇒ vec⟨m⟩(L(w))",
						BySets(space, partsL[0]))
					openV := a.Have(
						"V, the whole of ℝᵐ, is open",
						"V ∈ euclidean_topology(m)",
						By(space, euclidean_topology.EuclideanSpaceOpen.At(m)))
					chain := a.Have(
						"by the chain rule the Jacobian of L ∘ F at x is Q P, F and L being continuously differentiable",
						"vec_jacobian_matrix⟨n, m⟩(L ∘ F, x) = matrix_mul(m, Q, P)",
						By(
							Normalized,
							jacobianF,
							jacobianL,
							open,
							openV,
							intoV,
							inU,
							smoothF,
							smoothL,
							At(vec_smooth.VecSmoothMapClassOne, n, m, U, F),
							At(vec_smooth.VecSmoothMapClassOne, m, m, V, L),
							At(vec_smooth.JacobianChain, n, m, m, U, V, F, L, x)))
					selfDerivative := a.Have(
						"L, being linear on ℝᵐ, is its own derivative at the m-vector F(x)",
						"vec_derivative_at⟨m, m⟩(L, F(x), L)",
						By(
							inU,
							partsF[0],
							linear,
							mapsSpace,
							At(vec_derivative.VecDerivativeLinear, m, m, L, a.TermAs[Fun[Nat, Real]]("F(x)"))))
					actsAsDerivative := a.Have(
						"Q acts as the derivative of L at F(x), L being continuously differentiable on the open V",
						"vec_derivative_at⟨m, m⟩(L, F(x), matrix_act⟨m⟩(Q))",
						By(
							Normalized,
							jacobianL,
							openV,
							inU,
							intoV,
							smoothL,
							At(vec_smooth.VecSmoothMapClassOne, m, m, V, L),
							At(vec_smooth.JacobianDerivative, m, m, V, L, a.TermAs[Fun[Nat, Real]]("F(x)"))))
					throughL := a.Have(
						"the Jacobian of L ∘ F at x sends v to Q (P v), which is L(P v), the two derivatives of L agreeing",
						"∀v:(num → real). matrix_act⟨n⟩(vec_jacobian_matrix⟨n, m⟩(L ∘ F, x), v) = L(matrix_act⟨n⟩(P, v))",
						Derive(func(b *Argument) {
							v := b.FixAs[Fun[Nat, Real]]("v")
							b.Show(
								"Q P v = Q (P v), and Q agrees with L at the m-vector P v",
								By(
									chain,
									selfDerivative,
									actsAsDerivative,
									jacobianF,
									At(vec_smooth.JacobianIsMatrix, n, m, F, x),
									At(matrix.MatrixActVec.Read(real_ring.CommRing), m, n, P, v),
									At(matrix.MatrixActAssoc.Read(real_ring.CommRing), m, n, Q, P, v),
									At(
										vec_derivative.VecDerivativeUnique,
										m,
										m,
										L,
										b.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("matrix_act⟨m⟩(Q)"),
										L,
										b.TermAs[Fun[Nat, Real]]("F(x)"),
										b.TermAs[Fun[Nat, Real]]("matrix_act⟨n⟩(P, v)"))))
						}))
					cancels := a.Unfolded(oneToOne, functions.InjectiveOnDef)
					missedThrough := a.Have(
						"the Jacobian of L ∘ F misses L(z): L(P v) = L(z) would give P v = z, L being one-to-one on ℝᵐ",
						"∀v:(num → real). vec⟨n⟩(v) ⇒ matrix_act⟨n⟩(vec_jacobian_matrix⟨n, m⟩(L ∘ F, x), v) ≠ L(z)",
						Derive(func(b *Argument) {
							v := b.FixAs[Fun[Nat, Real]]("v")
							inDomain := b.Assume()
							image := b.Have(
								"P v is an m-vector, P being m × n",
								"vec⟨m⟩(matrix_act⟨n⟩(P, v))",
								By(
									inDomain,
									jacobianF,
									At(vec_smooth.JacobianIsMatrix, n, m, F, x),
									At(matrix.MatrixActVec.Read(real_ring.CommRing), m, n, P, v)))
							inV := b.Have(
								"so P v and z both lie in V, the m-vectors",
								"matrix_act⟨n⟩(P, v) ∈ V ∧ z ∈ V",
								BySets(space, image, missed))
							b.Show(
								"P v ≠ z, so L(P v) ≠ L(z)",
								By(
									inDomain,
									missed,
									inV,
									throughL.At(v),
									cancels.At(b.TermAs[Fun[Nat, Real]]("matrix_act⟨n⟩(P, v)"), z)))
						}))
					a.Show(
						"x is an n-vector at which the Jacobian of L ∘ F misses the m-vector L(z)",
						Simp(Fwd(CriticalPointDef)),
						SplitConj(
							Case(
								"x is an n-vector, being critical for F",
								By(vectorX)),
							Case(
								"L(z) is an m-vector that the Jacobian of L ∘ F at x misses",
								Witness(a.TermAs[Fun[Nat, Real]]("L(z)")),
								By(missed, mapsSpace, missedThrough))))
				})

			return ctx.Theorem(headline,
				func(
					arg *Argument,
					n, m *Expr[Nat],
					U *Expr[Set[Fun[Nat, Real]]],
					F *Arrow2[Fun[Nat, Real], Nat, Real],
					a *Arrow[Nat, Real],
					i, j *Expr[Nat],
					open, smooth, aInU, row, column, pivot, sard Fact,
				) {
					type point = Fun[Nat, Real]
					type pointMap = Fun2[point, Nat, Real]
					source := arg.TermAs[Nat]("n + 1")
					target := arg.TermAs[Nat]("m + 1")
					// g is the i-th coordinate of F, the one whose j-th partial at a is nonzero.
					g, coordinate := arg.LetAs[Fun[point, Real]]("g", "λx:(num → real). F(x, i)")
					smoothPivot := arg.Have(
						"g is smooth on U, a coordinate of F, and ∂ⱼg(a) is the nonzero Jacobian entry (i, j) of F",
						"vec_smooth_on⟨n + 1⟩(U, g) ∧ partial_derivative(g, j, a) ≠ &0",
						By(
							coordinate,
							smooth,
							row,
							column,
							pivot,
							At(vec_smooth.SmoothMapOnDef, source, target, U, F),
							At(vec_smooth.JacobianMatrixDef, source, target, F, a, i, j)))
					// The scalar chart: near a, a smooth K, inverse to H on V, turns g into the last coordinate.
					V, W, _, K, chart := arg.Unpack4As[Set[point], Set[point], pointMap, pointMap](
						GroupPremises(column, open, smoothPivot, aInU, ScalarSubmersionChart.At(n, j, U, g, a)),
						"V",
						"W",
						"H",
						"K")
					parts := arg.Conjuncts(
						chart,
						"V is open",
						"W is open",
						"a lies in V",
						"V lies in U",
						"K is smooth on W",
						"H takes V into W, and K takes it back",
						"K takes W into V, where g ∘ K is the last coordinate")
					openV, openW, aInV, insideU, smoothK, inverse, flattens :=
						parts[0], parts[1], parts[2], parts[3], parts[4], parts[5], parts[6]
					arg.Take(V)
					chartIntoU := arg.Have(
						"K takes W into V, which lies in U",
						"∀y:(num → real). y ∈ W ⇒ K(y) ∈ U",
						BySets(flattens, insideU))
					composite := arg.TermAs[pointMap]("F ∘ K")
					smoothComposite := arg.Have(
						"F ∘ K is smooth on W, a composite of smooth maps",
						"vec_smooth_map_on⟨n + 1, m + 1⟩(W, F ∘ K)",
						By(
							open,
							smooth,
							openW,
							smoothK,
							chartIntoU,
							At(vec_smooth.SmoothMapCompose, source, source, target, W, U, K, F)))
					// S is ℝᵐ⁺¹, and L swaps the output coordinates i and m, so that the coordinate g of
					// F comes last.
					S, space := arg.LetAs[Set[point]]("S", "{z:num → real | vec⟨m + 1⟩(z)}")
					L, swap := arg.LetAs[pointMap]("L", "λx:(num → real). λk:num. x(COND(k = i, m, COND(k = m, i, k)))")
					lastIndex := arg.Have(
						"m is the last output index",
						"m < m + 1",
						ByArith())
					swapLaws := arg.Have(
						"L, exchanging two coordinates of ℝᵐ⁺¹, is a smooth linear involution of it",
						"vec_linear(L) ∧ (∀x:(num → real). L(L(x)) = x) ∧ vec_smooth_map_on⟨m + 1, m + 1⟩(S, L)",
						Simp(Fwd(space), Fwd(swap)),
						By(row, lastIndex, vec_smooth.CoordinateSwap.At(target, i, m)))
					oneToOne := arg.Have(
						"L is one-to-one on S, being its own inverse",
						"injective_on(S, L)",
						By(swapLaws, functions.InjectiveOnDef.At(S, L)))
					intoS := arg.Have(
						"F ∘ K takes W into S, its values being (m + 1)-vectors",
						"∀y:(num → real). y ∈ W ⇒ (F ∘ K)(y) ∈ S",
						BySets(space, smoothComposite, At(vec_smooth.SmoothMapOnDef, source, target, W, composite)))
					// G is F read in the chart, its outputs i and m exchanged.
					G, straightened := arg.LetAs[pointMap]("G", "L ∘ (F ∘ K)")
					smoothG := arg.Have(
						"G is smooth on W: L is smooth on S, open as the whole of ℝᵐ⁺¹, and F ∘ K takes W into S",
						"vec_smooth_map_on⟨n + 1, m + 1⟩(W, G)",
						Simp(Fwd(straightened)),
						By(
							openW,
							smoothComposite,
							intoS,
							swapLaws,
							space,
							euclidean_topology.EuclideanSpaceOpen.At(target),
							At(vec_smooth.SmoothMapCompose, source, target, target, W, S, composite, L)))
					lastCoordinate := arg.Have(
						"the last coordinate of G is g read through K, which is the last coordinate of the point",
						"∀y:(num → real). y ∈ W ⇒ G(y, m) = y(n)",
						Derive(func(b *Argument) {
							y := b.FixAs[point]("y")
							inW := b.Assume()
							swapped := b.Have(
								"L reads coordinate i into the last place m",
								"COND(m = i, m, COND(m = m, i, m)) = i",
								ByArith())
							b.Show(
								"G(y, m) = F(K(y), i) = g(K(y)) = y(n)",
								Simp(Fwd(swap), Fwd(straightened), Fwd(functions.ComposeApply)),
								By(Normalized, coordinate, swapped, inW, flattens.At(y)))
						}))
					_, criticalG := arg.LetAs[Set[point]](
						"C", "{y:num → real | y ∈ W ∧ vec_critical_point⟨n + 1, m + 1⟩(G, y)}")
					nullStraightened := arg.Have(
						"the critical image of G is null: its last coordinate is that "+
							"of the point, and Sard one dimension down nulls each slice",
						"vec_null_set⟨m + 1⟩(image(G, C))",
						Simp(Fwd(criticalG)),
						By(openW, smoothG, lastCoordinate, sard, At(straightenedCriticalImageNull, n, m, W, G)))
					nullSwapped := arg.Have(
						"so is its image under the exchange L",
						"vec_null_set⟨m + 1⟩(image(L, image(G, C)))",
						Simp(Fwd(swap)),
						By(
							row,
							lastIndex,
							nullStraightened,
							vec_null.NullSwapCoordinates.At(target, i, m, arg.TermAs[Set[point]]("image(G, C)"))))
					_, criticalF := arg.LetAs[Set[point]](
						"T", "{x:num → real | x ∈ V ∧ vec_critical_point⟨n + 1, m + 1⟩(F, x)}")
					transported := arg.Have(
						"H carries a critical point x of F in V to a critical "+
							"point of G, at which L ∘ G takes the value F(x)",
						"∀x:(num → real). x ∈ T ⇒ H(x) ∈ C ∧ L(G(H(x))) = F(x)",
						Derive(func(b *Argument) {
							x := b.FixAs[point]("x")
							atX := b.Conjuncts(
								b.Simplified(b.Assume(), Fwd(criticalF)),
								"x lies in V",
								"x is critical for F")
							inV, criticalX := atX[0], atX[1]
							y, chartPoint := b.LetAs[point]("y", "H(x)")
							back := b.Have(
								"H takes x into W, and K takes y back to x",
								"y ∈ W ∧ K(y) = x",
								Simp(Fwd(chartPoint)),
								By(inV, inverse.At(x)))
							criticalComposite := b.Have(
								"y is critical for F ∘ K, K(y) = x being critical for F",
								"vec_critical_point⟨n + 1, m + 1⟩(F ∘ K, y)",
								By(
									open,
									smooth,
									openW,
									smoothK,
									chartIntoU,
									back,
									criticalX,
									At(criticalPrecomposition, source, source, target, W, U, K, F, y)))
							criticalY := b.Have(
								"y is critical for G = L ∘ (F ∘ K), L being smooth, linear and one-to-one on S",
								"vec_critical_point⟨n + 1, m + 1⟩(G, y)",
								Simp(Fwd(straightened)),
								By(
									openW,
									smoothComposite,
									swapLaws,
									oneToOne,
									space,
									back,
									criticalComposite,
									At(criticalPostcomposition, source, target, W, composite, L, y)))
							value := b.Have(
								"L(G(y)) = L(L(F(K(y)))) = F(K(y)) = F(x), L being an involution",
								"L(G(y)) = F(x)",
								Simp(Fwd(straightened), Fwd(functions.ComposeApply)),
								By(Normalized, swapLaws, back))
							b.Show(
								"so y lies in C, the critical points of G in W",
								BySets(criticalG, back, criticalY, value))
						}))
					covered := arg.Have(
						"so the critical image of F on V lies in the image under L of the critical image of G",
						"image(F, T) ⊆ image(L, image(G, C))",
						BySets(transported))
					arg.Show(
						"V is an open neighbourhood of a in U, on which the critical image of F lies in a null set",
						By(
							openV,
							aInV,
							insideU,
							covered,
							nullSwapped,
							vec_null.NullSubset.At(
								target,
								arg.TermAs[Set[point]]("image(F, T)"),
								arg.TermAs[Set[point]]("image(L, image(G, C))"))))
				})
		}),
})}
