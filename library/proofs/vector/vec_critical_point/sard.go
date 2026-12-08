package vec_critical_point

import (
	. "github.com/euc-ai/xugo/library/authoring"

	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"

	"github.com/euc-ai/xugo/library/proofs/real/real_ring"

	"github.com/euc-ai/xugo/library/proofs/sets/functions"

	"github.com/euc-ai/xugo/library/proofs/sets/set_image"

	"github.com/euc-ai/xugo/library/proofs/vector/dot"

	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"

	"github.com/euc-ai/xugo/library/proofs/vector/vec_null"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// SmoothSard — the critical values of a smooth map from an open set of ℝⁿ
// into ℝᵐ form a null set. The proof is induction on n. At n = 0 every m is
// 0 or exceeds n, and both cases are immediate: a map into ℝ⁰ has no
// critical points, and a map into a space of higher dimension has null
// image. One dimension up only m = 0 is immediate, and the critical points
// split by whether some Jacobian entry is nonzero. Near a point with a
// nonzero entry a chart straightens one coordinate, and Sard with source and
// target both one dimension lower makes the critical values null nearby. The
// points where the Jacobian vanishes split into strata by the order to which
// their partials vanish: each stratum but the deepest lies near each of its
// points on a hypersurface, where Sard with only the source one dimension
// lower applies, and the deepest is flat enough for the Taylor estimate.
var SmoothSard = smoothSardThm{family.Add(registry.ProofEntry{
	Name: "SmoothSard",
	Key:  "prop_e3a67679b41ce190",
	Reading: "U is open in ℝⁿ, f is smooth on U with values in ℝᵐ, a critical point is a " +
		"point of U at which the m × n Jacobian is not onto ℝᵐ, and a null set is one covered " +
		"by countably many cubes of total volume below any ε > 0. For n < m every point of U is " +
		"critical, so the statement says the whole image f(U) is null. For m = 0 no point is " +
		"critical, the Jacobian being onto ℝ⁰ = {0}, and the empty set is the one null set of ℝ⁰.",
	Build: family.Sections(Statement{
		Binders: "∀n m:num. ∀U:set(num → real). ∀f:((num → real) → (num → real)).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"vec_smooth_map_on⟨n, m⟩(U, f)",
		},
		Conclusion: "vec_null_set⟨m⟩(«criticalValues»(n, m, U, f))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// A smooth map into a space of higher dimension has null image: it
			// is of class C¹, so Lipschitz near each point, and a locally
			// Lipschitz map from ℝⁿ into ℝᵐ with n < m has null image.
			lowerDimensionalSmoothImageNull := ctx.Lemma(Statement{
				Binders: "∀n m:num. ∀U:set(num → real). ∀f:((num → real) → num → real).",
				Hypotheses: []string{
					"n < m",
					"U ∈ euclidean_topology(n)",
					"vec_smooth_map_on⟨n, m⟩(U, f)",
				},
				Conclusion: "vec_null_set⟨m⟩(image(f, U))",
			},
				func(
					a *Argument,
					n, m *Expr[Nat],
					U *Expr[Set[Fun[Nat, Real]]],
					f *VecFun[Real, DimN, DimM],
					lower, open, smooth Fact,
				) {
					values := a.Conjuncts(
						a.Unfolded(smooth, vec_smooth.SmoothMapOnDef),
						"f takes U into the m-vectors",
						"each coordinate of f is smooth on U")[0]
					lipschitz := a.Have(
						"f is of class C¹, hence Lipschitz on an open neighbourhood of each point of U",
						Statement{
							Binders: "∀x:(num → real).",
							Hypotheses: []string{
								"x ∈ U",
							},
							Conclusion: "∃V:set(num → real). " +
								"    V ∈ euclidean_topology(n) ∧ " +
								"    x ∈ V ∧ " +
								"    V ⊆ U ∧ " +
								"    lipschitz_map(V, vec_dist⟨n⟩, {y:num → real | vec⟨m⟩(y)}, vec_dist⟨m⟩, f)",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Real]]()
							inU := b.Assume()
							b.Show(
								"a smooth map is of class C¹, and a map of class C¹ is Lipschitz near each point",
								By(
									open,
									values,
									inU,
									smooth,
									vec_smooth.VecSmoothMapClassOne.At(U, f),
									vec_smooth.ContinuouslyDifferentiableLocallyLipschitz.At(U, f, x)))
						}))
					a.Show(
						"a locally Lipschitz map into a space of higher dimension has null image",
						By(lower, open, lipschitz, vec_null.LowerDimensionalImageNull.At(n, m, U, f)))
				})
			// Where m = 0 or n < m the critical values are null: a map into ℝ⁰
			// has none, and for n < m they lie in the image, null by the
			// section above.
			easyDimensionsNull := ctx.Lemma(Statement{
				Binders: "∀n m:num. ∀U:set(num → real). ∀f:((num → real) → num → real).",
				Hypotheses: []string{
					"m = 0 ∨ n < m",
					"U ∈ euclidean_topology(n)",
					"vec_smooth_map_on⟨n, m⟩(U, f)",
				},
				Conclusion: "vec_null_set⟨m⟩(«criticalValues»(n, m, U, f))",
			},
				func(
					a *Argument,
					n, m *Expr[Nat],
					U *Expr[Set[Fun[Nat, Real]]],
					f *Arrow2[Fun[Nat, Real], Nat, Real],
					easy, open, smooth Fact,
				) {
					a.Show(
						"m = 0 or n < m",
						easy.SplitDisj(
							LeftHolds(
								"m = 0: a map into ℝ⁰ has no critical points",
								Given(func(b *Argument, zero Fact) {
									none := b.Have(
										"no point is critical for a map into ℝ⁰",
										"«criticalValues»(n, 0, U, f) = ∅",
										BySets(At(CriticalPointNotZeroTarget, n, f)))
									b.Show(
										"so the critical values form the empty set, which is null",
										zero.Rw(),
										none.Rw(),
										Cite(vec_null.NullEmpty))
								})),
							RightHolds(
								"n < m: the whole image of U is null",
								Given(func(b *Argument, lower Fact) {
									part := b.Have(
										"the critical values are part of the image of U",
										"«criticalValues»(n, m, U, f) ⊆ image(f, U)",
										BySets())
									b.Show(
										"and a part of a null set is null",
										By(lower, open, smooth, part, At(lowerDimensionalSmoothImageNull, n, m, U, f), vec_null.NullSubset))
								}))))
				})
			// The critical points with a nonzero Jacobian entry have null image:
			// each has a neighbourhood on which the critical image is null, by
			// Sard with source and target one dimension lower, and countably
			// many of the neighbourhoods cover them.
			nonzeroJacobianCriticalImageNull := ctx.Lemma(Statement{
				Binders: "∀n m:num. ∀U:set(num → real). ∀f:((num → real) → num → real).",
				Hypotheses: []string{
					"U ∈ euclidean_topology(n + 1)",
					"vec_smooth_map_on⟨n + 1, m + 1⟩(U, f)",
					"«sardAt»(n, m)",
				},
				Conclusion: "vec_null_set⟨m + 1⟩(image(f, «nonzeroJacobian»))",
				Abbrev: Abbrev{
					{Name: "nonzeroJacobian", Text: "{x:num → real | " +
						"    x ∈ U ∧ " +
						"    vec_critical_point⟨n + 1, m + 1⟩(f, x) ∧ " +
						"    (∃i j:num. i < m + 1 ∧ j < n + 1 ∧ vec_jacobian_matrix⟨n + 1, m + 1⟩(f, x, i, j) ≠ &0)}"},
				},
			},
				func(
					a *Argument,
					n, m *Expr[Nat],
					U *Expr[Set[Fun[Nat, Real]]],
					f *Arrow2[Fun[Nat, Real], Nat, Real],
					open, smooth, sardBelow Fact,
				) {
					inSpace := a.Have(
						"these points lie in ℝⁿ⁺¹, U being open there",
						"«nonzeroJacobian» ⊆ ⋃euclidean_topology(n + 1)",
						BySets(
							open,
							euclidean_topology.OpenSubsetSpace.At(a.TermAs[Nat]("n + 1"), U),
							euclidean_topology.EuclideanSpace.At(a.TermAs[Nat]("n + 1"))))
					local := a.Have(
						"each of them has an open neighbourhood V such that those in V have null image",
						Statement{
							Binders: "∀x:(num → real).",
							Hypotheses: []string{
								"x ∈ «nonzeroJacobian»",
							},
							Conclusion: "∃V:set(num → real). " +
								"    V ∈ euclidean_topology(n + 1) ∧ x ∈ V ∧ vec_null_set⟨m + 1⟩(image(f, «nonzeroJacobian» ∩ V))",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Real]]("x")
							at := b.Conjuncts(
								b.Assume(),
								"x lies in U",
								"x is a critical point of f",
								"some entry of the Jacobian at x is nonzero")
							i, j, entry := b.Unpack2As[Nat, Nat](at[2], "i", "j")
							V, near := b.UnpackAs[Set[Fun[Nat, Real]]](
								GroupPremises(
									open,
									smooth,
									at[0],
									entry,
									sardBelow,
									NonzeroPartialCriticalImageLocalNull.At(n, m, U, f, x, i, j)),
								"V")
							inside := b.Have(
								"those of the points in V are critical points of f in V",
								"«nonzeroJacobian» ∩ V ⊆ {y:num → real | y ∈ V ∧ vec_critical_point⟨n + 1, m + 1⟩(f, y)}",
								BySets())
							b.Take(V)
							b.Show(
								"the critical values of f in V are null, and those of the points in V are among them",
								By(near, inside, set_image.ImageSubset, vec_null.NullSubset))
						}))
					a.Show(
						"so the image of all of them is null",
						By(inSpace, local, LocalNullImage))
				})
			// An n-vector where the Jacobian vanishes is critical when m is
			// positive: the zero matrix misses the first basis vector of ℝᵐ.
			zeroJacobianCritical := ctx.Lemma(Statement{
				Binders: "∀n m:num. ∀F:((num → real) → num → real). ∀x:(num → real).",
				Hypotheses: []string{
					"0 < m",
					"vec⟨n⟩(x)",
					"vec_jacobian_matrix⟨n, m⟩(F, x) = λi:num. λj:num. &0",
				},
				Conclusion: "vec_critical_point⟨n, m⟩(F, x)",
			},
				func(
					a *Argument,
					n, m *Expr[Nat],
					F *Arrow2[Fun[Nat, Real], Nat, Real],
					x *Arrow[Nat, Real],
					positive, isVector, vanishing Fact,
				) {
					inTarget := a.Have(
						"the first basis vector e₀ is an m-vector, m being positive",
						"vec⟨m⟩(basis_vector(0))",
						By(
							positive,
							vec_space.VecBasisVector.At(a.TermAs[Real]("&0"), a.TermAs[Real]("&1"), m, a.TermAs[Nat]("0"))))
					never := a.Have(
						"the zero Jacobian takes every n-vector to zero, never to e₀",
						"∀v:(num → real). vec⟨n⟩(v) ⇒ matrix_act⟨n⟩(vec_jacobian_matrix⟨n, m⟩(F, x), v) ≠ basis_vector(0)",
						Derive(func(b *Argument) {
							v := b.VecFixAs[Real, DimN]("v")
							b.Assume()
							pairsZero := b.Simplified(dot.ZeroLeft.Read(real_ring.CommRing).At(v), Fwd(vec_space.VecZeroDef))
							rowZero := b.Have(
								"the first row of the zero Jacobian pairs v to zero",
								"matrix_act⟨n⟩(vec_jacobian_matrix⟨n, m⟩(F, x), v, 0) = &0",
								Simp(Fwd(vanishing), Fwd(matrix.MatrixActDef)),
								By(pairsZero))
							unit := b.Have(
								"the first coordinate of e₀ is one",
								"basis_vector(0, 0) = &1",
								Simp(Fwd(vec_space.BasisVectorDef)),
								ByArith())
							contrary := b.SupposeNot()
							zeroIsOne := b.Have(
								"the image of v and e₀ would agree at their first coordinate, making 0 = 1",
								"&0 = &1",
								By(contrary, unit, rowZero))
							b.Show(
								"but 0 ≠ 1",
								ByArith(zeroIsOne))
						}))
					missed := a.Have(
						"so the Jacobian misses an m-vector, e₀",
						"∃y:(num → real). "+
							"    vec⟨m⟩(y) ∧ "+
							"    (∀v:(num → real). vec⟨n⟩(v) ⇒ matrix_act⟨n⟩(vec_jacobian_matrix⟨n, m⟩(F, x), v) ≠ y)",
						Witness(a.TermAs[Fun[Nat, Real]]("basis_vector(0)")),
						By(inTarget, never))
					a.Show(
						"x is an n-vector at which the Jacobian misses an m-vector",
						Simp(Fwd(CriticalPointDef)),
						By(isVector, missed))
				})
			// Critical points S of F on which a smooth g vanishes, g having a
			// nonzero partial at a point a of S, have null image near a: a
			// chart near a flattens the zero set of g into a slice of ℝⁿ, the
			// points of S are critical points of F read on the slice, and Sard
			// with only the source one dimension lower applies.
			scalarZeroLevelImageNull := ctx.Lemma(Statement{
				Binders: "∀n m j:num. " +
					"∀U S:set(num → real). " +
					"∀F:((num → real) → num → real). " +
					"∀g:((num → real) → real). " +
					"∀a:(num → real).",
				Hypotheses: []string{
					"j < n + 1",
					"U ∈ euclidean_topology(n + 1)",
					"vec_smooth_map_on⟨n + 1, m⟩(U, F)",
					"vec_smooth_on⟨n + 1⟩(U, g)",
					"S ⊆ U",
					"a ∈ S",
					"partial_derivative(g, j, a) ≠ &0",
					"∀x:(num → real). x ∈ S ⇒ g(x) = &0 ∧ vec_critical_point⟨n + 1, m⟩(F, x)",
					"«sardAt»(n, m)",
				},
				Conclusion: "∃V:set(num → real). " +
					"    V ∈ euclidean_topology(n + 1) ∧ a ∈ V ∧ vec_null_set⟨m⟩(image(F, S ∩ V))",
			},
				func(
					arg *Argument,
					n, m, j *Expr[Nat],
					U, S *Expr[Set[Fun[Nat, Real]]],
					F *Arrow2[Fun[Nat, Real], Nat, Real],
					g *Arrow[Fun[Nat, Real], Real],
					a *Arrow[Nat, Real],
					below, open, smoothF, smoothG, inside, inS, nonzero, flat, sardBelow Fact,
				) {
					aInU := arg.Have(
						"a lies in U",
						"a ∈ U",
						BySets(inside, inS))
					// g has a nonzero partial at a ∈ U, so a smooth chart K near a turns g into the last coordinate.
					V, W, _, K, chart := arg.Unpack4As[Set[Fun[Nat, Real]], Set[Fun[Nat, Real]], Fun2[Fun[Nat, Real], Nat, Real], Fun2[Fun[Nat, Real], Nat, Real]](
						GroupPremises(below, open, smoothG, aInU, nonzero, ScalarSubmersionChart.At(n, j, U, g, a)),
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
					openV, openW, aInV, inU, smoothK, inverse, flattens :=
						parts[0], parts[1], parts[2], parts[3], parts[4], parts[5], parts[6]
					arg.Take(V)
					// E appends a zero last coordinate, T is the slice of n-vectors E carries into W,
					// P = K ∘ E parametrizes the zero set of g near a, and Q = F ∘ P is F read on the slice.
					E, appendZero := arg.LetAs[Fun2[Fun[Nat, Real], Nat, Real]](
						"E", "λu:(num → real). «append»(u, &0)")
					T, slice := arg.LetAs[Set[Fun[Nat, Real]]]("T", "{u:num → real | vec⟨n⟩(u) ∧ E(u) ∈ W}")
					P, parametrization := arg.LetAs[Fun2[Fun[Nat, Real], Nat, Real]]("P", "K ∘ E")
					Q, restriction := arg.LetAs[Fun2[Fun[Nat, Real], Nat, Real]]("Q", "F ∘ P")
					sliceOpen := arg.Have(
						"the slice of the open set W at last coordinate 0 is open in ℝⁿ, and appending 0 is smooth on it",
						"T ∈ euclidean_topology(n) ∧ vec_smooth_map_on⟨n, n + 1⟩(T, E)",
						Simp(Fwd(slice), Fwd(appendZero)),
						By(openW, coordinateSliceDomain.At(n, arg.TermAs[Real]("&0"), W)))
					sliceParts := arg.Conjuncts(
						sliceOpen,
						"T is open",
						"E is smooth on T")
					openT, smoothE := sliceParts[0], sliceParts[1]
					intoW := arg.Have(
						"E takes the slice into W",
						"∀u:(num → real). u ∈ T ⇒ E(u) ∈ W",
						BySets(slice))
					smoothP := arg.Have(
						"P = K ∘ E is smooth on T, a composite of smooth maps",
						"vec_smooth_map_on⟨n, n + 1⟩(T, P)",
						Simp(Fwd(parametrization)),
						By(
							openT,
							openW,
							smoothE,
							intoW,
							smoothK,
							At(vec_smooth.SmoothMapCompose, n, arg.TermAs[Nat]("n + 1"), arg.TermAs[Nat]("n + 1"), T, W, E, K)))
					intoU := arg.Have(
						"P takes the slice into U, as K takes W into V ⊆ U",
						"∀u:(num → real). u ∈ T ⇒ P(u) ∈ U",
						Simp(Fwd(parametrization), Fwd(functions.ComposeApply)),
						BySets(intoW, flattens, inU))
					smoothQ := arg.Have(
						"Q = F ∘ P is smooth on T",
						"vec_smooth_map_on⟨n, m⟩(T, Q)",
						Simp(Fwd(restriction)),
						By(
							openT,
							open,
							smoothP,
							intoU,
							smoothF,
							At(vec_smooth.SmoothMapCompose, n, arg.TermAs[Nat]("n + 1"), m, T, U, P, F)))
					_, critical := arg.LetAs[Set[Fun[Nat, Real]]](
						"C", "{u:num → real | u ∈ T ∧ vec_critical_point⟨n, m⟩(Q, u)}")
					criticalValuesNull := arg.Have(
						"by Sard's theorem in dimension n, the critical values of Q form a null set",
						"vec_null_set⟨m⟩(image(Q, C))",
						Simp(Fwd(critical)),
						By(openT, smoothQ, sardBelow.At(T, Q)))
					onSlice := arg.Have(
						"each zero of g in V is P(u) for u in the slice: u "+
							"is H(x) with its last coordinate, g(x) = 0, dropped",
						"∀x:(num → real). x ∈ V ∧ g(x) = &0 ⇒ ∃u:(num → real). u ∈ T ∧ P(u) = x",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Real]]("x")
							zeroInV := b.Conjuncts(
								b.Assume(),
								"x lies in V",
								"g vanishes at x")
							inV, zero := zeroInV[0], zeroInV[1]
							y, chartPoint := b.LetAs[Fun[Nat, Real]]("y", "H(x)")
							back := b.Have(
								"H takes x into W, and K takes y back to x",
								"y ∈ W ∧ K(y) = x",
								Simp(Fwd(chartPoint)),
								By(inV, inverse.At(x)))
							last := b.Have(
								"the last coordinate of y is g(K(y)) = g(x) = 0",
								"y(n) = &0",
								By(Normalized, back, zero, flattens.At(y)))
							isVector := b.Have(
								"y lies in the open set W of ℝⁿ⁺¹, so it is an (n + 1)-vector",
								"vec⟨n + 1⟩(y)",
								BySets(back, openW, euclidean_topology.OpenSubsetSpace.At(b.TermAs[Nat]("n + 1"), W)))
							u, truncation := b.LetAs[Fun[Nat, Real]]("u", "λi:num. COND(i < n, y(i), &0)")
							restored := b.Have(
								"u, the first n coordinates of y, is an n-vector, and appending 0 to it gives y back",
								"vec⟨n⟩(u) ∧ E(u) = y",
								Simp(Fwd(truncation), Fwd(appendZero)),
								By(isVector, last, euclidean_topology.AppendTruncation.At(n, y, b.TermAs[Real]("&0"))))
							inT := b.Have(
								"u lies in the slice, as E(u) = y lies in W",
								"u ∈ T",
								BySets(slice, restored, back))
							b.Take(u)
							b.Show(
								"P(u) = K(E(u)) = K(y) = x",
								Simp(Fwd(parametrization), Fwd(functions.ComposeApply)),
								By(Normalized, inT, restored, back))
						}))
					lifts := arg.Have(
						"each point of S ∩ V is P(u) for a critical point u of Q, with Q(u) = F(x)",
						"∀x:(num → real). x ∈ S ∩ V ⇒ ∃u:(num → real). u ∈ C ∧ Q(u) = F(x)",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Real]]("x")
							inSV := b.Assume()
							inBoth := b.Have(
								"x lies in S and in V",
								"x ∈ S ∧ x ∈ V",
								BySets(inSV))
							level := b.Have(
								"g vanishes at x, a point of S, and x is critical for F",
								"g(x) = &0 ∧ vec_critical_point⟨n + 1, m⟩(F, x)",
								By(inBoth, flat.At(x)))
							u, lift := b.UnpackAs[Fun[Nat, Real]](GroupPremises(inBoth, level, onSlice.At(x)), "u")
							onU := b.Conjuncts(
								lift,
								"u lies in the slice",
								"P(u) = x")
							inT, atX := onU[0], onU[1]
							criticalAtU := b.Have(
								"P(u) = x is critical for F",
								"vec_critical_point⟨n + 1, m⟩(F, P(u))",
								Simp(Fwd(atX)),
								By(level))
							isCritical := b.Have(
								"so u is critical for Q = F ∘ P, precomposing with the smooth P keeping a critical point",
								"vec_critical_point⟨n, m⟩(Q, u)",
								Simp(Fwd(restriction)),
								By(
									openT,
									open,
									smoothP,
									smoothF,
									intoU,
									inT,
									criticalAtU,
									At(criticalPrecomposition, n, b.TermAs[Nat]("n + 1"), m, T, U, P, F, u)))
							value := b.Have(
								"Q(u) = F(P(u)) = F(x)",
								"Q(u) = F(x)",
								Simp(Fwd(restriction), Fwd(functions.ComposeApply), Fwd(atX)),
								TrivialNormalized())
							b.Take(u)
							b.Show(
								"u is a critical point of Q in the slice, and Q(u) = F(x)",
								BySets(critical, inT, isCritical, value))
						}))
					covered := arg.Have(
						"so F takes S ∩ V into the critical values of Q",
						"image(F, S ∩ V) ⊆ image(Q, C)",
						BySets(lifts))
					arg.Show(
						"V is an open neighbourhood of a, and F(S ∩ V) lies in a null set",
						By(
							openV,
							aInV,
							covered,
							criticalValuesNull,
							vec_null.NullSubset.At(
								m,
								arg.TermAs[Set[Fun[Nat, Real]]]("image(F, S ∩ V)"),
								arg.TermAs[Set[Fun[Nat, Real]]]("image(Q, C)"))))
				})
			// Where the strata S(j) ∖ S(j + 1) of positive index have null
			// images, so has S(1) once S(k + 1) has: S(j) lies in its stratum
			// together with S(j + 1), and induction on k peels the strata off
			// one at a time.
			peelNullStrata := ctx.Lemma(Statement{
				Binders: "∀m:num. ∀F:((num → real) → num → real). ∀S:(num → set(num → real)). ∀k:num.",
				Hypotheses: []string{
					"∀j:num. 0 < j ⇒ vec_null_set⟨m⟩(image(F, S(j) ∖ S(suc(j))))",
					"vec_null_set⟨m⟩(image(F, S(suc(k))))",
				},
				Conclusion: "vec_null_set⟨m⟩(image(F, S(1)))",
			},
				func(
					a *Argument,
					m *Expr[Nat],
					F *Arrow2[Fun[Nat, Real], Nat, Real],
					S *Arrow[Nat, Set[Fun[Nat, Real]]],
					strata Fact,
				) {
					a.Induct("k")
					a.Base(
						"at k = 0, S(suc(0)) is S(1) itself",
						Simp(Fwd(nat_arith.OneIsSucZero)),
						Basic())
					a.Step(
						"S(suc(k)) lies in its stratum S(suc(k)) ∖ S(suc(suc(k))) together with S(suc(suc(k)))",
						func(b *Argument, peeled Fact) {
							k := b.TermAs[Nat]("k")
							deeper := b.Assume()
							stratum := b.TermAs[Set[Fun[Nat, Real]]]("image(F, S(suc(k)) ∖ S(suc(suc(k))))")
							next := b.TermAs[Set[Fun[Nat, Real]]]("image(F, S(suc(suc(k))))")
							union := b.Have(
								"the stratum at the positive index suc(k) has null "+
									"image, and so has its union with that of S(suc(suc(k)))",
								"vec_null_set⟨m⟩(image(F, S(suc(k)) ∖ S(suc(suc(k)))) ∪ image(F, S(suc(suc(k)))))",
								By(
									deeper,
									nat_order.ZeroLessThanSuc.At(k),
									strata.At(b.TermAs[Nat]("suc(k)")),
									vec_null.NullUnion.At(m, stratum, next)))
							covered := b.Have(
								"the image of S(suc(k)) lies in that union",
								"image(F, S(suc(k))) ⊆ image(F, S(suc(k)) ∖ S(suc(suc(k)))) ∪ image(F, S(suc(suc(k))))",
								BySets())
							b.Show(
								"so the image of S(suc(k)) is null, and by induction so is that of S(1)",
								By(
									covered,
									union,
									peeled,
									vec_null.NullSubset.At(
										m,
										b.TermAs[Set[Fun[Nat, Real]]]("image(F, S(suc(k)))"),
										b.TermAs[Set[Fun[Nat, Real]]]("image(F, S(suc(k)) ∖ S(suc(suc(k)))) ∪ image(F, S(suc(suc(k))))"))))
						})
				})
			// The stratum of order k, where the ordered partials vanish through
			// order k but not through order k + 1, has null image: near each of
			// its points an ordered partial of order k with a nonzero first
			// partial vanishes on the stratum, which so lies on a hypersurface,
			// and Sard with only the source one dimension lower applies there.
			consecutiveDerivativeStrataNull := ctx.Lemma(Statement{
				Binders: "∀n m:num. ∀U:set(num → real). ∀F:((num → real) → num → real). ∀k:num.",
				Hypotheses: []string{
					"0 < m",
					"U ∈ euclidean_topology(n + 1)",
					"vec_smooth_map_on⟨n + 1, m⟩(U, F)",
					"«sardAt»(n, m)",
					"0 < k",
				},
				Conclusion: "vec_null_set⟨m⟩( " +
					"    image(F, «vanishingTo»(n + 1, m, U, F, k) ∖ «vanishingTo»(n + 1, m, U, F, suc(k))))",
			},
				func(
					a *Argument,
					n, m *Expr[Nat],
					U *Expr[Set[Fun[Nat, Real]]],
					F *Arrow2[Fun[Nat, Real], Nat, Real],
					positive, open, smooth, sardBelow Fact,
					k *Expr[Nat],
					positiveK Fact,
				) {
					coordinates := a.Conjuncts(
						a.Unfolded(smooth, vec_smooth.SmoothMapOnDef),
						"F takes U into the m-vectors",
						"each coordinate of F is smooth on U")[1]
					S, stratum := a.LetAs[Set[Fun[Nat, Real]]](
						"S", "«vanishingTo»(n + 1, m, U, F, k) ∖ «vanishingTo»(n + 1, m, U, F, suc(k))")
					inside := a.Have(
						"S lies in U",
						"S ⊆ U",
						BySets(stratum))
					inSpace := a.Have(
						"so S lies in ℝⁿ⁺¹, U being open there",
						"S ⊆ ⋃euclidean_topology(n + 1)",
						BySets(
							inside,
							open,
							euclidean_topology.OpenSubsetSpace.At(a.TermAs[Nat]("n + 1"), U),
							euclidean_topology.EuclideanSpace.At(a.TermAs[Nat]("n + 1"))))
					vanishingOnS := a.Have(
						"at each point of S the ordered partials of orders 1 to k vanish, and one of order k + 1 does not",
						"∀z:(num → real). z ∈ S ⇒ «vanishes»(n + 1, m, F, k, z) ∧ ¬«vanishes»(n + 1, m, F, suc(k), z)",
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Real]]("z")
							inS := b.Assume()
							placed := b.Have(
								"z is a point of U where the ordered partials vanish through "+
									"order k, and not one where they vanish through order k + 1",
								"z ∈ «vanishingTo»(n + 1, m, U, F, k) ∧ z ∉ «vanishingTo»(n + 1, m, U, F, suc(k))",
								BySets(stratum, inS))
							b.Show(
								"so they vanish at z through order k, and not through order k + 1",
								By(placed))
						}))
					critical := a.Have(
						"each point of S is critical for F, F's Jacobian "+
							"vanishing there with the ordered partials of order 1 ≤ k",
						"∀z:(num → real). z ∈ S ⇒ vec_critical_point⟨n + 1, m⟩(F, z)",
						Derive(func(b *Argument) {
							z := b.FixAs[Fun[Nat, Real]]("z")
							inS := b.Assume()
							vanishing := b.Conjuncts(
								GroupPremises(inS, vanishingOnS.At(z)),
								"the ordered partials of orders 1 to k vanish at z",
								"one of order k + 1 does not")[0]
							jacobian := b.Have(
								"so does F's Jacobian, its entries being the ordered partials of order 1",
								"vec_jacobian_matrix⟨n + 1, m⟩(F, z) = λi:num. λj:num. &0",
								By(
									positiveK,
									vanishing,
									At(OrderedPartialVanishingJacobianZero, b.TermAs[Nat]("n + 1"), m, k, F, z)))
							isVector := b.Have(
								"z, a point of S, lies in ℝⁿ⁺¹",
								"vec⟨n + 1⟩(z)",
								BySets(inS, inside, open, euclidean_topology.OpenSubsetSpace.At(b.TermAs[Nat]("n + 1"), U)))
							b.Show(
								"an (n + 1)-vector where the Jacobian vanishes is critical, m being positive",
								By(positive, isVector, jacobian, At(zeroJacobianCritical, b.TermAs[Nat]("n + 1"), m, F, z)))
						}))
					local := a.Have(
						"every point of S has an open neighbourhood V with F(S ∩ V) null",
						Statement{
							Binders: "∀x:(num → real).",
							Hypotheses: []string{
								"x ∈ S",
							},
							Conclusion: "∃V:set(num → real). " +
								"    V ∈ euclidean_topology(n + 1) ∧ x ∈ V ∧ vec_null_set⟨m⟩(image(F, S ∩ V))",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Real]]("x")
							inS := b.Assume()
							atX := b.Conjuncts(
								GroupPremises(inS, vanishingOnS.At(x)),
								"the ordered partials of orders 1 to k vanish at x",
								"one of order k + 1 does not")
							j, g, chart := b.Obtain2As[Nat, Fun[Fun[Nat, Real], Real]](
								"the first ordered partial not vanishing at x gives a smooth g "+
									"with a nonzero partial at x, zero wherever the orders 1 to k vanish",
								"∃j:num. ∃g:((num → real) → real). "+
									"    j < n + 1 ∧ "+
									"    vec_smooth_on⟨n + 1⟩(U, g) ∧ "+
									"    partial_derivative(g, j, x) ≠ &0 ∧ "+
									"    (∀z:(num → real). «vanishes»(n + 1, m, F, k, z) ⇒ g(z) = &0)",
								By(
									positiveK,
									coordinates,
									atX[0],
									atX[1],
									OrderedPartialStratumWitness.At(b.TermAs[Nat]("n + 1"), m, k, U, F, x)))
							flat := b.Have(
								"g vanishes on S, where the ordered partials through order k do, and the points of S are critical",
								"∀z:(num → real). z ∈ S ⇒ g(z) = &0 ∧ vec_critical_point⟨n + 1, m⟩(F, z)",
								By(vanishingOnS, critical, chart))
							b.Show(
								"and g has a nonzero partial at x, so near x the image of S is null",
								By(
									chart,
									open,
									smooth,
									inside,
									inS,
									flat,
									sardBelow,
									At(scalarZeroLevelImageNull, n, m, j, U, S, F, g, x)))
						}))
					a.Show(
						"every point of S has a neighbourhood whose part of S has null image, so F(S) is null",
						By(inSpace, local, LocalNullImage.At(a.TermAs[Nat]("n + 1"), m, S, F)))
				})
			// The critical points where the Jacobian vanishes have null image:
			// there the ordered partials of order one vanish, the strata of
			// orders 1 to n have null images by the section above, the deepest
			// stratum, where every ordered partial through order n + 1
			// vanishes, has null image by the Taylor estimate, and peeling the
			// strata off from the deepest up covers them all.
			zeroJacobianCriticalImageNull := ctx.Lemma(Statement{
				Binders: "∀n m:num. ∀U:set(num → real). ∀f:((num → real) → num → real).",
				Hypotheses: []string{
					"m ≠ 0",
					"U ∈ euclidean_topology(n + 1)",
					"vec_smooth_map_on⟨n + 1, m⟩(U, f)",
					"«sardAt»(n, m)",
				},
				Conclusion: "vec_null_set⟨m⟩(image(f, «zeroJacobian»))",
				Abbrev: Abbrev{
					{Name: "zeroJacobian", Text: "{x:num → real | " +
						"    x ∈ U ∧ " +
						"    vec_critical_point⟨n + 1, m⟩(f, x) ∧ " +
						"    ¬∃i j:num. i < m ∧ j < n + 1 ∧ vec_jacobian_matrix⟨n + 1, m⟩(f, x, i, j) ≠ &0}"},
				},
			},
				func(
					a *Argument,
					n, m *Expr[Nat],
					U *Expr[Set[Fun[Nat, Real]]],
					f *Arrow2[Fun[Nat, Real], Nat, Real],
					nonzero, open, smooth, sardBelow Fact,
				) {
					positive := a.Have(
						"m is positive",
						"0 < m",
						ByArith(nonzero))
					firstOrder := a.Have(
						"where the Jacobian vanishes, so do the ordered partials of order one",
						"∀x:(num → real). x ∈ «zeroJacobian» ⇒ «vanishes»(n + 1, m, f, 1, x)",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Real]]("x")
							zeroAtX := b.Assume()
							b.Show(
								"the partials of order one are the entries of the Jacobian, all zero at x",
								By(zeroAtX, At(FirstOrderVanishingIffJacobianZero, b.TermAs[Nat]("n + 1"), m, f, x)))
						}))
					inFirstOrder := a.Have(
						"so these points lie where the ordered partials of order one vanish",
						"«zeroJacobian» ⊆ «vanishingTo»(n + 1, m, U, f, 1)",
						BySets(firstOrder))
					strataNull := a.Have(
						"each stratum of positive order lies near each of its points "+
							"on a hypersurface, where Sard one source dimension down applies",
						Statement{
							Binders: "∀k:num.",
							Hypotheses: []string{
								"0 < k",
							},
							Conclusion: "vec_null_set⟨m⟩( " +
								"    image(f, «vanishingTo»(n + 1, m, U, f, k) ∖ «vanishingTo»(n + 1, m, U, f, suc(k))))",
						},
						By(positive, open, smooth, sardBelow, At(consecutiveDerivativeStrataNull, n, m, U, f)))
					deep := a.Have(
						"the Taylor estimate of order n + 2 needs n + 1 < m·(n + 2), which holds for every m ≥ 1",
						"n + 1 < m * suc(suc(n))",
						ByArith(nonzero))
					flat := a.Have(
						"where the ordered partials through order n + 1 all vanish, the deepest "+
							"stratum is flat enough for the Taylor estimate: its image is null",
						"vec_null_set⟨m⟩(image(f, «vanishingTo»(n + 1, m, U, f, suc(n))))",
						By(
							deep,
							open,
							smooth,
							At(OrderedPartialFlatImageNull, a.TermAs[Nat]("n + 1"), m, a.TermAs[Nat]("suc(n)"), U, f)))
					firstOrderNull := a.Have(
						"peeling the strata off from order n + 1 down to order one, the "+
							"points where the ordered partials of order one vanish have null image",
						"vec_null_set⟨m⟩(image(f, «vanishingTo»(n + 1, m, U, f, 1)))",
						By(
							strataNull,
							flat,
							At(
								peelNullStrata,
								m,
								f,
								a.TermAs[Fun[Nat, Set[Fun[Nat, Real]]]]("«vanishingTo»(n + 1, m, U, f)"),
								n)))
					a.Show(
						"and the points where the Jacobian vanishes lie in it",
						By(inFirstOrder, firstOrderNull, set_image.ImageSubset, vec_null.NullSubset))
				})
			return ctx.Theorem(headline,
				func(a *Argument, n *Expr[Nat]) {
					a.Induct("n")
					a.Base(
						"n = 0: every m is 0 or exceeds 0, and either way the case is easy",
						func(b *Argument) {
							m := b.FixAs[Nat]()
							b.FixAs[Set[Fun[Nat, Real]]]()
							b.FixAs[Fun2[Fun[Nat, Real], Nat, Real]]()
							given := b.Assume()
							b.Show(
								"m = 0 or 0 < m",
								By(given, nat_order.PosIffNonzero.At(m), easyDimensionsNull))
						})
					a.Step(
						"from n to n + 1: the critical points split by whether some Jacobian entry is nonzero",
						func(b *Argument, sardBelow Fact) {
							m := b.FixAs[Nat]()
							b.FixAs[Set[Fun[Nat, Real]]]()
							b.FixAs[Fun2[Fun[Nat, Real], Nat, Real]]()
							given := b.Assume()
							nonzero := b.Unless(
								b.TermAs[Bool]("m = 0"),
								"m = 0: the easy case of a map into ℝ⁰",
								Given(func(c *Argument, zero Fact) {
									c.Show(
										"a map into ℝ⁰ has no critical points",
										By(zero, given, easyDimensionsNull))
								}))
							split := b.Have(
								"a critical point has some nonzero Jacobian entry or none",
								"«criticalValues»(suc(n), m, U, f) ⊆ "+
									"image(f, "+
									"    {x:num → real | "+
									"        x ∈ U ∧ "+
									"        vec_critical_point⟨suc(n), m⟩(f, x) ∧ "+
									"        (∃i j:num. i < m ∧ j < suc(n) ∧ vec_jacobian_matrix⟨suc(n), m⟩(f, x, i, j) ≠ &0)}) ∪ "+
									"image(f, "+
									"    {x:num → real | "+
									"        x ∈ U ∧ "+
									"        vec_critical_point⟨suc(n), m⟩(f, x) ∧ "+
									"        ¬∃i j:num. i < m ∧ j < suc(n) ∧ vec_jacobian_matrix⟨suc(n), m⟩(f, x, i, j) ≠ &0})",
								BySets())
							nonzeroNull := b.Have(
								"where some entry is nonzero the critical values "+
									"are null: m is p + 1, and Sard from ℝⁿ into ℝᵖ holds",
								"vec_null_set⟨m⟩(image(f, "+
									"        {x:num → real | "+
									"            x ∈ U ∧ "+
									"            vec_critical_point⟨suc(n), m⟩(f, x) ∧ "+
									"            (∃i j:num. i < m ∧ j < suc(n) ∧ vec_jacobian_matrix⟨suc(n), m⟩(f, x, i, j) ≠ &0)}))",
								Derive(func(c *Argument) {
									p, predecessor := c.UnpackAs[Nat](GroupPremises(nonzero, nat_arith.NonzeroIsSucc.At(m)), "p")
									domain := c.Simplified(given, Fwd(predecessor), Fwd(nat_arith.Add1))
									c.Show(
										"read at n + 1 and p + 1, this is the section on the points with a nonzero entry",
										Simp(Fwd(predecessor), Fwd(nat_arith.Add1)),
										By(domain, sardBelow.At(p), nonzeroJacobianCriticalImageNull))
								}))
							zeroNull := b.Have(
								"where every entry vanishes the critical values are "+
									"null too: m is nonzero, and Sard from ℝⁿ into ℝᵐ holds",
								"vec_null_set⟨m⟩(image(f, "+
									"        {x:num → real | "+
									"            x ∈ U ∧ "+
									"            vec_critical_point⟨suc(n), m⟩(f, x) ∧ "+
									"            ¬∃i j:num. i < m ∧ j < suc(n) ∧ vec_jacobian_matrix⟨suc(n), m⟩(f, x, i, j) ≠ &0}))",
								Derive(func(c *Argument) {
									domain := c.Simplified(given, Fwd(nat_arith.Add1))
									c.Show(
										"read at n + 1, this is the section on the points where the Jacobian vanishes",
										Simp(Fwd(nat_arith.Add1)),
										By(nonzero, domain, sardBelow.At(m), zeroJacobianCriticalImageNull))
								}))
							b.Show(
								"every critical value lies in one of the two null images",
								By(split, nonzeroNull, zeroNull, vec_null.NullUnion, vec_null.NullSubset))
						})
				})
		}),
})}
