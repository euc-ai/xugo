// Smoothness is independent of atlas completion and is local on the
// source. Maps are total functions with conditions only on the carrier.

package smooth_manifold

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_derivative"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// CoordinateMapAtChartPoint — the coordinate map of f from c to d sends
// the c-coordinates of a point z of c's domain to the d-coordinates of
// f(z): c is injective on its domain, so its chosen inverse returns z.
var CoordinateMapAtChartPoint = coordinateMapAtChartPointThm{family.Add(registry.ProofEntry{
	Name: "CoordinateMapAtChartPoint",
	Key:  "prop_85916557c20e04ae",
	Build: family.Theorem(Statement{
		Binders:    "∀c:prod(set(A), A → num → real). ∀d:prod(set(B), B → num → real). ∀f:(A → B). ∀z:A.",
		Hypotheses: []string{"injective_on(fst(c), snd(c))", "z ∈ fst(c)"},
		Conclusion: "«coordinate map»(c, d, f)(snd(c, z)) = snd(d, f(z))",
	},
		func(
			a *Argument,
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			d *Expr[Prod[Set[B], Fun2[B, Nat, Real]]],
			f *Arrow[A, B],
			z *Expr[A],
			injective, inside Fact,
		) {
			a.Show(
				"The chart inverse recovers the original point",
				Simp(Fwd(functions.ComposeApply)),
				By(
					Normalized,
					inside,
					injective,
					functions.InverseOnLeft.At(a.TermAs[Set[A]]("fst(c)"), a.TermAs[Fun2[A, Nat, Real]]("snd(c)"), z)))
		}),
})}

// SmoothMapCompatibleCharts — a map between smooth manifolds is smooth
// exactly when it is continuous and smooth in every pair of compatible
// charts. Atlas charts are compatible, so the chart test contains the
// definition's. Conversely, near a point of the coordinate domain of
// compatible charts c and d, the coordinate map agrees with the transition
// from c to an atlas chart e, the atlas coordinate map from e to an atlas
// chart j, and the transition from j to d: the transitions are smooth by
// compatibility and the middle map by definition, so the composite is
// smooth there, and smoothness is local.
var SmoothMapCompatibleCharts = smoothMapCompatibleChartsThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapCompatibleCharts",
	Key:  "prop_75fba6f65a011217",
	Reading: "Each coordinate expression is tested on the source chart restricted by the target " +
		"chart's preimage. A whole source chart need not map into any one target chart. Continuity makes " +
		"these domains open, so smooth local agreement ignores arbitrary inverse_on values elsewhere.",
	Build: family.Sections(Statement{
		Binders: "∀n m:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀S:set(set(B)). " +
			"∀ℬ:set(prod(set(B), B → num → real)). " +
			"∀f:(A → B).",
		Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)", "smooth_manifold⟨m⟩(S, ℬ)"},
		Conclusion: "smooth_manifold_map⟨n, m⟩(T, 𝒜, S, ℬ, f) ⇔ " +
			"continuous_map(T, S, f) ∧ " +
			"(∀c:prod(set(A), A → num → real). ∀d:prod(set(B), B → num → real). " +
			"    compatible_chart⟨n⟩(T, 𝒜, c) ∧ compatible_chart⟨m⟩(S, ℬ, d) ⇒ " +
			"    vec_smooth_map_on⟨n, m⟩(«map domain»(c, d, f), «coordinate map»(c, d, f)))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			type point = Fun[Nat, Real]
			type vectorMap = Fun2[point, Nat, Real]

			// transitionAtChartPoint — a chart change reads a point of the first
			// chart's domain in the second chart: the first chart is injective on
			// its domain, so its chosen inverse returns the point.
			transitionAtChartPoint := ctx.Lemma(Statement{
				Binders:    "∀c d:prod(set(A), A → num → real). ∀z:A.",
				Hypotheses: []string{"injective_on(fst(c), snd(c))", "z ∈ fst(c)"},
				Conclusion: "«transition»(c, d)(snd(c, z)) = snd(d, z)",
			}, func(
				a *Argument,
				c, d *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
				z *Expr[A],
				injective, inside Fact,
			) {
				a.Show(
					"The chart inverse recovers the original point",
					Simp(Fwd(functions.ComposeApply)),
					By(
						Normalized,
						inside,
						injective,
						functions.InverseOnLeft.At(a.TermAs[Set[A]]("fst(c)"), a.TermAs[Fun2[A, Nat, Real]]("snd(c)"), z)))
			})

			// smoothNeighborhood — near a point of the coordinate domain the
			// coordinate map Q of (c, d) is the composite of the transition F from c
			// to an atlas chart e, the atlas coordinate map G from e to an atlas
			// chart j, and the transition H from j to d, on the c-coordinates of an
			// open set R around the point: each piece is smooth there, so the
			// composite is, and it agrees with Q.
			smoothNeighborhood := ctx.Lemma(Statement{
				Binders: "∀n m:num. " +
					"∀T:set(set(A)). " +
					"∀𝒜:set(prod(set(A), A → num → real)). " +
					"∀S:set(set(B)). " +
					"∀ℬ:set(prod(set(B), B → num → real)). " +
					"∀f:(A → B). " +
					"∀c:prod(set(A), A → num → real). " +
					"∀d:prod(set(B), B → num → real). " +
					"∀y:(num → real).",
				Hypotheses: []string{
					"smooth_manifold_map⟨n, m⟩(T, 𝒜, S, ℬ, f)",
					"compatible_chart⟨n⟩(T, 𝒜, c)",
					"compatible_chart⟨m⟩(S, ℬ, d)",
					"y ∈ «map domain»(c, d, f)",
				},
				Conclusion: "∃U:set(num → real). y ∈ U ∧ vec_smooth_map_on⟨n, m⟩(U, «coordinate map»(c, d, f))",
			}, func(
				a *Argument,
				n, m *Expr[Nat],
				T *Expr[Set[Set[A]]],
				𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
				S *Expr[Set[Set[B]]],
				ℬ *Expr[Set[Prod[Set[B], Fun2[B, Nat, Real]]]],
				f *Arrow[A, B],
				c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
				d *Expr[Prod[Set[B], Fun2[B, Nat, Real]]],
				y *Expr[point],
				smoothMap, sourceCompatible, targetCompatible, inDomain Fact,
			) {
				data := a.Conjuncts(
					a.Unfolded(smoothMap, SmoothMapDef),
					"The source is a smooth manifold",
					"The target is a smooth manifold",
					"The map is continuous",
					"The coordinate maps between atlas charts are smooth")
				sourceManifold, targetManifold, continuousMap, atlasCoordinates :=
					data[0], data[1], data[2], data[3]
				cDom := a.TermAs[Set[A]]("fst(c)")
				dDom := a.TermAs[Set[B]]("fst(d)")
				cCoords := a.TermAs[Fun2[A, Nat, Real]]("snd(c)")
				sourcePart := a.TermAs[Set[A]]("«chartPreimage»(c, f, fst(d))")
				x, atPoint := a.ObtainAs[A](
					"Choose the manifold point represented by y",
					"∃x:A. y = snd(c, x) ∧ x ∈ fst(c) ∧ f(x) ∈ fst(d)",
					By(inDomain, set_basic.InImage.At(cCoords, sourcePart, y)))

				cData := a.Conjuncts(
					a.Unfolded(sourceCompatible, CompatibleChartDef),
					"c is a source chart",
					"c changes smoothly to every chart of the source atlas")
				dData := a.Conjuncts(
					a.Unfolded(targetCompatible, CompatibleChartDef),
					"d is a target chart",
					"d changes smoothly to every chart of the target atlas")
				cChart, dChart := cData[0], dData[0]
				cOpen := a.Have(
					"The domain of c is open",
					"fst(c) ∈ T",
					By(cChart, ChartDef.At(n, T, c)))
				dOpen := a.Have(
					"The domain of d is open",
					"fst(d) ∈ S",
					By(dChart, ChartDef.At(m, S, d)))
				xInT := a.Have(
					"x belongs to the source space",
					"x ∈ ⋃T",
					BySets(atPoint, cOpen, set_order.MemberSubsetUnions.At(T, cDom)))
				fxInS := a.Have(
					"f(x) belongs to the target space",
					"f(x) ∈ ⋃S",
					BySets(atPoint, dOpen, set_order.MemberSubsetUnions.At(S, dDom)))

				coversSource := a.Have(
					"The source atlas covers the source space",
					"⋃image(fst, 𝒜) = ⋃T",
					By(sourceManifold, ManifoldDef.At(n, T, 𝒜), AtlasDef.At(n, T, 𝒜)))
				inSourceCover := a.Have(
					"x lies in the union of the original source charts",
					"x ∈ ⋃image(fst, 𝒜)",
					By(Normalized, xInT, coversSource))
				e, eAtPoint := a.ObtainAs[Prod[Set[A], Fun2[A, Nat, Real]]](
					"Choose an original source chart through x",
					"∃e:prod(set(A), A → num → real). e ∈ 𝒜 ∧ x ∈ fst(e)",
					BySets(inSourceCover))
				coversTarget := a.Have(
					"The target atlas covers the target space",
					"⋃image(fst, ℬ) = ⋃S",
					By(targetManifold, ManifoldDef.At(m, S, ℬ), AtlasDef.At(m, S, ℬ)))
				inTargetCover := a.Have(
					"f(x) lies in the union of the original target charts",
					"f(x) ∈ ⋃image(fst, ℬ)",
					By(Normalized, fxInS, coversTarget))
				j, jAtPoint := a.ObtainAs[Prod[Set[B], Fun2[B, Nat, Real]]](
					"Choose an original target chart through f(x)",
					"∃j:prod(set(B), B → num → real). j ∈ ℬ ∧ f(x) ∈ fst(j)",
					BySets(inTargetCover))
				eChart := a.Have(
					"e is a chart of the source atlas",
					"manifold_chart⟨n⟩(T, e)",
					By(eAtPoint, sourceManifold, ManifoldDef.At(n, T, 𝒜), AtlasDef.At(n, T, 𝒜)))
				jChart := a.Have(
					"j is a chart of the target atlas",
					"manifold_chart⟨m⟩(S, j)",
					By(jAtPoint, targetManifold, ManifoldDef.At(m, S, ℬ), AtlasDef.At(m, S, ℬ)))
				eOpen := a.Have(
					"The domain of e is open",
					"fst(e) ∈ T",
					By(eChart, ChartDef.At(n, T, e)))
				jOpen := a.Have(
					"The domain of j is open",
					"fst(j) ∈ S",
					By(jChart, ChartDef.At(m, S, j)))

				eDom := a.TermAs[Set[A]]("fst(e)")
				jDom := a.TermAs[Set[B]]("fst(j)")
				eCoords := a.TermAs[Fun2[A, Nat, Real]]("snd(e)")
				jCoords := a.TermAs[Fun2[B, Nat, Real]]("snd(j)")
				D, DDef := a.LetAs[Set[B]]("D", "fst(j) ∩ fst(d)")
				P, PDef := a.LetAs[Set[A]]("P", "preimage_on(⋃T, f, D)")
				R, RDef := a.LetAs[Set[A]]("R", "fst(c) ∩ fst(e) ∩ P")
				U, UDef := a.LetAs[Set[point]]("U", "image(snd(c), R)")
				V, VDef := a.LetAs[Set[point]]("V", "image(snd(e), R)")
				W, WDef := a.LetAs[Set[point]]("W", "«overlap»(j, d)")
				DOpen := a.Have(
					"The target overlap is open",
					"D ∈ S",
					By(
						Normalized,
						DDef,
						dOpen,
						jOpen,
						dChart,
						ChartDef.At(m, S, d),
						topological_space.InterOpen.At(S, jDom, dDom)))
				POpen := a.Have(
					"The overlap preimage is open",
					"P ∈ T",
					By(Normalized, PDef, DOpen, continuousMap, continuous.PreimageOpen.At(T, S, f, D)))
				ROpen := a.Have(
					"The common source neighborhood is open",
					"R ∈ T",
					By(
						Normalized,
						RDef,
						POpen,
						cOpen,
						eOpen,
						cChart,
						ChartDef.At(n, T, c),
						topological_space.InterOpen.At(T, cDom, eDom),
						topological_space.InterOpen.At(T, a.TermAs[Set[A]]("fst(c) ∩ fst(e)"), P)))
				inC := a.Have(
					"R lies in the domain of c",
					"R ⊆ fst(c)",
					BySets(RDef))
				inE := a.Have(
					"R lies in the domain of e",
					"R ⊆ fst(e)",
					BySets(RDef))
				inJ := a.Have(
					"D lies in the domain of j",
					"D ⊆ fst(j)",
					BySets(DDef))
				UOpen := a.Have(
					"The c-coordinates of R form an open set",
					"U ∈ euclidean_topology(n)",
					By(Normalized, UDef, ROpen, inC, cChart, ChartOpenImage.At(n, T, c, R)))
				VOpen := a.Have(
					"The e-coordinates of R form an open set",
					"V ∈ euclidean_topology(n)",
					By(Normalized, VDef, ROpen, inE, eChart, ChartOpenImage.At(n, T, e, R)))
				WOpen := a.Have(
					"The j-coordinates of D form an open set",
					"W ∈ euclidean_topology(m)",
					By(Normalized, WDef, DDef, DOpen, inJ, jChart, ChartOpenImage.At(m, S, j, D)))
				cInjective := a.Have(
					"The c-coordinate map is injective",
					"injective_on(fst(c), snd(c))",
					By(cChart, ChartInjective.At(n, T, c)))
				eInjective := a.Have(
					"The e-coordinate map is injective",
					"injective_on(fst(e), snd(e))",
					By(eChart, ChartInjective.At(n, T, e)))
				jInjective := a.Have(
					"The j-coordinate map is injective",
					"injective_on(fst(j), snd(j))",
					By(jChart, ChartInjective.At(m, S, j)))
				FDef := a.Let("F", a.TermAs[vectorMap]("«transition»(c, e)"))
				GDef := a.Let("G", a.TermAs[vectorMap]("«coordinate map»(e, j, f)"))
				HDef := a.Let("H", a.TermAs[vectorMap]("«transition»(j, d)"))
				QDef := a.Let("Q", a.TermAs[vectorMap]("«coordinate map»(c, d, f)"))
				F := a.VecFunAs[Real, DimN, DimN]("F")
				G := a.VecFunAs[Real, DimN, DimM]("G")
				H := a.VecFunAs[Real, DimM, DimM]("H")
				Q := a.VecFunAs[Real, DimN, DimM]("Q")
				targetTransitionAtChartPoint := ctx.AtTypeVars(transitionAtChartPoint, TypeBinder.BindA[B]())
				trace := a.Have(
					"Track a coordinate point through both transitions and the original map",
					"∀z:(num → real). z ∈ U ⇒ F(z) ∈ V ∧ G(F(z)) ∈ W ∧ (H ∘ (G ∘ F))(z) = Q(z)",
					Derive(func(atZ *Argument) {
						z := atZ.FixAs[point]("z")
						inU := atZ.Assume()
						w, represented := atZ.ObtainAs[A](
							"z represents a point of the common neighborhood",
							"∃w:A. z = snd(c, w) ∧ w ∈ R",
							By(inU, UDef, set_basic.InImage.At(cCoords, R, z)))
						inCharts := atZ.Have(
							"The point and its image lie in both chart domains",
							"w ∈ fst(c) ∧ w ∈ fst(e) ∧ f(w) ∈ fst(j) ∧ f(w) ∈ fst(d)",
							BySets(represented, RDef, PDef, DDef))
						fw := f.Apply(w)
						first := atZ.Have(
							"F reads w in e-coordinates",
							"F(z) = snd(e, w)",
							By(Normalized, FDef, represented, cInjective, inCharts, At(transitionAtChartPoint, c, e, w)))
						middle := atZ.Have(
							"G reads f(w) in j-coordinates",
							"G(F(z)) = snd(j, f(w))",
							By(Normalized, GDef, first, eInjective, inCharts, CoordinateMapAtChartPoint.At(e, j, f, w)))
						direct := atZ.Have(
							"Q reads f(w) in d-coordinates",
							"Q(z) = snd(d, f(w))",
							By(Normalized, QDef, represented, cInjective, inCharts, CoordinateMapAtChartPoint.At(c, d, f, w)))
						last := atZ.Have(
							"H changes from j-coordinates to d-coordinates",
							"H(G(F(z))) = snd(d, f(w))",
							By(Normalized, HDef, middle, jInjective, inCharts, At(targetTransitionAtChartPoint, j, d, fw)))
						fwInD := atZ.Have(
							"f(w) lies in the target overlap",
							"f(w) ∈ D",
							BySets(DDef, inCharts))
						inV := atZ.Have(
							"F lands in the e-coordinates of R",
							"F(z) ∈ V",
							By(Normalized, first, VDef, represented, set_image.FunInImage.At(eCoords, R, w)))
						inW := atZ.Have(
							"G lands in the j-coordinates of the target overlap",
							"G(F(z)) ∈ W",
							By(Normalized, middle, WDef, DDef, fwInD, set_image.FunInImage.At(jCoords, D, fw)))
						atZ.Show(
							"The composite reaches the same coordinates as Q",
							Simp(Fwd(functions.ComposeApply)),
							By(Normalized, inV, inW, last, direct))
					}))

				sourceOverlap := a.TermAs[Set[point]]("«overlap»(c, e)")
				originalDomain := a.TermAs[Set[point]]("«map domain»(e, j, f)")
				UInside := a.Have(
					"U lies in the full source overlap in c-coordinates",
					"U ⊆ «overlap»(c, e)",
					BySets(UDef, RDef))
				VInside := a.Have(
					"V lies in the original coordinate domain",
					"V ⊆ «map domain»(e, j, f)",
					BySets(VDef, RDef, PDef, DDef))
				FOnOverlap := a.Have(
					"Compatibility gives smoothness of the source transition",
					"vec_smooth_map_on⟨n, n⟩(«overlap»(c, e), F)",
					By(FDef, eAtPoint, cData[1].At(e)))
				GOnDomain := a.Have(
					"The original coordinate expression is smooth",
					"vec_smooth_map_on⟨n, m⟩(«map domain»(e, j, f), G)",
					By(GDef, atlasCoordinates.At(e, j), eAtPoint, jAtPoint))
				HSmooth := a.Have(
					"Compatibility gives smoothness of the target transition",
					"vec_smooth_map_on⟨m, m⟩(W, H)",
					By(Normalized, WDef, HDef, jAtPoint, dData[1].At(j)))
				FSmooth := a.Have(
					"Restrict the first transition to U",
					"vec_smooth_map_on⟨n, n⟩(U, F)",
					By(UInside, FOnOverlap, vec_smooth.VecSmoothMapSubset.At(sourceOverlap, U, F)))
				GSmooth := a.Have(
					"Restrict the original expression to V",
					"vec_smooth_map_on⟨n, m⟩(V, G)",
					By(VInside, GOnDomain, vec_smooth.VecSmoothMapSubset.At(originalDomain, V, G)))
				intoV := a.Have(
					"F takes U into V",
					"∀z:(num → real). z ∈ U ⇒ F(z) ∈ V",
					By(trace))
				intoW := a.Have(
					"G composed with F takes U into W",
					"∀z:(num → real). z ∈ U ⇒ (G ∘ F)(z) ∈ W",
					Simp(Fwd(functions.ComposeApply)),
					By(trace))
				agreement := a.Have(
					"The three-map composite agrees with Q on U",
					"∀z:(num → real). z ∈ U ⇒ (H ∘ (G ∘ F))(z) = Q(z)",
					By(trace))
				firstComposite := a.VecFunAs[Real, DimN, DimM]("G ∘ F")
				composite := a.VecFunAs[Real, DimN, DimM]("H ∘ (G ∘ F)")
				GFSmooth := a.Have(
					"Compose the source transition and original expression",
					"vec_smooth_map_on⟨n, m⟩(U, G ∘ F)",
					By(UOpen, VOpen, FSmooth, GSmooth, intoV, vec_smooth.SmoothMapCompose.At(U, V, F, G)))
				HGFSmooth := a.Have(
					"Compose with the target transition",
					"vec_smooth_map_on⟨n, m⟩(U, H ∘ (G ∘ F))",
					By(UOpen, WOpen, GFSmooth, HSmooth, intoW, vec_smooth.SmoothMapCompose.At(U, W, firstComposite, H)))
				QSmooth := a.Have(
					"Smoothness transfers to Q by agreement on U",
					"vec_smooth_map_on⟨n, m⟩(U, Q)",
					By(UOpen, HGFSmooth, agreement, vec_smooth.VecSmoothMapCongruence.At(U, composite, Q)))
				xInR := a.Have(
					"The original point x lies in the neighborhood R",
					"x ∈ R",
					BySets(RDef, PDef, DDef, atPoint, eAtPoint, jAtPoint, xInT))
				yInU := a.Have(
					"Its c-coordinates y lie in U",
					"y ∈ U",
					By(Normalized, UDef, xInR, atPoint, set_image.FunInImage.At(cCoords, R, x)))
				a.Take(U)
				a.Show(
					"U is a smooth neighborhood of y",
					By(yInU, QSmooth, QDef))
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				n, m *Expr[Nat],
				T *Expr[Set[Set[A]]],
				𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
				S *Expr[Set[Set[B]]],
				ℬ *Expr[Set[Prod[Set[B], Fun2[B, Nat, Real]]]],
				f *Arrow[A, B],
				manifolds Fact,
			) {
				a.Iff()
				a.Forward(
					"Smoothness holds in compatible charts",
					func(b *Argument, smooth Fact) {
						b.Show(
							"Continuity and smooth coordinate expressions",
							SplitConj(
								Case(
									"Continuity of the map",
									By(smooth, SmoothMapDef)),
								Case(
									"Smoothness of the coordinate expression",
									Derive(func(pair *Argument) {
										c := pair.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
										d := pair.FixAs[Prod[Set[B], Fun2[B, Nat, Real]]]("d")
										compatible := pair.Assume()
										domain := pair.TermAs[Set[point]]("«map domain»(c, d, f)")
										coordinates := pair.VecFunAs[Real, DimN, DimM]("«coordinate map»(c, d, f)")
										pair.Show(
											"Smoothness is local on the coordinate domain",
											By(
												smooth,
												compatible,
												At(smoothNeighborhood, n, m, T, 𝒜, S, ℬ, f, c, d),
												vec_smooth.VecSmoothMapLocal.At(domain, coordinates)))
									}))))
					})
				a.Backward(
					"The compatible-chart test includes the original atlases",
					func(b *Argument, test Fact) {
						conditions := b.Conjuncts(
							test,
							"The map is continuous",
							"Coordinate smoothness in compatible charts")
						b.Show(
							"Continuity and tests on the original charts give a smooth map",
							Simp(Fwd(SmoothMapDef)),
							SplitConj(
								Case(
									"The source and target are smooth manifolds and the map is continuous",
									By(manifolds, conditions[0])),
								Case(
									"Test the map on two original charts",
									Derive(func(pair *Argument) {
										c := pair.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
										d := pair.FixAs[Prod[Set[B], Fun2[B, Nat, Real]]]("d")
										original := pair.Assume()
										sourceCompatible := pair.Have(
											"An original source chart is compatible with the source atlas",
											"compatible_chart⟨n⟩(T, 𝒜, c)",
											By(original, manifolds, ManifoldDef.At(n, T, 𝒜), AtlasMemberCompatible.At(n, T, 𝒜, c)))
										targetCompatible := pair.Have(
											"An original target chart is compatible with the target atlas",
											"compatible_chart⟨m⟩(S, ℬ, d)",
											By(original, manifolds, ManifoldDef.At(m, S, ℬ), AtlasMemberCompatible.At(m, S, ℬ, d)))
										pair.Show(
											"Apply the test to the original chart pair",
											By(conditions[1].At(c, d), sourceCompatible, targetCompatible))
									}))))
					})
			})
		}),
})}

// CoordinateMapSmooth — for a smooth map and compatible charts c and d,
// the coordinate domain is open in ℝⁿ and the coordinate map is smooth
// on it: continuity makes the part of c's domain that f sends into d's
// domain open, c carries it to an open set, and smoothness in compatible
// charts is SmoothMapCompatibleCharts.
var CoordinateMapSmooth = coordinateMapSmoothThm{family.Add(registry.ProofEntry{
	Name: "CoordinateMapSmooth",
	Key:  "prop_31e712bdb8ff8abc",
	Build: family.Theorem(Statement{
		Binders: "∀n m:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀S:set(set(B)). " +
			"∀ℬ:set(prod(set(B), B → num → real)). " +
			"∀f:(A → B). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀d:prod(set(B), B → num → real).",
		Hypotheses: []string{
			"smooth_manifold_map⟨n, m⟩(T, 𝒜, S, ℬ, f)",
			"compatible_chart⟨n⟩(T, 𝒜, c)",
			"compatible_chart⟨m⟩(S, ℬ, d)",
		},
		Conclusion: "«map domain»(c, d, f) ∈ euclidean_topology(n) ∧ " +
			"vec_smooth_map_on⟨n, m⟩(«map domain»(c, d, f), «coordinate map»(c, d, f))",
	},
		func(
			a *Argument,
			n, m *Expr[Nat],
			T *Expr[Set[Set[A]]],
			𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
			S *Expr[Set[Set[B]]],
			ℬ *Expr[Set[Prod[Set[B], Fun2[B, Nat, Real]]]],
			f *Arrow[A, B],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			d *Expr[Prod[Set[B], Fun2[B, Nat, Real]]],
			smoothMap, sourceCompatible, targetCompatible Fact,
		) {
			mapProperties := a.Conjuncts(
				a.Unfolded(smoothMap, SmoothMapDef),
				"The source is a smooth manifold",
				"The target is a smooth manifold",
				"The map is continuous",
				"The coordinate maps between atlas charts are smooth")
			sourceManifold, targetManifold, continuousMap :=
				mapProperties[0], mapProperties[1], mapProperties[2]
			chart := a.Have(
				"The compatible source chart is a chart",
				"manifold_chart⟨n⟩(T, c)",
				By(sourceCompatible, CompatibleChartDef.At(n, T, 𝒜, c)))
			chartData := a.Conjuncts(
				a.Unfolded(chart, ChartDef),
				"The source carries a topology",
				"The source chart domain is open",
				"The source chart image is Euclidean open",
				"The source chart is a homeomorphism onto its image")
			topology, sourceOpen := chartData[0], chartData[1]
			sourceDomain := a.TermAs[Set[A]]("fst(c)")
			targetDomain := a.TermAs[Set[B]]("fst(d)")
			preimage := a.TermAs[Set[A]]("preimage_on(⋃T, f, fst(d))")
			targetOpen := a.Have(
				"The target chart domain is open",
				"fst(d) ∈ S",
				By(targetCompatible, CompatibleChartDef.At(m, S, ℬ, d), ChartDef.At(m, S, d)))
			preimageOpen := a.Have(
				"The preimage of the target chart domain is open",
				"preimage_on(⋃T, f, fst(d)) ∈ T",
				By(continuous.PreimageOpen.Read(continuousMap).At(proof.MemberOf(targetDomain, targetOpen))))
			activeDomain := a.TermAs[Set[A]]("«chartPreimage»(c, f, fst(d))")
			activeIsIntersection := a.Have(
				"The active source domain is the chart domain intersected with the preimage",
				"«chartPreimage»(c, f, fst(d)) = fst(c) ∩ preimage_on(⋃T, f, fst(d))",
				BySets(sourceOpen, set_order.MemberSubsetUnions.At(T, sourceDomain)))
			activeOpen := a.Have(
				"The active source domain is open",
				"«chartPreimage»(c, f, fst(d)) ∈ T",
				By(
					activeIsIntersection,
					topological_space.InterOpen.Read(topology).At(
						proof.MemberOf(sourceDomain, sourceOpen),
						proof.MemberOf(preimage, preimageOpen))))
			a.Show(
				"The coordinate domain is open and the coordinate map smooth on it",
				SplitConj(
					Case(
						"The chart carries the active source domain to a Euclidean open set",
						BySets(chart, activeOpen, ChartOpenImage.At(n, T, c, activeDomain))),
					Case(
						"Smoothness holds in compatible charts",
						By(
							sourceManifold,
							targetManifold,
							sourceCompatible,
							targetCompatible,
							smoothMap,
							SmoothMapCompatibleCharts.At(n, m, T, 𝒜, S, ℬ, f)))))
		}),
})}

// SmoothMapIdentity — the identity is smooth because its coordinate maps
// are the atlas transitions on chart overlaps.
var SmoothMapIdentity = smoothMapIdentityThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapIdentity",
	Key:  "prop_508f2c9eea280a12",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)).",
		Hypotheses: []string{
			"smooth_manifold⟨n⟩(T, 𝒜)",
		},
		Conclusion: "smooth_manifold_map⟨n, n⟩(T, 𝒜, T, 𝒜, identity_map)",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
			manifold Fact,
		) {
			atlas := a.Have(
				"The manifold has a smooth atlas",
				"smooth_atlas⟨n⟩(T, 𝒜)",
				By(manifold, ManifoldDef),
			)
			coordinates := a.Have(
				"The chart expression of the identity is smooth on the overlap",
				Statement{
					Binders: "∀c d:prod(set(A), A → num → real).",
					Hypotheses: []string{
						"c ∈ 𝒜",
						"d ∈ 𝒜",
					},
					Conclusion: "vec_smooth_map_on⟨n, n⟩(«map domain»(c, d, identity_map), " +
						"    «coordinate map»(c, d, identity_map))",
				},
				// Two passes: ComposeIdentity drops identity_map from the composite before it unfolds to λx. x.
				Simp(Fwd(functions.ComposeIdentity)),
				Simp(Fwd(functions.IdentityApply), Rev(set_basic.IntersectionDef)),
				By(atlas, AtlasDef),
			)
			a.Show(
				"Continuity and the smooth chart expressions give smoothness",
				By(manifold, coordinates, continuous.Identity, SmoothMapDef),
			)
		}),
})}

// TransitionDerivativeInverse — at a point z of two compatible charts, the
// derivative of the chart change from d to c undoes the derivative of the
// chart change from c to d on the n-vectors. On the overlap, open in c's
// coordinates, the change from d to c after the change from c to d is the
// identity; the chain rule on a ball about c's coordinates of z makes the
// composite of their Jacobian actions a derivative of the identity there,
// and the derivative is unique. The hypotheses are symmetric in c and d,
// so the member read at (d, c) is the right inverse.
var TransitionDerivativeInverse = transitionDerivativeInverseThm{family.Add(registry.ProofEntry{
	Name: "TransitionDerivativeInverse",
	Key:  "prop_e371ac4baadf42a2",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀c d:prod(set(A), A → num → real). " +
			"∀z:A. " +
			"∀u:(num → real).",
		Hypotheses: []string{
			"smooth_manifold⟨n⟩(T, 𝒜)",
			"compatible_chart⟨n⟩(T, 𝒜, c)",
			"compatible_chart⟨n⟩(T, 𝒜, d)",
			"z ∈ fst(c)",
			"z ∈ fst(d)",
			"vec⟨n⟩(u)",
		},
		Conclusion: "matrix_act⟨n⟩( " +
			"    vec_jacobian_matrix⟨n, n⟩(«coordinate map»(d, c, λt:A. t), snd(d, z)), " +
			"    matrix_act⟨n⟩(vec_jacobian_matrix⟨n, n⟩(«coordinate map»(c, d, λt:A. t), snd(c, z)), u)) = " +
			"u",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
			c, d *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			z *Expr[A],
			manifold, cCompatible, dCompatible, inC, inD Fact,
			u *Vec[Real, DimN],
			vector Fact,
		) {
			identity := a.TermAs[Fun[A, A]]("λt:A. t")
			identitySmooth := a.Have(
				"The identity is a smooth self-map of the manifold",
				"smooth_manifold_map⟨n, n⟩(T, 𝒜, T, 𝒜, λt:A. t)",
				Simp(Rev(functions.IdentityApply.Inst[A]())),
				By(manifold, SmoothMapIdentity.At(n, T, 𝒜)))
			chartC := a.Have(
				"The compatible chart c is a chart",
				"manifold_chart⟨n⟩(T, c)",
				By(cCompatible, CompatibleChartDef.At(n, T, 𝒜, c)))
			chartD := a.Have(
				"The compatible chart d is a chart",
				"manifold_chart⟨n⟩(T, d)",
				By(dCompatible, CompatibleChartDef.At(n, T, 𝒜, d)))
			injectiveC := a.Have(
				"The chart c is injective on its domain",
				"injective_on(fst(c), snd(c))",
				By(chartC, ChartInjective.At(n, T, c)))
			forward := a.VecFunAs[Real, DimN, DimN]("«coordinate map»(c, d, λt:A. t)")
			backward := a.VecFunAs[Real, DimN, DimN]("«coordinate map»(d, c, λt:A. t)")
			domain := a.TermAs[Set[Fun[Nat, Real]]]("«map domain»(c, d, λt:A. t)")
			reverseDomain := a.TermAs[Set[Fun[Nat, Real]]]("«map domain»(d, c, λt:A. t)")
			overlap := a.TermAs[Set[A]]("«chartPreimage»(c, λt:A. t, fst(d))")
			reverseOverlap := a.TermAs[Set[A]]("«chartPreimage»(d, λt:A. t, fst(c))")
			coordinatesC := a.TermAs[Fun2[A, Nat, Real]]("snd(c)")
			coordinatesD := a.TermAs[Fun2[A, Nat, Real]]("snd(d)")
			p := a.VecAs[Real, DimN]("snd(c, z)")
			q := a.VecAs[Real, DimN]("snd(d, z)")
			forwardChange := a.Conjuncts(
				GroupPremises(
					identitySmooth,
					cCompatible,
					dCompatible,
					CoordinateMapSmooth.At(n, n, T, 𝒜, T, 𝒜, identity, c, d)),
				"The change from c to d has an open domain in c's coordinates",
				"and is smooth on it")
			backwardChange := a.Conjuncts(
				GroupPremises(
					identitySmooth,
					dCompatible,
					cCompatible,
					CoordinateMapSmooth.At(n, n, T, 𝒜, T, 𝒜, identity, d, c)),
				"The change from d to c has an open domain in d's coordinates",
				"and is smooth on it")
			zInOverlap := a.Have(
				"The point lies in the overlap read from c",
				"z ∈ «chartPreimage»(c, λt:A. t, fst(d))",
				BySets(inC, inD))
			pInDomain := a.Have(
				"Its c-coordinates lie in the domain of the change from c to d",
				"snd(c, z) ∈ «map domain»(c, d, λt:A. t)",
				By(zInOverlap, set_image.FunInImage.At(coordinatesC, overlap, z)))
			zInReverseOverlap := a.Have(
				"The point lies in the overlap read from d",
				"z ∈ «chartPreimage»(d, λt:A. t, fst(c))",
				BySets(inD, inC))
			qInDomain := a.Have(
				"Its d-coordinates lie in the domain of the change from d to c",
				"snd(d, z) ∈ «map domain»(d, c, λt:A. t)",
				By(zInReverseOverlap, set_image.FunInImage.At(coordinatesD, reverseOverlap, z)))
			forwardAtP := a.Have(
				"The change from c to d, smooth and so of class C¹ on its open domain, "+
					"has its Jacobian action for derivative at the c-coordinates of z",
				"vec_derivative_at⟨n, n⟩(«coordinate map»(c, d, λt:A. t), "+
					"    snd(c, z), "+
					"    matrix_act⟨n⟩(vec_jacobian_matrix⟨n, n⟩(«coordinate map»(c, d, λt:A. t), snd(c, z))))",
				By(
					forwardChange[0],
					forwardChange[1],
					pInDomain,
					vec_smooth.VecSmoothMapClassOne.At(domain, forward),
					vec_smooth.JacobianDerivative.At(domain, forward, p)))
			backwardAtQ := a.Have(
				"The change from d to c has its Jacobian action for derivative at the d-coordinates of z",
				"vec_derivative_at⟨n, n⟩(«coordinate map»(d, c, λt:A. t), "+
					"    snd(d, z), "+
					"    matrix_act⟨n⟩(vec_jacobian_matrix⟨n, n⟩(«coordinate map»(d, c, λt:A. t), snd(d, z))))",
				By(
					backwardChange[0],
					backwardChange[1],
					qInDomain,
					vec_smooth.VecSmoothMapClassOne.At(reverseDomain, backward),
					vec_smooth.JacobianDerivative.At(reverseDomain, backward, q)))
			forwardValue := a.Have(
				"The change from c to d sends the c-coordinates of z to its d-coordinates",
				"«coordinate map»(c, d, λt:A. t)(snd(c, z)) = snd(d, z)",
				By(injectiveC, inC, CoordinateMapAtChartPoint.At(c, d, identity, z)))
			pointwise := a.Have(
				"At the c-coordinates of each point of the overlap the change "+
					"to d gives an n-vector, and the change back returns them",
				Statement{
					Binders:    "∀w:A.",
					Hypotheses: []string{"w ∈ «chartPreimage»(c, λt:A. t, fst(d))"},
					Conclusion: "vec⟨n⟩(«coordinate map»(c, d, λt:A. t)(snd(c, w))) ∧ " +
						"snd(c, w) = «coordinate map»(d, c, λt:A. t)(«coordinate map»(c, d, λt:A. t)(snd(c, w)))",
				},
				Derive(func(atW *Argument) {
					w := atW.FixAs[A]("w")
					active := atW.Assume()
					wInC := atW.Have(
						"The point belongs to the domain of c",
						"w ∈ fst(c)",
						BySets(active))
					wInD := atW.Have(
						"The point belongs to the domain of d",
						"w ∈ fst(d)",
						BySets(active))
					forwardAtW := atW.Have(
						"The change from c to d gives the d-coordinates",
						"«coordinate map»(c, d, λt:A. t)(snd(c, w)) = snd(d, w)",
						By(injectiveC, wInC, CoordinateMapAtChartPoint.At(c, d, identity, w)))
					backwardAtW := atW.Have(
						"The change from d to c returns the c-coordinates",
						"«coordinate map»(d, c, λt:A. t)(snd(d, w)) = snd(c, w)",
						By(chartD, ChartInjective.At(n, T, d), wInD, CoordinateMapAtChartPoint.At(d, c, identity, w)))
					atW.Do(SplitConjAll(
						Case(
							"The d-coordinates form an n-vector",
							By(forwardAtW, chartD, wInD, ChartCoordinateVector.At(n, T, d, w))),
						Case(
							"The two changes undo each other",
							By(forwardAtW, backwardAtW))))
				}))
			vectorValues := a.TermAs[Set[Fun[Nat, Real]]](
				"λv:(num → real). vec⟨n⟩(«coordinate map»(c, d, λt:A. t)(v))")
			returns := a.TermAs[Set[Fun[Nat, Real]]](
				"λv:(num → real). v = «coordinate map»(d, c, λt:A. t)(«coordinate map»(c, d, λt:A. t)(v))")
			mapped := a.Have(
				"On its domain the change from c to d takes n-vector values",
				"∀v:(num → real). v ∈ «map domain»(c, d, λt:A. t) ⇒ vec⟨n⟩(«coordinate map»(c, d, λt:A. t)(v))",
				By(pointwise, set_image.ForallInImage.At(coordinatesC, overlap, vectorValues)))
			inverse := a.Have(
				"On that domain the change back undoes it",
				Statement{
					Binders:    "∀v:(num → real).",
					Hypotheses: []string{"v ∈ «map domain»(c, d, λt:A. t)"},
					Conclusion: "v = «coordinate map»(d, c, λt:A. t)(«coordinate map»(c, d, λt:A. t)(v))",
				},
				By(pointwise, set_image.ForallInImage.At(coordinatesC, overlap, returns)))
			r, ball := a.ObtainAs[Real](
				"A ball about the c-coordinates of z lies in the open domain",
				"∃r:real. "+
					"    &0 < r ∧ "+
					"    (∀v:(num → real). vec⟨n⟩(v) ∧ ‖v - snd(c, z)‖_n < r ⇒ v ∈ «map domain»(c, d, λt:A. t))",
				By(forwardChange[0], pInDomain, euclidean_topology.OpenIffNorm.At(n, domain)),
				Named("r"))
			radius := a.Conjuncts(
				ball,
				"The radius is positive",
				"The ball lies in the domain")
			ballValues := a.Have(
				"The change from c to d takes the ball to n-vectors",
				"∀v:(num → real). vec⟨n⟩(v) ∧ ‖v - snd(c, z)‖_n < r ⇒ vec⟨n⟩(«coordinate map»(c, d, λt:A. t)(v))",
				Derive(func(b *Argument) {
					v := b.FixAs[Fun[Nat, Real]]("v")
					near := b.Assume()
					b.Show(
						"The ball lies in the domain",
						By(near, radius[1].At(v), mapped.At(v)))
				}))
			ballIdentity := a.Have(
				"On the ball the change back after the change from c to d is the identity",
				Statement{
					Binders: "∀v:(num → real).",
					Hypotheses: []string{
						"vec⟨n⟩(v)",
						"‖v - snd(c, z)‖_n < r",
					},
					Conclusion: "v = («coordinate map»(d, c, λt:A. t) ∘ «coordinate map»(c, d, λt:A. t))(v)",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[Fun[Nat, Real]]("v")
					near := b.Assume()
					b.Show(
						"The ball lies in the domain, where the change back undoes the change",
						By(near, radius[1].At(v), inverse.At(v), functions.ComposeApply.At(backward, forward)))
				}))
			L := a.VecFunAs[Real, DimN, DimN](
				"matrix_act⟨n⟩(vec_jacobian_matrix⟨n, n⟩(«coordinate map»(c, d, λt:A. t), snd(c, z)))")
			K := a.VecFunAs[Real, DimN, DimN](
				"matrix_act⟨n⟩(vec_jacobian_matrix⟨n, n⟩(«coordinate map»(d, c, λt:A. t), snd(d, z)))")
			round := a.VecFunAs[Real, DimN, DimN](
				"«coordinate map»(d, c, λt:A. t) ∘ «coordinate map»(c, d, λt:A. t)")
			composite := a.VecFunAs[Real, DimN, DimN](
				"matrix_act⟨n⟩(vec_jacobian_matrix⟨n, n⟩(«coordinate map»(d, c, λt:A. t), snd(d, z))) ∘ " +
					"matrix_act⟨n⟩(vec_jacobian_matrix⟨n, n⟩(«coordinate map»(c, d, λt:A. t), snd(c, z)))")
			identityMap := a.VecFunAs[Real, DimN, DimN]("λv:(num → real). v")
			backwardAtImage := a.Have(
				"At the image of the c-coordinates of z, its d-coordinates, "+
					"the change from d to c has its Jacobian action for derivative",
				"vec_derivative_at⟨n, n⟩(«coordinate map»(d, c, λt:A. t), "+
					"    «coordinate map»(c, d, λt:A. t)(snd(c, z)), "+
					"    matrix_act⟨n⟩(vec_jacobian_matrix⟨n, n⟩(«coordinate map»(d, c, λt:A. t), snd(d, z))))",
				Simp(Fwd(forwardValue)),
				By(backwardAtQ))
			roundDerivative := a.Have(
				"By the chain rule the round trip has the composite of the two Jacobian actions for derivative",
				"vec_derivative_at⟨n, n⟩(«coordinate map»(d, c, λt:A. t) ∘ «coordinate map»(c, d, λt:A. t), "+
					"    snd(c, z), "+
					"    matrix_act⟨n⟩(vec_jacobian_matrix⟨n, n⟩(«coordinate map»(d, c, λt:A. t), snd(d, z))) ∘ "+
					"    matrix_act⟨n⟩(vec_jacobian_matrix⟨n, n⟩(«coordinate map»(c, d, λt:A. t), snd(c, z))))",
				By(
					forwardAtP,
					backwardAtImage,
					radius[0],
					ballValues,
					vec_derivative.VecDerivativeChain.At(forward, backward, L, K, p, r)))
			identityByChain := a.Have(
				"The identity agrees with the round trip on the ball, so has the same derivative",
				"vec_derivative_at⟨n, n⟩(λv:(num → real). v, "+
					"    snd(c, z), "+
					"    matrix_act⟨n⟩(vec_jacobian_matrix⟨n, n⟩(«coordinate map»(d, c, λt:A. t), snd(d, z))) ∘ "+
					"    matrix_act⟨n⟩(vec_jacobian_matrix⟨n, n⟩(«coordinate map»(c, d, λt:A. t), snd(c, z))))",
				By(
					radius[0],
					ballIdentity,
					roundDerivative,
					vec_derivative.VecDerivativeLocal.At(identityMap, round, composite, p, r)))
			pVector := a.Have(
				"The c-coordinates of z form an n-vector",
				"vec⟨n⟩(snd(c, z))",
				By(chartC, inC, ChartCoordinateVector.At(n, T, c, z)))
			a.Show(
				"The identity being its own derivative, and the derivative unique, "+
					"the composite of the Jacobian actions is the identity on n-vectors",
				By(
					identityByChain,
					vec_derivative.VecDerivativeIdentity.At(proof.Inhabit(p, pVector)),
					vec_derivative.VecDerivativeUnique.At(
						identityMap, composite, identityMap, p, proof.Inhabit(u, vector)),
					functions.ComposeApply.At(K, L)))
		}),
})}

var SmoothMapCompose = smoothMapComposeThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapCompose",
	Key:  "prop_a24950b04f0c1862",
	Deps: []registry.EntryLike{
		SmoothMapDef,
		continuous.Compose,
		functions.InverseOnLeft,
		vec_smooth.SmoothMapCompose,
		vec_smooth.SmoothLocal,
		vec_smooth.ContinuouslyDifferentiableCongruence,
	},
	Build: family.Card(Statement{
		Binders: "∀n m k:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀S:set(set(B)). " +
			"∀ℬ:set(prod(set(B), B → num → real)). " +
			"∀R:set(set(C)). " +
			"∀𝒞:set(prod(set(C), C → num → real)). " +
			"∀f:(A → B). " +
			"∀g:(B → C).",
		Hypotheses: []string{
			"smooth_manifold_map⟨n, m⟩(T, 𝒜, S, ℬ, f)",
			"smooth_manifold_map⟨m, k⟩(S, ℬ, R, 𝒞, g)",
		},
		Conclusion: "smooth_manifold_map⟨n, k⟩(T, 𝒜, R, 𝒞, g ∘ f)",
	},
		"Continuity composes. Locally choose an intermediate chart containing f(x); the "+
			"coordinate expression of g∘f agrees with the composite of the two coordinate "+
			"expressions on an open neighbourhood. SmoothMapCompose and SmoothLocal then "+
			"give the required expression on each source/target chart preimage."),
})}

var SmoothMapConstant = smoothMapConstantThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapConstant",
	Key:  "prop_cd7384cb1b0dfb07",
	Deps: []registry.EntryLike{
		SmoothMapDef,
		continuous.Constant,
		vec_smooth.SmoothConst,
		vec_smooth.ContinuouslyDifferentiableCongruence,
	},
	Build: family.Card(Statement{
		Binders: "∀n m:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀S:set(set(B)). " +
			"∀ℬ:set(prod(set(B), B → num → real)). " +
			"∀b:B.",
		Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)", "smooth_manifold⟨m⟩(S, ℬ)", "b ∈ ⋃S"},
		Conclusion: "smooth_manifold_map⟨n, m⟩(T, 𝒜, S, ℬ, λx:A. b)",
	},
		"The constant carrier map is continuous. For a target chart containing b its coordinate "+
			"expression is the constant coordinate vector of b on the source chart image; for other "+
			"target charts the tested domain is empty. SmoothConst handles every coordinate."),
})}

var SmoothMapCongruence = smoothMapCongruenceThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapCongruence",
	Key:  "prop_9070af64bc20570f",
	Deps: []registry.EntryLike{
		SmoothMapDef,
		continuous.Eq,
		functions.InverseOnIn,
		vec_smooth.ContinuouslyDifferentiableCongruence,
	},
	Build: family.Card(Statement{
		Binders: "∀n m:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀S:set(set(B)). " +
			"∀ℬ:set(prod(set(B), B → num → real)). " +
			"∀f g:(A → B).",
		Hypotheses: []string{
			"smooth_manifold_map⟨n, m⟩(T, 𝒜, S, ℬ, f)",
			"∀x:A. x ∈ ⋃T ⇒ f(x) = g(x)",
		},
		Conclusion: "smooth_manifold_map⟨n, m⟩(T, 𝒜, S, ℬ, g)",
	},
		"Carrier agreement preserves continuity and every chart preimage domain. On that open "+
			"domain the chosen chart inverse lies in the carrier, so the coordinate expressions "+
			"agree; smoothness is preserved by open-domain congruence in every coordinate."),
})}

var SmoothMapRestrict = smoothMapRestrictThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapRestrict",
	Key:  "prop_19e80147b40ffe8f",
	Deps: []registry.EntryLike{
		SmoothMapCompatibleCharts,
		OpenSubmanifold,
		OpenCompatibleChart,
		continuous.FromSubtopology,
		continuous.IntoSubtopology,
		vec_smooth.SmoothSubset,
	},
	Build: family.Card(Statement{
		Binders: "∀n m:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀S:set(set(B)). " +
			"∀ℬ:set(prod(set(B), B → num → real)). " +
			"∀f:(A → B). " +
			"∀U:set(A). " +
			"∀V:set(B).",
		Hypotheses: []string{
			"smooth_manifold_map⟨n, m⟩(T, 𝒜, S, ℬ, f)",
			"U ∈ T",
			"V ∈ S",
			"image(f, U) ⊆ V",
		},
		Conclusion: "smooth_manifold_map⟨n, m⟩(subtopology(T, U), " +
			"    open_submanifold_atlas⟨n⟩(T, 𝒜, U), " +
			"    subtopology(S, V), " +
			"    open_submanifold_atlas⟨m⟩(S, ℬ, V), " +
			"    f)",
	},
		"The restricted carrier map is continuous into the target subspace. "+
			"OpenCompatibleChart identifies both restricted chart families with "+
			"compatible original charts, so SmoothMapCompatibleCharts supplies "+
			"the same coordinate expressions on their restricted open domains."),
})}

var SmoothMapLocal = smoothMapLocalThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapLocal",
	Key:  "prop_993fc5d37a08f50f",
	Deps: []registry.EntryLike{
		SmoothMapCompatibleCharts,
		OpenCompatibleChart,
		ChartRestrict,
		continuous.OpenPasting,
		vec_smooth.SmoothLocal,
		vec_smooth.ContinuouslyDifferentiableCongruence,
	},
	Build: family.Card(Statement{
		Binders: "∀n m:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀S:set(set(B)). " +
			"∀ℬ:set(prod(set(B), B → num → real)). " +
			"∀f:(A → B).",
		Hypotheses: []string{
			"smooth_manifold⟨n⟩(T, 𝒜)",
			"smooth_manifold⟨m⟩(S, ℬ)",
			"∀x:A. " +
				"    x ∈ ⋃T ⇒ " +
				"    ∃U:set(A). " +
				"        U ∈ T ∧ " +
				"        x ∈ U ∧ " +
				"        smooth_manifold_map⟨n, m⟩(subtopology(T, U), open_submanifold_atlas⟨n⟩(T, 𝒜, U), S, ℬ, f)",
		},
		Conclusion: "smooth_manifold_map⟨n, m⟩(T, 𝒜, S, ℬ, f)",
	},
		"The open neighbourhoods in the hypothesis cover the carrier, so OpenPasting gives "+
			"global continuity. Restrict each original source chart to these neighbourhoods; the "+
			"local smooth-map hypotheses give smooth coordinate expressions on the corresponding "+
			"open pieces. SmoothLocal in each target coordinate yields the global chart test."),
})}

var SmoothOpenInclusion = smoothOpenInclusionThm{family.Add(registry.ProofEntry{
	Name: "SmoothOpenInclusion",
	Key:  "prop_90ced164a84dc851",
	Deps: []registry.EntryLike{
		OpenSubmanifold,
		OpenCompatibleChart,
		CompatibleTransition,
		continuous.FromSubtopology,
		continuous.Identity,
	},
	Build: family.Card(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀U:set(A).",
		Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)", "U ∈ T"},
		Conclusion: "smooth_manifold_map⟨n, n⟩(subtopology(T, U), " +
			"    open_submanifold_atlas⟨n⟩(T, 𝒜, U), " +
			"    T, " +
			"    𝒜, " +
			"    identity_map)",
	},
		"Subspace inclusion is continuous. Its coordinate expressions "+
			"are transitions from the compatible charts lying in U to the "+
			"original atlas charts, which are smooth by CompatibleTransition."),
})}

var SmoothMapEuclidean = smoothMapEuclideanThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapEuclidean",
	Key:  "prop_ccdb22f19a6355d9",
	Reading: "The explicit image condition is retained even when the target dimension is " +
		"zero. Arbitrary function values outside U do not affect either side because U is open.",
	Deps: []registry.EntryLike{
		EuclideanManifold,
		SmoothMapDef,
		euclidean_topology.ContinuousIffCoordinates,
		continuous.IntoSubtopology,
		functions.InverseOnLeft,
		vec_smooth.ContinuouslyDifferentiableCongruence,
	},
	Build: family.Card(Statement{
		Binders:    "∀n m:num. ∀U V:set(num → real). ∀f:((num → real) → num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n)", "V ∈ euclidean_topology(m)"},
		Conclusion: "smooth_manifold_map⟨n, m⟩(subtopology(euclidean_topology(n), U), " +
			"    euclidean_atlas(U), " +
			"    subtopology(euclidean_topology(m), V), " +
			"    euclidean_atlas(V), " +
			"    f) ⇔ " +
			"vec_smooth_map_on⟨n, m⟩(U, f) ∧ image(f, U) ⊆ V",
	},
		"With the two identity charts the coordinate expression agrees with f on U. Smooth coordinate "+
			"functions give continuity into Euclidean space, and the image condition gives continuity "+
			"into V; conversely the manifold map supplies the image condition and the sole chart test on "+
			"all of U. In target dimension zero continuity follows from the singleton target carrier."),
})}
