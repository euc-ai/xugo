// Smooth maps between manifolds: smoothness may be tested in any compatible
// charts, composes, restricts to open submanifolds and corestricts to an open
// submanifold holding its values, and between open sets of Euclidean spaces
// in their identity charts is smoothness on the open set, so a linear map
// carrying one such open set into another is smooth; the identity, the
// inclusion of an open submanifold and that of one open set of ℝⁿ into a
// larger one are smooth, and the Jacobians of the two chart changes at a
// point are inverse.

package smooth_manifold

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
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

// ChartPointIn — the point of a chart's domain over a coordinate point of
// the image of a part S of that domain lies in S: the coordinate point comes
// from some point of S, and the chart, one-to-one on its domain, is inverted
// there by its inverse.
var ChartPointIn = chartPointInThm{family.Add(registry.ProofEntry{
	Name: "ChartPointIn",
	Key:  "prop_cdbae3842395ea1c",
	Build: family.Theorem(Statement{
		Binders: "∀c:prod(set(A), A → num → real). ∀S:set(A). ∀y:(num → real).",
		Hypotheses: []string{
			"injective_on(fst(c), snd(c))",
			"S ⊆ fst(c)",
			"y ∈ image(snd(c), S)",
		},
		Conclusion: "inverse_on(fst(c), snd(c), y) ∈ S",
	}, func(
		a *Argument,
		c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		S *Expr[Set[A]],
		y *Arrow[Nat, Real],
		injective, inDomain, inImage Fact,
	) {
		domain := a.TermAs[Set[A]]("fst(c)")
		chart := a.TermAs[Fun2[A, Nat, Real]]("snd(c)")
		x, from := a.ObtainAs[A](
			"y is the coordinate point of some x in S",
			"∃x:A. y = snd(c, x) ∧ x ∈ S",
			By(inImage, set_basic.InImage.At(chart, S, y)))
		a.Show(
			"x lies in the domain of c, so the inverse of c returns x at y",
			By(injective, inDomain, from, functions.InverseOnLeft.At(domain, chart, x), set_basic.SubsetDef))
	}),
})}

// MapDomainPointIn — h carries the point of c over a coordinate point z of
// the map domain of c, t and h into the domain of t: the map domain is the
// image under c of the points of c's domain that h carries into t, and
// ChartPointIn returns z to one of them.
var MapDomainPointIn = mapDomainPointInThm{family.Add(registry.ProofEntry{
	Name: "MapDomainPointIn",
	Key:  "prop_1efd6655dd70fd62",
	Build: family.Theorem(Statement{
		Binders: "∀c:prod(set(A), A → num → real). " +
			"∀t:prod(set(B), B → num → real). " +
			"∀h:(A → B). " +
			"∀z:(num → real).",
		Hypotheses: []string{
			"injective_on(fst(c), snd(c))",
			"z ∈ «map domain»(c, t, h)",
		},
		Conclusion: "h(inverse_on(fst(c), snd(c), z)) ∈ fst(t)",
	}, func(
		a *Argument,
		c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		t *Expr[Prod[Set[B], Fun2[B, Nat, Real]]],
		h *Arrow[A, B],
		z *Expr[Fun[Nat, Real]],
		injective, inDomain Fact,
	) {
		part := a.Have(
			"the points of c that h carries into t lie in the domain of c",
			"«chartPreimage»(c, h, fst(t)) ⊆ fst(c)",
			BySets())
		a.Show(
			"the point of c over z is one of them",
			By(
				injective,
				part,
				inDomain,
				ChartPointIn.At(c, a.TermAs[Set[A]]("«chartPreimage»(c, h, fst(t))"), z)))
	}),
})}

// TargetChartAround — every coordinate point y of a compatible chart c of
// the source of a smooth map f lies in the map domain of c and some
// compatible chart of the target: f carries the point x of c over y into
// the target, whose smooth atlas has a compatible chart around f(x).
var TargetChartAround = targetChartAroundThm{family.Add(registry.ProofEntry{
	Name: "TargetChartAround",
	Key:  "prop_e5fb7a23dcb84ee2",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀f:(A → B). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"compatible_chart(M, c)",
			"y ∈ image(snd(c), fst(c))",
		},
		Conclusion: "∃d:prod(set(B), B → num → real). compatible_chart(N, d) ∧ y ∈ «map domain»(c, d, f)",
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		N *Expr[ManifoldOps[B]],
		f *Arrow[A, B],
		c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		y *Arrow[Nat, Real],
		smooth, compatible, inImage Fact,
	) {
		data := a.Conjuncts(
			a.Unfolded(smooth, SmoothMapDef),
			"the source is a smooth manifold",
			"the target is a smooth manifold",
			"f is continuous",
			"the coordinate maps between atlas charts are smooth")
		x := a.TermAs[A]("inverse_on(fst(c), snd(c), y)")
		image := a.Have(
			"f carries the point x of c over y into the target",
			"f(inverse_on(fst(c), snd(c), y)) ∈ ⋃N.topology",
			By(compatible, inImage, CompatibleChartImage.At(M, c), continuous.MapsInto.Read(data[2])))
		d, around := a.ObtainAs[Prod[Set[B], Fun2[B, Nat, Real]]](
			"the smooth atlas of the target has a compatible chart d around f(x)",
			"∃d:prod(set(B), B → num → real). "+
				"    compatible_chart(N, d) ∧ f(inverse_on(fst(c), snd(c), y)) ∈ fst(d)",
			By(image, SmoothManifoldAtlas.Read(data[1]), CompatibleChartAround.At(N, f.Apply(x))))
		domain := a.TermAs[Set[A]]("fst(c)")
		chart := a.TermAs[Fun2[A, Nat, Real]]("snd(c)")
		a.Take(d)
		a.Show(
			"y is the coordinate point of x, which lies in the domain of c and is carried into d",
			By(
				around,
				inImage,
				functions.InverseOnIn.At(domain, chart, y),
				functions.InverseOnRight.At(domain, chart, y),
				set_basic.InImage.At(chart, a.TermAs[Set[A]]("«chartPreimage»(c, f, fst(d))"), y)))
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
	Key:  "prop_46de0dd45989e6de",
	Reading: "Each coordinate expression is tested on the part of the source chart that f " +
		"carries into the target chart: a whole source chart need not map into any one target chart.",
	Build: family.Sections(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀N:smooth_manifold_on(B). ∀f:(A → B).",
		Conclusion: "smooth_manifold_map(M, N, f) ⇔ " +
			"continuous_map(M.topology, N.topology, f) ∧ " +
			"(∀c:prod(set(A), A → num → real). ∀d:prod(set(B), B → num → real). " +
			"    compatible_chart(M, c) ∧ compatible_chart(N, d) ⇒ " +
			"    vec_smooth_map_on⟨M.dim, N.dim⟩(«map domain»(c, d, f), «coordinate map»(c, d, f)))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			type point = Fun[Nat, Real]
			type vectorMap = Fun2[point, Nat, Real]

			smoothNeighborhood := ctx.Lemma(Statement{
				Binders: "∀M:manifold_ops(A). " +
					"∀N:manifold_ops(B). " +
					"∀f:(A → B). " +
					"∀c:prod(set(A), A → num → real). " +
					"∀d:prod(set(B), B → num → real). " +
					"∀y:(num → real).",
				Hypotheses: []string{
					"smooth_manifold_map(M, N, f)",
					"compatible_chart(M, c)",
					"compatible_chart(N, d)",
					"y ∈ «map domain»(c, d, f)",
				},
				Conclusion: "∃U:set(num → real). " +
					"    y ∈ U ∧ vec_smooth_map_on⟨M.dim, N.dim⟩(U, «coordinate map»(c, d, f))",
			}, func(
				a *Argument,
				M *Expr[ManifoldOps[A]],
				N *Expr[ManifoldOps[B]],
				f *Arrow[A, B],
				c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
				d *Expr[Prod[Set[B], Fun2[B, Nat, Real]]],
				y *Expr[point],
				smoothMap, sourceCompatible, targetCompatible, inDomain Fact,
			) {
				n := a.TermAs[Nat]("M.dim")
				m := a.TermAs[Nat]("N.dim")
				T := a.TermAs[Set[Set[A]]]("M.topology")
				𝒜 := a.TermAs[Set[Prod[Set[A], Fun2[A, Nat, Real]]]]("M.atlas")
				S := a.TermAs[Set[Set[B]]]("N.topology")
				ℬ := a.TermAs[Set[Prod[Set[B], Fun2[B, Nat, Real]]]]("N.atlas")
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
				cChart, cChanges := cData[0], cData[1]
				dChart, dChanges := dData[0], dData[1]
				cOpen := a.Have(
					"The domain of c is open",
					"fst(c) ∈ M.topology",
					By(sourceCompatible, CompatibleChartDomainOpen.At(M, c)))
				dOpen := a.Have(
					"The domain of d is open",
					"fst(d) ∈ N.topology",
					By(targetCompatible, CompatibleChartDomainOpen.At(N, d)))
				xInT := a.Have(
					"x belongs to the source space",
					"x ∈ ⋃M.topology",
					BySets(atPoint, cOpen, set_order.MemberSubsetUnions.At(T, cDom)))
				fxInS := a.Have(
					"f(x) belongs to the target space",
					"f(x) ∈ ⋃N.topology",
					BySets(atPoint, dOpen, set_order.MemberSubsetUnions.At(S, dDom)))

				coversSource := a.Have(
					"The source atlas covers the source space",
					"⋃image(fst, M.atlas) = ⋃M.topology",
					By(sourceManifold, SmoothManifoldOn.At(M), AtlasDef.At(n, T, 𝒜)))
				e, eAtPoint := a.ObtainAs[Prod[Set[A], Fun2[A, Nat, Real]]](
					"Choose an original source chart through x",
					"∃e:prod(set(A), A → num → real). e ∈ M.atlas ∧ x ∈ fst(e)",
					BySets(coversSource, xInT))
				coversTarget := a.Have(
					"The target atlas covers the target space",
					"⋃image(fst, N.atlas) = ⋃N.topology",
					By(targetManifold, SmoothManifoldOn.At(N), AtlasDef.At(m, S, ℬ)))
				j, jAtPoint := a.ObtainAs[Prod[Set[B], Fun2[B, Nat, Real]]](
					"Choose an original target chart through f(x)",
					"∃j:prod(set(B), B → num → real). j ∈ N.atlas ∧ f(x) ∈ fst(j)",
					BySets(coversTarget, fxInS))
				eChart := a.Have(
					"e is a chart of the source atlas",
					"manifold_chart⟨M.dim⟩(M.topology, e)",
					By(eAtPoint, sourceManifold, SmoothManifoldOn.At(M), AtlasDef.At(n, T, 𝒜)))
				jChart := a.Have(
					"j is a chart of the target atlas",
					"manifold_chart⟨N.dim⟩(N.topology, j)",
					By(jAtPoint, targetManifold, SmoothManifoldOn.At(N), AtlasDef.At(m, S, ℬ)))
				eOpen := a.Have(
					"The domain of e is open",
					"fst(e) ∈ M.topology",
					By(eChart, ChartDomainOpen.At(n, T, e)))
				jOpen := a.Have(
					"The domain of j is open",
					"fst(j) ∈ N.topology",
					By(jChart, ChartDomainOpen.At(m, S, j)))

				eDom := a.TermAs[Set[A]]("fst(e)")
				jDom := a.TermAs[Set[B]]("fst(j)")
				eCoords := a.TermAs[Fun2[A, Nat, Real]]("snd(e)")
				jCoords := a.TermAs[Fun2[B, Nat, Real]]("snd(j)")
				D, DDef := a.LetAs[Set[B]]("D", "fst(j) ∩ fst(d)")
				P, PDef := a.LetAs[Set[A]]("P", "preimage_on(⋃M.topology, f, D)")
				R, RDef := a.LetAs[Set[A]]("R", "fst(c) ∩ fst(e) ∩ P")
				U, UDef := a.LetAs[Set[point]]("U", "image(snd(c), R)")
				V, VDef := a.LetAs[Set[point]]("V", "image(snd(e), R)")
				W, WDef := a.LetAs[Set[point]]("W", "«overlap»(j, d)")
				sourceTopology := SmoothManifoldTopology.Read(sourceManifold)
				targetTopology := SmoothManifoldTopology.Read(targetManifold)
				DOpen := a.Have(
					"The common domain of j and d is open",
					"D ∈ N.topology",
					By(
						Normalized,
						DDef,
						topological_space.InterOpen.Read(targetTopology).At(
							proof.MemberOf(jDom, jOpen),
							proof.MemberOf(dDom, dOpen))))
				POpen := a.Have(
					"The points that f carries into the common domain form an open set",
					"P ∈ M.topology",
					By(Normalized, PDef, continuous.PreimageOpen.Read(continuousMap).At(proof.MemberOf(D, DOpen))))
				ROpen := a.Have(
					"The common source neighborhood is open",
					"R ∈ M.topology",
					By(
						Normalized,
						RDef,
						topological_space.InterOpen.Read(sourceTopology).At(
							topological_space.InterOpen.Read(sourceTopology).At(
								proof.MemberOf(cDom, cOpen),
								proof.MemberOf(eDom, eOpen)),
							proof.MemberOf(P, POpen))))
				inC := a.Have(
					"R lies in the domain of c",
					"R ⊆ fst(c)",
					BySets(RDef))
				inE := a.Have(
					"R lies in the domain of e",
					"R ⊆ fst(e)",
					BySets(RDef))
				UOpen := a.Have(
					"The c-coordinates of R form an open set",
					"U ∈ euclidean_topology(M.dim)",
					By(Normalized, UDef, ROpen, inC, cChart, ChartOpenImage.At(n, T, c, R)))
				VOpen := a.Have(
					"The e-coordinates of R form an open set",
					"V ∈ euclidean_topology(M.dim)",
					By(Normalized, VDef, ROpen, inE, eChart, ChartOpenImage.At(n, T, e, R)))
				WOpen := a.Have(
					"The j-coordinates of D form an open set",
					"W ∈ euclidean_topology(N.dim)",
					By(Normalized, WDef, jChart, dChart, ChartOverlapOpen.At(m, S, j, d)))
				cInjective := a.Have(
					"The c-coordinate map is injective",
					"injective_on(fst(c), snd(c))",
					By(sourceCompatible, CompatibleChartInjective.At(M, c)))
				eInjective := a.Have(
					"The e-coordinate map is injective",
					"injective_on(fst(e), snd(e))",
					By(eChart, ChartInjective.At(n, T, e)))
				jInjective := a.Have(
					"The j-coordinate map is injective",
					"injective_on(fst(j), snd(j))",
					By(jChart, ChartInjective.At(m, S, j)))
				F, FDef := a.LetAs[vectorMap]("F", "«transition»(c, e)")
				G, GDef := a.LetAs[vectorMap]("G", "«coordinate map»(e, j, f)")
				H, HDef := a.LetAs[vectorMap]("H", "«transition»(j, d)")
				Q, QDef := a.LetAs[vectorMap]("Q", "«coordinate map»(c, d, f)")
				trace := a.Have(
					"Track a coordinate point through both transitions and the original map",
					"∀z:(num → real). z ∈ U ⇒ F(z) ∈ V ∧ G(F(z)) ∈ W ∧ (H ∘ (G ∘ F))(z) = Q(z)",
					Simp(Fwd(UDef), Fwd(set_image.ForallInImage)),
					Derive(func(atW *Argument) {
						w := atW.FixAs[A]("w")
						inR := atW.Assume()
						_, zDef := atW.LetAs[point]("z", "snd(c, w)")
						inCharts := atW.Have(
							"The point of R and its image lie in the four chart domains",
							"w ∈ fst(c) ∧ w ∈ fst(e) ∧ f(w) ∈ fst(j) ∧ f(w) ∈ fst(d)",
							BySets(inR, RDef, PDef, DDef))
						fw := f.Apply(w)
						first := atW.Have(
							"F reads w in e-coordinates",
							"F(z) = snd(e, w)",
							By(Normalized, FDef, zDef, cInjective, inCharts, TransitionAtChartPoint.At(c, e, w)))
						middle := atW.Have(
							"G reads f(w) in j-coordinates",
							"G(F(z)) = snd(j, f(w))",
							By(Normalized, GDef, first, eInjective, inCharts, CoordinateMapAtChartPoint.At(e, j, f, w)))
						direct := atW.Have(
							"Q reads f(w) in d-coordinates",
							"Q(z) = snd(d, f(w))",
							By(Normalized, QDef, zDef, cInjective, inCharts, CoordinateMapAtChartPoint.At(c, d, f, w)))
						last := atW.Have(
							"H changes from j-coordinates to d-coordinates",
							"H(G(F(z))) = snd(d, f(w))",
							By(Normalized, HDef, middle, jInjective, inCharts, TransitionAtChartPoint.At(j, d, fw)))
						fwInD := atW.Have(
							"f(w) lies in the common domain of j and d",
							"f(w) ∈ D",
							BySets(DDef, inCharts))
						inV := atW.Have(
							"F lands in the e-coordinates of R",
							"F(z) ∈ V",
							By(Normalized, first, VDef, inR, set_image.FunInImage.At(eCoords, R, w)))
						inW := atW.Have(
							"G lands in the overlap of j and d",
							"G(F(z)) ∈ W",
							By(Normalized, middle, WDef, DDef, fwInD, set_image.FunInImage.At(jCoords, D, fw)))
						atW.Show(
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
					"vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(c, e), F)",
					By(FDef, eAtPoint, cChanges.At(e)))
				GOnDomain := a.Have(
					"The original coordinate expression is smooth",
					"vec_smooth_map_on⟨M.dim, N.dim⟩(«map domain»(e, j, f), G)",
					By(GDef, atlasCoordinates.At(e, j), eAtPoint, jAtPoint))
				HSmooth := a.Have(
					"Compatibility gives smoothness of the target transition",
					"vec_smooth_map_on⟨N.dim, N.dim⟩(W, H)",
					By(Normalized, WDef, HDef, jAtPoint, dChanges.At(j)))
				FSmooth := a.Have(
					"Restrict the first transition to U",
					"vec_smooth_map_on⟨M.dim, M.dim⟩(U, F)",
					By(UInside, FOnOverlap, At(vec_smooth.VecSmoothMapSubset, n, n, sourceOverlap, U, F)))
				GSmooth := a.Have(
					"Restrict the original expression to V",
					"vec_smooth_map_on⟨M.dim, N.dim⟩(V, G)",
					By(VInside, GOnDomain, At(vec_smooth.VecSmoothMapSubset, n, m, originalDomain, V, G)))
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
				firstComposite := a.TermAs[vectorMap]("G ∘ F")
				composite := a.TermAs[vectorMap]("H ∘ (G ∘ F)")
				GFSmooth := a.Have(
					"Compose the source transition and original expression",
					"vec_smooth_map_on⟨M.dim, N.dim⟩(U, G ∘ F)",
					By(UOpen, VOpen, FSmooth, GSmooth, intoV, At(vec_smooth.SmoothMapCompose, n, n, m, U, V, F, G)))
				HGFSmooth := a.Have(
					"Compose with the target transition",
					"vec_smooth_map_on⟨M.dim, N.dim⟩(U, H ∘ (G ∘ F))",
					By(
						UOpen,
						WOpen,
						GFSmooth,
						HSmooth,
						intoW,
						At(vec_smooth.SmoothMapCompose, n, m, m, U, W, firstComposite, H)))
				QSmooth := a.Have(
					"Smoothness transfers to Q by agreement on U",
					"vec_smooth_map_on⟨M.dim, N.dim⟩(U, Q)",
					By(UOpen, HGFSmooth, agreement, At(vec_smooth.VecSmoothMapCongruence, n, m, U, composite, Q)))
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
				sourceManifold, targetManifold Fact,
				f *Arrow[A, B],
			) {
				M := a.TermAs[ManifoldOps[A]]("M")
				N := a.TermAs[ManifoldOps[B]]("N")
				n := a.TermAs[Nat]("M.dim")
				m := a.TermAs[Nat]("N.dim")
				a.Iff()
				a.Forward(
					"Smoothness holds in compatible charts",
					func(b *Argument, smooth Fact) {
						b.Show(
							"Continuity and smooth coordinate expressions",
							SplitConj(
								Case(
									"Continuity of the map",
									By(smooth, SmoothMapContinuous)),
								Case(
									"Smoothness of the coordinate expression",
									Derive(func(pair *Argument) {
										c := pair.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
										d := pair.FixAs[Prod[Set[B], Fun2[B, Nat, Real]]]("d")
										compatible := pair.Assume()
										domain := pair.TermAs[Set[point]]("«map domain»(c, d, f)")
										coordinates := pair.TermAs[vectorMap]("«coordinate map»(c, d, f)")
										pair.Show(
											"Smoothness is local on the coordinate domain",
											By(
												smooth,
												compatible,
												At(smoothNeighborhood, M, N, f, c, d),
												At(vec_smooth.VecSmoothMapLocal, n, m, domain, coordinates)))
									}))))
					})
				a.Backward(
					"The compatible-chart test includes the original atlases",
					func(b *Argument, test Fact) {
						conditions := b.Conjuncts(
							test,
							"The map is continuous",
							"Coordinate smoothness in compatible charts")
						continuity, compatibleTest := conditions[0], conditions[1]
						b.Show(
							"Continuity and tests on the original charts give a smooth map",
							Simp(Fwd(SmoothMapDef)),
							SplitConj(
								Case(
									"The source and target are smooth manifolds and the map is continuous",
									By(sourceManifold, targetManifold, continuity)),
								Case(
									"Test the map on two original charts",
									Derive(func(pair *Argument) {
										c := pair.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
										d := pair.FixAs[Prod[Set[B], Fun2[B, Nat, Real]]]("d")
										original := pair.Assume()
										sourceCompatible := pair.Have(
											"An original source chart is compatible with the source atlas",
											"compatible_chart(M, c)",
											By(original, sourceManifold, SmoothManifoldOn.At(M), AtlasMemberCompatible.At(M, c)))
										targetCompatible := pair.Have(
											"An original target chart is compatible with the target atlas",
											"compatible_chart(N, d)",
											By(original, targetManifold, SmoothManifoldOn.At(N), AtlasMemberCompatible.At(N, d)))
										pair.Show(
											"Apply the test to the original chart pair",
											By(compatibleTest.At(c, d), sourceCompatible, targetCompatible))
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
	Key:  "prop_6b88f1842de444fd",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀f:(A → B). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀d:prod(set(B), B → num → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"compatible_chart(M, c)",
			"compatible_chart(N, d)",
		},
		Conclusion: "«map domain»(c, d, f) ∈ euclidean_topology(M.dim) ∧ " +
			"vec_smooth_map_on⟨M.dim, N.dim⟩(«map domain»(c, d, f), «coordinate map»(c, d, f))",
	},
		func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			N *Expr[ManifoldOps[B]],
			f *Arrow[A, B],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			d *Expr[Prod[Set[B], Fun2[B, Nat, Real]]],
			smoothMap, sourceCompatible, targetCompatible Fact,
		) {
			n := a.TermAs[Nat]("M.dim")
			T := a.TermAs[Set[Set[A]]]("M.topology")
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
				"manifold_chart⟨M.dim⟩(M.topology, c)",
				By(sourceCompatible, CompatibleChartIsChart.At(M, c)))
			chartData := a.Conjuncts(
				a.Unfolded(chart, ChartDef),
				"The source carries a topology",
				"The source chart domain is open",
				"The source chart image is Euclidean open",
				"The source chart is a homeomorphism onto its image")
			topology, sourceOpen := chartData[0], chartData[1]
			sourceDomain := a.TermAs[Set[A]]("fst(c)")
			targetDomain := a.TermAs[Set[B]]("fst(d)")
			preimage := a.TermAs[Set[A]]("preimage_on(⋃M.topology, f, fst(d))")
			targetOpen := a.Have(
				"The target chart domain is open",
				"fst(d) ∈ N.topology",
				By(targetCompatible, CompatibleChartDomainOpen.At(N, d)))
			preimageOpen := a.Have(
				"The preimage of the target chart domain is open",
				"preimage_on(⋃M.topology, f, fst(d)) ∈ M.topology",
				By(continuous.PreimageOpen.Read(continuousMap).At(proof.MemberOf(targetDomain, targetOpen))))
			activeDomain := a.TermAs[Set[A]]("«chartPreimage»(c, f, fst(d))")
			activeIsIntersection := a.Have(
				"The active source domain is the chart domain intersected with the preimage",
				"«chartPreimage»(c, f, fst(d)) = fst(c) ∩ preimage_on(⋃M.topology, f, fst(d))",
				BySets(sourceOpen, set_order.MemberSubsetUnions.At(T, sourceDomain)))
			activeOpen := a.Have(
				"The active source domain is open",
				"«chartPreimage»(c, f, fst(d)) ∈ M.topology",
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
							SmoothMapCompatibleCharts.At(M, N, f)))))
		}),
})}

// SmoothMapIdentity — the identity is smooth because its coordinate maps
// are the atlas transitions on chart overlaps.
var SmoothMapIdentity = smoothMapIdentityThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapIdentity",
	Key:  "prop_13f05bb8b600ed0c",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A).",
		Conclusion: "smooth_manifold_map(M, M, identity_map)",
	},
		func(a *Argument, manifold Fact) {
			atlas := a.Have(
				"The manifold has a smooth atlas",
				"smooth_atlas⟨M.dim⟩(M.topology, M.atlas)",
				By(manifold, SmoothManifoldOn),
			)
			coordinates := a.Have(
				"The chart expression of the identity is smooth on the overlap",
				Statement{
					Binders: "∀c d:prod(set(A), A → num → real).",
					Hypotheses: []string{
						"c ∈ M.atlas",
						"d ∈ M.atlas",
					},
					Conclusion: "vec_smooth_map_on⟨M.dim, M.dim⟩(«map domain»(c, d, identity_map), " +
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

// TransitionDerivativeInverse — at a point z of two charts compatible with a
// smooth atlas, the derivative of the chart change from d to c undoes the
// derivative of the chart change from c to d on the n-vectors. Each change is
// smooth on its open domain, the overlap read in coordinates, as between
// compatible charts; there the change from d to c after the change from c to
// d is the identity; the chain rule on a ball about c's coordinates of z
// makes the composite of their Jacobian actions a derivative of the identity
// there, and the derivative is unique. The hypotheses are symmetric in c and
// d, so the member read at (d, c) is the right inverse.
var TransitionDerivativeInverse = transitionDerivativeInverseThm{family.Add(registry.ProofEntry{
	Name: "TransitionDerivativeInverse",
	Key:  "prop_a46d68b0e04cca77",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). ∀c d:prod(set(A), A → num → real). ∀z:A. ∀u:(num → real).",
		Hypotheses: []string{
			"smooth_atlas⟨M.dim⟩(M.topology, M.atlas)",
			"compatible_chart(M, c)",
			"compatible_chart(M, d)",
			"z ∈ fst(c)",
			"z ∈ fst(d)",
			"vec⟨M.dim⟩(u)",
		},
		Conclusion: "matrix_act⟨M.dim⟩( " +
			"    vec_jacobian_matrix⟨M.dim, M.dim⟩(«coordinate map»(d, c, λt:A. t), snd(d, z)), " +
			"    matrix_act⟨M.dim⟩( " +
			"        vec_jacobian_matrix⟨M.dim, M.dim⟩(«coordinate map»(c, d, λt:A. t), snd(c, z)), u)) = " +
			"u",
	},
		func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			c, d *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			z *Expr[A],
			u *Expr[Fun[Nat, Real]],
			atlas, cCompatible, dCompatible, inC, inD, vector Fact,
		) {
			n := a.TermAs[Nat]("M.dim")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			identity := a.TermAs[Fun[A, A]]("λt:A. t")
			changes := a.Have(
				"Between two compatible charts the change of coordinates has an open domain and is smooth on it",
				Statement{
					Binders:    "∀c₁ c₂:prod(set(A), A → num → real).",
					Hypotheses: []string{"compatible_chart(M, c₁)", "compatible_chart(M, c₂)"},
					Conclusion: "«map domain»(c₁, c₂, λt:A. t) ∈ euclidean_topology(M.dim) ∧ " +
						"vec_smooth_map_on⟨M.dim, M.dim⟩(«map domain»(c₁, c₂, λt:A. t), «coordinate map»(c₁, c₂, λt:A. t))",
				},
				Derive(func(b *Argument) {
					first := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c₁")
					second := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c₂")
					compatible := b.Assume()
					common := b.Have(
						"The points of the first domain lying in the second form the two domains' intersection",
						"«chartPreimage»(c₁, λt:A. t, fst(c₂)) = fst(c₁) ∩ fst(c₂)",
						BySets())
					b.Show(
						"So the domain is the overlap and the change is the "+
							"transition, open and smooth as between compatible charts",
						Simp(Rev(functions.IdentityApply.Inst[A]()), Fwd(functions.ComposeIdentity)),
						By(
							common,
							atlas,
							compatible,
							CompatibleTransition.At(M, first, second),
							CompatibleTransitionSmooth.At(M, first, second)))
				}))
			chartC := a.Have(
				"The compatible chart c is a chart",
				"manifold_chart⟨M.dim⟩(M.topology, c)",
				By(cCompatible, CompatibleChartIsChart.At(M, c)))
			chartD := a.Have(
				"The compatible chart d is a chart",
				"manifold_chart⟨M.dim⟩(M.topology, d)",
				By(dCompatible, CompatibleChartIsChart.At(M, d)))
			injectiveC := a.Have(
				"The chart c is injective on its domain",
				"injective_on(fst(c), snd(c))",
				By(cCompatible, CompatibleChartInjective.At(M, c)))
			forward := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«coordinate map»(c, d, λt:A. t)")
			backward := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("«coordinate map»(d, c, λt:A. t)")
			domain := a.TermAs[Set[Fun[Nat, Real]]]("«map domain»(c, d, λt:A. t)")
			reverseDomain := a.TermAs[Set[Fun[Nat, Real]]]("«map domain»(d, c, λt:A. t)")
			commonDomain := a.TermAs[Set[A]]("«chartPreimage»(c, λt:A. t, fst(d))")
			reverseCommonDomain := a.TermAs[Set[A]]("«chartPreimage»(d, λt:A. t, fst(c))")
			coordinatesC := a.TermAs[Fun2[A, Nat, Real]]("snd(c)")
			coordinatesD := a.TermAs[Fun2[A, Nat, Real]]("snd(d)")
			p := a.TermAs[Fun[Nat, Real]]("snd(c, z)")
			q := a.TermAs[Fun[Nat, Real]]("snd(d, z)")
			forwardChange := a.Conjuncts(
				GroupPremises(cCompatible, dCompatible, changes.At(c, d)),
				"The change from c to d has an open domain in c's coordinates",
				"and is smooth on it")
			forwardOpen, forwardSmooth := forwardChange[0], forwardChange[1]
			backwardChange := a.Conjuncts(
				GroupPremises(dCompatible, cCompatible, changes.At(d, c)),
				"The change from d to c has an open domain in d's coordinates",
				"and is smooth on it")
			backwardOpen, backwardSmooth := backwardChange[0], backwardChange[1]
			zInCommon := a.Have(
				"The point lies in the common domain of c and d, read from c",
				"z ∈ «chartPreimage»(c, λt:A. t, fst(d))",
				BySets(inC, inD))
			pInDomain := a.Have(
				"Its c-coordinates lie in the domain of the change from c to d",
				"snd(c, z) ∈ «map domain»(c, d, λt:A. t)",
				By(zInCommon, set_image.FunInImage.At(coordinatesC, commonDomain, z)))
			zInReverseCommon := a.Have(
				"and in the common domain read from d",
				"z ∈ «chartPreimage»(d, λt:A. t, fst(c))",
				BySets(inD, inC))
			qInDomain := a.Have(
				"Its d-coordinates lie in the domain of the change from d to c",
				"snd(d, z) ∈ «map domain»(d, c, λt:A. t)",
				By(zInReverseCommon, set_image.FunInImage.At(coordinatesD, reverseCommonDomain, z)))
			forwardAtP := a.Have(
				"The change from c to d, smooth and so of class C¹ on its open domain, "+
					"has its Jacobian action for derivative at the c-coordinates of z",
				"vec_derivative_at⟨M.dim, M.dim⟩(«coordinate map»(c, d, λt:A. t), "+
					"    snd(c, z), "+
					"    matrix_act⟨M.dim⟩( "+
					"        vec_jacobian_matrix⟨M.dim, M.dim⟩(«coordinate map»(c, d, λt:A. t), snd(c, z))))",
				By(
					forwardOpen,
					forwardSmooth,
					pInDomain,
					At(vec_smooth.VecSmoothMapClassOne, n, n, domain, forward),
					At(vec_smooth.JacobianDerivative, n, n, domain, forward, p)))
			backwardAtQ := a.Have(
				"The change from d to c has its Jacobian action for derivative at the d-coordinates of z",
				"vec_derivative_at⟨M.dim, M.dim⟩(«coordinate map»(d, c, λt:A. t), "+
					"    snd(d, z), "+
					"    matrix_act⟨M.dim⟩( "+
					"        vec_jacobian_matrix⟨M.dim, M.dim⟩(«coordinate map»(d, c, λt:A. t), snd(d, z))))",
				By(
					backwardOpen,
					backwardSmooth,
					qInDomain,
					At(vec_smooth.VecSmoothMapClassOne, n, n, reverseDomain, backward),
					At(vec_smooth.JacobianDerivative, n, n, reverseDomain, backward, q)))
			forwardValue := a.Have(
				"The change from c to d sends the c-coordinates of z to its d-coordinates",
				"«coordinate map»(c, d, λt:A. t)(snd(c, z)) = snd(d, z)",
				By(injectiveC, inC, CoordinateMapAtChartPoint.At(c, d, identity, z)))
			pointwise := a.Have(
				"At the c-coordinates of each point of the common domain the "+
					"change to d gives an n-vector, and the change back returns them",
				Statement{
					Binders:    "∀w:A.",
					Hypotheses: []string{"w ∈ «chartPreimage»(c, λt:A. t, fst(d))"},
					Conclusion: "vec⟨M.dim⟩(«coordinate map»(c, d, λt:A. t)(snd(c, w))) ∧ " +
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
						By(
							dCompatible,
							CompatibleChartInjective.At(M, d),
							wInD,
							CoordinateMapAtChartPoint.At(d, c, identity, w)))
					atW.Do(SplitConjAll(
						Case(
							"The d-coordinates form an n-vector",
							By(forwardAtW, chartD, wInD, ChartCoordinateVector.At(n, T, d, w))),
						Case(
							"The two changes undo each other",
							By(forwardAtW, backwardAtW))))
				}))
			vectorValues := a.TermAs[Set[Fun[Nat, Real]]](
				"λv:(num → real). vec⟨M.dim⟩(«coordinate map»(c, d, λt:A. t)(v))")
			returns := a.TermAs[Set[Fun[Nat, Real]]](
				"λv:(num → real). v = «coordinate map»(d, c, λt:A. t)(«coordinate map»(c, d, λt:A. t)(v))")
			mapped := a.Have(
				"On its domain the change from c to d takes n-vector values",
				"∀v:(num → real). v ∈ «map domain»(c, d, λt:A. t) ⇒ vec⟨M.dim⟩(«coordinate map»(c, d, λt:A. t)(v))",
				By(pointwise, set_image.ForallInImage.At(coordinatesC, commonDomain, vectorValues)))
			inverse := a.Have(
				"On that domain the change back undoes it",
				Statement{
					Binders:    "∀v:(num → real).",
					Hypotheses: []string{"v ∈ «map domain»(c, d, λt:A. t)"},
					Conclusion: "v = «coordinate map»(d, c, λt:A. t)(«coordinate map»(c, d, λt:A. t)(v))",
				},
				By(pointwise, set_image.ForallInImage.At(coordinatesC, commonDomain, returns)))
			r, ball := a.ObtainAs[Real](
				"A ball about the c-coordinates of z lies in the open domain",
				"∃r:real. "+
					"    &0 < r ∧ "+
					"    (∀v:(num → real). "+
					"        vec⟨M.dim⟩(v) ∧ ‖v - snd(c, z)‖_(M.dim) < r ⇒ v ∈ «map domain»(c, d, λt:A. t))",
				By(forwardOpen, pInDomain, euclidean_topology.OpenIffNorm.At(n, domain)),
				Named("r"))
			radius := a.Conjuncts(
				ball,
				"The radius is positive",
				"The ball lies in the domain")
			positive, ballInDomain := radius[0], radius[1]
			ballValues := a.Have(
				"The change from c to d takes the ball to n-vectors",
				Statement{
					Binders: "∀v:(num → real).",
					Hypotheses: []string{
						"vec⟨M.dim⟩(v)",
						"‖v - snd(c, z)‖_(M.dim) < r",
					},
					Conclusion: "vec⟨M.dim⟩(«coordinate map»(c, d, λt:A. t)(v))",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[Fun[Nat, Real]]("v")
					near := b.Assume()
					b.Show(
						"The ball lies in the domain",
						By(near, ballInDomain.At(v), mapped.At(v)))
				}))
			ballIdentity := a.Have(
				"On the ball the change back after the change from c to d is the identity",
				Statement{
					Binders: "∀v:(num → real).",
					Hypotheses: []string{
						"vec⟨M.dim⟩(v)",
						"‖v - snd(c, z)‖_(M.dim) < r",
					},
					Conclusion: "v = («coordinate map»(d, c, λt:A. t) ∘ «coordinate map»(c, d, λt:A. t))(v)",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[Fun[Nat, Real]]("v")
					near := b.Assume()
					b.Show(
						"The ball lies in the domain, where the change back undoes the change",
						By(near, ballInDomain.At(v), inverse.At(v), functions.ComposeApply.At(backward, forward)))
				}))
			L := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]](
				"matrix_act⟨M.dim⟩(vec_jacobian_matrix⟨M.dim, M.dim⟩(«coordinate map»(c, d, λt:A. t), snd(c, z)))")
			K := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]](
				"matrix_act⟨M.dim⟩(vec_jacobian_matrix⟨M.dim, M.dim⟩(«coordinate map»(d, c, λt:A. t), snd(d, z)))")
			round := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]](
				"«coordinate map»(d, c, λt:A. t) ∘ «coordinate map»(c, d, λt:A. t)")
			composite := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]](
				"matrix_act⟨M.dim⟩( " +
					"    vec_jacobian_matrix⟨M.dim, M.dim⟩(«coordinate map»(d, c, λt:A. t), snd(d, z))) ∘ " +
					"matrix_act⟨M.dim⟩(vec_jacobian_matrix⟨M.dim, M.dim⟩(«coordinate map»(c, d, λt:A. t), snd(c, z)))")
			identityMap := a.TermAs[Fun2[Fun[Nat, Real], Nat, Real]]("λv:(num → real). v")
			backwardAtImage := a.Have(
				"At the image of the c-coordinates of z, its d-coordinates, "+
					"the change from d to c has its Jacobian action for derivative",
				"vec_derivative_at⟨M.dim, M.dim⟩(«coordinate map»(d, c, λt:A. t), "+
					"    «coordinate map»(c, d, λt:A. t)(snd(c, z)), "+
					"    matrix_act⟨M.dim⟩( "+
					"        vec_jacobian_matrix⟨M.dim, M.dim⟩(«coordinate map»(d, c, λt:A. t), snd(d, z))))",
				Simp(Fwd(forwardValue)),
				By(backwardAtQ))
			roundDerivative := a.Have(
				"By the chain rule the round trip has the composite of the two Jacobian actions for derivative",
				"vec_derivative_at⟨M.dim, M.dim⟩( "+
					"    «coordinate map»(d, c, λt:A. t) ∘ «coordinate map»(c, d, λt:A. t), "+
					"    snd(c, z), "+
					"    matrix_act⟨M.dim⟩( "+
					"        vec_jacobian_matrix⟨M.dim, M.dim⟩(«coordinate map»(d, c, λt:A. t), snd(d, z))) ∘ "+
					"    matrix_act⟨M.dim⟩( "+
					"        vec_jacobian_matrix⟨M.dim, M.dim⟩(«coordinate map»(c, d, λt:A. t), snd(c, z))))",
				By(
					forwardAtP,
					backwardAtImage,
					positive,
					ballValues,
					At(vec_derivative.VecDerivativeChain, n, n, n, forward, backward, L, K, p, r)))
			identityByChain := a.Have(
				"The identity agrees with the round trip on the ball, so has the same derivative",
				"vec_derivative_at⟨M.dim, M.dim⟩(λv:(num → real). v, "+
					"    snd(c, z), "+
					"    matrix_act⟨M.dim⟩( "+
					"        vec_jacobian_matrix⟨M.dim, M.dim⟩(«coordinate map»(d, c, λt:A. t), snd(d, z))) ∘ "+
					"    matrix_act⟨M.dim⟩( "+
					"        vec_jacobian_matrix⟨M.dim, M.dim⟩(«coordinate map»(c, d, λt:A. t), snd(c, z))))",
				By(
					positive,
					ballIdentity,
					roundDerivative,
					At(vec_derivative.VecDerivativeLocal, n, n, identityMap, round, composite, p, r)))
			pVector := a.Have(
				"The c-coordinates of z form an n-vector",
				"vec⟨M.dim⟩(snd(c, z))",
				By(chartC, inC, ChartCoordinateVector.At(n, T, c, z)))
			a.Show(
				"The identity being its own derivative, and the derivative unique, "+
					"the composite of the Jacobian actions is the identity on n-vectors",
				By(
					identityByChain,
					pVector,
					vector,
					At(vec_derivative.VecDerivativeIdentity, n, p),
					At(vec_derivative.VecDerivativeUnique, n, n, identityMap, composite, identityMap, p, u),
					functions.ComposeApply.At(K, L)))
		}),
})}

// SmoothMapCompose — a composite of smooth maps is smooth. Continuity
// composes. Near a point of the coordinate domain of g ∘ f in charts c and
// e, take an atlas chart d about the image point in the middle manifold: on
// the c-coordinates of the open set of points that f carries into d and g
// then into e, the coordinate map of g ∘ f is the coordinate map of g from d
// to e after that of f from c to d, smooth as a composite of smooth maps.
// Smoothness is local.
var SmoothMapCompose = smoothMapComposeThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapCompose",
	Key:  "prop_8dc95138f6ce921e",
	Build: family.Sections(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀P:manifold_ops(C). ∀f:(A → B). ∀g:(B → C).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"smooth_manifold_map(N, P, g)",
		},
		Conclusion: "smooth_manifold_map(M, P, g ∘ f)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			type point = Fun[Nat, Real]
			type vectorMap = Fun2[point, Nat, Real]

			smoothNeighborhood := ctx.Lemma(Statement{
				Binders: "∀M:manifold_ops(A). " +
					"∀N:manifold_ops(B). " +
					"∀P:manifold_ops(C). " +
					"∀f:(A → B). " +
					"∀g:(B → C). " +
					"∀c:prod(set(A), A → num → real). " +
					"∀e:prod(set(C), C → num → real). " +
					"∀y:(num → real).",
				Hypotheses: []string{
					"smooth_manifold_map(M, N, f)",
					"smooth_manifold_map(N, P, g)",
					"compatible_chart(M, c)",
					"compatible_chart(P, e)",
					"y ∈ «map domain»(c, e, g ∘ f)",
				},
				Conclusion: "∃W:set(num → real). " +
					"    y ∈ W ∧ vec_smooth_map_on⟨M.dim, P.dim⟩(W, «coordinate map»(c, e, g ∘ f))",
			}, func(
				a *Argument,
				M *Expr[ManifoldOps[A]],
				N *Expr[ManifoldOps[B]],
				P *Expr[ManifoldOps[C]],
				f *Arrow[A, B],
				g *Arrow[B, C],
				c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
				e *Expr[Prod[Set[C], Fun2[C, Nat, Real]]],
				y *Expr[point],
				smoothF, smoothG, cCompatible, eCompatible, inDomain Fact,
			) {
				n := a.TermAs[Nat]("M.dim")
				m := a.TermAs[Nat]("N.dim")
				k := a.TermAs[Nat]("P.dim")
				TM := a.TermAs[Set[Set[A]]]("M.topology")
				TN := a.TermAs[Set[Set[B]]]("N.topology")
				atlasN := a.TermAs[Set[Prod[Set[B], Fun2[B, Nat, Real]]]]("N.atlas")
				fData := a.Conjuncts(
					a.Unfolded(smoothF, SmoothMapDef),
					"M is a smooth manifold",
					"N is a smooth manifold",
					"f is continuous",
					"f is smooth between atlas charts")
				manifoldM, manifoldN, continuousF := fData[0], fData[1], fData[2]
				continuousG := a.Have(
					"g is continuous",
					"continuous_map(N.topology, P.topology, g)",
					By(smoothG, SmoothMapContinuous.At(N, P, g)))
				cDom := a.TermAs[Set[A]]("fst(c)")
				eDom := a.TermAs[Set[C]]("fst(e)")
				cCoords := a.TermAs[Fun2[A, Nat, Real]]("snd(c)")
				gf := a.TermAs[Fun[A, C]]("g ∘ f")
				x, atPoint := a.ObtainAs[A](
					"Choose the point of M that y represents",
					"∃x:A. y = snd(c, x) ∧ x ∈ fst(c) ∧ g(f(x)) ∈ fst(e)",
					By(
						inDomain,
						set_basic.InImage.At(cCoords, a.TermAs[Set[A]]("«chartPreimage»(c, g ∘ f, fst(e))"), y),
						functions.ComposeApply.At(g, f)))
				cOpen := a.Have(
					"The domain of c is open",
					"fst(c) ∈ M.topology",
					By(cCompatible, CompatibleChartDomainOpen.At(M, c)))
				xInM := a.Have(
					"x lies in M",
					"x ∈ ⋃M.topology",
					BySets(atPoint, cOpen, set_order.MemberSubsetUnions.At(TM, cDom)))
				fxInN := a.Have(
					"f, being continuous, takes x into N",
					"f(x) ∈ ⋃N.topology",
					By(xInM, continuous.MapsInto.Read(continuousF).At(x)))
				coversN := a.Have(
					"The atlas of N covers N",
					"⋃image(fst, N.atlas) = ⋃N.topology",
					By(manifoldN, SmoothManifoldOn.At(N), AtlasDef.At(m, TN, atlasN)))
				d, dAtPoint := a.ObtainAs[Prod[Set[B], Fun2[B, Nat, Real]]](
					"Choose an atlas chart d of N through f(x)",
					"∃d:prod(set(B), B → num → real). d ∈ N.atlas ∧ f(x) ∈ fst(d)",
					BySets(coversN, fxInN))
				dCompatible := a.Have(
					"d is compatible with the atlas of N",
					"compatible_chart(N, d)",
					By(dAtPoint, manifoldN, SmoothManifoldOn.At(N), AtlasMemberCompatible.At(N, d)))
				gCoordinates := a.Conjuncts(
					GroupPremises(smoothG, dCompatible, eCompatible, CoordinateMapSmooth.At(N, P, g, d, e)),
					"The coordinate domain of g from d to e is open",
					"and the coordinate map of g is smooth on it")
				gDomainOpen, gSmooth := gCoordinates[0], gCoordinates[1]
				dOpen := a.Have(
					"The domain of d is open",
					"fst(d) ∈ N.topology",
					By(dCompatible, CompatibleChartDomainOpen.At(N, d)))
				eOpen := a.Have(
					"The domain of e is open",
					"fst(e) ∈ P.topology",
					By(eCompatible, CompatibleChartDomainOpen.At(P, e)))

				dDom := a.TermAs[Set[B]]("fst(d)")
				dCoords := a.TermAs[Fun2[B, Nat, Real]]("snd(d)")
				D, DDef := a.LetAs[Set[B]]("D", "fst(d) ∩ preimage_on(⋃N.topology, g, fst(e))")
				R, RDef := a.LetAs[Set[A]]("R", "fst(c) ∩ preimage_on(⋃M.topology, f, D)")
				W, WDef := a.LetAs[Set[point]]("W", "image(snd(c), R)")
				DOpen := a.Have(
					"The points of d's domain that g carries into e's domain form an open set D",
					"D ∈ N.topology",
					By(
						Normalized,
						DDef,
						topological_space.InterOpen.Read(SmoothManifoldTopology.Read(manifoldN)).At(
							proof.MemberOf(dDom, dOpen),
							a.MemberOf[on.Any](
								a.TermAs[Set[B]]("preimage_on(⋃N.topology, g, fst(e))"),
								continuous.PreimageOpen.Read(continuousG).At(proof.MemberOf(eDom, eOpen))))))
				ROpen := a.Have(
					"The points of c's domain that f carries into D form an open set R",
					"R ∈ M.topology",
					By(
						Normalized,
						RDef,
						topological_space.InterOpen.Read(SmoothManifoldTopology.Read(manifoldM)).At(
							proof.MemberOf(cDom, cOpen),
							a.MemberOf[on.Any](
								a.TermAs[Set[A]]("preimage_on(⋃M.topology, f, D)"),
								continuous.PreimageOpen.Read(continuousF).At(proof.MemberOf(D, DOpen))))))
				inC := a.Have(
					"R lies in the domain of c",
					"R ⊆ fst(c)",
					BySets(RDef))
				WOpen := a.Have(
					"Its c-coordinates W form an open set",
					"W ∈ euclidean_topology(M.dim)",
					By(
						Normalized,
						WDef,
						ROpen,
						inC,
						cCompatible,
						CompatibleChartIsChart.At(M, c),
						ChartOpenImage.At(n, TM, c, R)))
				cInjective := a.Have(
					"c is injective on its domain",
					"injective_on(fst(c), snd(c))",
					By(cCompatible, CompatibleChartInjective.At(M, c)))
				dInjective := a.Have(
					"d is injective on its domain",
					"injective_on(fst(d), snd(d))",
					By(dCompatible, CompatibleChartInjective.At(N, d)))
				trace := a.Have(
					"On W the coordinate map of g ∘ f passes through d-coordinates",
					Statement{
						Binders:    "∀z:(num → real).",
						Hypotheses: []string{"z ∈ W"},
						Conclusion: "«coordinate map»(c, d, f)(z) ∈ «map domain»(d, e, g) ∧ " +
							"«coordinate map»(d, e, g)(«coordinate map»(c, d, f)(z)) = «coordinate map»(c, e, g ∘ f)(z)",
					},
					Simp(Fwd(WDef), Fwd(set_image.ForallInImage)),
					Derive(func(atW *Argument) {
						w := atW.FixAs[A]("w")
						inR := atW.Assume()
						_, zDef := atW.LetAs[point]("z", "snd(c, w)")
						inCharts := atW.Have(
							"w, f(w) and g(f(w)) lie in the domains of c, d and e",
							"w ∈ fst(c) ∧ f(w) ∈ fst(d) ∧ g(f(w)) ∈ fst(e)",
							BySets(inR, RDef, DDef))
						fw := f.Apply(w)
						toD := atW.Have(
							"The coordinate map of f reads f(w) in d-coordinates",
							"«coordinate map»(c, d, f)(z) = snd(d, f(w))",
							By(Normalized, zDef, cInjective, inCharts, CoordinateMapAtChartPoint.At(c, d, f, w)))
						fromD := atW.Have(
							"The coordinate map of g reads g(f(w)) in e-coordinates",
							"«coordinate map»(d, e, g)(snd(d, f(w))) = snd(e, g(f(w)))",
							By(dInjective, inCharts, CoordinateMapAtChartPoint.At(d, e, g, fw)))
						direct := atW.Have(
							"So does the coordinate map of g ∘ f",
							"«coordinate map»(c, e, g ∘ f)(z) = snd(e, g(f(w)))",
							By(
								zDef,
								cInjective,
								inCharts,
								CoordinateMapAtChartPoint.At(c, e, gf, w),
								functions.ComposeApply.At(g, f)))
						landed := atW.Have(
							"f(w) in d-coordinates lies in the coordinate domain of g",
							"«coordinate map»(c, d, f)(z) ∈ «map domain»(d, e, g)",
							By(
								toD,
								inCharts,
								set_image.FunInImage.At(dCoords, a.TermAs[Set[B]]("«chartPreimage»(d, g, fst(e))"), fw)))
						atW.Show(
							"Both routes reach the e-coordinates of g(f(w))",
							By(landed, toD, fromD, direct))
					}))

				F := a.TermAs[vectorMap]("«coordinate map»(c, d, f)")
				G := a.TermAs[vectorMap]("«coordinate map»(d, e, g)")
				GF := a.TermAs[vectorMap]("«coordinate map»(d, e, g) ∘ «coordinate map»(c, d, f)")
				Q := a.TermAs[vectorMap]("«coordinate map»(c, e, g ∘ f)")
				fDomain := a.TermAs[Set[point]]("«map domain»(c, d, f)")
				gDomain := a.TermAs[Set[point]]("«map domain»(d, e, g)")
				inFDomain := a.Have(
					"W lies in the coordinate domain of f from c to d",
					"W ⊆ «map domain»(c, d, f)",
					BySets(WDef, RDef, DDef))
				FSmooth := a.Have(
					"The coordinate map of f, smooth on its domain, is smooth on W",
					"vec_smooth_map_on⟨M.dim, N.dim⟩(W, «coordinate map»(c, d, f))",
					By(
						inFDomain,
						smoothF,
						cCompatible,
						dCompatible,
						CoordinateMapSmooth.At(M, N, f, c, d),
						At(vec_smooth.VecSmoothMapSubset, n, m, fDomain, W, F)))
				GFSmooth := a.Have(
					"and so is the coordinate map of g after it",
					"vec_smooth_map_on⟨M.dim, P.dim⟩(W, «coordinate map»(d, e, g) ∘ «coordinate map»(c, d, f))",
					By(
						WOpen,
						gDomainOpen,
						FSmooth,
						trace,
						gSmooth,
						At(vec_smooth.SmoothMapCompose, n, m, k, W, gDomain, F, G)))
				QSmooth := a.Have(
					"The coordinate map of g ∘ f agrees with that composite on W, so is smooth there",
					"vec_smooth_map_on⟨M.dim, P.dim⟩(W, «coordinate map»(c, e, g ∘ f))",
					By(
						WOpen,
						trace,
						GFSmooth,
						functions.ComposeApply.At(G, F),
						At(vec_smooth.VecSmoothMapCongruence, n, k, W, GF, Q)))
				xInR := a.Have(
					"x lies in R",
					"x ∈ R",
					BySets(RDef, DDef, atPoint, dAtPoint, xInM, fxInN))
				yInW := a.Have(
					"so y lies in W",
					"y ∈ W",
					By(Normalized, WDef, xInR, atPoint, set_image.FunInImage.At(cCoords, R, x)))
				a.Take(W)
				a.Show(
					"W is a neighbourhood of y on which the coordinate map of g ∘ f is smooth",
					By(yInW, QSmooth))
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				M *Expr[ManifoldOps[A]],
				N *Expr[ManifoldOps[B]],
				P *Expr[ManifoldOps[C]],
				f *Arrow[A, B],
				g *Arrow[B, C],
				smoothF, smoothG Fact,
			) {
				n := a.TermAs[Nat]("M.dim")
				k := a.TermAs[Nat]("P.dim")
				TP := a.TermAs[Set[Set[C]]]("P.topology")
				fData := a.Conjuncts(
					a.Unfolded(smoothF, SmoothMapDef),
					"M is a smooth manifold",
					"N is a smooth manifold",
					"f is continuous",
					"f is smooth between atlas charts")
				gData := a.Conjuncts(
					a.Unfolded(smoothG, SmoothMapDef),
					"N is a smooth manifold",
					"P is a smooth manifold",
					"g is continuous",
					"g is smooth between atlas charts")
				manifoldM, continuousF := fData[0], fData[2]
				manifoldP, continuousG := gData[1], gData[2]
				chartTest := a.Have(
					"The coordinate maps of g ∘ f between atlas charts are smooth",
					Statement{
						Binders: "∀c:prod(set(A), A → num → real). ∀e:prod(set(C), C → num → real).",
						Hypotheses: []string{
							"c ∈ M.atlas",
							"e ∈ P.atlas",
						},
						Conclusion: "vec_smooth_map_on⟨M.dim, P.dim⟩(«map domain»(c, e, g ∘ f), " +
							"    «coordinate map»(c, e, g ∘ f))",
					},
					Derive(func(pair *Argument) {
						c := pair.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
						e := pair.FixAs[Prod[Set[C], Fun2[C, Nat, Real]]]("e")
						atlasCharts := pair.Assume()
						cCompatible := pair.Have(
							"An atlas chart of M is compatible with its atlas",
							"compatible_chart(M, c)",
							By(atlasCharts, manifoldM, SmoothManifoldOn.At(M), AtlasMemberCompatible.At(M, c)))
						eCompatible := pair.Have(
							"An atlas chart of P is compatible with its atlas",
							"compatible_chart(P, e)",
							By(atlasCharts, manifoldP, SmoothManifoldOn.At(P), AtlasMemberCompatible.At(P, e)))
						domain := pair.TermAs[Set[point]]("«map domain»(c, e, g ∘ f)")
						coordinates := pair.TermAs[vectorMap]("«coordinate map»(c, e, g ∘ f)")
						pair.Show(
							"Smoothness is decided near each point of the coordinate domain",
							By(
								smoothF,
								smoothG,
								cCompatible,
								eCompatible,
								At(smoothNeighborhood, M, N, P, f, g, c, e),
								At(vec_smooth.VecSmoothMapLocal, n, k, domain, coordinates)))
					}))
				a.Show(
					"Continuity composes, and with the chart test g ∘ f is smooth",
					By(
						manifoldM,
						manifoldP,
						continuousG,
						continuous.Compose.Read(continuousF).At(TP, g),
						chartTest,
						SmoothMapDef))
			})
		}),
})}

// SmoothMapConstant — a constant map to a point of the target manifold is smooth.
var SmoothMapConstant = smoothMapConstantThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapConstant",
	Key:  "prop_f34d5b40ca0292e5",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀N:smooth_manifold_on(B). ∀b:B.",
		Hypotheses: []string{"b ∈ ⋃N.topology"},
		Conclusion: "smooth_manifold_map(M, N, λx:A. b)",
	},
		func(a *Argument, M, N Fact, b *Expr[B], inTarget Fact) {
			continuity := a.Have(
				"The constant carrier map is continuous",
				"continuous_map(M.topology, N.topology, λx:A. b)",
				By(M, inTarget, SmoothManifoldTopology, continuous.Constant))
			chartTest := a.Have(
				"The constant map is smooth in every pair of atlas charts",
				Statement{
					Binders:    "∀c:prod(set(A), A → num → real). ∀d:prod(set(B), B → num → real).",
					Hypotheses: []string{"c ∈ M.atlas", "d ∈ N.atlas"},
					Conclusion: "vec_smooth_map_on⟨M.dim, N.dim⟩(«map domain»(c, d, λx:A. b), " +
						"    «coordinate map»(c, d, λx:A. b))",
				},
				Derive(func(pair *Argument) {
					c := pair.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
					pair.FixAs[Prod[Set[B], Fun2[B, Nat, Real]]]("d")
					charts := pair.Assume()
					n := pair.TermAs[Nat]("M.dim")
					m := pair.TermAs[Nat]("N.dim")
					sourceTopology := pair.TermAs[Set[Set[A]]]("M.topology")
					targetTopology := pair.TermAs[Set[Set[B]]]("N.topology")
					sourceChart := pair.Have(
						"The source atlas member is a chart of M",
						"manifold_chart⟨M.dim⟩(M.topology, c)",
						By(
							M,
							charts,
							SmoothManifoldAtlas,
							AtlasDef.At(
								n, sourceTopology, pair.TermAs[Set[Prod[Set[A], Fun2[A, Nat, Real]]]]("M.atlas"))))
					sourceCoordinates := pair.TermAs[Fun2[A, Nat, Real]]("snd(c)")
					preimage := pair.TermAs[Set[A]]("«chartPreimage»(c, λx:A. b, fst(d))")
					sourceVectors := pair.Have(
						"The coordinate domain consists of source vectors",
						"«map domain»(c, d, λx:A. b) ⊆ {u:num → real | vec⟨M.dim⟩(u)}",
						BySets(
							sourceChart,
							At(ChartCoordinateVector.Inst[A](), n, sourceTopology, c),
							set_image.ImageSubsetIff.At(sourceCoordinates, preimage,
								pair.TermAs[Set[Fun[Nat, Real]]]("{u:num → real | vec⟨M.dim⟩(u)}"))))
					targetChart := pair.Have(
						"The target atlas member is a chart of N",
						"manifold_chart⟨N.dim⟩(N.topology, d)",
						By(
							N,
							charts,
							SmoothManifoldAtlas,
							AtlasDef.At(
								m, targetTopology, pair.TermAs[Set[Prod[Set[B], Fun2[B, Nat, Real]]]]("N.atlas"))))
					targetVectors := pair.Have(
						"The constant coordinate value is a target vector wherever the map is tested",
						"∀u:(num → real). u ∈ «map domain»(c, d, λx:A. b) ⇒ vec⟨N.dim⟩(snd(d, b))",
						Derive(func(atPoint *Argument) {
							atPoint.Fix()
							inDomain := atPoint.Assume()
							inChart := atPoint.Have(
								"A point in the coordinate domain forces b into the target chart",
								"b ∈ fst(d)",
								BySets(inDomain))
							atPoint.Show(
								"The target chart sends b to a target vector",
								By(inChart, targetChart, ChartCoordinateVector))
						}))
					scalarCoordinates := pair.Have(
						"Each scalar coordinate is smooth because it is constant",
						Statement{
							Binders:    "∀i:num.",
							Hypotheses: []string{"i < N.dim"},
							Conclusion: "vec_smooth_on⟨M.dim⟩(«map domain»(c, d, λx:A. b), λu:(num → real). snd(d, b, i))",
						},
						By(sourceVectors, vec_smooth.SmoothConst))
					pair.Show(
						"The constant coordinate map has target-vector values and smooth coordinates",
						Simp(Fwd(functions.ComposeApply)),
						By(targetVectors, scalarCoordinates, vec_smooth.SmoothMapOnDef))
				}))
			a.Show(
				"Continuity and smooth coordinate maps give smoothness",
				By(M, N, chartTest, continuity, SmoothMapDef))
		}),
})}

// SmoothMapCongruence — a map agreeing on the source carrier with a
// smooth map is smooth. The maps have the same coordinate domains and
// agree there after applying the source chart inverse.
var SmoothMapCongruence = smoothMapCongruenceThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapCongruence",
	Key:  "prop_d498deffc41ac547",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f g:(A → B).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"∀x:A. x ∈ ⋃M.topology ⇒ f(x) = g(x)",
		},
		Conclusion: "smooth_manifold_map(M, N, g)",
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		N *Expr[ManifoldOps[B]],
		f, g *Arrow[A, B],
		smoothF, agree Fact,
	) {
		manifolds := a.Conjuncts(
			GroupPremises(smoothF, SmoothMapManifolds.At(M, N, f)),
			"The source is a smooth manifold",
			"The target is a smooth manifold")
		continuousF := a.Have(
			"A smooth map is continuous",
			"continuous_map(M.topology, N.topology, f)",
			By(smoothF, SmoothMapContinuous.At(M, N, f)))
		continuousG := a.Have(
			"Carrier agreement makes g continuous",
			"continuous_map(M.topology, N.topology, g)",
			By(agree, continuous.Eq.Read(continuousF).At(g)))
		chartTest := a.Have(
			"The coordinate map of g between any two atlas charts is smooth",
			Statement{
				Binders:    "∀c:prod(set(A), A → num → real). ∀d:prod(set(B), B → num → real).",
				Hypotheses: []string{"c ∈ M.atlas", "d ∈ N.atlas"},
				Conclusion: "vec_smooth_map_on⟨M.dim, N.dim⟩(«map domain»(c, d, g), «coordinate map»(c, d, g))",
			},
			Derive(func(pair *Argument) {
				c := pair.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
				d := pair.FixAs[Prod[Set[B], Fun2[B, Nat, Real]]]("d")
				charts := pair.Assume()
				cCompatible := pair.Have(
					"The source atlas chart is compatible with M",
					"compatible_chart(M, c)",
					By(charts, manifolds[0], SmoothManifoldOn.At(M), AtlasMemberCompatible.At(M, c)))
				dCompatible := pair.Have(
					"The target atlas chart is compatible with N",
					"compatible_chart(N, d)",
					By(charts, manifolds[1], SmoothManifoldOn.At(N), AtlasMemberCompatible.At(N, d)))
				fCoordinates := pair.Conjuncts(
					GroupPremises(smoothF, cCompatible, dCompatible, CoordinateMapSmooth.At(M, N, f, c, d)),
					"The coordinate domain of f is open",
					"The coordinate map of f is smooth")
				sourceDomain := pair.TermAs[Set[A]]("fst(c)")
				sourceChart := pair.TermAs[Fun2[A, Nat, Real]]("snd(c)")
				chartInCarrier := pair.Have(
					"The open source chart domain lies in the source carrier",
					"fst(c) ⊆ ⋃M.topology",
					By(
						cCompatible,
						CompatibleChartDomainOpen.At(M, c),
						set_order.MemberSubsetUnions.At(pair.TermAs[Set[Set[A]]]("M.topology"), sourceDomain)))
				preimagesEqual := pair.Have(
					"f and g carry the same part of the source chart into the target chart",
					"«chartPreimage»(c, f, fst(d)) = «chartPreimage»(c, g, fst(d))",
					BySets(chartInCarrier, agree))
				domainsEqual := pair.Have(
					"The source chart sends that part to the common coordinate domain",
					"«map domain»(c, d, f) = «map domain»(c, d, g)",
					By(preimagesEqual))
				coordinateAgreement := pair.Have(
					"The two coordinate maps agree throughout their common domain",
					Statement{
						Binders:    "∀u:(num → real).",
						Hypotheses: []string{"u ∈ «map domain»(c, d, f)"},
						Conclusion: "«coordinate map»(c, d, f, u) = «coordinate map»(c, d, g, u)",
					},
					Derive(func(atPoint *Argument) {
						u := atPoint.FixAs[Fun[Nat, Real]]("u")
						inDomain := atPoint.Assume()
						inChartImage := atPoint.Have(
							"Each point of the coordinate domain lies in the source chart image",
							"u ∈ «chart image»(c)",
							BySets(inDomain))
						inCarrier := atPoint.Have(
							"The inverse chart sends u into the source carrier",
							"«chart inverse»(c, u) ∈ ⋃M.topology",
							BySets(inChartImage, chartInCarrier, functions.InverseOnIn.At(sourceDomain, sourceChart, u)))
						atPoint.Show(
							"Apply the target chart to the common value of f and g at the inverse chart point",
							Simp(Fwd(functions.ComposeApply)),
							By(inCarrier, agree.At(atPoint.TermAs[A]("«chart inverse»(c, u)"))))
					}))
				n := pair.TermAs[Nat]("M.dim")
				m := pair.TermAs[Nat]("N.dim")
				domain := pair.TermAs[Set[Fun[Nat, Real]]]("«map domain»(c, d, f)")
				coordinatesF := pair.VecFunAt[Real](n, m, "«coordinate map»(c, d, f)")
				coordinatesG := pair.VecFunAt[Real](n, m, "«coordinate map»(c, d, g)")
				pair.Show(
					"Coordinate smoothness transfers to g on the common open domain",
					By(
						domainsEqual,
						fCoordinates[0],
						fCoordinates[1],
						coordinateAgreement,
						vec_smooth.VecSmoothMapCongruence.At(domain, coordinatesF, coordinatesG)))
			}))
		a.Show(
			"Continuity and the atlas chart test establish smoothness of g",
			By(manifolds[0], manifolds[1], continuousG, chartTest, SmoothMapDef))
	}),
})}

// SmoothMapRestrict — a smooth map carrying an open set U into an open set V
// restricts to a smooth map between the open submanifolds on U and V. The
// restriction is continuous from the subspace on U into the subspace on V,
// and a chart of either submanifold is a chart compatible with its manifold,
// between which the coordinate maps of a smooth map are smooth.
var SmoothMapRestrict = smoothMapRestrictThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapRestrict",
	Key:  "prop_682108c9b5f7c444",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B). ∀U:set(A). ∀V:set(B).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"U ∈ M.topology",
			"V ∈ N.topology",
			"image(f, U) ⊆ V",
		},
		Conclusion: "smooth_manifold_map(open_submanifold(M, U), open_submanifold(N, V), f)",
	},
		func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			N *Expr[ManifoldOps[B]],
			f *Arrow[A, B],
			U *Expr[Set[A]],
			V *Expr[Set[B]],
			smoothF, uOpen, vOpen, imageInV Fact,
		) {
			T := a.TermAs[Set[Set[A]]]("M.topology")
			S := a.TermAs[Set[Set[B]]]("N.topology")
			subspaceU := a.TermAs[Set[Set[A]]]("subtopology(M.topology, U)")
			fData := a.Conjuncts(
				a.Unfolded(smoothF, SmoothMapDef),
				"M is a smooth manifold",
				"N is a smooth manifold",
				"f is continuous",
				"f is smooth between atlas charts")
			manifoldM, manifoldN, continuousF := fData[0], fData[1], fData[2]
			intoV := a.Have(
				"U, open, is the carrier of its subspace, so f takes every point of the subspace into V",
				"∀x:A. x ∈ ⋃subtopology(M.topology, U) ⇒ f(x) ∈ V",
				BySets(
					uOpen,
					imageInV,
					set_order.MemberSubsetUnions.At(T, U),
					topological_space.SubtopologySpaceOfSubset.At(T, U)))
			continuity := a.Have(
				"f is continuous from the subspace on U into the subspace on V",
				"continuous_map(subtopology(M.topology, U), subtopology(N.topology, V), f)",
				By(
					intoV,
					continuous.FromSubtopology.Read(continuousF).At(U),
					continuous.IntoSubtopology.At(subspaceU, S, f, V)))
			chartTest := a.Have(
				"The coordinate maps of f between charts of the two submanifolds are smooth",
				Statement{
					Binders:    "∀c:prod(set(A), A → num → real). ∀d:prod(set(B), B → num → real).",
					Hypotheses: []string{"c ∈ open_submanifold(M, U).atlas", "d ∈ open_submanifold(N, V).atlas"},
					Conclusion: "vec_smooth_map_on⟨open_submanifold(M, U).dim, open_submanifold(N, V).dim⟩( " +
						"    «map domain»(c, d, f), «coordinate map»(c, d, f))",
				},
				Derive(func(pair *Argument) {
					c := pair.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
					d := pair.FixAs[Prod[Set[B], Fun2[B, Nat, Real]]]("d")
					charts := pair.Assume()
					pair.Show(
						"Charts of the submanifolds are charts compatible with M and N, in the same dimensions",
						By(
							charts,
							smoothF,
							OpenSubmanifoldDef.At(M, U),
							OpenSubmanifoldDef.At(N, V),
							CoordinateMapSmooth.At(M, N, f, c, d)))
				}))
			submanifolds := a.Have(
				"The open submanifolds on U and V are smooth manifolds",
				"smooth_manifold_on(open_submanifold(M, U)) ∧ smooth_manifold_on(open_submanifold(N, V))",
				By(manifoldM, manifoldN, uOpen, vOpen, OpenSubmanifold.At(M, U), OpenSubmanifold.At(N, V)))
			a.Show(
				"f is continuous between the open submanifolds and smooth in their charts",
				By(
					submanifolds,
					OpenSubmanifoldDef.At(M, U),
					OpenSubmanifoldDef.At(N, V),
					continuity,
					chartTest,
					SmoothMapDef))
		}),
})}

// SmoothMapCorestrict — a smooth map whose values lie in an open set V of its
// target is a smooth map into the open submanifold on V. It is continuous into
// the subspace on V; the open submanifold is a smooth manifold of the target's
// dimension whose compatible charts are the target's compatible charts inside
// V; and between compatible charts the coordinate maps of a smooth map are
// smooth, which is smoothness in compatible charts.
var SmoothMapCorestrict = smoothMapCorestrictThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapCorestrict",
	Key:  "prop_c502c03ed9c77451",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B). ∀V:set(B).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"V ∈ N.topology",
			"image(f, ⋃M.topology) ⊆ V",
		},
		Conclusion: "smooth_manifold_map(M, open_submanifold(N, V), f)",
	},
		func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			N *Expr[ManifoldOps[B]],
			f *Arrow[A, B],
			V *Expr[Set[B]],
			smoothF, vOpen, intoV Fact,
		) {
			fData := a.Conjuncts(
				a.Unfolded(smoothF, SmoothMapDef),
				"M is a smooth manifold",
				"N is a smooth manifold",
				"f is continuous",
				"f is smooth between atlas charts")
			continuity := a.Have(
				"f, taking M into V, is continuous into the subspace on V",
				"continuous_map(M.topology, subtopology(N.topology, V), f)",
				By(
					intoV,
					fData[2],
					continuous.IntoSubtopology.At(
						a.TermAs[Set[Set[A]]]("M.topology"), a.TermAs[Set[Set[B]]]("N.topology"), f, V),
					set_image.ImageSubsetIff))
			submanifold := a.Have(
				"the open submanifold on V is a smooth manifold of the "+
					"dimension of N, whose compatible charts are those of N inside V",
				"smooth_manifold_on(open_submanifold(N, V)) ∧ "+
					"open_submanifold(N, V).dim = N.dim ∧ "+
					"(∀d:prod(set(B), B → num → real). "+
					"    compatible_chart(open_submanifold(N, V), d) ⇔ compatible_chart(N, d) ∧ fst(d) ⊆ V)",
				By(
					vOpen,
					fData[1],
					OpenSubmanifold.At(N, V),
					OpenSubmanifoldDef.At(N, V),
					SmoothManifoldAtlas.Read(fData[1]),
					At(OpenCompatibleChart, N, V),
					ManifoldDimDef))
			a.Show(
				"f is continuous into the open submanifold and smooth in "+
					"its compatible charts, which are compatible charts of N",
				By(
					fData[0],
					submanifold,
					continuity,
					smoothF,
					At(SmoothMapCompatibleCharts, M, a.TermAs[ManifoldOps[B]]("open_submanifold(N, V)"), f),
					At(CoordinateMapSmooth, M, N, f),
					OpenSubmanifoldDef.At(N, V),
					ManifoldTopologyDef))
		}),
})}

var SmoothMapLocal = smoothMapLocalThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapLocal",
	Key:  "prop_470e18eea07981e1",
	Deps: []registry.EntryLike{
		SmoothMapCompatibleCharts,
		OpenCompatibleChart,
		ChartRestrict,
		continuous.OpenPasting,
		vec_smooth.VecSmoothMapLocal,
		vec_smooth.VecSmoothMapCongruence,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀N:smooth_manifold_on(B). ∀f:(A → B).",
		Hypotheses: []string{
			"∀x:A. " +
				"    x ∈ ⋃M.topology ⇒ " +
				"    ∃U:set(A). U ∈ M.topology ∧ x ∈ U ∧ smooth_manifold_map(open_submanifold(M, U), N, f)",
		},
		Conclusion: "smooth_manifold_map(M, N, f)",
	},
		"The open neighbourhoods in the hypothesis cover the carrier, so OpenPasting gives "+
			"global continuity. Restrict each original source chart to these neighbourhoods; "+
			"the local smooth-map hypotheses give smooth coordinate expressions on the "+
			"corresponding open pieces, where they agree with the original ones "+
			"(VecSmoothMapCongruence), and VecSmoothMapLocal yields the global chart test."),
})}

// SmoothOpenInclusion — the inclusion of an open submanifold is smooth. It
// is continuous from the subspace topology on U, and its coordinate map from
// a chart of the submanifold, a chart compatible with M inside U, to an atlas
// chart of M is the transition between two compatible charts on their
// overlap, which is smooth.
var SmoothOpenInclusion = smoothOpenInclusionThm{family.Add(registry.ProofEntry{
	Name: "SmoothOpenInclusion",
	Key:  "prop_39f813be50131414",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀U:set(A).",
		Hypotheses: []string{"U ∈ M.topology"},
		Conclusion: "smooth_manifold_map(open_submanifold(M, U), M, identity_map)",
	},
		func(a *Argument, manifold Fact, U *Expr[Set[A]], uOpen Fact) {
			M := a.TermAs[ManifoldOps[A]]("M")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			identity := a.TermAs[Fun[A, A]]("identity_map")
			atlas := SmoothManifoldAtlas.Read(manifold)
			coordinates := a.Have(
				"The coordinate maps of the inclusion between atlas charts are smooth",
				Statement{
					Binders:    "∀c d:prod(set(A), A → num → real).",
					Hypotheses: []string{"c ∈ open_submanifold(M, U).atlas", "d ∈ M.atlas"},
					Conclusion: "vec_smooth_map_on⟨open_submanifold(M, U).dim, M.dim⟩( " +
						"    «map domain»(c, d, identity_map), «coordinate map»(c, d, identity_map))",
				},
				Derive(func(pair *Argument) {
					c := pair.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
					d := pair.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("d")
					charts := pair.Assume()
					pair.Show(
						"Each is the transition on the overlap from a chart compatible "+
							"with M inside U to an atlas chart of M, itself compatible",
						// Two passes, as in SmoothMapIdentity: ComposeIdentity drops identity_map from the composite
						// before IdentityApply unfolds it to λx. x.
						Simp(Fwd(functions.ComposeIdentity)),
						Simp(Fwd(functions.IdentityApply), Rev(set_basic.IntersectionDef)),
						By(
							charts,
							OpenSubmanifoldDef.At(M, U),
							atlas,
							AtlasMemberCompatible.At(M, d),
							CompatibleTransitionSmooth.At(M, c, d)))
				}))
			a.Show(
				"The inclusion is continuous from the subspace on U, and with smooth coordinate maps it is smooth",
				By(
					manifold,
					uOpen,
					OpenSubmanifold.At(M, U),
					OpenSubmanifoldDef.At(M, U),
					continuous.Identity.At(T),
					continuous.FromSubtopology.At(T, T, identity, U),
					coordinates,
					SmoothMapDef))
		}),
})}

// SmoothMapEuclidean — a map between open sets U of ℝⁿ and V of ℝᵐ, each
// carrying its identity chart, is a smooth map of the two manifolds exactly
// when it is smooth on U and carries U into V. In the identity charts the
// coordinate map agrees with f on U, and its domain is U once f carries U
// into V. One way, continuity into the subspace on V carries U into V, and
// the chart test is then smoothness of f on U. The other way, f, smooth, is
// continuous on U, into V by the image condition, and passes the chart test.
var SmoothMapEuclidean = smoothMapEuclideanThm{family.Add(registry.ProofEntry{
	Name: "SmoothMapEuclidean",
	Key:  "prop_aec32d62dd196a60",
	Reading: "The explicit image condition is retained even when the target dimension is " +
		"zero. Arbitrary function values outside U do not affect either side because U is open.",
	Build: family.Theorem(Statement{
		Binders:    "∀n m:num. ∀U V:set(num → real). ∀f:((num → real) → num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n)", "V ∈ euclidean_topology(m)"},
		Conclusion: "smooth_manifold_map(euclidean_open_manifold(n, U), " +
			"    euclidean_open_manifold(m, V), " +
			"    f) ⇔ " +
			"vec_smooth_map_on⟨n, m⟩(U, f) ∧ image(f, U) ⊆ V",
	},
		func(
			a *Argument,
			n, m *Expr[Nat],
			U, V *Expr[Set[Fun[Nat, Real]]],
			f *Arrow2[Fun[Nat, Real], Nat, Real],
			uOpen, vOpen Fact,
		) {
			type point = Fun[Nat, Real]
			type chart = Prod[Set[point], Fun2[point, Nat, Real]]
			En := a.TermAs[Set[Set[point]]]("euclidean_topology(n)")
			Em := a.TermAs[Set[Set[point]]]("euclidean_topology(m)")
			subspaceU := a.TermAs[Set[Set[point]]]("subtopology(euclidean_topology(n), U)")
			chartU := a.TermAs[chart]("(U, identity_map)")
			chartV := a.TermAs[chart]("(V, identity_map)")
			coordinates := a.TermAs[Fun2[point, Nat, Real]](
				"«coordinate map»((U, identity_map), (V, identity_map), f)")
			agreement := a.Have(
				"In the identity charts the coordinate map agrees with f on U",
				"∀x:(num → real). x ∈ U ⇒ «coordinate map»((U, identity_map), (V, identity_map), f)(x) = f(x)",
				Derive(func(b *Argument) {
					x := b.FixAs[point]("x")
					inU := b.Assume()
					b.Show(
						"the inverse of the identity on U returns x",
						Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(functions.ComposeIdentity), Fwd(functions.ComposeApply)),
						By(Normalized, inU, functions.InverseOnIdentity.At(U, x)))
				}))
			domain := a.Have(
				"Once f carries U into V, the coordinate domain is U",
				"image(f, U) ⊆ V ⇒ «map domain»((U, identity_map), (V, identity_map), f) = U",
				BySets(pairs.Fst, pairs.Snd, functions.IdentityApply.Inst[point]()))
			sourceRecord := a.Have(
				"The source has dimension n, the subspace topology on U and the identity chart of U",
				"euclidean_open_manifold(n, U).dim = n ∧ "+
					"euclidean_open_manifold(n, U).topology = subtopology(euclidean_topology(n), U) ∧ "+
					"euclidean_open_manifold(n, U).atlas = {(U, identity_map)}",
				By(EuclideanOpenManifoldDef.At(n, U), EuclideanAtlasDef.At(U)))
			targetRecord := a.Have(
				"The target has dimension m, the subspace topology on V and the identity chart of V",
				"euclidean_open_manifold(m, V).dim = m ∧ "+
					"euclidean_open_manifold(m, V).topology = subtopology(euclidean_topology(m), V) ∧ "+
					"euclidean_open_manifold(m, V).atlas = {(V, identity_map)}",
				By(EuclideanOpenManifoldDef.At(m, V), EuclideanAtlasDef.At(V)))
			a.Iff()
			a.Forward(
				"A smooth map of the two manifolds is smooth on U and carries U into V",
				func(b *Argument, smooth Fact) {
					parts := b.Conjuncts(
						b.Unfolded(smooth, SmoothMapDef),
						"the source is a smooth manifold",
						"the target is a smooth manifold",
						"f is continuous from the subspace on U to the subspace on V",
						"f is smooth in the identity charts")
					continuity, identityCharts := parts[2], parts[3]
					intoV := b.Have(
						"Continuity into the subspace on V carries U, the carrier of the subspace on U, into V",
						"image(f, U) ⊆ V",
						BySets(
							uOpen,
							vOpen,
							continuous.MapsInto.Read(continuity).AsFact(),
							set_order.MemberSubsetUnions.At(En, U),
							topological_space.SubtopologySpaceOfSubset.At(En, U),
							set_order.MemberSubsetUnions.At(Em, V),
							topological_space.SubtopologySpaceOfSubset.At(Em, V)))
					chartTest := b.Have(
						"The chart test at the two identity charts",
						"vec_smooth_map_on⟨n, m⟩(«map domain»((U, identity_map), (V, identity_map), f), "+
							"    «coordinate map»((U, identity_map), (V, identity_map), f))",
						BySets(identityCharts.At(chartU, chartV), sourceRecord, targetRecord))
					b.Show(
						"so f is smooth on U, the coordinate domain, where the coordinate map agrees with it",
						By(
							uOpen,
							intoV,
							domain,
							agreement,
							chartTest,
							At(vec_smooth.VecSmoothMapCongruence, n, m, U, coordinates, f)))
				})
			a.Backward(
				"A smooth map on U carrying U into V is a smooth map of the two manifolds",
				func(b *Argument, given Fact) {
					parts := b.Conjuncts(
						given,
						"f is smooth on U",
						"f carries U into V")
					smoothOnU, imageInV := parts[0], parts[1]
					intoV := b.Have(
						"f carries the points of the subspace on U, those of U, into V",
						"∀x:(num → real). x ∈ ⋃subtopology(euclidean_topology(n), U) ⇒ f(x) ∈ V",
						BySets(
							uOpen,
							imageInV,
							set_order.MemberSubsetUnions.At(En, U),
							topological_space.SubtopologySpaceOfSubset.At(En, U)))
					continuity := b.Have(
						"f, smooth, is continuous on the subspace on U, and into the subspace on V",
						"continuous_map(subtopology(euclidean_topology(n), U), subtopology(euclidean_topology(m), V), f)",
						By(
							smoothOnU,
							intoV,
							vec_smooth.VecSmoothMapContinuous.At(U, b.VecFunAt[Real](n, m, "f")),
							continuous.IntoSubtopology.At(subspaceU, Em, f, V)))
					chartTest := b.Have(
						"The chart test at the two identity charts: on its domain U the coordinate map is f",
						"vec_smooth_map_on⟨n, m⟩(«map domain»((U, identity_map), (V, identity_map), f), "+
							"    «coordinate map»((U, identity_map), (V, identity_map), f))",
						By(
							uOpen,
							smoothOnU,
							imageInV,
							domain,
							agreement,
							At(vec_smooth.VecSmoothMapCongruence, n, m, U, f, coordinates)))
					b.Show(
						"Both records are smooth manifolds, and f is continuous and passes their one chart test",
						Simp(Fwd(SmoothMapDef), Fwd(sourceRecord), Fwd(targetRecord), Fwd(set_basic.InSing)),
						By(
							uOpen,
							vOpen,
							continuity,
							chartTest,
							EuclideanOpenManifold.At(n, U),
							EuclideanOpenManifold.At(m, V)))
				})
		}),
})}

// SmoothEuclideanInclusion — for open sets V ⊆ U of ℝⁿ, each with its
// identity chart, the inclusion of V into U is smooth: each coordinate is
// smooth on V, a set of n-vectors, so the identity is a smooth map of V, and
// it carries V into U (SmoothMapEuclidean).
var SmoothEuclideanInclusion = smoothEuclideanInclusionThm{family.Add(registry.ProofEntry{
	Name: "SmoothEuclideanInclusion",
	Key:  "prop_b5c6363164851b78",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀U V:set(num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n)", "V ∈ euclidean_topology(n)", "V ⊆ U"},
		Conclusion: "smooth_manifold_map(euclidean_open_manifold(n, V), " +
			"    euclidean_open_manifold(n, U), " +
			"    identity_map)",
	},
		func(a *Argument, n *Expr[Nat], U, V *Expr[Set[Fun[Nat, Real]]], uOpen, vOpen, inside Fact) {
			// identity_map is polymorphic, and a term built alone has no context to
			// infer its type from: the annotation makes it the identity of ℝⁿ's points.
			identity := a.VecFunAt[Real](n, n, "identity_map⟨A:num → real⟩")
			smooth := a.Have(
				"each coordinate is smooth on V, a set of n-vectors, so the identity is a smooth map of V",
				"vec_smooth_map_on⟨n, n⟩(V, identity_map)",
				By(
					vOpen,
					euclidean_topology.OpenSubsetSpace.At(n, V),
					At(vec_smooth.SmoothCoordinate, n, V),
					vec_smooth.SmoothMapOnDef.At(V, identity),
					functions.IdentityApply,
					set_basic.SubsetDef))
			into := a.Have(
				"and it carries V into U",
				"image(identity_map, V) ⊆ U",
				Simp(Fwd(functions.IdentityApply)),
				BySets(inside))
			a.Show(
				"so it is a smooth map of the two open sets in their identity charts",
				By(uOpen, vOpen, smooth, into, At(SmoothMapEuclidean, n, n, V, U, identity)))
		}),
})}

// LinearEuclideanSmooth — a linear map of ℝᵐ into ℝᵖ carrying an open set V
// into an open set U is a smooth map of the open manifold on V into the one on
// U: linear, it is smooth on V, and a map smooth on V with image in U is a
// smooth map of the open manifolds.
var LinearEuclideanSmooth = linearEuclideanSmoothThm{family.Add(registry.ProofEntry{
	Name: "LinearEuclideanSmooth",
	Key:  "prop_24620c37d58e7424",
	Build: family.Theorem(Statement{
		Binders: "∀m p:num. ∀V U:set(num → real). ∀g:((num → real) → num → real).",
		Hypotheses: []string{
			"V ∈ euclidean_topology(m)",
			"U ∈ euclidean_topology(p)",
			"vec_linear(g)",
			"∀u:(num → real). vec⟨m⟩(u) ⇒ vec⟨p⟩(g(u))",
			"image(g, V) ⊆ U",
		},
		Conclusion: "smooth_manifold_map(euclidean_open_manifold(m, V), euclidean_open_manifold(p, U), g)",
	}, func(
		a *Argument,
		m, p *Expr[Nat],
		V, U *Expr[Set[Fun[Nat, Real]]],
		g *Arrow[Fun[Nat, Real], Fun[Nat, Real]],
		openV, openU, linear, landing, inside Fact,
	) {
		smoothOnV := a.Have(
			"g, linear, is smooth on V",
			"vec_smooth_map_on⟨m, p⟩(V, g)",
			By(openV, linear, landing, euclidean_topology.OpenSubsetSpace, vec_smooth.LinearSmoothMap))
		a.Show(
			"and carries V into U, so it is a smooth map of the open manifolds",
			By(openV, openU, inside, smoothOnV, SmoothMapEuclidean))
	}),
})}
