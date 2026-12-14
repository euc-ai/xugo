// Charts and atlases. A chart is injective on its domain, carries the open
// subsets of its domain to Euclidean open sets and restricts to a chart on
// each of them, its points whose coordinates lie in a Euclidean open set form
// an open set, and the transition from one chart to another sends the
// coordinates of a point in the first to its coordinates in the second. A
// compatible chart's image is open and its inverse sends it into the
// carrier. Compatibility with a smooth atlas is checked locally, through an
// atlas chart about each point: two compatible charts change smoothly into
// each other, and their transition is a diffeomorphism of the two overlap
// images. Completing an atlas by its compatible charts, or keeping a part of
// it whose domains still cover the space, changes no compatible chart; a
// second countable manifold has a countable such part. Every point of an open
// set lies in an open part of it inside a compatible chart's domain whose
// image in the chart is an open convex box.

package smooth_manifold

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/countability"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// ChartOpenImage transports an open subset of a chart domain to Euclidean space.
var ChartOpenImage = chartOpenImageThm{family.Add(registry.ProofEntry{
	Name: "ChartOpenImage",
	Key:  "prop_5e5ddb7a06820d2a",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀T:set(set(A)). ∀c:prod(set(A), A → num → real). ∀U:set(A).",
		Hypotheses: []string{
			"manifold_chart⟨n⟩(T, c)",
			"U ∈ T",
			"U ⊆ fst(c)",
		},
		Conclusion: "image(snd(c), U) ∈ euclidean_topology(n)",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			U *Expr[Set[A]],
			chart, openU, inDomain Fact,
		) {
			chartProperties := a.Unfolded(chart, ChartDef)
			openInDomain := a.Have(
				"U is open in the chart domain",
				"U ∈ subtopology(T, fst(c))",
				By(
					openU,
					inDomain,
					chartProperties,
					topological_space.OpenInOpenSubtopology.At(T, a.TermAs[Set[A]]("fst(c)"), U)),
			)
			domainTopology := a.TermAs[Set[Set[A]]]("subtopology(T, fst(c))")
			imageTopology := a.TermAs[Set[Set[Fun[Nat, Real]]]](
				"subtopology(euclidean_topology(n), «chart image»(c))")
			coordinates := a.TermAs[Fun2[A, Nat, Real]]("snd(c)")
			openInImage := a.Have(
				"The chart sends U to an open subset of its image",
				"image(snd(c), U) ∈ subtopology(euclidean_topology(n), «chart image»(c))",
				By(
					openInDomain,
					chartProperties,
					continuous.HomeomorphismIffOpenBijection.At(domainTopology, imageTopology, coordinates),
					continuous.OpenMap.At(domainTopology, imageTopology, coordinates)),
			)
			a.Show(
				"The chart image is Euclidean open",
				By(
					openInImage,
					chartProperties,
					euclidean_topology.EuclideanTopology.At(n),
					topological_space.OpenInOpenSubtopology.At(
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)"),
						a.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)"),
						a.TermAs[Set[Fun[Nat, Real]]]("image(snd(c), U)"))),
			)
		}),
})}

// ChartInjective gives injectivity of the coordinate map on the chart domain.
var ChartInjective = chartInjectiveThm{family.Add(registry.ProofEntry{
	Name: "ChartInjective",
	Key:  "prop_e430f4ebbbb2f6da",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀T:set(set(A)). ∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{
			"manifold_chart⟨n⟩(T, c)",
		},
		Conclusion: "injective_on(fst(c), snd(c))",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			chart Fact,
		) {
			chartProperties := a.Unfolded(chart, ChartDef)
			domain := a.TermAs[Set[A]]("fst(c)")
			chartCarrier := a.Have(
				"The chart domain is open, so it lies in the space and is the carrier of its subspace",
				"⋃subtopology(T, fst(c)) = fst(c)",
				By(chartProperties, topological_space.SubtopologySpaceOfOpen.At(T, domain)),
			)
			a.Show(
				"The chart homeomorphism is injective on its carrier",
				By(
					chartCarrier,
					chartProperties,
					continuous.HomeomorphismIffOpenBijection.At(
						a.TermAs[Set[Set[A]]]("subtopology(T, fst(c))"),
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("subtopology(euclidean_topology(n), «chart image»(c))"),
						a.TermAs[Fun2[A, Nat, Real]]("snd(c)"))),
			)
		}),
})}

// ChartCoordinateVector — the coordinates of a point of a chart's domain
// are a zero-padded n-vector: they lie in the chart image, which is
// Euclidean open, and Euclidean open sets hold only such vectors.
var ChartCoordinateVector = chartCoordinateVectorThm{family.Add(registry.ProofEntry{
	Name: "ChartCoordinateVector",
	Key:  "prop_20a58d045391464d",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀c:prod(set(A), A → num → real). ∀z:A.",
		Hypotheses: []string{"manifold_chart⟨n⟩(T, c)", "z ∈ fst(c)"},
		Conclusion: "vec⟨n⟩(snd(c, z))",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			z *Expr[A],
			chart, inside Fact,
		) {
			chartImage := a.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)")
			openImage := a.Have(
				"The chart image is Euclidean open",
				"«chart image»(c) ∈ euclidean_topology(n)",
				By(chart, ChartImageOpen.At(n, T, c)))
			imageMember := a.Have(
				"The coordinates belong to the chart image",
				"snd(c, z) ∈ «chart image»(c)",
				By(
					inside,
					set_image.FunInImage.At(a.TermAs[Fun2[A, Nat, Real]]("snd(c)"), a.TermAs[Set[A]]("fst(c)"), z)))
			a.Show(
				"Every point of a Euclidean open set is a zero-padded vector",
				By(openImage, imageMember, euclidean_topology.OpenIffNorm.At(n, chartImage)))
		}),
})}

// ChartRestrict — a chart restricted to an open subset of its domain is a
// chart: the restriction of the chart homeomorphism to U is a homeomorphism
// of the subspace U onto the subspace of its image, the subspace of a
// subspace being the subspace on the smaller set, and the image of U is open.
var ChartRestrict = chartRestrictThm{family.Add(registry.ProofEntry{
	Name: "ChartRestrict",
	Key:  "prop_9460a8927168f2a4",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀c:prod(set(A), A → num → real). ∀U:set(A).",
		Hypotheses: []string{"manifold_chart⟨n⟩(T, c)", "U ∈ T", "U ⊆ fst(c)"},
		Conclusion: "manifold_chart⟨n⟩(T, (U, snd(c)))",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			U *Expr[Set[A]],
			chart, openU, inDomain Fact,
		) {
			chartData := a.Conjuncts(
				a.Unfolded(chart, ChartDef),
				"T is a topology",
				"The domain of c is open",
				"Its image is open in ℝⁿ",
				"c is a homeomorphism of its domain onto its image")
			topology, domainOpen, homeomorphism := chartData[0], chartData[1], chartData[3]
			domain := a.TermAs[Set[A]]("fst(c)")
			imageOpen := a.Have(
				"c carries U to an open set",
				"image(snd(c), U) ∈ euclidean_topology(n)",
				By(chart, openU, inDomain, ChartOpenImage.At(n, T, c, U)))
			carrier := a.Have(
				"The domain of c is the carrier of its subspace",
				"⋃subtopology(T, fst(c)) = fst(c)",
				By(domainOpen, topological_space.SubtopologySpaceOfOpen.At(T, domain)))
			restricted := a.Have(
				"c restricts to a homeomorphism of the subspace U of its domain onto the subspace of its image",
				"homeomorphic_map(subtopology(subtopology(T, fst(c)), U), "+
					"    subtopology(subtopology(euclidean_topology(n), «chart image»(c)), image(snd(c), U)), "+
					"    snd(c))",
				By(
					homeomorphism,
					carrier,
					inDomain,
					continuous.HomeomorphismSubtopologies.At(
						a.TermAs[Set[Set[A]]]("subtopology(T, fst(c))"),
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("subtopology(euclidean_topology(n), «chart image»(c))"),
						a.TermAs[Fun2[A, Nat, Real]]("snd(c)"),
						U)))
			domainCut := a.Have(
				"U lies in the domain of c",
				"fst(c) ∩ U = U",
				BySets(inDomain))
			imageCut := a.Have(
				"so its image lies in the image of the domain",
				"«chart image»(c) ∩ image(snd(c), U) = image(snd(c), U)",
				BySets(inDomain))
			subspaces := a.Simplified(
				restricted,
				Fwd(topological_space.SubtopologySubtopology),
				Fwd(domainCut),
				Fwd(imageCut))
			a.Show(
				"The restriction has the open domain U, an open image and a homeomorphism between their subspaces",
				Unfold(ChartDef),
				Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
				By(topology, openU, imageOpen, subspaces))
		}),
})}

// ChartOverlapOpen — the overlap of two charts on one space is open in the
// coordinates of the first: the two domains are open, so is their
// intersection, and the first chart carries it to an open set.
var ChartOverlapOpen = chartOverlapOpenThm{family.Add(registry.ProofEntry{
	Name: "ChartOverlapOpen",
	Key:  "prop_913fe1db091f736",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀c d:prod(set(A), A → num → real).",
		Hypotheses: []string{"manifold_chart⟨n⟩(T, c)", "manifold_chart⟨n⟩(T, d)"},
		Conclusion: "«overlap»(c, d) ∈ euclidean_topology(n)",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			c, d *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			cChart, dChart Fact,
		) {
			a.Show(
				"The two domains are open, so is their intersection, and c carries it to an open set",
				BySets(
					cChart,
					dChart,
					ChartDef.At(n, T, c),
					ChartDef.At(n, T, d),
					topological_space.InterOpen.At(T, a.TermAs[Set[A]]("fst(c)"), a.TermAs[Set[A]]("fst(d)")),
					ChartOpenImage.At(n, T, c, a.TermAs[Set[A]]("fst(c) ∩ fst(d)"))))
		}),
})}

// ChartPreimageOpen — the points of a chart's domain whose coordinates lie in
// a Euclidean open set form an open set: the chart is continuous on its
// domain, so the preimage is open in the open domain.
var ChartPreimageOpen = chartPreimageOpenThm{family.Add(registry.ProofEntry{
	Name: "ChartPreimageOpen",
	Key:  "prop_2a6463b0855c4375",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀T:set(set(A)). ∀c:prod(set(A), A → num → real). ∀E:set(num → real).",
		Hypotheses: []string{
			"manifold_chart⟨n⟩(T, c)",
			"E ∈ euclidean_topology(n)",
		},
		Conclusion: "«chartPreimage»(c, snd(c), E) ∈ T",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			E *Expr[Set[Fun[Nat, Real]]],
			chart, openE Fact,
		) {
			properties := a.Conjuncts(
				a.Unfolded(chart, ChartDef),
				"T is a topology",
				"the chart domain is open",
				"the chart image is Euclidean open",
				"the chart is a homeomorphism of its domain onto its image")
			isTopology, domainOpen, homeomorphism := properties[0], properties[1], properties[3]
			domain := a.TermAs[Set[A]]("fst(c)")
			chartImage := a.TermAs[Set[Fun[Nat, Real]]]("«chart image»(c)")
			trace := a.Have(
				"E meets the chart image in an open set of the image",
				"E ∩ «chart image»(c) ∈ subtopology(euclidean_topology(n), «chart image»(c))",
				By(
					openE,
					topological_space.TraceOpen.At(
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("euclidean_topology(n)"), chartImage, E)))
			continuity := continuous.HomeomorphismContinuous.Read(homeomorphism)
			preimage := a.Have(
				"the chart is continuous on its domain, so that trace pulls back to an open set of the domain",
				"preimage_on(⋃subtopology(T, fst(c)), snd(c), E ∩ «chart image»(c)) ∈ subtopology(T, fst(c))",
				By(continuous.PreimageOpen.Read(continuity).At(
					proof.MemberOf(a.TermAs[Set[Fun[Nat, Real]]]("E ∩ «chart image»(c)"), trace))))
			chartPoints := a.Have(
				"the pulled-back set is the set of chart points with coordinates in E",
				"preimage_on(⋃subtopology(T, fst(c)), snd(c), E ∩ «chart image»(c)) = "+
					"«chartPreimage»(c, snd(c), E)",
				Unfold(functions.PreimageOnDef),
				BySets(
					domainOpen,
					topological_space.SubtopologySpace.At(T, domain),
					// FunInImage's point stays bound: the equation of sets reads it at every chart point
					At(
						set_image.FunInImage.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[Fun[Nat, Real]]()),
						a.TermAs[Fun2[A, Nat, Real]]("snd(c)"),
						domain),
					set_order.MemberSubsetUnions.At(T, domain)))
			a.Show(
				"an open set of the open domain is open in T",
				By(
					chartPoints,
					preimage,
					topological_space.OpenInOpenSubtopology.Read(isTopology).At(
						proof.MemberOf(domain, domainOpen),
						a.TermAs[Set[A]]("«chartPreimage»(c, snd(c), E)"))))
		}),
})}

// TransitionAtChartPoint — the transition from c to d sends the
// c-coordinates of a point of c's domain to its d-coordinates: c is
// injective on its domain, so its chosen inverse returns the point.
var TransitionAtChartPoint = transitionAtChartPointThm{family.Add(registry.ProofEntry{
	Name: "TransitionAtChartPoint",
	Key:  "prop_de63509e311c669a",
	Build: family.Theorem(Statement{
		Binders:    "∀c d:prod(set(A), A → num → real). ∀z:A.",
		Hypotheses: []string{"injective_on(fst(c), snd(c))", "z ∈ fst(c)"},
		Conclusion: "«transition»(c, d)(snd(c, z)) = snd(d, z)",
	},
		func(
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
		}),
})}

// CutTransition — cutting a chart's domain down to its part in V does not
// change its transition to another chart on the coordinates of that part:
// the chart is injective on its domain, so its inverse on the smaller domain
// is its own inverse there.
var CutTransition = cutTransitionThm{family.Add(registry.ProofEntry{
	Name: "CutTransition",
	Key:  "prop_2e7117e3fd831a2d",
	Build: family.Theorem(Statement{
		Binders:    "∀c d:prod(set(A), A → num → real). ∀V:set(A). ∀y:(num → real).",
		Hypotheses: []string{"injective_on(fst(c), snd(c))", "y ∈ image(snd(c), fst(c) ∩ V)"},
		Conclusion: "«transition»(«chart cut»(c, V), d)(y) = «transition»(c, d)(y)",
	},
		func(
			a *Argument,
			c, d *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			V *Expr[Set[A]],
			y *Expr[Fun[Nat, Real]],
			injective, inCutImage Fact,
		) {
			a.Show(
				"the inverse of c on its cut domain is c's own inverse at y",
				By(
					injective,
					inCutImage,
					set_order.InterSubset,
					functions.InverseOnSubset.At(
						a.TermAs[Set[A]]("fst(c)"),
						a.TermAs[Set[A]]("fst(c) ∩ V"),
						a.TermAs[Fun2[A, Nat, Real]]("snd(c)"),
						y),
					pairs.Fst,
					pairs.Snd,
					functions.ComposeApply))
		}),
})}

// CompatibleChartInjective — a chart compatible with M is injective on its
// domain, being a chart of M.
var CompatibleChartInjective = compatibleChartInjectiveThm{family.Add(registry.ProofEntry{
	Name: "CompatibleChartInjective",
	Key:  "prop_3fcfdabeec810e88",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"compatible_chart(M, c)"},
		Conclusion: "injective_on(fst(c), snd(c))",
	},
		func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			compatible Fact,
		) {
			a.Show(
				"a compatible chart is a chart, and a chart is injective on its domain",
				By(
					compatible,
					CompatibleChartIsChart.At(M, c),
					ChartInjective.At(a.TermAs[Nat]("M.dim"), a.TermAs[Set[Set[A]]]("M.topology"), c)))
		}),
})}

// CompatibleChartDomainOpen — the domain of a chart compatible with M is open
// in M, being the domain of a chart of M.
var CompatibleChartDomainOpen = compatibleChartDomainOpenThm{family.Add(registry.ProofEntry{
	Name: "CompatibleChartDomainOpen",
	Key:  "prop_bb21ffe7bbdb23d7",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"compatible_chart(M, c)"},
		Conclusion: "fst(c) ∈ M.topology",
	},
		func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			compatible Fact,
		) {
			a.Show(
				"a compatible chart is a chart, and a chart's domain is open",
				By(
					compatible,
					CompatibleChartIsChart.At(M, c),
					ChartDomainOpen.At(a.TermAs[Nat]("M.dim"), a.TermAs[Set[Set[A]]]("M.topology"), c)))
		}),
})}

// CompatibleChartImage — the coordinate image of a chart compatible with a
// manifold is open, and the chart's inverse sends it into the carrier: the
// chart's domain is one of the open sets.
var CompatibleChartImage = compatibleChartImageThm{family.Add(registry.ProofEntry{
	Name: "CompatibleChartImage",
	Key:  "prop_7e059c5af2a56c58",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"compatible_chart(M, c)"},
		Conclusion: "«chart image»(c) ∈ euclidean_topology(M.dim) ∧ " +
			"(∀y:(num → real). y ∈ «chart image»(c) ⇒ inverse_on(fst(c), snd(c), y) ∈ ⋃M.topology)",
	}, func(
		a *Argument,
		M *Expr[ManifoldOps[A]],
		c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		compatible Fact,
	) {
		chart := a.Have(
			"c is a chart of the manifold's dimension",
			"manifold_chart⟨M.dim⟩(M.topology, c)",
			By(compatible, CompatibleChartIsChart))
		a.Show(
			"its domain is an open set, inside the carrier, and its image is open",
			BySets(a.Unfolded(chart, ChartDef), functions.InverseOnIn, set_order.MemberSubsetUnions))
	}),
})}

// AtlasMemberCompatible — every chart of an atlas is compatible with the
// atlas: the atlas condition supplies the chart and its transitions with
// every member in both orders, which are the compatibility conditions.
var AtlasMemberCompatible = atlasMemberCompatibleThm{family.Add(registry.ProofEntry{
	Name: "AtlasMemberCompatible",
	Key:  "prop_1bd8eb94b079f6e1",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"smooth_atlas⟨M.dim⟩(M.topology, M.atlas)", "c ∈ M.atlas"},
		Conclusion: "compatible_chart(M, c)",
	},
		func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			atlas, member Fact,
		) {
			a.Show(
				"The atlas supplies the chart and its transitions in both orders",
				By(
					atlas,
					member,
					AtlasDef.At(
						a.TermAs[Nat]("M.dim"),
						a.TermAs[Set[Set[A]]]("M.topology"),
						a.TermAs[Set[Prod[Set[A], Fun2[A, Nat, Real]]]]("M.atlas")),
					CompatibleChartDef.At(M, c)))
		}),
})}

// CompatibleChartAround — every point of a space with a smooth atlas lies in
// the domain of a compatible chart: the domains of the atlas charts cover the
// space, and every atlas chart is compatible.
var CompatibleChartAround = compatibleChartAroundThm{family.Add(registry.ProofEntry{
	Name: "CompatibleChartAround",
	Key:  "prop_68558683ded2b5d0",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀x:A.",
		Hypotheses: []string{"smooth_atlas⟨M.dim⟩(M.topology, M.atlas)", "x ∈ ⋃M.topology"},
		Conclusion: "∃c:prod(set(A), A → num → real). compatible_chart(M, c) ∧ x ∈ fst(c)",
	},
		func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			x *Expr[A],
			atlas, point Fact,
		) {
			covers := a.Have(
				"the domains of the charts of M.atlas cover the space",
				"⋃image(fst, M.atlas) = ⋃M.topology",
				By(
					atlas,
					AtlasDef.At(
						a.TermAs[Nat]("M.dim"),
						a.TermAs[Set[Set[A]]]("M.topology"),
						a.TermAs[Set[Prod[Set[A], Fun2[A, Nat, Real]]]]("M.atlas"))))
			a.Show(
				"so a chart of M.atlas holds x, and it is compatible",
				BySets(covers, point, atlas, AtlasMemberCompatible))
		}),
})}

// CompatibleChartRestrict — a compatible chart restricted to an open subset
// U of its domain is compatible. It is a chart (ChartRestrict). With an
// atlas chart d, the transition from the restriction to d is snd(d) after
// the inverse of c on U: on the open image of U ∩ fst(d), inside the overlap
// of c and d, it agrees with c's own transition to d, both chart inverses
// returning the point. The transition from d to the restriction is c's own
// transition from d, on a part of its overlap.
var CompatibleChartRestrict = compatibleChartRestrictThm{family.Add(registry.ProofEntry{
	Name: "CompatibleChartRestrict",
	Key:  "prop_d71da2b826726249",
	Reading: "U need only be open and inside the chart's domain; the empty U " +
		"gives the empty chart, compatible with everything. The atlas hypothesis " +
		"makes each atlas domain open, so the restricted chart's overlap images " +
		"are open and its transitions are the original ones on smaller open sets.",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). ∀c:prod(set(A), A → num → real). ∀U:set(A).",
		Hypotheses: []string{
			"smooth_atlas⟨M.dim⟩(M.topology, M.atlas)",
			"compatible_chart(M, c)",
			"U ∈ M.topology",
			"U ⊆ fst(c)",
		},
		Conclusion: "compatible_chart(M, (U, snd(c)))",
	},
		func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			U *Expr[Set[A]],
			atlas, cCompatible, openU, inDomain Fact,
		) {
			type point = Fun[Nat, Real]
			type chart = Prod[Set[A], Fun2[A, Nat, Real]]
			n := a.TermAs[Nat]("M.dim")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			𝒜 := a.TermAs[Set[chart]]("M.atlas")
			cData := a.Conjuncts(
				a.Unfolded(cCompatible, CompatibleChartDef),
				"c is a chart",
				"c changes smoothly to and from every atlas chart")
			cChart, cTransitions := cData[0], cData[1]
			coordinates := a.TermAs[Fun2[A, Nat, Real]]("snd(c)")
			restrictedChart := a.Have(
				"The restriction of c to U is a chart",
				"manifold_chart⟨M.dim⟩(M.topology, (U, snd(c)))",
				By(cChart, openU, inDomain, ChartRestrict.At(n, T, c, U)))
			transitions := a.Have(
				"The restriction changes smoothly to and from every atlas chart",
				Statement{
					Binders:    "∀d:prod(set(A), A → num → real).",
					Hypotheses: []string{"d ∈ M.atlas"},
					Conclusion: "vec_smooth_map_on⟨M.dim, M.dim⟩(image(snd(c), U ∩ fst(d)), " +
						"    snd(d) ∘ inverse_on(U, snd(c))) ∧ " +
						"vec_smooth_map_on⟨M.dim, M.dim⟩(image(snd(d), fst(d) ∩ U), «transition»(d, c))",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[chart]("d")
					inAtlas := b.Assume()
					cWithD := b.Conjuncts(
						GroupPremises(inAtlas, cTransitions.At(d)),
						"c changes smoothly to d",
						"and from d")
					smoothToD, smoothFromD := cWithD[0], cWithD[1]
					dChart := b.Have(
						"d is a chart",
						"manifold_chart⟨M.dim⟩(M.topology, d)",
						By(inAtlas, atlas, AtlasDef.At(n, T, 𝒜)))
					dDomain := b.TermAs[Set[A]]("fst(d)")
					cutOpen := b.Have(
						"The part U ∩ fst(d) of U in the domain of d is open",
						"U ∩ fst(d) ∈ M.topology",
						By(openU, dChart, ChartDef.At(n, T, d), topological_space.InterOpen.At(T, U, dDomain)))
					cutInDomain := b.Have(
						"and lies in the domain of c",
						"U ∩ fst(d) ⊆ fst(c)",
						BySets(inDomain))
					imageOpen := b.Have(
						"so its c-coordinates form an open set",
						"image(snd(c), U ∩ fst(d)) ∈ euclidean_topology(M.dim)",
						By(cChart, cutOpen, cutInDomain, ChartOpenImage.At(n, T, c, b.TermAs[Set[A]]("U ∩ fst(d)"))))
					forwardInside := b.Have(
						"which lies in the overlap of c and d",
						"image(snd(c), U ∩ fst(d)) ⊆ «overlap»(c, d)",
						BySets(inDomain))
					agreement := b.Have(
						"There the transition from the restriction to d is "+
							"c's own, both chart inverses returning the point",
						Statement{
							Binders:    "∀x:(num → real).",
							Hypotheses: []string{"x ∈ image(snd(c), U ∩ fst(d))"},
							Conclusion: "«transition»(c, d)(x) = (snd(d) ∘ inverse_on(U, snd(c)))(x)",
						},
						Derive(func(atX *Argument) {
							x := atX.FixAs[point]("x")
							inImage := atX.Assume()
							inUImage := atX.Have(
								"x is the c-coordinates of a point of U",
								"x ∈ image(snd(c), U)",
								BySets(
									inImage,
									set_order.InterSubset,
									set_image.ImageSubset.At(coordinates, atX.TermAs[Set[A]]("U ∩ fst(d)"), U)))
							atX.Show(
								"The inverse of c on U is c's own inverse there",
								By(
									inUImage,
									cCompatible,
									CompatibleChartInjective.At(M, c),
									inDomain,
									functions.InverseOnSubset.At(atX.TermAs[Set[A]]("fst(c)"), U, coordinates, x),
									functions.ComposeApply))
						}))
					backwardInside := b.Have(
						"The d-coordinates of fst(d) ∩ U lie in the overlap of d and c",
						"image(snd(d), fst(d) ∩ U) ⊆ «overlap»(d, c)",
						BySets(inDomain))
					forwardImage := b.TermAs[Set[point]]("image(snd(c), U ∩ fst(d))")
					toD := b.VecFunAt[Real](n, n, "«transition»(c, d)")
					b.Show(
						"Both transitions are c's own on parts of its overlaps",
						SplitConj(
							Case(
								"The transition to d agrees with c's on an open part of the overlap, where c's is smooth",
								By(
									imageOpen,
									forwardInside,
									smoothToD,
									agreement,
									vec_smooth.VecSmoothMapSubset.At(b.TermAs[Set[point]]("«overlap»(c, d)"), forwardImage, toD),
									vec_smooth.VecSmoothMapCongruence.At(
										forwardImage,
										toD,
										b.VecFunAt[Real](n, n, "snd(d) ∘ inverse_on(U, snd(c))")))),
							Case(
								"The transition from d is c's own on a part of the overlap",
								By(
									backwardInside,
									smoothFromD,
									vec_smooth.VecSmoothMapSubset.At(
										b.TermAs[Set[point]]("«overlap»(d, c)"),
										b.TermAs[Set[point]]("image(snd(d), fst(d) ∩ U)"),
										b.VecFunAt[Real](n, n, "«transition»(d, c)"))))))
				}))
			a.Show(
				"The restriction is a chart that changes smoothly to and from every atlas chart",
				Unfold(CompatibleChartDef),
				Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
				By(restrictedChart, transitions))
		}),
})}

// CompatibleChartCut — a compatible chart cut down to an open set is
// compatible: its domain meets the open set in an open subset of the domain,
// to which a compatible chart restricts (CompatibleChartRestrict).
var CompatibleChartCut = compatibleChartCutThm{family.Add(registry.ProofEntry{
	Name: "CompatibleChartCut",
	Key:  "prop_c6ddef3f76adb227",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀c:prod(set(A), A → num → real). ∀V:set(A).",
		Hypotheses: []string{"compatible_chart(M, c)", "V ∈ M.topology"},
		Conclusion: "compatible_chart(M, «chart cut»(c, V))",
	}, func(
		a *Argument,
		manifold Fact,
		c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
		V *Expr[Set[A]],
		compatible, open Fact,
	) {
		M := a.TermAs[ManifoldOps[A]]("M")
		domain := a.TermAs[Set[A]]("fst(c)")
		cut := a.Have(
			"the domain of c meets V in an open set",
			"fst(c) ∩ V ∈ M.topology",
			By(
				compatible,
				open,
				CompatibleChartDomainOpen.At(M, c),
				topological_space.InterOpen.Read(SmoothManifoldTopology.Read(manifold)).AsFact().At(domain, V)))
		a.Show(
			"c restricts to that open subset of its domain",
			By(
				SmoothManifoldAtlas.Read(manifold),
				compatible,
				cut,
				set_order.InterSubset.At(domain, V),
				CompatibleChartRestrict.At(M, c, a.TermAs[Set[A]]("fst(c) ∩ V"))))
	}),
})}

// CompatibleTransitionSmooth — the transition between two charts compatible
// with a smooth atlas is smooth on their overlap. Near the c-coordinates of a
// point z of both domains it is the transition from c to an atlas chart e
// about z followed by the transition from e to d, both smooth by
// compatibility, so it is smooth there; and smoothness is local.
var CompatibleTransitionSmooth = compatibleTransitionSmoothThm{family.Add(registry.ProofEntry{
	Name: "CompatibleTransitionSmooth",
	Key:  "prop_ee6fe5dfbd79dc63",
	Reading: "The covering condition is essential: compatibility with an " +
		"empty, noncovering chart family would impose no smoothness. No " +
		"Hausdorff or countability assumption is needed for this local argument.",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). ∀c d:prod(set(A), A → num → real).",
		Hypotheses: []string{
			"smooth_atlas⟨M.dim⟩(M.topology, M.atlas)",
			"compatible_chart(M, c)",
			"compatible_chart(M, d)",
		},
		Conclusion: "vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(c, d), «transition»(c, d))",
	},
		func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			c, d *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			atlas, cCompatible, dCompatible Fact,
		) {
			type point = Fun[Nat, Real]
			type chart = Prod[Set[A], Fun2[A, Nat, Real]]
			n := a.TermAs[Nat]("M.dim")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			cData := a.Conjuncts(
				a.Unfolded(cCompatible, CompatibleChartDef),
				"c is a chart",
				"c changes smoothly to and from every atlas chart")
			dData := a.Conjuncts(
				a.Unfolded(dCompatible, CompatibleChartDef),
				"d is a chart",
				"d changes smoothly to and from every atlas chart")
			cChart, cTransitions := cData[0], cData[1]
			dChart, dTransitions := dData[0], dData[1]
			atlasData := a.Conjuncts(
				a.Unfolded(atlas, AtlasDef),
				"M.topology is a topology",
				"Every atlas member is a chart",
				"The domains of the atlas charts cover the space",
				"Atlas transitions are smooth")
			topology, atlasCharts, covers := atlasData[0], atlasData[1], atlasData[2]
			cOpen := a.Have(
				"The domain of c is open",
				"fst(c) ∈ M.topology",
				By(cCompatible, CompatibleChartDomainOpen.At(M, c)))
			dOpen := a.Have(
				"The domain of d is open",
				"fst(d) ∈ M.topology",
				By(dCompatible, CompatibleChartDomainOpen.At(M, d)))
			cInjective := a.Have(
				"c is injective on its domain",
				"injective_on(fst(c), snd(c))",
				By(cCompatible, CompatibleChartInjective.At(M, c)))
			cCoordinates := a.TermAs[Fun2[A, Nat, Real]]("snd(c)")
			overlap := a.TermAs[Set[point]]("«overlap»(c, d)")
			transition := a.VecFunAt[Real](n, n, "«transition»(c, d)")
			local := a.Have(
				"Near each point of the overlap the transition is smooth",
				Statement{
					Binders:    "∀y:(num → real).",
					Hypotheses: []string{"y ∈ «overlap»(c, d)"},
					Conclusion: "∃W:set(num → real). y ∈ W ∧ vec_smooth_map_on⟨M.dim, M.dim⟩(W, «transition»(c, d))",
				},
				Derive(func(b *Argument) {
					b.FixAs[point]("y")
					inOverlap := b.Assume()
					z, atPoint := b.ObtainAs[A](
						"y is the c-coordinates of a point z of both domains",
						"∃z:A. y = snd(c, z) ∧ z ∈ fst(c) ∧ z ∈ fst(d)",
						BySets(inOverlap))
					zInSpace := b.Have(
						"z lies in the space",
						"z ∈ ⋃M.topology",
						BySets(atPoint, cOpen, set_order.MemberSubsetUnions.At(T, b.TermAs[Set[A]]("fst(c)"))))
					e, eAtPoint := b.ObtainAs[chart](
						"Choose an atlas chart e through z",
						"∃e:prod(set(A), A → num → real). e ∈ M.atlas ∧ z ∈ fst(e)",
						BySets(covers, zInSpace))
					eChart := b.Have(
						"e is a chart",
						"manifold_chart⟨M.dim⟩(M.topology, e)",
						By(eAtPoint, atlasCharts))
					eOpen := b.Have(
						"The domain of e is open",
						"fst(e) ∈ M.topology",
						By(eChart, ChartDomainOpen.At(n, T, e)))
					eInjective := b.Have(
						"e is injective on its domain",
						"injective_on(fst(e), snd(e))",
						By(eChart, ChartInjective.At(n, T, e)))

					R, RDef := b.LetAs[Set[A]]("R", "fst(c) ∩ fst(d) ∩ fst(e)")
					W, WDef := b.LetAs[Set[point]]("W", "image(snd(c), R)")
					ROpen := b.Have(
						"The common domain R of c, d and e is open",
						"R ∈ M.topology",
						By(
							Normalized,
							RDef,
							cOpen,
							dOpen,
							eOpen,
							topology,
							topological_space.InterOpen.At(T, b.TermAs[Set[A]]("fst(c)"), b.TermAs[Set[A]]("fst(d)")),
							topological_space.InterOpen.At(T, b.TermAs[Set[A]]("fst(c) ∩ fst(d)"), b.TermAs[Set[A]]("fst(e)"))))
					inC := b.Have(
						"R lies in the domain of c",
						"R ⊆ fst(c)",
						BySets(RDef))
					WOpen := b.Have(
						"Its c-coordinates W form an open set",
						"W ∈ euclidean_topology(M.dim)",
						By(Normalized, WDef, ROpen, inC, cChart, ChartOpenImage.At(n, T, c, R)))
					eOverlapOpen := b.Have(
						"The overlap of e and d is open in e-coordinates",
						"«overlap»(e, d) ∈ euclidean_topology(M.dim)",
						By(eChart, dChart, ChartOverlapOpen.At(n, T, e, d)))
					trace := b.Have(
						"On W the transition from c to d passes through e-coordinates",
						Statement{
							Binders:    "∀x:(num → real).",
							Hypotheses: []string{"x ∈ W"},
							Conclusion: "«transition»(c, e)(x) ∈ «overlap»(e, d) ∧ " +
								"«transition»(e, d)(«transition»(c, e)(x)) = «transition»(c, d)(x)",
						},
						Derive(func(atX *Argument) {
							x := atX.FixAs[point]("x")
							inW := atX.Assume()
							w, represented := atX.ObtainAs[A](
								"x is the c-coordinates of a point w of R",
								"∃w:A. x = snd(c, w) ∧ w ∈ R",
								By(inW, WDef, set_basic.InImage.At(cCoordinates, R, x)))
							inCharts := atX.Have(
								"w lies in the three domains",
								"w ∈ fst(c) ∧ w ∈ fst(d) ∧ w ∈ fst(e)",
								BySets(represented, RDef))
							toEAtW := atX.Have(
								"The transition from c to e reads w in e-coordinates",
								"«transition»(c, e)(x) = snd(e, w)",
								By(Normalized, represented, cInjective, inCharts, TransitionAtChartPoint.At(c, e, w)))
							fromEAtW := atX.Have(
								"The transition from e to d reads it in d-coordinates",
								"«transition»(e, d)(snd(e, w)) = snd(d, w)",
								By(eInjective, inCharts, TransitionAtChartPoint.At(e, d, w)))
							direct := atX.Have(
								"So does the transition from c to d",
								"«transition»(c, d)(x) = snd(d, w)",
								By(Normalized, represented, cInjective, inCharts, TransitionAtChartPoint.At(c, d, w)))
							inEOverlap := atX.Have(
								"The e-coordinates of w lie in the overlap of e and d",
								"snd(e, w) ∈ «overlap»(e, d)",
								BySets(inCharts))
							atX.Show(
								"Both routes reach the d-coordinates of w",
								By(toEAtW, fromEAtW, direct, inEOverlap))
						}))

					toE := b.VecFunAt[Real](n, n, "«transition»(c, e)")
					fromE := b.VecFunAt[Real](n, n, "«transition»(e, d)")
					throughE := b.VecFunAt[Real](n, n, "«transition»(e, d) ∘ «transition»(c, e)")
					inside := b.Have(
						"W lies in the overlap of c and e",
						"W ⊆ «overlap»(c, e)",
						BySets(WDef, RDef))
					toESmooth := b.Have(
						"The transition from c to e, smooth on the overlap by compatibility, is smooth on W",
						"vec_smooth_map_on⟨M.dim, M.dim⟩(W, «transition»(c, e))",
						By(
							inside,
							eAtPoint,
							cTransitions.At(e),
							vec_smooth.VecSmoothMapSubset.At(b.TermAs[Set[point]]("«overlap»(c, e)"), W, toE)))
					throughESmooth := b.Have(
						"and so is the transition from e to d after it, smooth on its overlap by compatibility",
						"vec_smooth_map_on⟨M.dim, M.dim⟩(W, «transition»(e, d) ∘ «transition»(c, e))",
						By(
							WOpen,
							eOverlapOpen,
							toESmooth,
							trace,
							eAtPoint,
							dTransitions.At(e),
							vec_smooth.SmoothMapCompose.At(W, b.TermAs[Set[point]]("«overlap»(e, d)"), toE, fromE)))
					smoothOnW := b.Have(
						"The transition from c to d agrees with that composite on W, so is smooth there",
						"vec_smooth_map_on⟨M.dim, M.dim⟩(W, «transition»(c, d))",
						By(
							WOpen,
							trace,
							throughESmooth,
							functions.ComposeApply.At(fromE, toE),
							vec_smooth.VecSmoothMapCongruence.At(W, throughE, transition)))
					zInR := b.Have(
						"z lies in R",
						"z ∈ R",
						BySets(RDef, atPoint, eAtPoint))
					yInW := b.Have(
						"so y lies in W",
						"y ∈ W",
						By(Normalized, WDef, zInR, atPoint, set_image.FunInImage.At(cCoordinates, R, z)))
					b.Take(W)
					b.Show(
						"W is a neighbourhood of y on which the transition is smooth",
						By(yInW, smoothOnW))
				}))
			a.Show(
				"Smoothness is decided near each point",
				By(local, vec_smooth.VecSmoothMapLocal.At(overlap, transition)))
		}),
})}

// CompatibleTransition — two charts compatible with a smooth atlas have
// open overlap images, and the transition between them is a diffeomorphism
// of one onto the other: it is smooth on its overlap
// (CompatibleTransitionSmooth), and the transition back, smooth in turn, is
// its inverse, each chart's inverse returning the point.
var CompatibleTransition = compatibleTransitionThm{family.Add(registry.ProofEntry{
	Name: "CompatibleTransition",
	Key:  "prop_98c819ce94a139b6",
	Reading: "The two overlap images are stated open beside the " +
		"diffeomorphism, which vec_diffeomorphic_map means between open sets.",
	Build: family.Sections(Statement{
		Binders: "∀M:manifold_ops(A). ∀c d:prod(set(A), A → num → real).",
		Hypotheses: []string{
			"smooth_atlas⟨M.dim⟩(M.topology, M.atlas)",
			"compatible_chart(M, c)",
			"compatible_chart(M, d)",
		},
		Conclusion: "«overlap»(c, d) ∈ euclidean_topology(M.dim) ∧ " +
			"«overlap»(d, c) ∈ euclidean_topology(M.dim) ∧ " +
			"vec_diffeomorphic_map⟨M.dim⟩(«overlap»(c, d), «overlap»(d, c), «transition»(c, d))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			type point = Fun[Nat, Real]
			type chart = Prod[Set[A], Fun2[A, Nat, Real]]
			type vectorMap = Fun2[point, Nat, Real]

			roundTrip := ctx.Lemma(Statement{
				Binders: "∀c d:prod(set(A), A → num → real). ∀x:(num → real).",
				Hypotheses: []string{
					"injective_on(fst(c), snd(c))",
					"injective_on(fst(d), snd(d))",
					"x ∈ «overlap»(c, d)",
				},
				Conclusion: "«transition»(c, d)(x) ∈ «overlap»(d, c) ∧ " +
					"«transition»(d, c)(«transition»(c, d)(x)) = x",
			}, func(
				a *Argument,
				c, d *Expr[chart],
				x *Expr[point],
				cInjective, dInjective, inOverlap Fact,
			) {
				z, atPoint := a.ObtainAs[A](
					"x is the c-coordinates of a point z of both domains",
					"∃z:A. x = snd(c, z) ∧ z ∈ fst(c) ∧ z ∈ fst(d)",
					BySets(inOverlap))
				there := a.Have(
					"The transition from c to d reads z in d-coordinates",
					"«transition»(c, d)(x) = snd(d, z)",
					By(Normalized, atPoint, cInjective, TransitionAtChartPoint.At(c, d, z)))
				back := a.Have(
					"and the transition from d to c reads it back in c-coordinates",
					"«transition»(d, c)(snd(d, z)) = snd(c, z)",
					By(atPoint, dInjective, TransitionAtChartPoint.At(d, c, z)))
				inOther := a.Have(
					"The d-coordinates of z lie in the overlap read from d",
					"snd(d, z) ∈ «overlap»(d, c)",
					BySets(atPoint))
				a.Show(
					"The transition lands in the other overlap, and the transition back returns x",
					By(there, back, inOther, atPoint))
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				M *Expr[ManifoldOps[A]],
				c, d *Expr[chart],
				atlas, cCompatible, dCompatible Fact,
			) {
				n := a.TermAs[Nat]("M.dim")
				T := a.TermAs[Set[Set[A]]]("M.topology")
				cChart := a.Have(
					"c is a chart",
					"manifold_chart⟨M.dim⟩(M.topology, c)",
					By(cCompatible, CompatibleChartIsChart.At(M, c)))
				dChart := a.Have(
					"d is a chart",
					"manifold_chart⟨M.dim⟩(M.topology, d)",
					By(dCompatible, CompatibleChartIsChart.At(M, d)))
				cInjective := a.Have(
					"c is injective on its domain",
					"injective_on(fst(c), snd(c))",
					By(cCompatible, CompatibleChartInjective.At(M, c)))
				dInjective := a.Have(
					"d is injective on its domain",
					"injective_on(fst(d), snd(d))",
					By(dCompatible, CompatibleChartInjective.At(M, d)))
				a.Show(
					"The overlaps are open, and the transition from d to c is a smooth inverse of the transition",
					Unfold(vec_smooth.DiffeomorphicMapDef),
					SplitConjAll(
						Case(
							"c carries the overlap to an open set",
							By(cChart, dChart, ChartOverlapOpen.At(n, T, c, d))),
						Case(
							"and so does d",
							By(dChart, cChart, ChartOverlapOpen.At(n, T, d, c))),
						Case(
							"The transition from c to d is smooth on the overlap",
							By(atlas, cCompatible, dCompatible, CompatibleTransitionSmooth.At(M, c, d))),
						Case(
							"It carries the overlap read from c into the overlap read from d",
							By(cInjective, dInjective, At(roundTrip, c, d))),
						Case(
							"The transition from d to c inverts it",
							Witness(a.TermAs[vectorMap]("«transition»(d, c)")),
							SplitConjAll(
								Case(
									"The transition from d to c is smooth on its overlap",
									By(atlas, dCompatible, cCompatible, CompatibleTransitionSmooth.At(M, d, c))),
								Case(
									"It carries the overlap read from d into the overlap "+
										"read from c, and the transition from c to d undoes it",
									By(dInjective, cInjective, At(roundTrip, d, c))),
								Case(
									"and it undoes the transition from c to d",
									By(cInjective, dInjective, At(roundTrip, c, d)))))))
			})
		}),
})}

// CompatibleAtlas — the charts compatible with a smooth atlas form a smooth
// atlas on the same space. Each is a chart, and its domain, an open set, lies
// in the space; the atlas charts are among them and already cover it; and two
// compatible charts change smoothly into each other (CompatibleTransitionSmooth).
var CompatibleAtlas = compatibleAtlasThm{family.Add(registry.ProofEntry{
	Name: "CompatibleAtlas",
	Key:  "prop_7e37d3e4d1ece12a",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A).",
		Hypotheses: []string{"smooth_atlas⟨M.dim⟩(M.topology, M.atlas)"},
		Conclusion: "smooth_atlas⟨M.dim⟩(M.topology, «compatible atlas»(M))",
	},
		func(a *Argument, M *Expr[ManifoldOps[A]], atlas Fact) {
			inSpace := a.Have(
				"The domain of a compatible chart is open, so it lies in the space",
				"∀c:prod(set(A), A → num → real). compatible_chart(M, c) ⇒ fst(c) ⊆ ⋃M.topology",
				By(CompatibleChartDomainOpen, set_order.MemberSubsetUnions))
			a.Show(
				"The compatible charts are charts on the topology of M "+
					"that cover the space and change smoothly into each other",
				Simp(Fwd(AtlasDef)),
				SplitConjAll(
					Case(
						"M.topology is a topology",
						By(atlas, AtlasDef)),
					Case(
						"every compatible chart is a chart",
						By(CompatibleChartIsChart)),
					Case(
						"their domains lie in the space, and the atlas charts among them cover it",
						BySets(inSpace, atlas, CompatibleChartAround)),
					Case(
						"two compatible charts change smoothly into each other",
						By(atlas, CompatibleTransitionSmooth))))
		}),
})}

// CompatibleAtlasInvariant — completing an atlas by all its compatible
// charts changes no compatibility. A chart compatible with every compatible
// chart is compatible with the atlas charts, which are among them; a chart
// compatible with the atlas changes smoothly to and from every compatible
// chart (CompatibleTransitionSmooth).
var CompatibleAtlasInvariant = compatibleAtlasInvariantThm{family.Add(registry.ProofEntry{
	Name: "CompatibleAtlasInvariant",
	Key:  "prop_61aefa5d64572a7e",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"smooth_atlas⟨M.dim⟩(M.topology, M.atlas)"},
		Conclusion: "compatible_chart(mk_manifold(M.dim, M.topology, «compatible atlas»(M)), c) ⇔ " +
			"compatible_chart(M, c)",
	},
		func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			atlas Fact,
		) {
			completed := a.TermAs[ManifoldOps[A]]("mk_manifold(M.dim, M.topology, «compatible atlas»(M))")
			a.Iff()
			a.Forward(
				"Compatibility with every compatible chart includes compatibility with the atlas charts",
				func(b *Argument, withCompleted Fact) {
					b.Show(
						"The atlas charts are compatible, so among the charts c changes smoothly to and from",
						By(
							withCompleted,
							atlas,
							CompatibleChartDef.At(completed, c),
							CompatibleChartDef.At(M, c),
							AtlasMemberCompatible))
				})
			a.Backward(
				"A chart compatible with the atlas is compatible with every compatible chart",
				func(b *Argument, compatible Fact) {
					transitions := b.Have(
						"c changes smoothly to and from every chart compatible with the atlas",
						Statement{
							Binders:    "∀d:prod(set(A), A → num → real).",
							Hypotheses: []string{"compatible_chart(M, d)"},
							Conclusion: "vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(c, d), «transition»(c, d)) ∧ " +
								"vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(d, c), «transition»(d, c))",
						},
						Derive(func(atD *Argument) {
							d := atD.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("d")
							dCompatible := atD.Assume()
							atD.Show(
								"The transitions between two compatible charts are smooth both ways",
								By(
									atlas,
									compatible,
									dCompatible,
									CompatibleTransitionSmooth.At(M, c, d),
									CompatibleTransitionSmooth.At(M, d, c)))
						}))
					b.Show(
						"c is a chart, and it changes smoothly to and from every chart of the completed atlas",
						By(compatible, transitions, CompatibleChartDef.At(completed, c), CompatibleChartDef.At(M, c)))
				})
		}),
})}

// AtlasSubcover — a part of a smooth atlas whose chart domains still cover
// the space is a smooth atlas, with exactly the compatible charts of the
// whole. Its charts and transitions are the atlas's own. Compatibility with
// the atlas restricts to the part; conversely every atlas chart is compatible
// with the part, so a chart compatible with the part changes smoothly to and
// from each atlas chart (CompatibleTransitionSmooth over the part).
var AtlasSubcover = atlasSubcoverThm{family.Add(registry.ProofEntry{
	Name: "AtlasSubcover",
	Key:  "prop_38545d148d2bc2ce",
	Build: family.Theorem(Statement{
		Binders: "∀M:manifold_ops(A). ∀ℬ:set(prod(set(A), A → num → real)).",
		Hypotheses: []string{
			"smooth_atlas⟨M.dim⟩(M.topology, M.atlas)",
			"ℬ ⊆ M.atlas",
			"⋃image(fst, ℬ) = ⋃M.topology",
		},
		Conclusion: "smooth_atlas⟨M.dim⟩(M.topology, ℬ) ∧ " +
			"«compatible atlas»(mk_manifold(M.dim, M.topology, ℬ)) = «compatible atlas»(M)",
	},
		func(
			a *Argument,
			M *Expr[ManifoldOps[A]],
			ℬ *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
			atlas, inAtlas, covers Fact,
		) {
			type chart = Prod[Set[A], Fun2[A, Nat, Real]]
			n := a.TermAs[Nat]("M.dim")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			𝒜 := a.TermAs[Set[chart]]("M.atlas")
			subcover := a.TermAs[ManifoldOps[A]]("mk_manifold(M.dim, M.topology, ℬ)")
			subatlas := a.Have(
				"ℬ takes its charts and transitions from M.atlas, and covers the space",
				"smooth_atlas⟨M.dim⟩(M.topology, ℬ)",
				By(
					covers,
					inAtlas,
					atlas,
					AtlasDef.At(n, T, ℬ),
					AtlasDef.At(n, T, 𝒜),
					set_basic.SubsetDef.At(ℬ, 𝒜)))
			restrict := a.Have(
				"A chart compatible with M.atlas is compatible with its part ℬ",
				Statement{
					Binders:    "∀c:prod(set(A), A → num → real).",
					Hypotheses: []string{"compatible_chart(M, c)"},
					Conclusion: "compatible_chart(mk_manifold(M.dim, M.topology, ℬ), c)",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[chart]("c")
					compatible := b.Assume()
					b.Show(
						"c is a chart, and the tests against ℬ are among the tests against M.atlas",
						By(
							compatible,
							inAtlas,
							CompatibleChartDef.At(subcover, c),
							CompatibleChartDef.At(M, c),
							set_basic.SubsetDef.At(ℬ, 𝒜)))
				}))
			atlasCharts := a.Have(
				"So every chart of M.atlas, being compatible with M.atlas, is compatible with ℬ",
				Statement{
					Binders:    "∀d:prod(set(A), A → num → real).",
					Hypotheses: []string{"d ∈ M.atlas"},
					Conclusion: "compatible_chart(mk_manifold(M.dim, M.topology, ℬ), d)",
				},
				By(restrict, atlas, AtlasMemberCompatible))
			sameCharts := a.Have(
				"ℬ and M.atlas have the same compatible charts",
				"«compatible atlas»(mk_manifold(M.dim, M.topology, ℬ)) = «compatible atlas»(M)",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(b *Argument) {
					c := b.FixAs[chart]("c")
					b.Iff()
					b.Forward(
						"A chart compatible with ℬ is compatible with M.atlas",
						func(forward *Argument, withSubcover Fact) {
							transitions := forward.Have(
								"c changes smoothly to and from every chart of M.atlas",
								Statement{
									Binders:    "∀d:prod(set(A), A → num → real).",
									Hypotheses: []string{"d ∈ M.atlas"},
									Conclusion: "vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(c, d), «transition»(c, d)) ∧ " +
										"vec_smooth_map_on⟨M.dim, M.dim⟩(«overlap»(d, c), «transition»(d, c))",
								},
								Derive(func(atD *Argument) {
									d := atD.FixAs[chart]("d")
									inM := atD.Assume()
									atD.Show(
										"c and d are both compatible with the atlas ℬ, so their transitions are smooth both ways",
										By(
											subatlas,
											withSubcover,
											inM,
											atlasCharts.At(d),
											CompatibleTransitionSmooth.At(subcover, c, d),
											CompatibleTransitionSmooth.At(subcover, d, c)))
								}))
							forward.Show(
								"c is a chart of the space, so it is compatible with M.atlas",
								By(
									Normalized,
									withSubcover,
									transitions,
									CompatibleChartDef.At(subcover, c),
									CompatibleChartDef.At(M, c)))
						})
					b.Backward(
						"A chart compatible with M.atlas is compatible with ℬ",
						func(backward *Argument, withM Fact) {
							backward.Show(
								"Compatibility restricts to ℬ",
								By(restrict, withM))
						})
				}))
			a.Show(
				"ℬ is a smooth atlas with the compatible charts of M.atlas",
				By(subatlas, sameCharts))
		}),
})}

// CountableAtlasDomains — countably many atlas domains cover the
// carrier of a manifold: the atlas domains are an open cover, and a
// second countable space is Lindelöf.
var CountableAtlasDomains = countableAtlasDomainsThm{family.Add(registry.ProofEntry{
	Name: "CountableAtlasDomains",
	Key:  "prop_1fb764d3926dbd",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A).",
		Conclusion: "∃D:set(set(A)). D ⊆ image(fst, M.atlas) ∧ countable(D) ∧ ⋃M.topology ⊆ ⋃D",
	},
		func(a *Argument, manifold Fact) {
			atlas := a.Unfolded(SmoothManifoldAtlas.Read(manifold), AtlasDef)
			coversSpace := a.Have(
				"The atlas domains cover the space",
				"⋃image(fst, M.atlas) = ⋃M.topology",
				By(atlas))
			lindelof := a.Have(
				"The second countable space is Lindelöf",
				"lindelof_space(M.topology)",
				By(SmoothManifoldSecondCountable.Read(manifold), countability.SecondCountableImpLindelof))
			n := a.TermAs[Nat]("M.dim")
			T := a.TermAs[Set[Set[A]]]("M.topology")
			domainsOpen := a.Have(
				"Every atlas domain is open",
				"image(fst, M.atlas) ⊆ M.topology",
				Simp(Fwd(set_basic.SubsetDef)),
				Derive(func(b *Argument) {
					b.FixAs[Set[A]]("U")
					domain := b.Assume()
					c, chartDomain := b.ObtainAs[Prod[Set[A], Fun2[A, Nat, Real]]](
						"The domain comes from an atlas chart",
						"∃c:prod(set(A), A → num → real). U = fst(c) ∧ c ∈ M.atlas",
						By(domain, set_basic.InImage),
						Named("c"))
					chart := b.Have(
						"The atlas member is a chart",
						"manifold_chart⟨M.dim⟩(M.topology, c)",
						By(chartDomain, atlas))
					b.Show(
						"The chart domain is open",
						By(Normalized, chartDomain, chart, ChartDomainOpen.At(n, T, c)))
				}))
			subcover := a.Unfolded(lindelof, countability.LindelofSpaceDef)
			domains := a.TermAs[Set[Set[A]]]("image(fst, M.atlas)")
			a.Show(
				"A countable subfamily of the open cover by atlas domains covers the space",
				By(subcover.At(domains), coversSpace, domainsOpen, set_order.SubsetRefl))
		}),
})}

var CountableAtlas = countableAtlasThm{family.Add(registry.ProofEntry{
	Name: "CountableAtlas",
	Key:  "prop_7e2cb5f07e08967",
	Reading: "Countability is of the selected charts, not just of their domains. " +
		"Choice selects one original chart above each domain in a countable subcover; " +
		"duplicate domains cause no problem. The empty carrier admits the empty subatlas.",
	Deps: []registry.EntryLike{SmoothManifoldOn, CountableAtlasDomains, AtlasSubcover},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A).",
		Conclusion: "∃ℬ:set(prod(set(A), A → num → real)). " +
			"    ℬ ⊆ M.atlas ∧ " +
			"    countable(ℬ) ∧ " +
			"    smooth_atlas⟨M.dim⟩(M.topology, ℬ) ∧ " +
			"    «compatible atlas»(mk_manifold(M.dim, M.topology, ℬ)) = «compatible atlas»(M)",
	},
		"CountableAtlasDomains selects countably many atlas domains covering "+
			"the carrier. Choose one original chart for each selected domain, then "+
			"apply AtlasSubcover to retain precisely the same compatible charts."),
})}

// ConvexChartNeighbourhood — every point x of an open set W of a smooth
// manifold lies in an open B ⊆ W inside the domain of a compatible chart c
// whose image in c is open and convex. Take c about x and an open box about
// the image of x inside the image of W ∩ fst(c), which is open
// (ChartOpenImage); B is the part of W ∩ fst(c) that c sends into the box,
// open as the preimage of an open set under the restricted chart, and its
// image is the box.
var ConvexChartNeighbourhood = convexChartNeighbourhoodThm{family.Add(registry.ProofEntry{
	Name: "ConvexChartNeighbourhood",
	Key:  "prop_a87d17fa2d91213e",
	Build: family.Theorem(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀W:set(A). ∀x:A.",
		Hypotheses: []string{"W ∈ M.topology", "x ∈ W"},
		Conclusion: "∃c:prod(set(A), A → num → real). ∃B:set(A). " +
			"    compatible_chart(M, c) ∧ " +
			"    B ∈ M.topology ∧ " +
			"    x ∈ B ∧ " +
			"    B ⊆ W ∧ " +
			"    B ⊆ fst(c) ∧ " +
			"    image(snd(c), B) ∈ euclidean_topology(M.dim) ∧ " +
			"    convex(image(snd(c), B))",
	}, func(arg *Argument, manifold Fact, W *Expr[Set[A]], x *Expr[A], open, inW Fact) {
		type point = Fun[Nat, Real]
		type chart = Prod[Set[A], Fun2[A, Nat, Real]]
		M := arg.TermAs[ManifoldOps[A]]("M")
		dim := arg.TermAs[Nat]("M.dim")
		T := arg.TermAs[Set[Set[A]]]("M.topology")
		inSpace := arg.Have(
			"x is a point of the space",
			"x ∈ ⋃M.topology",
			BySets(open, inW))
		c, around := arg.ObtainAs[chart](
			"a compatible chart c has x in its domain",
			"∃c:prod(set(A), A → num → real). compatible_chart(M, c) ∧ x ∈ fst(c)",
			By(inSpace, SmoothManifoldAtlas.Read(manifold), At(CompatibleChartAround, M, x)))
		at := arg.Conjuncts(
			around,
			"c is compatible with M",
			"x lies in its domain")
		isChart := arg.Have(
			"c is a chart of M's topology",
			"manifold_chart⟨M.dim⟩(M.topology, c)",
			By(at[0], CompatibleChartIsChart))
		meet := arg.Have(
			"the part of W in the domain of c is open",
			"W ∩ fst(c) ∈ M.topology",
			By(
				open,
				isChart,
				SmoothManifoldTopology.Read(manifold),
				ChartDomainOpen,
				topological_space.InterOpen))
		part := arg.TermAs[Set[A]]("W ∩ fst(c)")
		inside := arg.Have(
			"it lies in the domain of c",
			"W ∩ fst(c) ⊆ fst(c)",
			BySets())
		small := arg.Have(
			"so c restricted to it is a chart",
			"manifold_chart⟨M.dim⟩(M.topology, (W ∩ fst(c), snd(c)))",
			By(isChart, meet, inside, At(ChartRestrict, dim, T, c, part)))
		image := arg.TermAs[Set[point]]("image(snd(c), W ∩ fst(c))")
		imageOpen := arg.Have(
			"whose image is open in ℝⁿ",
			"image(snd(c), W ∩ fst(c)) ∈ euclidean_topology(M.dim)",
			By(isChart, meet, inside, At(ChartOpenImage, dim, T, c, part)))
		centre := arg.Have(
			"the image of x lies in it",
			"snd(c, x) ∈ image(snd(c), W ∩ fst(c))",
			BySets(inW, at[1]))
		_, _, box := arg.Obtain2As[point, point](
			"an open box about the image of x lies in the image of W ∩ fst(c)",
			"∃a b:(num → real). "+
				"    snd(c, x) ∈ euclidean_open_box⟨M.dim⟩(a, b) ∧ "+
				"    euclidean_open_box⟨M.dim⟩(a, b) ⊆ image(snd(c), W ∩ fst(c))",
			By(
				imageOpen,
				centre,
				At(euclidean_topology.OpenBoxBasis, dim, image, arg.TermAs[point]("snd(c, x)"))))
		corners := arg.Conjuncts(
			box,
			"the box holds the image of x",
			"and lies in the image of W ∩ fst(c)")
		cube := arg.TermAs[Set[point]]("euclidean_open_box⟨M.dim⟩(a, b)")
		ball := arg.TermAs[Set[A]]("{z:A | z ∈ W ∩ fst(c) ∧ snd(c, z) ∈ euclidean_open_box⟨M.dim⟩(a, b)}")
		boxOpen := arg.Have(
			"the box is open",
			"euclidean_open_box⟨M.dim⟩(a, b) ∈ euclidean_topology(M.dim)",
			By(At(euclidean_topology.OpenBoxOpen, dim, arg.TermAs[point]("a"), arg.TermAs[point]("b"))))
		ballOpen := arg.Have(
			"the points of W ∩ fst(c) that c sends into the box are an open set B",
			"{z:A | z ∈ W ∩ fst(c) ∧ snd(c, z) ∈ euclidean_open_box⟨M.dim⟩(a, b)} ∈ M.topology",
			By(
				small,
				boxOpen,
				pairs.Fst,
				pairs.Snd,
				At(ChartPreimageOpen, dim, T, arg.TermAs[chart]("(W ∩ fst(c), snd(c))"), cube)))
		ballImage := arg.Have(
			"the image of B is the box, which lies in the image of W ∩ fst(c)",
			"image(snd(c), {z:A | z ∈ W ∩ fst(c) ∧ snd(c, z) ∈ euclidean_open_box⟨M.dim⟩(a, b)}) = "+
				"euclidean_open_box⟨M.dim⟩(a, b)",
			BySets(corners[1]))
		placed := arg.Have(
			"B holds x and lies in W and in the domain of c",
			"x ∈ {z:A | z ∈ W ∩ fst(c) ∧ snd(c, z) ∈ euclidean_open_box⟨M.dim⟩(a, b)} ∧ "+
				"{z:A | z ∈ W ∩ fst(c) ∧ snd(c, z) ∈ euclidean_open_box⟨M.dim⟩(a, b)} ⊆ W ∧ "+
				"{z:A | z ∈ W ∩ fst(c) ∧ snd(c, z) ∈ euclidean_open_box⟨M.dim⟩(a, b)} ⊆ fst(c)",
			BySets(inW, at[1], corners[0]))
		arg.Take(c)
		arg.Take(ball)
		arg.Show(
			"B is open and its image is the box, open and convex",
			ballImage.Rw(),
			By(
				at[0],
				ballOpen,
				placed,
				boxOpen,
				At(euclidean_topology.OpenBoxConvex, dim, arg.TermAs[point]("a"), arg.TermAs[point]("b"))))
	}),
})}

// OpenSubmanifoldSpace — the points of the open submanifold on a set U of
// points of M are the points of U: its topology is the subspace on U.
var OpenSubmanifoldSpace = openSubmanifoldSpaceThm{family.Add(registry.ProofEntry{
	Name: "OpenSubmanifoldSpace",
	Key:  "prop_927937bb7e0f367d",
	Build: family.Theorem(Statement{
		Binders:    "∀M:manifold_ops(A). ∀U:set(A).",
		Hypotheses: []string{"U ⊆ ⋃M.topology"},
		Conclusion: "⋃open_submanifold(M, U).topology = U",
	}, func(a *Argument, M *Expr[ManifoldOps[A]], U *Expr[Set[A]], inside Fact) {
		a.Show(
			"the subspace on U has the points of U",
			By(
				inside,
				OpenSubmanifoldDef,
				At(topological_space.SubtopologySpaceOfSubset, a.TermAs[Set[Set[A]]]("M.topology"), U)))
	}),
})}
