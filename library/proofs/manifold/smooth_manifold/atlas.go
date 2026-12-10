// A chart is injective on its domain and carries the open sets inside its
// domain to Euclidean open sets. Every point of a space with a smooth atlas
// lies in the domain of a compatible chart. Restriction, completion by
// compatible charts, and smaller covering atlases all preserve the same
// smooth coordinate changes.

package smooth_manifold

import (
	. "github.com/euc-ai/xugo/library/authoring"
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
				"subtopology(euclidean_topology(n), image(snd(c), fst(c)))")
			coordinates := a.TermAs[Fun2[A, Nat, Real]]("snd(c)")
			openInImage := a.Have(
				"The chart sends U to an open subset of its image",
				"image(snd(c), U) ∈ subtopology(euclidean_topology(n), image(snd(c), fst(c)))",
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
						a.TermAs[Set[Fun[Nat, Real]]]("image(snd(c), fst(c))"),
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
				By(
					chartProperties,
					set_order.MemberSubsetUnions.At(T, domain),
					topological_space.SubtopologySpaceOfSubset.At(T, domain)),
			)
			a.Show(
				"The chart homeomorphism is injective on its carrier",
				By(
					chartCarrier,
					chartProperties,
					continuous.HomeomorphismIffOpenBijection.At(
						a.TermAs[Set[Set[A]]]("subtopology(T, fst(c))"),
						a.TermAs[Set[Set[Fun[Nat, Real]]]]("subtopology(euclidean_topology(n), image(snd(c), fst(c)))"),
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
			chartImage := a.TermAs[Set[Fun[Nat, Real]]]("image(snd(c), fst(c))")
			openImage := a.Have(
				"The chart image is Euclidean open",
				"image(snd(c), fst(c)) ∈ euclidean_topology(n)",
				By(chart, ChartDef.At(n, T, c)))
			imageMember := a.Have(
				"The coordinates belong to the chart image",
				"snd(c, z) ∈ image(snd(c), fst(c))",
				By(
					inside,
					set_image.FunInImage.At(a.TermAs[Fun2[A, Nat, Real]]("snd(c)"), a.TermAs[Set[A]]("fst(c)"), z)))
			a.Show(
				"Every point of a Euclidean open set is a zero-padded vector",
				By(openImage, imageMember, euclidean_topology.OpenIffNorm.At(n, chartImage)))
		}),
})}

var ChartRestrict = chartRestrictThm{family.Add(registry.ProofEntry{
	Name: "ChartRestrict",
	Key:  "prop_9460a8927168f2a4",
	Deps: []registry.EntryLike{
		ChartDef,
		continuous.HomeomorphismSubtopologies,
		continuous.HomeomorphismIffOpenBijection,
		topological_space.OpenInOpenSubtopology,
	},
	Build: family.Card(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀c:prod(set(A), A → num → real). ∀U:set(A).",
		Hypotheses: []string{"manifold_chart⟨n⟩(T, c)", "U ∈ T", "U ⊆ fst(c)"},
		Conclusion: "manifold_chart⟨n⟩(T, (U, snd(c)))",
	},
		"Restrict the chart homeomorphism to U. Its image is open in the chart "+
			"image and hence in Euclidean space, and subtopology transitivity "+
			"identifies the source and target topologies of the restriction."),
})}

// AtlasMemberCompatible — every chart of an atlas is compatible with the
// atlas: the atlas condition supplies the chart and its transitions with
// every member in both orders, which are the compatibility conditions.
var AtlasMemberCompatible = atlasMemberCompatibleThm{family.Add(registry.ProofEntry{
	Name: "AtlasMemberCompatible",
	Key:  "prop_dd807c9224d7d1fc",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"smooth_atlas⟨n⟩(T, 𝒜)", "c ∈ 𝒜"},
		Conclusion: "compatible_chart⟨n⟩(T, 𝒜, c)",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
			c *Expr[Prod[Set[A], Fun2[A, Nat, Real]]],
			atlas, member Fact,
		) {
			a.Show(
				"The atlas supplies the chart and its transitions in both orders",
				By(atlas, member, AtlasDef.At(n, T, 𝒜), CompatibleChartDef.At(n, T, 𝒜, c)))
		}),
})}

// CompatibleChartAround — every point of a space with a smooth atlas lies in
// the domain of a compatible chart: the domains of the atlas charts cover the
// space, and every atlas chart is compatible.
var CompatibleChartAround = compatibleChartAroundThm{family.Add(registry.ProofEntry{
	Name: "CompatibleChartAround",
	Key:  "prop_298b873c2a4e62b0",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀x:A.",
		Hypotheses: []string{
			"smooth_atlas⟨n⟩(T, 𝒜)",
			"x ∈ ⋃T",
		},
		Conclusion: "∃c:prod(set(A), A → num → real). compatible_chart⟨n⟩(T, 𝒜, c) ∧ x ∈ fst(c)",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
			x *Expr[A],
			atlas, point Fact,
		) {
			covers := a.Have(
				"the domains of the charts of 𝒜 cover the space",
				"⋃image(fst, 𝒜) = ⋃T",
				By(atlas, AtlasDef.At(n, T, 𝒜)))
			a.Show(
				"so a chart of 𝒜 holds x, and it is compatible",
				BySets(covers, point, atlas, AtlasMemberCompatible))
		}),
})}

var CompatibleTransition = compatibleTransitionThm{family.Add(registry.ProofEntry{
	Name: "CompatibleTransition",
	Key:  "prop_7b755040f834cbc2",
	Reading: "The covering condition is essential: compatibility with an " +
		"empty, noncovering chart family would impose no smoothness. No " +
		"Hausdorff or countability assumption is needed for this local argument.",
	Deps: []registry.EntryLike{
		CompatibleChartDef,
		AtlasDef,
		continuous.HomeomorphismInverse,
		functions.InverseOnLeft,
		functions.InverseOnRight,
		vec_smooth.SmoothMapCompose,
		vec_smooth.SmoothLocal,
		vec_smooth.ContinuouslyDifferentiableCongruence,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀c d:prod(set(A), A → num → real).",
		Hypotheses: []string{
			"smooth_atlas⟨n⟩(T, 𝒜)",
			"compatible_chart⟨n⟩(T, 𝒜, c)",
			"compatible_chart⟨n⟩(T, 𝒜, d)",
		},
		Conclusion: "«overlap»(c, d) ∈ euclidean_topology(n) ∧ " +
			"«overlap»(d, c) ∈ euclidean_topology(n) ∧ " +
			"vec_diffeomorphic_map⟨n⟩(«overlap»(c, d), «overlap»(d, c), «transition»(c, d))",
	},
		"At each overlap point choose an atlas chart containing the corresponding manifold point. On "+
			"the resulting open triple overlap, the transition factors through two smooth transitions; "+
			"local smoothness and agreement on open sets glue these expressions. Interchanging c and d "+
			"gives a smooth inverse, with the inverse identities supplied by inverse_on on the chart images."),
})}

// CompatibleChartDiffeomorphism — a compatible chart of a manifold is a
// diffeomorphism of its domain, an open submanifold, onto its image, an open
// subset of ℝⁿ with the identity chart.
var CompatibleChartDiffeomorphism = compatibleChartDiffeomorphismThm{family.Add(registry.ProofEntry{
	Name: "CompatibleChartDiffeomorphism",
	Key:  "prop_ecb90a195231748d",
	Deps: []registry.EntryLike{
		DiffeomorphismDef,
		ChartDef,
		OpenSubmanifold,
		OpenCompatibleChart,
		EuclideanManifold,
		CompatibleTransition,
		SmoothMapCompatibleCharts,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{
			"smooth_manifold⟨n⟩(T, 𝒜)",
			"compatible_chart⟨n⟩(T, 𝒜, c)",
		},
		Conclusion: "smooth_manifold_diffeomorphism⟨n⟩(subtopology(T, fst(c)), " +
			"    open_submanifold_atlas⟨n⟩(T, 𝒜, fst(c)), " +
			"    subtopology(euclidean_topology(n), image(snd(c), fst(c))), " +
			"    euclidean_atlas(image(snd(c), fst(c))), " +
			"    snd(c))",
	}, "Both sides are manifolds: the domain is open (ChartDef), so OpenSubmanifold, and its image "+
		"is open in ℝⁿ, so EuclideanManifold. The chart is a homeomorphism of the two (ChartDef), and "+
		"inverse_on of the domain is its inverse there. Test smoothness in compatible charts "+
		"(SmoothMapCompatibleCharts): a chart of the submanifold is a chart compatible with 𝒜 inside the "+
		"domain (OpenCompatibleChart), so the chart read in it is a transition between charts compatible "+
		"with 𝒜, smooth by CompatibleTransition, followed by a chart compatible with the identity chart, "+
		"smooth by that compatibility; the inverse is read the same way in the other order."),
	Reading: "The domain fst(c) is open, so the source is the open submanifold on " +
		"it; the image is open in ℝⁿ and carries the identity chart alone. The predicate " +
		"reads the inverse as inverse_on(fst(c), snd(c)), the union of the subtopology " +
		"being fst(c). This is what moves a statement about an open subset of ℝⁿ, such " +
		"as a convex set's smooth contraction, into a coordinate ball of the manifold.",
})}

var CompatibleAtlas = compatibleAtlasThm{family.Add(registry.ProofEntry{
	Name: "CompatibleAtlas",
	Key:  "prop_2f4b435695525063",
	Deps: []registry.EntryLike{AtlasMemberCompatible, CompatibleTransition, AtlasDef},
	Build: family.Card(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)).",
		Hypotheses: []string{"smooth_atlas⟨n⟩(T, 𝒜)"},
		Conclusion: "smooth_atlas⟨n⟩(T, «compatible atlas»)",
	},
		"Every original chart lies in the compatible family, so it still "+
			"covers the space. CompatibleTransition supplies smooth transitions "+
			"for every pair in that family; each member is a chart by definition."),
})}

var CompatibleAtlasInvariant = compatibleAtlasInvariantThm{family.Add(registry.ProofEntry{
	Name: "CompatibleAtlasInvariant",
	Key:  "prop_da1bd0fc193c4598",
	Deps: []registry.EntryLike{AtlasMemberCompatible, CompatibleTransition, CompatibleChartDef},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"smooth_atlas⟨n⟩(T, 𝒜)"},
		Conclusion: "compatible_chart⟨n⟩(T, «compatible atlas», c) ⇔ compatible_chart⟨n⟩(T, 𝒜, c)",
	},
		"Compatibility with all compatible charts implies compatibility with the "+
			"original subfamily. Conversely, CompatibleTransition gives both smooth "+
			"transition directions between any two charts compatible with the original atlas."),
})}

var AtlasSubcover = atlasSubcoverThm{family.Add(registry.ProofEntry{
	Name: "AtlasSubcover",
	Key:  "prop_78461a9024f648a4",
	Deps: []registry.EntryLike{AtlasDef, CompatibleTransition, AtlasMemberCompatible},
	Build: family.Card(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜 ℬ:set(prod(set(A), A → num → real)).",
		Hypotheses: []string{"smooth_atlas⟨n⟩(T, 𝒜)", "ℬ ⊆ 𝒜", "⋃image(fst, ℬ) = ⋃T"},
		Conclusion: "smooth_atlas⟨n⟩(T, ℬ) ∧ " +
			"{c:prod(set(A), A → num → real) | compatible_chart⟨n⟩(T, ℬ, c)} = «compatible atlas»",
	},
		"The subcover inherits charts and transitions, so it is an atlas. Every original "+
			"chart is compatible with this subatlas; applying CompatibleTransition relative to "+
			"the subatlas shows that any chart compatible with it is compatible with the original "+
			"atlas. The reverse inclusion follows by restriction of the compatibility tests."),
})}

// CountableAtlasDomains — countably many atlas domains cover the
// carrier of a manifold: the atlas domains are an open cover, and a
// second countable space is Lindelöf.
var CountableAtlasDomains = countableAtlasDomainsThm{family.Add(registry.ProofEntry{
	Name: "CountableAtlasDomains",
	Key:  "prop_ea30963f13b0a9ee",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)).",
		Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)"},
		Conclusion: "∃D:set(set(A)). D ⊆ image(fst, 𝒜) ∧ countable(D) ∧ ⋃T ⊆ ⋃D",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
			manifold Fact,
		) {
			properties := a.Conjuncts(
				a.Unfolded(manifold, ManifoldDef),
				"The space carries a topology",
				"The space is Hausdorff",
				"The space is second countable",
				"The space carries the given smooth atlas")
			atlas := a.Unfolded(properties[3], AtlasDef)
			coversSpace := a.Have(
				"The atlas domains cover the space",
				"⋃image(fst, 𝒜) = ⋃T",
				By(atlas))
			lindelof := a.Have(
				"The second countable space is Lindelöf",
				"lindelof_space(T)",
				By(properties[2], countability.SecondCountableImpLindelof))
			domainsOpen := a.Have(
				"Every atlas domain is open",
				"image(fst, 𝒜) ⊆ T",
				Simp(Fwd(set_basic.SubsetDef)),
				Derive(func(b *Argument) {
					b.FixAs[Set[A]]("U")
					domain := b.Assume()
					c, chartDomain := b.ObtainAs[Prod[Set[A], Fun2[A, Nat, Real]]](
						"The domain comes from an atlas chart",
						"∃c:prod(set(A), A → num → real). U = fst(c) ∧ c ∈ 𝒜",
						By(domain, set_basic.InImage),
						Named("c"))
					chart := b.Have(
						"The atlas member is a chart",
						"manifold_chart⟨n⟩(T, c)",
						By(chartDomain, atlas))
					b.Show(
						"The chart domain is open",
						By(Normalized, chartDomain, chart, ChartDef.At(n, T, c)))
				}))
			subcover := a.Unfolded(lindelof, countability.LindelofSpaceDef)
			domains := a.TermAs[Set[Set[A]]]("image(fst, 𝒜)")
			a.Show(
				"A countable subfamily of the open cover by atlas domains covers the space",
				By(subcover.At(domains), coversSpace, domainsOpen, set_order.SubsetRefl))
		}),
})}

var CountableAtlas = countableAtlasThm{family.Add(registry.ProofEntry{
	Name: "CountableAtlas",
	Key:  "prop_eb6d8c3c85c0f3d",
	Reading: "Countability is of the selected charts, not just of their domains. " +
		"Choice selects one original chart above each domain in a countable subcover; " +
		"duplicate domains cause no problem. The empty carrier admits the empty subatlas.",
	Deps: []registry.EntryLike{ManifoldDef, CountableAtlasDomains, AtlasSubcover},
	Build: family.Card(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)).",
		Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)"},
		Conclusion: "∃ℬ:set(prod(set(A), A → num → real)). " +
			"    ℬ ⊆ 𝒜 ∧ " +
			"    countable(ℬ) ∧ " +
			"    smooth_atlas⟨n⟩(T, ℬ) ∧ " +
			"    {c:prod(set(A), A → num → real) | compatible_chart⟨n⟩(T, ℬ, c)} = «compatible atlas»",
	},
		"CountableAtlasDomains selects countably many atlas domains covering "+
			"the carrier. Choose one original chart for each selected domain, then "+
			"apply AtlasSubcover to retain precisely the same compatible charts."),
})}
