// Euclidean open sets, the empty space, open submanifolds and products
// satisfy the manifold carrier conditions, including dimension zero; the
// open submanifold on the whole space carries every compatible chart, and an
// open submanifold of an open submanifold is one of the manifold.

package smooth_manifold

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/countability"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var EuclideanManifold = euclideanManifoldThm{family.Add(registry.ProofEntry{
	Name: "EuclideanManifold",
	Key:  "prop_dd67c0060d896f69",
	Deps: []registry.EntryLike{
		EuclideanAtlasDef,
		ManifoldDef,
		continuous.HomeomorphismIdentity,
		euclidean_topology.EuclideanTopology,
		euclidean_topology.EuclideanHausdorff,
		euclidean_topology.EuclideanSecondCountable,
		countability.SecondCountableSubtopology,
		topological_space.HausdorffSubtopology,
		vec_smooth.LinearSmoothMap,
	},
	Build: family.Card(Statement{
		Binders:    "∀n:num. ∀U:set(num → real).",
		Hypotheses: []string{"U ∈ euclidean_topology(n)"},
		Conclusion: "smooth_manifold⟨n⟩(subtopology(euclidean_topology(n), U), euclidean_atlas(U))",
	},
		"Use the identity chart on U. Its transition agrees with the identity on U and is "+
			"smooth there; Euclidean Hausdorffness and second countability pass to the subtopology. "+
			"This includes the empty open set and the singleton zero-dimensional Euclidean space."),
})}

var EmptyManifold = emptyManifoldThm{family.Add(registry.ProofEntry{
	Name: "EmptyManifold",
	Key:  "prop_f784427d2ccd6160",
	Deps: []registry.EntryLike{ManifoldDef, AtlasDef, countability.SecondCountableSpaceDef},
	Build: family.Card(
		"∀n:num. smooth_manifold⟨n⟩({∅⟨A:A⟩}, ∅⟨A:prod(set(A), A → num → real)⟩)",
		"The topology containing only the empty set has empty carrier, is Hausdorff and has an empty "+
			"countable base. The empty atlas covers it and all chart and transition conditions are vacuous."),
})}

var OpenSubmanifold = openSubmanifoldThm{family.Add(registry.ProofEntry{
	Name: "OpenSubmanifold",
	Key:  "prop_ef4c68439fdf7d8e",
	Deps: []registry.EntryLike{
		OpenAtlasDef,
		ChartRestrict,
		CompatibleTransition,
		AtlasMemberCompatible,
		countability.SecondCountableSubtopology,
		topological_space.HausdorffSubtopology,
		topological_space.OpenInOpenSubtopology,
		vec_smooth.SmoothSubset,
		vec_smooth.ContinuouslyDifferentiableCongruence,
	},
	Build: family.Card(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀U:set(A).",
		Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)", "U ∈ T"},
		Conclusion: "smooth_manifold⟨n⟩(subtopology(T, U), open_submanifold_atlas⟨n⟩(T, 𝒜, U))",
	},
		"Restrict each original chart to its intersection with U. The restricted inverse "+
			"agrees on its image with the original inverse, so smoothness on these open subsets "+
			"makes the restricted chart compatible. These charts cover U; CompatibleTransition "+
			"gives all transitions, and Hausdorffness and second countability pass to the subspace."),
})}

var OpenCompatibleChart = openCompatibleChartThm{family.Add(registry.ProofEntry{
	Name: "OpenCompatibleChart",
	Key:  "prop_2e2be595cc77797e",
	Reading: "U must be open in T: only then is a submanifold chart domain " +
		"also open in the original space. The formula uses exactly the same chart " +
		"pair and makes no choice of an extension of its coordinate function.",
	Deps: []registry.EntryLike{
		OpenSubmanifold,
		OpenAtlasDef,
		CompatibleTransition,
		ChartRestrict,
		topological_space.OpenInOpenSubtopology,
		vec_smooth.SmoothLocal,
		vec_smooth.ContinuouslyDifferentiableCongruence,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀U:set(A). " +
			"∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)", "U ∈ T"},
		Conclusion: "compatible_chart⟨n⟩(subtopology(T, U), open_submanifold_atlas⟨n⟩(T, 𝒜, U), c) ⇔ " +
			"compatible_chart⟨n⟩(T, 𝒜, c) ∧ fst(c) ⊆ U",
	},
		"A compatible chart of the submanifold has domain in U, and its overlaps with "+
			"original charts can be tested against their restrictions to U. Conversely a chart "+
			"compatible with the original atlas and lying in U is a chart of the subspace and "+
			"has smooth transitions with every member of its atlas by CompatibleTransition."),
})}

// WholeOpenSubmanifoldAtlas — the atlas of the open submanifold on the whole
// space is every compatible chart: a compatible chart has an open domain,
// which lies in the whole space.
var WholeOpenSubmanifoldAtlas = wholeOpenSubmanifoldAtlasThm{family.Add(registry.ProofEntry{
	Name: "WholeOpenSubmanifoldAtlas",
	Key:  "prop_b6e2db2983531698",
	Build: family.Theorem(
		"∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). "+
			"    open_submanifold_atlas⟨n⟩(T, 𝒜, ⋃T) = «compatible atlas»",
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
		) {
			domainsOpen := a.Have(
				"a compatible chart has an open domain",
				"∀c:prod(set(A), A → num → real). compatible_chart⟨n⟩(T, 𝒜, c) ⇒ fst(c) ∈ T",
				By(CompatibleChartDef, ChartDef))
			a.Show(
				"so it lies in the whole space",
				Unfold(OpenAtlasDef),
				BySets(domainsOpen))
		}),
})}

// NestedOpenSubmanifold — for an open V of a smooth manifold and any U ⊆ V,
// the open submanifold U of the open submanifold V is the open submanifold U
// of the manifold: the subspace U of the subspace V is the subspace U, and a
// chart is compatible with V and lies in U exactly when it is compatible with
// the manifold and lies in U.
var NestedOpenSubmanifold = nestedOpenSubmanifoldThm{family.Add(registry.ProofEntry{
	Name: "NestedOpenSubmanifold",
	Key:  "prop_2ccde0137bf69cc0",
	Build: family.Theorem(Statement{
		Binders: "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀U V:set(A).",
		Hypotheses: []string{
			"smooth_manifold⟨n⟩(T, 𝒜)",
			"V ∈ T",
			"U ⊆ V",
		},
		Conclusion: "subtopology(subtopology(T, V), U) = subtopology(T, U) ∧ " +
			"open_submanifold_atlas⟨n⟩(subtopology(T, V), open_submanifold_atlas⟨n⟩(T, 𝒜, V), U) = " +
			"open_submanifold_atlas⟨n⟩(T, 𝒜, U)",
	},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			𝒜 *Expr[Set[Prod[Set[A], Fun2[A, Nat, Real]]]],
			U, V *Expr[Set[A]],
			manifold, vOpen, inside Fact,
		) {
			space := a.Have(
				"the subspace U of the subspace V is the subspace U",
				"subtopology(subtopology(T, V), U) = subtopology(T, U)",
				Simp(Fwd(topological_space.SubtopologySubtopology)),
				By(
					Normalized,
					a.Have(
						"V ∩ U is U",
						"V ∩ U = U",
						BySets(inside))))
			atlas := a.Have(
				"a chart compatible with V that lies in U is a chart compatible with the manifold that lies in U",
				"open_submanifold_atlas⟨n⟩(subtopology(T, V), open_submanifold_atlas⟨n⟩(T, 𝒜, V), U) = "+
					"open_submanifold_atlas⟨n⟩(T, 𝒜, U)",
				Simp(Fwd(OpenAtlasDef), Fwd(set_basic.Extension)),
				Derive(func(b *Argument) {
					c := b.FixAs[Prod[Set[A], Fun2[A, Nat, Real]]]("c")
					compatible := b.Simplified(
						GroupPremises(manifold, vOpen, OpenCompatibleChart.At(n, T, 𝒜, V, c)),
						Fwd(OpenAtlasDef))
					b.Show(
						"compatibility with V is compatibility with the manifold inside V, and U lies in V",
						By(inside, compatible, set_order.SubsetTrans.At(b.TermAs[Set[A]]("fst(c)"), U, V)))
				}))
			a.Show(
				"both",
				By(space, atlas))
		}),
})}

var ProductManifold = productManifoldThm{family.Add(registry.ProofEntry{
	Name: "ProductManifold",
	Key:  "prop_e79967ba29691c68",
	Reading: "Product coordinates have a separate zero guard after " +
		"n+m. No nonempty or positive-dimension hypothesis is needed; " +
		"the product atlas may be empty when a factor has empty carrier.",
	Deps: []registry.EntryLike{
		ProductAtlasDef,
		ManifoldDef,
		product_topology.ProductTopology,
		product_topology.HausdorffProduct,
		product_topology.SecondCountableProduct,
		product_topology.PairedContinuousIff,
		euclidean_topology.ContinuousIffCoordinates,
		vec_smooth.SmoothMapCompose,
		vec_smooth.LinearSmoothMap,
	},
	Build: family.Card(Statement{
		Binders: "∀n m:num. " +
			"∀T:set(set(A)). " +
			"∀𝒜:set(prod(set(A), A → num → real)). " +
			"∀S:set(set(B)). " +
			"∀ℬ:set(prod(set(B), B → num → real)).",
		Hypotheses: []string{"smooth_manifold⟨n⟩(T, 𝒜)", "smooth_manifold⟨m⟩(S, ℬ)"},
		Conclusion: "smooth_manifold⟨n + m⟩(product_topology(T, S), smooth_product_atlas⟨n, m⟩(𝒜, ℬ))",
	},
		"Concatenation and its two padded coordinate projections identify the product of "+
			"Euclidean chart images with an open set in R^(n+m); they are continuous linear maps in "+
			"coordinates. Each product transition is the pair of the factor transitions, so its "+
			"coordinates are smooth compositions with the block projections. Chart pairs cover the "+
			"product, and the existing product theorems supply Hausdorffness and second countability."),
})}
