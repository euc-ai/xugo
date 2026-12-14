// Smooth coordinate changes preserve chartwise nullity, including the zero-dimensional convention.

package manifold_critical_point

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_null"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var NullEmpty = nullEmptyThm{family.Add(registry.ProofEntry{
	Name: "NullEmpty",
	Key:  "prop_177d2349670cec05",
	Deps: []registry.EntryLike{NullSetDef, vec_null.NullEmpty},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A).",
		Conclusion: "manifold_null_set(M, ∅)",
	},
		"Every chart image of the empty set is empty. Apply NullEmpty "+
			"in Euclidean coordinates and the carrier clause of NullSetDef."),
})}

var NullSubset = nullSubsetThm{family.Add(registry.ProofEntry{
	Name: "NullSubset",
	Key:  "prop_c733e29b24695259",
	Deps: []registry.EntryLike{NullSetDef, vec_null.NullSubset},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀K L:set(A).",
		Hypotheses: []string{
			"K ⊆ L",
			"manifold_null_set(M, L)",
		},
		Conclusion: "manifold_null_set(M, K)",
	},
		"The carrier inclusion and each chart-image inclusion follow from K being "+
			"a subset of L. Apply Euclidean NullSubset in every compatible chart."),
})}

var NullCountableUnion = nullCountableUnionThm{family.Add(registry.ProofEntry{
	Name: "NullCountableUnion",
	Key:  "prop_ae31e693e706d894",
	Reading: "Countability is of the family of sets; no countability of " +
		"individual members is required. The empty family gives the empty null set.",
	Deps: []registry.EntryLike{NullSetDef, vec_null.NullCountableUnion},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀𝒦:set(set(A)).",
		Hypotheses: []string{
			"countable(𝒦)",
			"∀K:set(A). K ∈ 𝒦 ⇒ manifold_null_set(M, K)",
		},
		Conclusion: "manifold_null_set(M, ⋃𝒦)",
	},
		"Intersect with a chart domain and take its image to commute these operations with the union. "+
			"The resulting family of coordinate sets is countable, so Euclidean NullCountableUnion applies."),
})}

var NullAtlasCriterion = nullAtlasCriterionThm{family.Add(registry.ProofEntry{
	Name: "NullAtlasCriterion",
	Key:  "prop_f02c6381a0641090",
	Reading: "The original atlas may be uncountable. Second countability selects a " +
		"countable covering subatlas before the union argument; the all-compatible-chart " +
		"definition cannot be replaced by an arbitrary uncountable union argument.",
	Deps: []registry.EntryLike{
		NullSetDef,
		smooth_manifold.AtlasMemberCompatible,
		smooth_manifold.CountableAtlas,
		smooth_manifold.CompatibleTransition,
		vec_smooth.ContinuouslyDifferentiableLocallyLipschitz,
		vec_null.LocallyLipschitzPreservesNull,
		vec_null.NullSubset,
		vec_null.NullCountableUnion,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀K:set(A).",
		Conclusion: "manifold_null_set(M, K) ⇔ " +
			"K ⊆ ⋃M.topology ∧ " +
			"(∀c:prod(set(A), A → num → real). c ∈ M.atlas ⇒ vec_null_set⟨M.dim⟩(image(snd(c), K ∩ fst(c))))",
	},
		"The forward implication uses AtlasMemberCompatible. Choose a countable subatlas for the "+
			"converse; each part of a compatible chart image is the image of a null coordinate subset "+
			"under a smooth transition, hence null by ContinuouslyDifferentiableLocallyLipschitz and "+
			"LocallyLipschitzPreservesNull. Assemble the countably many parts by NullCountableUnion."),
})}

var NullAtlasInvariant = nullAtlasInvariantThm{family.Add(registry.ProofEntry{
	Name: "NullAtlasInvariant",
	Key:  "prop_83dbea6f0ee08b5b",
	Reading: "The second family must itself be a covering smooth atlas. An empty " +
		"noncovering family would not determine the same null sets on a nonempty carrier.",
	Deps: []registry.EntryLike{
		NullAtlasCriterion,
		smooth_manifold.CompatibleTransition,
		smooth_manifold.CompatibleChartDef,
		vec_smooth.SmoothLocal,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀ℬ:set(prod(set(A), A → num → real)). ∀K:set(A).",
		Hypotheses: []string{
			"smooth_manifold_on(mk_manifold(M.dim, M.topology, ℬ))",
			"∀c:prod(set(A), A → num → real). c ∈ ℬ ⇒ compatible_chart(M, c)",
		},
		Conclusion: "manifold_null_set(M, K) ⇔ manifold_null_set(mk_manifold(M.dim, M.topology, ℬ), K)",
	},
		"The positive direction tests the covering atlas ℬ by NullAtlasCriterion. Compatibility "+
			"with the covering family ℬ implies compatibility with M.atlas by locally factoring "+
			"transitions through its charts; the reverse implication then uses the same criterion."),
})}

var NullOpenRestrict = nullOpenRestrictThm{family.Add(registry.ProofEntry{
	Name: "NullOpenRestrict",
	Key:  "prop_9a3ba2797cfe5b93",
	Reading: "K must lie inside the open U. The atlas is the ambient compatible " +
		"atlas restricted to U; no independent smooth structure is substituted.",
	Deps: []registry.EntryLike{
		NullSetDef,
		smooth_manifold.OpenSubmanifold,
		smooth_manifold.OpenCompatibleChart,
		smooth_manifold.ChartRestrict,
		vec_null.NullSubset,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀U K:set(A).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"K ⊆ U",
		},
		Conclusion: "manifold_null_set(open_submanifold(M, U), K) ⇔ manifold_null_set(M, K)",
	},
		"OpenCompatibleChart identifies the submanifold charts with ambient "+
			"compatible charts lying in U. Restrict any ambient chart to its intersection "+
			"with U; its image of K is unchanged there, giving both implications."),
})}

var NullEuclidean = nullEuclideanThm{family.Add(registry.ProofEntry{
	Name: "NullEuclidean",
	Key:  "prop_da5e809d37c0a290",
	Deps: []registry.EntryLike{
		NullAtlasCriterion,
		smooth_manifold.EuclideanOpenManifold,
		smooth_manifold.EuclideanAtlasDef,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀U K:set(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"K ⊆ U",
		},
		Conclusion: "manifold_null_set(euclidean_open_manifold(n, U), K) ⇔ vec_null_set⟨n⟩(K)",
	},
		"Apply NullAtlasCriterion to the single identity chart of the "+
			"Euclidean open U. Its image of K is K by the given inclusion."),
})}

var NullZeroDimension = nullZeroDimensionThm{family.Add(registry.ProofEntry{
	Name: "NullZeroDimension",
	Key:  "prop_ffdb76c5d2974f5f",
	Reading: "The zero-dimensional convention does not declare isolated " +
		"points null. This conclusion also includes the empty manifold.",
	Deps: []registry.EntryLike{
		NullSetDef,
		NullEmpty,
		smooth_manifold.AtlasDef,
		vec_null.NullZeroDimension,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀K:set(A).",
		Hypotheses: []string{"M.dim = 0"},
		Conclusion: "manifold_null_set(M, K) ⇔ K = ∅",
	},
		"Euclidean NullZeroDimension makes the image of K in each chart "+
			"empty. The chart domains cover the carrier and NullSetDef excludes "+
			"exterior points, so K is empty; NullEmpty proves the converse."),
})}

var NullOpenIffEmpty = nullOpenIffEmptyThm{family.Add(registry.ProofEntry{
	Name: "NullOpenIffEmpty",
	Key:  "prop_fc1ce82cdcc3ff5c",
	Reading: "This holds in dimension zero as well as positive " +
		"dimension, using the explicit zero-dimensional null convention.",
	Deps: []registry.EntryLike{
		NullSetDef,
		NullEmpty,
		NullZeroDimension,
		smooth_manifold.ChartRestrict,
		vec_null.OpenNonemptyNotNull,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀U:set(A).",
		Hypotheses: []string{"U ∈ M.topology"},
		Conclusion: "manifold_null_set(M, U) ⇔ U = ∅",
	},
		"For a nonempty open U choose a chart through one of its points. Its image of U intersected "+
			"with the chart domain is a nonempty Euclidean open set, contradicting OpenNonemptyNotNull "+
			"when M.dim is positive; NullZeroDimension handles M.dim zero. NullEmpty supplies the converse."),
})}

var NullDiffeomorphism = nullDiffeomorphismThm{family.Add(registry.ProofEntry{
	Name: "NullDiffeomorphism",
	Key:  "prop_ebdf94990a2ac69e",
	Reading: "The source and target dimensions agree and f has a smooth inverse. No " +
		"orientation or compactness is required; no assertion is made for arbitrary " +
		"dimension-changing smooth maps. The carrier restriction on K is needed to recover " +
		"it through the carrier inverse; chart tests cannot control exterior points.",
	Deps: []registry.EntryLike{
		NullAtlasCriterion,
		smooth_manifold.CountableAtlas,
		smooth_manifold.DiffeomorphismDef,
		smooth_manifold.DiffeomorphismInverse,
		smooth_manifold.SmoothMapCompatibleCharts,
		vec_smooth.ContinuouslyDifferentiableLocallyLipschitz,
		vec_null.LocallyLipschitzPreservesNull,
		vec_null.NullSubset,
		vec_null.NullCountableUnion,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B). ∀K:set(A).",
		Hypotheses: []string{
			"smooth_manifold_diffeomorphism(M, N, f)",
			"K ⊆ ⋃M.topology",
		},
		Conclusion: "manifold_null_set(N, image(f, K)) ⇔ manifold_null_set(M, K)",
	},
		"Choose countable source charts and work inside each target-chart preimage. Coordinate "+
			"expressions are smooth maps of equal dimensions and preserve null subsets by local "+
			"Lipschitzness. Use the carrier inverse and DiffeomorphismInverse for the reverse implication."),
})}
