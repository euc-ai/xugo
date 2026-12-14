// Compactness supplies a finite smooth good cover for homogeneous bases,
// the Künneth comparison, and self-product external-product spanning.

package de_rham_kunneth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_cover"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_product"
	"github.com/euc-ai/xugo/library/proofs/manifold/good_cover"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/registry"
)

var CompactManifoldHomogeneousBasis = compactManifoldHomogeneousBasisThm{family.Add(registry.ProofEntry{
	Name: "CompactManifoldHomogeneousBasis",
	Key:  "prop_365e9483f5b9e361",
	Deps: []registry.EntryLike{de_rham_cover.CompactManifoldFiniteCohomology, HomogeneousBasisExists},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A).",
		Hypotheses: []string{
			"compact_in(M.topology, ⋃M.topology)",
		},
		Conclusion: "∃E:set(prod(num, " +
			"            set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real))). " +
			"    de_rham_homogeneous_basis(M, E)",
	},
		"Apply CompactManifoldFiniteCohomology in every degree and then HomogeneousBasisExists. "+
			"The vanishing above the manifold dimension makes the degree-tagged union finite."),
})}

var CompactManifoldKunnethComparison = compactManifoldKunnethComparisonThm{family.Add(registry.ProofEntry{
	Name: "CompactManifoldKunnethComparison",
	Key:  "prop_851cc25fc5c118b5",
	Reading: "Only the first factor is assumed compact. The second factor can be any smooth " +
		"manifold with the supplied finite homogeneous cohomology basis, including the empty one.",
	Deps: []registry.EntryLike{
		good_cover.CountableSmoothGoodCover,
		GoodCoverKunneth,
		KunnethNaturality,
		smooth_manifold.OpenSubmanifold,
		smooth_manifold.WholeOpenSubmanifoldAtlas,
		smooth_manifold.CompatibleAtlasInvariant,
		smooth_manifold.SmoothMapIdentity,
		de_rham.Complex,
		de_rham.PullbackCochain,
		cochain_complex.CohomologyMapIdentity,
		cochain_complex.CohomologyMapCompose,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀N:smooth_manifold_on(B). " +
			"∀k:num. " +
			"∀E:set(prod(num, set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real))).",
		Hypotheses: []string{
			"compact_in(M.topology, ⋃M.topology)",
			"de_rham_homogeneous_basis(N, E)",
		},
		Conclusion: "module_isomorphism(real_ring, " +
			"    de_rham_kunneth_module(M, k, E), " +
			"    de_rham_cohomology_module(product_manifold(M, N), k), " +
			"    de_rham_kunneth_map(M, N, k, E))",
	},
		"CountableSmoothGoodCover for the trivial cover {⋃M.topology} extracts a finite smooth "+
			"good cover 𝒮 of ⋃M.topology, and GoodCoverKunneth gives the comparison isomorphism on "+
			"open_submanifold(M, ⋃M.topology). Because open_submanifold(M, ⋃M.topology) has the "+
			"same topology and compatible charts as M (WholeOpenSubmanifoldAtlas, "+
			"CompatibleAtlasInvariant), its de Rham complex and product with N coincide with those "+
			"of M via smooth identity maps and KunnethNaturality."),
})}

var CompactManifoldKunneth = compactManifoldKunnethThm{family.Add(registry.ProofEntry{
	Name: "CompactManifoldKunneth",
	Key:  "prop_c4ac860ed85c956f",
	Reading: "The span denotes finite linear combinations, so this is the finite-product " +
		"expansion of every self-product class. Both factor degrees are explicit nonnegative " +
		"numbers summing to k. No orientation, connectedness or supplied embedding is required. A " +
		"spanning product is the class of a wedge of projection pullbacks of closed " +
		"representatives of its factors, by ExternalProductClass and CohomologyClassRepresentative.",
	Deps: []registry.EntryLike{
		CompactManifoldHomogeneousBasis,
		CompactManifoldKunnethComparison,
		KunnethMapDef,
		de_rham_product.ExternalProductBilinear,
		submodule.SpanSubmodule,
		submodule.SubmoduleModuleSum,
		linear_independence.SpanCombinations,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀k:num.",
		Hypotheses: []string{
			"compact_in(M.topology, ⋃M.topology)",
		},
		Conclusion: "de_rham_cohomology_module(product_manifold(M, M), k).carrier = " +
			"module_span(real_ring, " +
			"    de_rham_cohomology_module(product_manifold(M, M), k), " +
			"    {z:set(prod(set(prod(A, A)), prod(A, A) → num → real) → " +
			"            (num → real) → " +
			"            (num → num → real) → " +
			"            real) | " +
			"        ∃p q:num. " +
			"        ∃s t:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"            p + q = k ∧ " +
			"            s ∈ de_rham_cohomology_module(M, p).carrier ∧ " +
			"            t ∈ de_rham_cohomology_module(M, q).carrier ∧ " +
			"            z = de_rham_external_product(M, M, p, q, s, t)})",
	},
		"CompactManifoldHomogeneousBasis supplies a finite homogeneous basis E of M. Surjectivity "+
			"of CompactManifoldKunnethComparison writes each self-product class as a finite sum of "+
			"external products, hence in the indicated span. Conversely, ExternalProductBilinear puts "+
			"every generator in the target carrier, which is a submodule and contains its span."),
})}
