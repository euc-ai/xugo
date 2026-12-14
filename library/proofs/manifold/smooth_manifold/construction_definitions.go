// Canonical manifold records on Euclidean spaces, Euclidean open sets,
// open submanifolds and products. Product coordinates concatenate two
// finite blocks.

package smooth_manifold

import "github.com/euc-ai/xugo/library/registry"

// EuclideanAtlasDef — the single identity chart on an open set.
var EuclideanAtlasDef = euclideanAtlasDefThm{family.Define(registry.DefEntry{
	Name:      "EuclideanAtlasDef",
	Key:       "prop_370378167849ab42",
	Const:     "euclidean_atlas",
	Type:      "set(num → real) → set(prod(set(num → real), (num → real) → num → real))",
	Equations: []string{"∀U:set(num → real). euclidean_atlas(U) = {(U, identity_map)}"},
})}

// EuclideanManifoldDef — R^n with its Euclidean topology and identity chart.
var EuclideanManifoldDef = euclideanManifoldDefThm{family.Define(registry.DefEntry{
	Name:  "EuclideanManifoldDef",
	Key:   "prop_c434b6630edbc460",
	Const: "euclidean_manifold",
	Type:  "num → manifold_ops(num → real)",
	Deps:  []registry.EntryLike{EuclideanAtlasDef, ManifoldOpsData.Inj},
	Equations: []string{
		"∀n:num. " +
			"    euclidean_manifold(n) = " +
			"    mk_manifold(n, euclidean_topology(n), euclidean_atlas({x:(num → real) | vec⟨n⟩(&0, x)}))",
	},
})}

// EuclideanOpenManifoldDef — an open subset U of R^n with the identity chart.
var EuclideanOpenManifoldDef = euclideanOpenManifoldDefThm{family.Define(registry.DefEntry{
	Name:  "EuclideanOpenManifoldDef",
	Key:   "prop_270e36e40914ac22",
	Const: "euclidean_open_manifold",
	Type:  "num → set(num → real) → manifold_ops(num → real)",
	Deps:  []registry.EntryLike{EuclideanAtlasDef, ManifoldOpsData.Inj},
	Equations: []string{
		"∀n:num. ∀U:set(num → real). " +
			"    euclidean_open_manifold(n, U) = " +
			"    mk_manifold(n, subtopology(euclidean_topology(n), U), euclidean_atlas(U))",
	},
})}

// OpenSubmanifoldDef — the open submanifold on U carrying all compatible
// charts whose domains lie in U.
var OpenSubmanifoldDef = openSubmanifoldDefThm{family.Define(registry.DefEntry{
	Name:  "OpenSubmanifoldDef",
	Key:   "prop_b07677fac65506b0",
	Const: "open_submanifold",
	Type:  "manifold_ops(A) → set(A) → manifold_ops(A)",
	Deps: []registry.EntryLike{
		CompatibleChartDef,
		ManifoldOpsData.Fields[0],
		ManifoldOpsData.Fields[1],
	},
	Equations: []string{
		"∀M:manifold_ops(A). ∀U:set(A). " +
			"    open_submanifold(M, U) = " +
			"    mk_manifold(M.dim, " +
			"        subtopology(M.topology, U), " +
			"        {c:prod(set(A), A → num → real) | compatible_chart(M, c) ∧ fst(c) ⊆ U})",
	},
})}

// ProductManifoldDef — the product manifold, carrying the products of an atlas
// chart of M and an atlas chart of N: the first block of a point's coordinates
// holds the M-chart's coordinates, the second block the N-chart's, and the
// rest are 0.
var ProductManifoldDef = productManifoldDefThm{family.Define(registry.DefEntry{
	Name:  "ProductManifoldDef",
	Key:   "prop_6ace41dcadded812",
	Const: "product_manifold",
	Type:  "manifold_ops(A) → manifold_ops(B) → manifold_ops(prod(A, B))",
	Reading: "The product dimension is M.dim + N.dim. A product chart's first block of coordinates " +
		"is the M-chart's and its second block the N-chart's, the shifted index i - M.dim read only " +
		"there; its coordinates from M.dim + N.dim on are 0. Either factor dimension may be zero.",
	Deps: []registry.EntryLike{
		ManifoldOpsData.Fields[0],
		ManifoldOpsData.Fields[1],
		ManifoldOpsData.Fields[2],
	},
	Equations: []string{
		"∀M:manifold_ops(A). ∀N:manifold_ops(B). " +
			"    product_manifold(M, N) = " +
			"    mk_manifold(M.dim + N.dim, " +
			"        product_topology(M.topology, N.topology), " +
			"        {e:prod(set(prod(A, B)), prod(A, B) → num → real) | " +
			"            ∃c:prod(set(A), A → num → real). ∃d:prod(set(B), B → num → real). " +
			"                c ∈ M.atlas ∧ d ∈ N.atlas ∧ e = «product chart»(M, N, c, d)})",
	},
})}
