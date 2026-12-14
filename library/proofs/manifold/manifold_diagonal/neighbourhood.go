// A compact embedded manifold has a uniform tangent-disk model of a diagonal neighbourhood.

package manifold_diagonal

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/manifold_embedding"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/manifold/tangent"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var DiagonalMapZeroSection = diagonalMapZeroSectionThm{family.Add(registry.ProofEntry{
	Name: "DiagonalMapZeroSection",
	Key:  "prop_a1c73e5c631a6f39",
	Reading: "An identity of the definitions: only the retraction equation " +
		"at x is read. The Euclidean differential of the zero tangent is the " +
		"zero vector whether or not x lies in the manifold or i is smooth.",
	Deps: []registry.EntryLike{
		diagonalMapDef,
		tangent.EuclideanDifferentialDef,
		tangent.DifferentialDef,
		tangent.ZeroSectionDef,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀N:num. ∀i:(A → num → real). ∀r:((num → real) → A). ∀x:A.",
		Hypotheses: []string{"r(i(x)) = x"},
		Conclusion: "diagonal_neighbourhood_map(M, N, i, r)(tangent_zero_section(x)) = (x, x)",
	},
		"DifferentialDef evaluates a Jacobian on the zero coordinate vector or returns zero "+
			"outright, so the Euclidean differential of the zero tangent is zero. diagonalMapDef "+
			"then reduces the second coordinate to r(i(x)), which is x by the retraction equation."),
})}

var DiagonalMapLocalDiffeomorphism = diagonalMapLocalDiffeomorphismThm{family.Add(registry.ProofEntry{
	Name: "DiagonalMapLocalDiffeomorphism",
	Key:  "prop_e12502d9ec96f8",
	Reading: "No compactness is required for the local assertion. Both tangent and product manifolds " +
		"have dimension 2 * M.dim; the zero-dimensional block matrix is the empty invertible matrix.",
	Deps: []registry.EntryLike{
		diagonalMapDef,
		DiagonalMapZeroSection,
		tangent.EuclideanDifferentialCoordinate,
		tangent.EuclideanDifferentialBundleSmooth,
		tangent.DifferentialCompose,
		tangent.DifferentialIdentity,
		tangent.TangentChartInverse,
		tangent.TangentChartTransition,
		smooth_manifold.ProductCompatibleChart,
		smooth_manifold.DiffeomorphismDef,
		vec_smooth.SmoothInverseFunction,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀i:(A → num → real). " +
			"∀U:set(num → real). " +
			"∀r:((num → real) → A). " +
			"∀x:A.",
		Hypotheses: []string{
			"smooth_manifold_embedding(M, euclidean_manifold(N), i)",
			"U ∈ euclidean_topology(N)",
			"image(i, ⋃M.topology) ⊆ U",
			"smooth_manifold_map(euclidean_open_manifold(N, U), M, r)",
			"∀y:A. y ∈ ⋃M.topology ⇒ r(i(y)) = y",
			"x ∈ ⋃M.topology",
		},
		Conclusion: "∃O:set(prod(A, prod(set(A), A → num → real) → num → real)). ∃V:set(prod(A, A)). " +
			"    O ∈ tangent_manifold(M).topology ∧ " +
			"    V ∈ product_manifold(M, M).topology ∧ " +
			"    tangent_zero_section(x) ∈ O ∧ " +
			"    smooth_manifold_diffeomorphism(open_submanifold(tangent_manifold(M), O), " +
			"        open_submanifold(product_manifold(M, M), V), " +
			"        diagonal_neighbourhood_map(M, N, i, r))",
	},
		"In a lifted source chart and the paired target chart at (x,x), differentiate the diagonal map "+
			"at the zero tangent. The retraction identity gives dr after di equal to the identity, so the "+
			"block derivative is (a,b)↦(a,a+b), hence invertible. SmoothInverseFunction gives the local "+
			"inverse after restricting to ambient steps in U; transport it through the compatible charts."),
})}

var DiagonalNeighbourhood = diagonalNeighbourhoodThm{family.Add(registry.ProofEntry{
	Name: "DiagonalNeighbourhood",
	Key:  "prop_6c8048ca712bb53",
	Reading: "The supplied retraction (U, r) is provided in practice by " +
		"manifold_embedding.CompactTubularRetraction. No ambient time-strip " +
		"clause is needed: the homotopy in DiagonalHomotopy scales fibers " +
		"inside D_δ directly. Empty bases give empty disks and neighbourhoods.",
	Deps: []registry.EntryLike{
		DiagonalMapLocalDiffeomorphism,
		DiagonalMapZeroSection,
		EmbeddedTangentDiskOpen,
		EmbeddedTangentDiskZeroSection,
		CompactZeroSectionDisk,
		manifold_embedding.CompactTubularRetraction,
		tangent.TangentZeroSection,
		smooth_manifold.InjectiveImmersionDiffeomorphism,
		smooth_manifold.ImmersionLocal,
		continuous.ImageCompact,
		continuous.CompactLocallyInjectiveNeighbourhood,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀i:(A → num → real). " +
			"∀U:set(num → real). " +
			"∀r:((num → real) → A).",
		Hypotheses: []string{
			"smooth_manifold_embedding(M, euclidean_manifold(N), i)",
			"U ∈ euclidean_topology(N)",
			"image(i, ⋃M.topology) ⊆ U",
			"smooth_manifold_map(euclidean_open_manifold(N, U), M, r)",
			"∀x:A. x ∈ ⋃M.topology ⇒ r(i(x)) = x",
			"compact_in(M.topology, ⋃M.topology)",
		},
		Conclusion: "∃δ:real. ∃W:set(prod(A, A)). " +
			"    &0 < δ ∧ " +
			"    W ∈ product_manifold(M, M).topology ∧ " +
			"    image((λx:A. (x, x)), ⋃M.topology) ⊆ W ∧ " +
			"    image(diagonal_neighbourhood_map(M, N, i, r), embedded_tangent_disk(M, N, i, δ)) = W ∧ " +
			"    smooth_manifold_diffeomorphism(«disk manifold»(M, N, i, δ), " +
			"        «diagonal target manifold»(M, W), " +
			"        diagonal_neighbourhood_map(M, N, i, r))",
	},
		"DiagonalMapLocalDiffeomorphism shows that Φ = diagonal_neighbourhood_map is a local "+
			"diffeomorphism (hence an immersion and locally injective) at every point of the compact "+
			"zero section K = image(tangent_zero_section, ⋃M.topology), and DiagonalMapZeroSection "+
			"makes Φ injective on K. Restricting to the open preimage O₀ = {(x, v) ∈ TM | i(x) + "+
			"di_x(v) ∈ U}, CompactLocallyInjectiveNeighbourhood gives an open neighbourhood O ⊆ O₀ "+
			"of K on which Φ is injective and a local diffeomorphism, and CompactZeroSectionDisk "+
			"puts InjectiveImmersionDiffeomorphism makes Φ a diffeomorphism from D_δ onto its open "+
			"image W; (U, r) is supplied downstream by manifold_embedding.CompactTubularRetraction."),
})}
