// Coordinate immersion tests are independent of the atlas and compose locally.

package smooth_manifold

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/vector/basis"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var ImmersionAtlasCriterion = immersionAtlasCriterionThm{family.Add(registry.ProofEntry{
	Name: "ImmersionAtlasCriterion",
	Key:  "prop_a0c7e78bc6831889",
	Reading: "It is enough to test original atlas pairs, but only where " +
		"the source point and its image lie in their respective domains. " +
		"Empty source carriers satisfy the derivative condition vacuously.",
	Deps: []registry.EntryLike{
		ImmersionDef,
		AtlasMemberCompatible,
		CompatibleTransition,
		vec_smooth.JacobianChain,
		vec_smooth.DiffeomorphismJacobianNonzero,
		matrix.MatrixActAssoc,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B).",
		Hypotheses: []string{"smooth_manifold_map(M, N, f)"},
		Conclusion: "smooth_manifold_immersion(M, N, f) ⇔ " +
			"(∀c:prod(set(A), A → num → real). ∀d:prod(set(B), B → num → real). ∀x:A. " +
			"    c ∈ M.atlas ∧ d ∈ N.atlas ∧ x ∈ fst(c) ∧ f(x) ∈ fst(d) ⇒ " +
			"    injective_on({y:num → real | vec⟨M.dim⟩(y)}, " +
			"        matrix_act⟨M.dim⟩( " +
			"            vec_jacobian_matrix⟨M.dim, N.dim⟩(«coordinate map»(c, d, f), snd(c)(x)))))",
	},
		"The forward direction uses AtlasMemberCompatible. For the converse, choose "+
			"original charts through the source point and its image; CompatibleTransition "+
			"and JacobianChain express the desired Jacobian as the tested one composed "+
			"with invertible transition Jacobians, so injectivity is preserved."),
})}

var ImmersionCompose = immersionComposeThm{family.Add(registry.ProofEntry{
	Name: "ImmersionCompose",
	Key:  "prop_5e97c7f30db19176",
	Deps: []registry.EntryLike{
		ImmersionDef,
		SmoothMapCompose,
		CompatibleTransition,
		vec_smooth.JacobianChain,
		matrix.MatrixActAssoc,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀P:manifold_ops(C). ∀f:(A → B). ∀g:(B → C).",
		Hypotheses: []string{
			"smooth_manifold_immersion(M, N, f)",
			"smooth_manifold_immersion(N, P, g)",
		},
		Conclusion: "smooth_manifold_immersion(M, P, g ∘ f)",
	},
		"Choose an intermediate compatible chart through f(x) and shrink to the common "+
			"chart preimages. JacobianChain and MatrixActAssoc express the composite "+
			"differential as two injective linear maps; SmoothMapCompose supplies smoothness."),
})}

var ImmersionLocal = immersionLocalThm{family.Add(registry.ProofEntry{
	Name: "ImmersionLocal",
	Key:  "prop_bcd59a8d5d701a2d",
	Deps: []registry.EntryLike{
		ImmersionDef,
		SmoothMapLocal,
		OpenCompatibleChart,
		ChartRestrict,
		vec_smooth.PartialDerivativeLocal,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀N:smooth_manifold_on(B). ∀f:(A → B).",
		Hypotheses: []string{
			"∀x:A. " +
				"    x ∈ ⋃M.topology ⇒ " +
				"    ∃U:set(A). U ∈ M.topology ∧ x ∈ U ∧ smooth_manifold_immersion(open_submanifold(M, U), N, f)",
		},
		Conclusion: "smooth_manifold_immersion(M, N, f)",
	},
		"SmoothMapLocal gives the global smooth map. Restrict a compatible source "+
			"chart to its intersection with the supplied immersion neighbourhood; "+
			"OpenCompatibleChart identifies it with a chart of that open submanifold, "+
			"and locality of partial derivatives transfers the injective Jacobian back."),
})}

var ImmersionDimensionBound = immersionDimensionBoundThm{family.Add(registry.ProofEntry{
	Name: "ImmersionDimensionBound",
	Key:  "prop_ea26c4fb0cd73b81",
	Reading: "Nonemptiness is essential: an empty n-manifold immerses into an empty " +
		"m-manifold for arbitrary n and m. No target nonemptiness assumption is needed separately.",
	Deps: []registry.EntryLike{
		ImmersionDef,
		basis.StandardBasis,
		basis.IndependentBound,
		matrix.MatrixActLinear,
		vec_smooth.JacobianMatrixDef,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B).",
		Hypotheses: []string{
			"smooth_manifold_immersion(M, N, f)",
			"⋃M.topology ≠ ∅",
		},
		Conclusion: "M.dim ≤ N.dim",
	},
		"Choose a source point and active chart pair. Its Jacobian sends the "+
			"M.dim standard basis vectors to independent normalized N.dim-vectors, "+
			"since it acts injectively; IndependentBound gives M.dim≤N.dim."),
})}

var CompactInjectiveImmersion = compactInjectiveImmersionThm{family.Add(registry.ProofEntry{
	Name: "CompactInjectiveImmersion",
	Key:  "prop_5dd97a3f52324389",
	Reading: "Compactness is used only to recover the topology of the image. This " +
		"statement does not identify arbitrary injective immersions with embeddings.",
	Deps: []registry.EntryLike{
		EmbeddingDef,
		ImmersionDef,
		SmoothManifoldOn,
		continuous.CompactHausdorffEmbedding,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B).",
		Hypotheses: []string{
			"smooth_manifold_immersion(M, N, f)",
			"compact_in(M.topology, ⋃M.topology)",
			"injective_on(⋃M.topology, f)",
		},
		Conclusion: "smooth_manifold_embedding(M, N, f)",
	},
		"The immersion supplies a continuous map and a Hausdorff target. "+
			"CompactHausdorffEmbedding turns its injectivity into a topological "+
			"embedding; EmbeddingDef then combines it with the given immersion."),
})}
