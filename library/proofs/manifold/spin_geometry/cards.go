package spin_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/clifford_spin"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/manifold/embedding_normal"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/manifold/tangent"
	"github.com/euc-ai/xugo/library/registry"
)

var SpinorBundleExists = spinorBundleExistsThm{family.Add(registry.ProofEntry{
	Name: "SpinorBundleExists",
	Key:  "prop_135ea4c2108f2f54",
	Deps: []registry.EntryLike{
		SpinAtlasDef,
		spinorRealizationDef,
		SpinStructureOpsData.Inj,
		clifford_spin.RepresentationProduct,
		clifford_spin.SpinRepresentationUnitary,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀σ:spin_structure_ops(A).",
		Hypotheses: []string{"spin_atlas(M, σ)"},
		Conclusion: "∃S:projection_bundle_ops(A). ∃W:(num → A → num → num → complex). " +
			"    spinor_realization(M, " +
			"        mk_spin_structure(σ.half_dim, " +
			"            σ.ambient_dim, " +
			"            σ.embedding, " +
			"            σ.count, " +
			"            σ.cover, " +
			"            σ.frame, " +
			"            σ.transition, " +
			"            S, " +
			"            W, " +
			"            σ.connection))",
	},
		"Glue the finite-dimensional unitary spin representation using the lifted "+
			"cocycle. A finite subordinate partition of unity embeds the associated Hermitian "+
			"bundle in a finite trivial bundle and produces its smooth orthogonal projection."),
})}

var GradedSpinorBundles = gradedSpinorBundlesThm{family.Add(registry.ProofEntry{
	Name: "GradedSpinorBundles",
	Key:  "prop_3fd8ee631dc75c54",
	Deps: []registry.EntryLike{
		spinorRealizationDef,
		ParityDef,
		clifford_spin.SpinRepresentationUnitary,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀σ:spin_structure_ops(A).",
		Hypotheses: []string{"spinor_realization(M, σ)"},
		Conclusion: "(∀e:num. smooth_projection_bundle(M, spinor_parity(M, σ, e))) ∧ " +
			"projection_isomorphic(M.topology, " +
			"    σ.bundle, " +
			"    projection_sum(spinor_parity(M, σ, 0), spinor_parity(M, σ, 1)))",
	},
		"The Spin representation preserves exterior parity, so the local "+
			"orthogonal parity projections agree on overlaps and descend smoothly."),
})}

var SpinConnectionExists = spinConnectionExistsThm{family.Add(registry.ProofEntry{
	Name: "SpinConnectionExists",
	Key:  "prop_5e898edd8bcf7ea0",
	Deps: []registry.EntryLike{
		spinorRealizationDef,
		SpinConnectionDef,
		SpinStructureOpsData.Inj,
		clifford_spin.RepresentationProduct,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀σ:spin_structure_ops(A).",
		Hypotheses: []string{"spinor_realization(M, σ)"},
		Conclusion: "∃Γ:(num → " +
			"        num → " +
			"        prod(set(A), A → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        complex). " +
			"    spinor_connection(M, " +
			"        mk_spin_structure(σ.half_dim, " +
			"            σ.ambient_dim, " +
			"            σ.embedding, " +
			"            σ.count, " +
			"            σ.cover, " +
			"            σ.frame, " +
			"            σ.transition, " +
			"            σ.bundle, " +
			"            σ.spinor_frame, " +
			"            Γ))",
	},
		"Differentiate the lifted transition identity. The differential of the spin representation "+
			"sends a skew matrix omega to minus one quarter sum omega_ab c_a c_b. Consequently the "+
			"displayed local connection forms transform correctly and define a projected global connection."),
})}

var FrameVector = frameVectorThm{family.Add(registry.ProofEntry{
	Name: "FrameVector",
	Key:  "prop_1cd9685d50762005",
	Deps: []registry.EntryLike{
		SpinAtlasDef,
		FrameVectorDef,
		embedding_normal.NormalProjectionSpec,
		embedding_normal.NormalBundleDef,
		embedding_normal.ComplexTangentDef,
		tangent.EuclideanDifferentialLinear,
		tangent.TangentModule,
		module_dimension.AnnihilatorDimension,
		module_dimension.AnnihilatorSubspace,
		module_dimension.SubmoduleDimEq,
		smooth_manifold.EmbeddingDef,
		smooth_manifold.ImmersionDef,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀σ:spin_structure_ops(A). ∀i j:num. ∀x:A.",
		Hypotheses: []string{"spin_atlas(M, σ)", "i < σ.count", "j < 2 * σ.half_dim", "x ∈ σ.cover(i)"},
		Conclusion: "tangent_vector_on(M, x, spin_frame_vector(M, σ, i, x, j)) ∧ " +
			"manifold_euclidean_differential(M, " +
			"    σ.ambient_dim, " +
			"    σ.embedding, " +
			"    x, " +
			"    spin_frame_vector(M, σ, i, x, j)) = " +
			"(λa:num. σ.frame(i, x, a, j))",
	},
		"The ε in FrameVectorDef needs only some tangent vector with differential w, the j-th "+
			"column of σ.frame(i, x); injectivity is not used. The frame laws give FᵀF = I and FFᵀ "+
			"= I − R(x) for the normal projection R, so Rw = 0, and NormalProjectionSpec makes R "+
			"symmetric with image the annihilator of the differential's image V; hence w lies in "+
			"the double annihilator of V. V is a subspace (tangent.EuclideanDifferentialLinear), so "+
			"its double annihilator is V by dimension count (AnnihilatorDimension, SubmoduleDimEq)."),
})}
