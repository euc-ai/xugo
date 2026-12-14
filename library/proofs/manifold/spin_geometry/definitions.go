package spin_geometry

import (
	"github.com/euc-ai/xugo/library/registry"
)

var SpinAtlasDef = spinAtlasDefThm{family.Define(registry.DefEntry{
	Name: "SpinAtlasDef",
	Key:  "prop_f77f5cf073c9199c",
	Deps: []registry.EntryLike{
		SpinStructureOpsData.Fields[0],
		SpinStructureOpsData.Fields[1],
		SpinStructureOpsData.Fields[2],
		SpinStructureOpsData.Fields[3],
		SpinStructureOpsData.Fields[4],
		SpinStructureOpsData.Fields[5],
		SpinStructureOpsData.Fields[6],
	},
	Const: "spin_atlas",
	Type:  "manifold_ops(A) → spin_structure_ops(A) → bool",
	Equations: []string{
		"∀M:manifold_ops(A). ∀σ:spin_structure_ops(A). " +
			"    spin_atlas(M, σ) ⇔ " +
			"    oriented_manifold_on(M) ∧ " +
			"    M.dim = 2 * σ.half_dim ∧ " +
			"    smooth_manifold_embedding(M, euclidean_manifold(σ.ambient_dim), σ.embedding) ∧ " +
			"    (∀x:A. x ∈ ⋃M.topology ⇒ ∃i:num. i < σ.count ∧ x ∈ σ.cover(i)) ∧ " +
			"    (∀i:num. " +
			"        i < σ.count ⇒ " +
			"        smooth_projection_frame(M, " +
			"            embedding_complex_tangent(M, σ.ambient_dim, σ.embedding), " +
			"            2 * σ.half_dim, " +
			"            σ.cover(i), " +
			"            λx:A. λa:num. λb:num. complex_of_real(σ.frame(i, x, a, b))) ∧ " +
			"        (∀c:prod(set(A), A → num → real). ∀x:A. " +
			"            positive_manifold_chart(M, c) ∧ x ∈ fst(c) ∩ σ.cover(i) ⇒ " +
			"            &0 < " +
			"            determinant(real_ring, " +
			"                2 * σ.half_dim, " +
			"                λa:num. λb:num. " +
			"                    COND(a < 2 * σ.half_dim ∧ b < 2 * σ.half_dim, " +
			"                        real_sum({h:num | h < σ.ambient_dim}, " +
			"                            λh:num. " +
			"                                σ.frame(i, x, h, a) * " +
			"                                vec_jacobian_matrix⟨2 * σ.half_dim, σ.ambient_dim⟩( " +
			"                                    σ.embedding ∘ inverse_on(fst(c), snd(c)), " +
			"                                    snd(c)(x), " +
			"                                    h, " +
			"                                    b)), " +
			"                        &0)))) ∧ " +
			"    (∀i j:num. " +
			"        i < σ.count ∧ j < σ.count ⇒ " +
			"        (∀a:num. " +
			"            smooth_manifold_function(open_submanifold(M, σ.cover(i) ∩ σ.cover(j)), " +
			"                λx:A. σ.transition(i, j, x, a))) ∧ " +
			"        (∀x:A. " +
			"            x ∈ σ.cover(i) ∩ σ.cover(j) ⇒ " +
			"            spin_element(2 * σ.half_dim, σ.transition(i, j, x)) ∧ " +
			"            (∀a b:num. " +
			"                spin_vector_action(2 * σ.half_dim, σ.transition(i, j, x), a, b) = " +
			"                COND(a < 2 * σ.half_dim ∧ b < 2 * σ.half_dim, " +
			"                    real_sum({h:num | h < σ.ambient_dim}, " +
			"                        λh:num. σ.frame(i, x, h, a) * σ.frame(j, x, h, b)), " +
			"                    &0)))) ∧ " +
			"    (∀i j k:num. ∀x:A. " +
			"        i < σ.count ∧ j < σ.count ∧ k < σ.count ∧ x ∈ σ.cover(i) ∩ σ.cover(j) ∩ σ.cover(k) ⇒ " +
			"        clifford_product(2 * σ.half_dim, σ.transition(i, j, x), σ.transition(j, k, x)) = " +
			"        σ.transition(i, k, x))",
	},
})}

var spinorRealizationDef = spinorRealizationDefThm{family.Define(registry.DefEntry{
	Name: "spinorRealizationDef",
	Key:  "prop_5116cbf10df52893",
	Deps: []registry.EntryLike{
		SpinAtlasDef,
		SpinStructureOpsData.Fields[0],
		SpinStructureOpsData.Fields[3],
		SpinStructureOpsData.Fields[4],
		SpinStructureOpsData.Fields[6],
		SpinStructureOpsData.Fields[7],
		SpinStructureOpsData.Fields[8],
	},
	Const: "spinor_realization",
	Type:  "manifold_ops(A) → spin_structure_ops(A) → bool",
	Equations: []string{
		"∀M:manifold_ops(A). ∀σ:spin_structure_ops(A). " +
			"    spinor_realization(M, σ) ⇔ " +
			"    spin_atlas(M, σ) ∧ " +
			"    smooth_projection_bundle(M, σ.bundle) ∧ " +
			"    (∀i:num. " +
			"        i < σ.count ⇒ " +
			"        smooth_projection_frame(M, " +
			"            σ.bundle, " +
			"            nat_pow(2, σ.half_dim), " +
			"            σ.cover(i), " +
			"            σ.spinor_frame(i))) ∧ " +
			"    (∀i j:num. ∀x:A. ∀a b:num. " +
			"        i < σ.count ∧ j < σ.count ∧ x ∈ σ.cover(i) ∩ σ.cover(j) ⇒ " +
			"        σ.spinor_frame(j, x, a, b) = " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {h:num | h < nat_pow(2, σ.half_dim)}, " +
			"            λh:num. " +
			"                σ.spinor_frame(i, x, a, h) * " +
			"                spinor_representation(σ.half_dim, σ.transition(i, j, x), h, b)))",
	},
})}

var ParityDef = parityDefThm{family.Define(registry.DefEntry{
	Name: "ParityDef",
	Key:  "prop_987f7cd6affc7eeb",
	Deps: []registry.EntryLike{
		SpinStructureOpsData.Fields[0],
		SpinStructureOpsData.Fields[3],
		SpinStructureOpsData.Fields[4],
		SpinStructureOpsData.Fields[7],
		SpinStructureOpsData.Fields[8],
	},
	Const: "spinor_parity",
	Type:  "manifold_ops(A) → spin_structure_ops(A) → num → projection_bundle_ops(A)",
	Equations: []string{
		"∀M:manifold_ops(A). ∀σ:spin_structure_ops(A). ∀e:num. " +
			"    spinor_parity(M, σ, e) = " +
			"    mk_projection_bundle(σ.bundle.size, " +
			"        λx:A. λa:num. λc:num. " +
			"            COND(x ∈ ⋃M.topology, " +
			"                module_sum(complex_add, " +
			"                    complex_of_real(&0), " +
			"                    {b:num | " +
			"                        b < nat_pow(2, σ.half_dim) ∧ " +
			"                        nat_mod(card(exterior_mask(σ.half_dim, b)), 2) = e}, " +
			"                    λb:num. " +
			"                        σ.spinor_frame((εi:num. i < σ.count ∧ x ∈ σ.cover(i)), x, a, b) * " +
			"                        complex_conj( " +
			"                            σ.spinor_frame((εi:num. i < σ.count ∧ x ∈ σ.cover(i)), x, c, b))), " +
			"                complex_of_real(&0)))",
	},
})}

var localSpinConnectionDef = localSpinConnectionDefThm{family.Define(registry.DefEntry{
	Name: "localSpinConnectionDef",
	Key:  "prop_6e6b0246ab005410",
	Deps: []registry.EntryLike{
		SpinStructureOpsData.Fields[0],
		SpinStructureOpsData.Fields[1],
		SpinStructureOpsData.Fields[5],
	},
	Const: "spin_local_connection",
	Type: "manifold_ops(A) → " +
		"spin_structure_ops(A) → " +
		"num → " +
		"num → " +
		"num → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀σ:spin_structure_ops(A). " +
			"∀i p q:num. " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀V:(num → num → real). " +
			"    spin_local_connection(M, σ, i, p, q, c, y, V) = " +
			"    module_sum(complex_add, " +
			"        complex_of_real(&0), " +
			"        {a:num | a < 2 * σ.half_dim}, " +
			"        λa:num. " +
			"            module_sum(complex_add, " +
			"                complex_of_real(&0), " +
			"                {b:num | b < 2 * σ.half_dim}, " +
			"                λb:num. " +
			"                    complex_of_real(-(real_sum({h:num | h < σ.ambient_dim}, " +
			"                                λh:num. " +
			"                                    manifold_form_wedge(M, " +
			"                                        0, " +
			"                                        1, " +
			"                                        manifold_function_form(M, λx:A. σ.frame(i, x, h, a)), " +
			"                                        manifold_exterior_derivative(M, " +
			"                                            0, " +
			"                                            manifold_function_form(M, " +
			"                                                λx:A. σ.frame(i, x, h, b))))(c, y, V))) / " +
			"                        &4) * " +
			"                    matrix_mul(complex_add, " +
			"                        complex_mul, " +
			"                        nat_pow(2, σ.half_dim), " +
			"                        spinor_generator(σ.half_dim, a), " +
			"                        spinor_generator(σ.half_dim, b), " +
			"                        p, " +
			"                        q)))",
	},
})}

var SpinConnectionDef = spinConnectionDefThm{family.Define(registry.DefEntry{
	Name: "SpinConnectionDef",
	Key:  "prop_fd4d5502a40abcff",
	Deps: []registry.EntryLike{
		spinorRealizationDef,
		localSpinConnectionDef,
		SpinStructureOpsData.Fields[3],
		SpinStructureOpsData.Fields[4],
		SpinStructureOpsData.Fields[7],
		SpinStructureOpsData.Fields[8],
		SpinStructureOpsData.Fields[9],
	},
	Const: "spinor_connection",
	Type:  "manifold_ops(A) → spin_structure_ops(A) → bool",
	Equations: []string{
		"∀M:manifold_ops(A). ∀σ:spin_structure_ops(A). " +
			"    spinor_connection(M, σ) ⇔ " +
			"    spinor_realization(M, σ) ∧ " +
			"    projection_connection(M, σ.bundle, σ.connection) ∧ " +
			"    (∀i p q:num. ∀c:prod(set(A), A → num → real). ∀y:(num → real). ∀V:(num → num → real). " +
			"        i < σ.count ∧ " +
			"        compatible_chart(M, c) ∧ " +
			"        fst(c) ⊆ σ.cover(i) ∧ " +
			"        y ∈ image(snd(c), fst(c)) ⇒ " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {a:num | a < σ.bundle.size}, " +
			"            λa:num. " +
			"                complex_form_wedge(M, " +
			"                    0, " +
			"                    1, " +
			"                    chern_matrix_function(M, " +
			"                        (λx:A. λa:num. λb:num. complex_conj(σ.spinor_frame(i, x, b, a))))(p, " +
			"                        a), " +
			"                    complex_form_derivative(M, " +
			"                        0, " +
			"                        chern_matrix_function(M, σ.spinor_frame(i))(a, q)))(c, y, V) + " +
			"                module_sum(complex_add, " +
			"                    complex_of_real(&0), " +
			"                    {b:num | b < σ.bundle.size}, " +
			"                    λb:num. " +
			"                        complex_form_wedge(M, " +
			"                            0, " +
			"                            1, " +
			"                            chern_matrix_function(M, " +
			"                                (λx:A. λa:num. λb:num. " +
			"                                    complex_conj(σ.spinor_frame(i, x, b, a))))(p, a), " +
			"                            complex_form_wedge(M, " +
			"                                1, " +
			"                                0, " +
			"                                σ.connection(a, b), " +
			"                                chern_matrix_function(M, σ.spinor_frame(i))(b, q)))(c, " +
			"                            y, " +
			"                            V))) = " +
			"        spin_local_connection(M, σ, i, p, q, c, y, V))",
	},
})}

var FrameVectorDef = frameVectorDefThm{family.Define(registry.DefEntry{
	Name: "FrameVectorDef",
	Key:  "prop_7b38d1262fad05d8",
	Deps: []registry.EntryLike{
		SpinStructureOpsData.Fields[1],
		SpinStructureOpsData.Fields[2],
		SpinStructureOpsData.Fields[5],
	},
	Const: "spin_frame_vector",
	Type: "manifold_ops(A) → " +
		"spin_structure_ops(A) → " +
		"num → " +
		"A → " +
		"num → " +
		"prod(set(A), A → num → real) → " +
		"num → " +
		"real",
	Equations: []string{
		"∀M:manifold_ops(A). ∀σ:spin_structure_ops(A). ∀i:num. ∀x:A. ∀j:num. " +
			"    spin_frame_vector(M, σ, i, x, j) = " +
			"    εv:(prod(set(A), A → num → real) → num → real). " +
			"        tangent_vector_on(M, x, v) ∧ " +
			"        manifold_euclidean_differential(M, σ.ambient_dim, σ.embedding, x, v) = " +
			"        (λa:num. σ.frame(i, x, a, j))",
	},
})}
