package dirac_index

import (
	"github.com/euc-ai/xugo/library/registry"
)

var directionalDerivativeDef = directionalDerivativeDefThm{family.Define(registry.DefEntry{
	Name:  "directionalDerivativeDef",
	Key:   "prop_1ae802e092d835d7",
	Const: "complex_directional_derivative",
	Type: "manifold_ops(A) → " +
		"(A → complex) → " +
		"A → " +
		"(prod(set(A), A → num → real) → num → real) → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). ∀h:(A → complex). ∀x:A. ∀v:(prod(set(A), A → num → real) → num → real). " +
			"    complex_directional_derivative(M, h, x, v) = " +
			"    complex_of_real(manifold_euclidean_differential(M, " +
			"            1, " +
			"            λy:A. λj:num. COND(j = 0, re(h(y)), &0), " +
			"            x, " +
			"            v, " +
			"            0)) + " +
			"    complex_i * " +
			"    complex_of_real( " +
			"        manifold_euclidean_differential(M, 1, λy:A. λj:num. COND(j = 0, im(h(y)), &0), x, v, 0))",
	},
})}

var oneFormPairingDef = oneFormPairingDefThm{family.Define(registry.DefEntry{
	Name:  "oneFormPairingDef",
	Key:   "prop_fd60bb459d407e75",
	Const: "complex_form_pairing",
	Type: "manifold_ops(A) → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"A → " +
		"(prod(set(A), A → num → real) → num → real) → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀x:A. " +
			"∀v:(prod(set(A), A → num → real) → num → real). " +
			"    complex_form_pairing(M, ω, x, v) = " +
			"    COND(x ∈ ⋃M.topology, " +
			"        ω((εc:prod(set(A), A → num → real). compatible_chart(M, c) ∧ x ∈ fst(c)), " +
			"            snd((εc:prod(set(A), A → num → real). compatible_chart(M, c) ∧ x ∈ fst(c)))(x), " +
			"            (λi:num. λj:num. " +
			"                COND(j = 0, " +
			"                    v((εc:prod(set(A), A → num → real). compatible_chart(M, c) ∧ x ∈ fst(c)), " +
			"                        i), " +
			"                    &0))), " +
			"        complex_of_real(&0))",
	},
})}

var covariantDerivativeDef = covariantDerivativeDefThm{family.Define(registry.DefEntry{
	Name:  "covariantDerivativeDef",
	Key:   "prop_35b58d9d036c45bc",
	Deps:  []registry.EntryLike{directionalDerivativeDef, oneFormPairingDef},
	Const: "projected_covariant_derivative",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"(A → num → complex) → " +
		"A → " +
		"(prod(set(A), A → num → real) → num → real) → " +
		"num → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀P:projection_bundle_ops(A). " +
			"∀Γ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀s:(A → num → complex). " +
			"∀x:A. " +
			"∀v:(prod(set(A), A → num → real) → num → real). " +
			"∀i:num. " +
			"    projected_covariant_derivative(M, P, Γ, s, x, v, i) = " +
			"    COND(x ∈ ⋃M.topology ∧ i < P.size, " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {j:num | j < P.size}, " +
			"            λj:num. " +
			"                P.projection(x, i, j) * " +
			"                complex_directional_derivative(M, λy:A. s(y, j), x, v) + " +
			"                complex_form_pairing(M, Γ(i, j), x, v) * s(x, j)), " +
			"        complex_of_real(&0))",
	},
})}

var tensorConnectionDef = tensorConnectionDefThm{family.Define(registry.DefEntry{
	Name:  "tensorConnectionDef",
	Key:   "prop_a5ef610ae5241e47",
	Const: "tensor_projection_connection",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"projection_bundle_ops(A) → " +
		"(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"num → " +
		"num → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀S E:projection_bundle_ops(A). " +
			"∀Γ Δ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀i j:num. " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀V:(num → num → real). " +
			"    tensor_projection_connection(M, S, Γ, E, Δ, i, j, c, y, V) = " +
			"    COND(i < S.size * E.size ∧ j < S.size * E.size, " +
			"        complex_form_wedge(M, " +
			"            1, " +
			"            0, " +
			"            Γ(nat_div(i, E.size), nat_div(j, E.size)), " +
			"            chern_matrix_function(M, E.projection)(nat_mod(i, E.size), nat_mod(j, E.size)), " +
			"            c, " +
			"            y, " +
			"            V) + " +
			"        complex_form_wedge(M, " +
			"            0, " +
			"            1, " +
			"            chern_matrix_function(M, S.projection)(nat_div(i, E.size), nat_div(j, E.size)), " +
			"            Δ(nat_mod(i, E.size), nat_mod(j, E.size)), " +
			"            c, " +
			"            y, " +
			"            V), " +
			"        complex_of_real(&0))",
	},
})}

var cliffordMatrixDef = cliffordMatrixDefThm{family.Define(registry.DefEntry{
	Name:  "cliffordMatrixDef",
	Key:   "prop_a3c134454e09f4b9",
	Const: "spinor_clifford_matrix",
	Type:  "manifold_ops(A) → spin_structure_ops(A) → A → (num → real) → num → num → complex",
	Equations: []string{
		"∀M:manifold_ops(A). ∀σ:spin_structure_ops(A). ∀x:A. ∀v:(num → real). ∀i j:num. " +
			"    spinor_clifford_matrix(M, σ, x, v, i, j) = " +
			"    COND(x ∈ ⋃M.topology ∧ i < σ.bundle.size ∧ j < σ.bundle.size, " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {a:num | a < nat_pow(2, σ.half_dim)}, " +
			"            λa:num. " +
			"                module_sum(complex_add, " +
			"                    complex_of_real(&0), " +
			"                    {b:num | b < nat_pow(2, σ.half_dim)}, " +
			"                    λb:num. " +
			"                        σ.spinor_frame((εk:num. k < σ.count ∧ x ∈ σ.cover(k)), x, i, a) * " +
			"                        module_sum(complex_add, " +
			"                            complex_of_real(&0), " +
			"                            {l:num | l < 2 * σ.half_dim}, " +
			"                            λl:num. " +
			"                                complex_of_real(v(l)) * " +
			"                                spinor_generator(σ.half_dim, l, a, b)) * " +
			"                        complex_conj( " +
			"                            σ.spinor_frame((εk:num. k < σ.count ∧ x ∈ σ.cover(k)), x, j, b)))), " +
			"        complex_of_real(&0))",
	},
})}

var OperatorDef = operatorDefThm{family.Define(registry.DefEntry{
	Name:  "OperatorDef",
	Key:   "prop_707f31a06b313dbe",
	Deps:  []registry.EntryLike{covariantDerivativeDef, tensorConnectionDef, cliffordMatrixDef},
	Const: "spin_dirac_operator",
	Type: "manifold_ops(A) → " +
		"spin_structure_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"(A → num → complex) → " +
		"A → " +
		"num → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀σ:spin_structure_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀Δ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀s:(A → num → complex). " +
			"∀x:A. " +
			"∀i:num. " +
			"    spin_dirac_operator(M, σ, E, Δ, s, x, i) = " +
			"    COND(x ∈ ⋃M.topology ∧ i < σ.bundle.size * E.size, " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {l:num | l < 2 * σ.half_dim}, " +
			"            λl:num. " +
			"                module_sum(complex_add, " +
			"                    complex_of_real(&0), " +
			"                    {h:num | h < σ.bundle.size * E.size}, " +
			"                    λh:num. " +
			"                        spinor_clifford_matrix(M, " +
			"                            σ, " +
			"                            x, " +
			"                            (λj:num. COND(j = l, &1, &0)), " +
			"                            nat_div(i, E.size), " +
			"                            nat_div(h, E.size)) * " +
			"                        E.projection(x, nat_mod(i, E.size), nat_mod(h, E.size)) * " +
			"                        projected_covariant_derivative(M, " +
			"                            projection_tensor(σ.bundle, E), " +
			"                            tensor_projection_connection(M, σ.bundle, σ.connection, E, Δ), " +
			"                            s, " +
			"                            x, " +
			"                            spin_frame_vector(M, " +
			"                                σ, " +
			"                                (εk:num. k < σ.count ∧ x ∈ σ.cover(k)), " +
			"                                x, " +
			"                                l), " +
			"                            h))), " +
			"        complex_of_real(&0))",
	},
})}

var SymbolDef = symbolDefThm{family.Define(registry.DefEntry{
	Name:  "SymbolDef",
	Key:   "prop_87577c07462d2e79",
	Deps:  []registry.EntryLike{cliffordMatrixDef},
	Const: "spin_dirac_symbol",
	Type: "manifold_ops(A) → " +
		"spin_structure_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"prod(A, prod(set(A), A → num → real) → num → real) → " +
		"num → " +
		"num → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀σ:spin_structure_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀p:prod(A, prod(set(A), A → num → real) → num → real). " +
			"∀i j:num. " +
			"    spin_dirac_symbol(M, σ, E, p, i, j) = " +
			"    COND(p ∈ cotangent_punctured(M) ∧ i < σ.bundle.size * E.size ∧ j < σ.bundle.size * E.size, " +
			"        complex_i * " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {a:num | a < σ.bundle.size}, " +
			"            λa:num. " +
			"                spinor_clifford_matrix(M, " +
			"                    σ, " +
			"                    fst(p), " +
			"                    (λl:num. " +
			"                        real_sum({h:num | h < 2 * σ.half_dim}, " +
			"                            λh:num. " +
			"                                snd(p)((εc:prod(set(A), A → num → real). " +
			"                                        compatible_chart(M, c) ∧ fst(p) ∈ fst(c)), " +
			"                                    h) * " +
			"                                spin_frame_vector(M, " +
			"                                    σ, " +
			"                                    (εu:num. u < σ.count ∧ fst(p) ∈ σ.cover(u)), " +
			"                                    fst(p), " +
			"                                    l)((εc:prod(set(A), A → num → real). " +
			"                                        compatible_chart(M, c) ∧ fst(p) ∈ fst(c)), " +
			"                                    h))), " +
			"                    nat_div(i, E.size), " +
			"                    a) * " +
			"                spinor_parity(M, σ, 0).projection(fst(p), a, nat_div(j, E.size))) * " +
			"        E.projection(fst(p), nat_mod(i, E.size), nat_mod(j, E.size)), " +
			"        complex_of_real(&0))",
	},
})}

var AHatDef = aHatDefThm{family.Define(registry.DefEntry{
	Name:  "AHatDef",
	Key:   "prop_7a12dd5fc36fe8c4",
	Const: "a_hat_class",
	Type: "manifold_ops(A) → " +
		"num → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"    a_hat_class(M) = " +
			"    εb:(num → set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)). " +
			"        b(0) = de_rham_class(M, 0, manifold_form_unit(M)) ∧ " +
			"        (∀k:num. b(k) ∈ de_rham_cohomology_module(M, 2 * k).carrier) ∧ " +
			"        (∀k:num. " +
			"            module_sum(de_rham_cohomology_module(M, 2 * k).add, " +
			"                de_rham_cohomology_module(M, 2 * k).zero, " +
			"                {j:num | j ≤ k}, " +
			"                λj:num. de_rham_wedge(M, 2 * j, 2 * (k - j), b(j), b(k - j))) = " +
			"            tangent_todd_class(M, k))",
	},
})}

var IntegrandDef = integrandDefThm{family.Define(registry.DefEntry{
	Name:  "IntegrandDef",
	Key:   "prop_6a638bb8ee944d26",
	Deps:  []registry.EntryLike{AHatDef},
	Const: "twisted_dirac_character",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Equations: []string{
		"∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). " +
			"    twisted_dirac_character(M, E) = " +
			"    module_sum(de_rham_cohomology_module(M, M.dim).add, " +
			"        de_rham_cohomology_module(M, M.dim).zero, " +
			"        {j:num | j ≤ nat_div(M.dim, 2)}, " +
			"        λj:num. " +
			"            de_rham_wedge(M, " +
			"                2 * j, " +
			"                2 * (nat_div(M.dim, 2) - j), " +
			"                a_hat_class(M, j), " +
			"                chern_character(M, E, nat_div(M.dim, 2) - j)))",
	},
})}
