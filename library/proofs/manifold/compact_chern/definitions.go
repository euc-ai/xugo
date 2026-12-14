package compact_chern

import (
	"github.com/euc-ai/xugo/library/registry"
)

var smoothTripleDef = smoothTripleDefThm{family.Define(registry.DefEntry{
	Name:  "smoothTripleDef",
	Key:   "prop_4df70c26f4c6ca6a",
	Const: "smooth_kc_triple",
	Type:  "manifold_ops(A) → relative_triple(A) → bool",
	Equations: []string{
		"∀M:manifold_ops(A). ∀t:relative_triple(A). " +
			"    smooth_kc_triple(M, t) ⇔ " +
			"    kc_triple(M.topology, t) ∧ " +
			"    smooth_projection_bundle(M, t.source) ∧ " +
			"    smooth_projection_bundle(M, t.target) ∧ " +
			"    (∀i j:num. " +
			"        smooth_manifold_function(M, λx:A. re(t.map(x, i, j))) ∧ " +
			"        smooth_manifold_function(M, λx:A. im(t.map(x, i, j))))",
	},
})}

var covariantMapDerivativeDef = covariantMapDerivativeDefThm{family.Define(registry.DefEntry{
	Name:  "covariantMapDerivativeDef",
	Key:   "prop_3acbb6b1794bef2b",
	Const: "relative_map_derivative",
	Type: "manifold_ops(A) → " +
		"relative_triple(A) → " +
		"(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"num → " +
		"num → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀t:relative_triple(A). " +
			"∀Γ Δ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀i j:num. " +
			"∀c:prod(set(A), A → num → real). " +
			"∀y:(num → real). " +
			"∀V:(num → num → real). " +
			"    relative_map_derivative(M, t, Γ, Δ, i, j, c, y, V) = " +
			"    module_sum(complex_add, " +
			"        complex_of_real(&0), " +
			"        {l:num | l < t.target.size}, " +
			"        λl:num. " +
			"            module_sum(complex_add, " +
			"                complex_of_real(&0), " +
			"                {h:num | h < t.source.size}, " +
			"                λh:num. " +
			"                    complex_form_wedge(M, " +
			"                        0, " +
			"                        1, " +
			"                        chern_matrix_function(M, t.target.projection)(i, l), " +
			"                        complex_form_wedge(M, " +
			"                            1, " +
			"                            0, " +
			"                            complex_form_derivative(M, " +
			"                                0, " +
			"                                chern_matrix_function(M, t.map)(l, h)), " +
			"                            chern_matrix_function(M, t.source.projection)(h, j)))(c, y, V))) + " +
			"    module_sum(complex_add, " +
			"        complex_of_real(&0), " +
			"        {l:num | l < t.target.size}, " +
			"        λl:num. " +
			"            complex_form_wedge(M, 1, 0, Δ(i, l), chern_matrix_function(M, t.map)(l, j))(c, " +
			"                y, " +
			"                V)) - " +
			"    module_sum(complex_add, " +
			"        complex_of_real(&0), " +
			"        {l:num | l < t.source.size}, " +
			"        λl:num. " +
			"            complex_form_wedge(M, 0, 1, chern_matrix_function(M, t.map)(i, l), Γ(l, j))(c, y, V))",
	},
})}

var adaptedConnectionsDef = adaptedConnectionsDefThm{family.Define(registry.DefEntry{
	Name:  "adaptedConnectionsDef",
	Key:   "prop_2824988c38c4a7e",
	Deps:  []registry.EntryLike{smoothTripleDef, covariantMapDerivativeDef},
	Const: "relative_chern_connections",
	Type: "manifold_ops(A) → " +
		"relative_triple(A) → " +
		"set(A) → " +
		"(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex) → " +
		"bool",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀t:relative_triple(A). " +
			"∀K:set(A). " +
			"∀Γ Δ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"    relative_chern_connections(M, t, K, Γ, Δ) ⇔ " +
			"    smooth_kc_triple(M, t) ∧ " +
			"    kc_supported_in(M.topology, K, t) ∧ " +
			"    projection_connection(M, t.source, Γ) ∧ " +
			"    projection_connection(M, t.target, Δ) ∧ " +
			"    (∀c:prod(set(A), A → num → real). ∀y:(num → real). ∀V:(num → num → real). ∀i j:num. " +
			"        compatible_chart(M, c) ∧ " +
			"        y ∈ image(snd(c), fst(c)) ∧ " +
			"        inverse_on(fst(c), snd(c), y) ∉ K ⇒ " +
			"        relative_map_derivative(M, t, Γ, Δ, i, j, c, y, V) = complex_of_real(&0))",
	},
})}

var CharacterDef = characterDefThm{family.Define(registry.DefEntry{
	Name:  "CharacterDef",
	Key:   "prop_a05a22da32d1e9c8",
	Deps:  []registry.EntryLike{adaptedConnectionsDef},
	Const: "compact_chern_character",
	Type: "manifold_ops(A) → " +
		"set(relative_triple(A)) → " +
		"num → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Equations: []string{
		"∀M:manifold_ops(A). ∀a:set(relative_triple(A)). ∀k:num. " +
			"    compact_chern_character(M, a, k) = " +
			"    εb:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    ∃t:relative_triple(A). " +
			"    ∃K:set(A). " +
			"    ∃Γ Δ:(num → " +
			"            num → " +
			"            prod(set(A), A → num → real) → " +
			"            (num → real) → " +
			"            (num → num → real) → " +
			"            complex). " +
			"        relative_chern_connections(M, t, K, Γ, Δ) ∧ " +
			"        a = kc_class(M.topology, t) ∧ " +
			"        b = " +
			"        compact_de_rham_class(M, " +
			"            2 * k, " +
			"            (λc:prod(set(A), A → num → real). λy:(num → real). λV:(num → num → real). " +
			"                chern_character_form(M, t.source, Γ, k, c, y, V) - " +
			"                chern_character_form(M, t.target, Δ, k, c, y, V)))",
	},
})}
