package pseudo_differential

import (
	"github.com/euc-ai/xugo/library/registry"
)

var smoothModuleDef = smoothModuleDefThm{family.Define(registry.DefEntry{
	Name:  "smoothModuleDef",
	Key:   "prop_5c21fcc63c682d82",
	Const: "ps_smooth_module",
	Type:  "manifold_ops(A) → projection_bundle_ops(A) → module_ops(complex, A → num → complex)",
	Equations: []string{
		"∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). " +
			"    ps_smooth_module(M, E) = " +
			"    mk_module(λf:(A → num → complex). λg:(A → num → complex). λx:A. λi:num. f(x, i) + g(x, i), " +
			"        λx:A. λi:num. complex_of_real(&0), " +
			"        λf:(A → num → complex). λx:A. λi:num. -f(x, i), " +
			"        λz:complex. λf:(A → num → complex). λx:A. λi:num. z * f(x, i), " +
			"        {f:(A → num → complex) | smooth_projected_section(M, E, f)})",
	},
})}

var PuncturedDef = puncturedDefThm{family.Define(registry.DefEntry{
	Name:  "PuncturedDef",
	Key:   "prop_c56d1085e7cab8f9",
	Const: "cotangent_punctured",
	Type:  "manifold_ops(A) → set(prod(A, prod(set(A), A → num → real) → num → real))",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"    cotangent_punctured(M) = " +
			"    {p:prod(A, prod(set(A), A → num → real) → num → real) | " +
			"        p ∈ cotangent_bundle(M) ∧ snd(p) ≠ (λc:prod(set(A), A → num → real). λi:num. &0)}",
	},
})}

var PrincipalSymbolDef = principalSymbolDefThm{family.Define(registry.DefEntry{
	Name:  "PrincipalSymbolDef",
	Key:   "prop_233c78b608e4a75c",
	Deps:  []registry.EntryLike{PuncturedDef},
	Const: "ps_principal_symbol",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"int → " +
		"(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex) → " +
		"bool",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E F:projection_bundle_ops(A). " +
			"∀m:int. " +
			"∀σ:(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex). " +
			"    ps_principal_symbol(M, E, F, m, σ) ⇔ " +
			"    smooth_projection_bundle(M, E) ∧ " +
			"    smooth_projection_bundle(M, F) ∧ " +
			"    (∀p:prod(A, prod(set(A), A → num → real) → num → real). ∀i j:num. " +
			"        p ∉ cotangent_punctured(M) ∨ F.size ≤ i ∨ E.size ≤ j ⇒ " +
			"        σ(p, i, j) = complex_of_real(&0)) ∧ " +
			"    (∀p:prod(A, prod(set(A), A → num → real) → num → real). ∀i j:num. " +
			"        p ∈ cotangent_punctured(M) ∧ i < F.size ∧ j < E.size ⇒ " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {k:num | k < F.size}, " +
			"            λk:num. F.projection(fst(p), i, k) * σ(p, k, j)) = " +
			"        σ(p, i, j) ∧ " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {k:num | k < E.size}, " +
			"            λk:num. σ(p, i, k) * E.projection(fst(p), k, j)) = " +
			"        σ(p, i, j)) ∧ " +
			"    (∀p:prod(A, prod(set(A), A → num → real) → num → real). ∀t:real. ∀i j:num. " +
			"        p ∈ cotangent_punctured(M) ∧ &0 < t ⇒ " +
			"        σ(cotangent_scale(t, p), i, j) = complex_of_real(real_zpow(t, m)) * σ(p, i, j)) ∧ " +
			"    (∀c:prod(set(A), A → num → real). ∀i j:num. " +
			"        compatible_chart(M, c) ∧ i < F.size ∧ j < E.size ⇒ " +
			"        vec_smooth_on⟨2 * M.dim⟩({z:(num → real) | " +
			"                vec⟨2 * M.dim⟩(&0, z) ∧ " +
			"                ps_base(M.dim, z) ∈ image(snd(c), fst(c)) ∧ " +
			"                ps_frequency(M.dim, z) ≠ (λi:num. &0)}, " +
			"            λz:(num → real). " +
			"                re(σ((inverse_on(fst(c), snd(c), ps_base(M.dim, z)), " +
			"                            cotangent_from_chart(M, " +
			"                                c, " +
			"                                inverse_on(fst(c), snd(c), ps_base(M.dim, z)), " +
			"                                ps_frequency(M.dim, z))), " +
			"                        i, " +
			"                        j))) ∧ " +
			"        vec_smooth_on⟨2 * M.dim⟩({z:(num → real) | " +
			"                vec⟨2 * M.dim⟩(&0, z) ∧ " +
			"                ps_base(M.dim, z) ∈ image(snd(c), fst(c)) ∧ " +
			"                ps_frequency(M.dim, z) ≠ (λi:num. &0)}, " +
			"            λz:(num → real). " +
			"                im(σ((inverse_on(fst(c), snd(c), ps_base(M.dim, z)), " +
			"                            cotangent_from_chart(M, " +
			"                                c, " +
			"                                inverse_on(fst(c), snd(c), ps_base(M.dim, z)), " +
			"                                ps_frequency(M.dim, z))), " +
			"                        i, " +
			"                        j))))",
	},
})}

var EllipticDef = ellipticDefThm{family.Define(registry.DefEntry{
	Name:  "EllipticDef",
	Key:   "prop_38adc893583761d3",
	Deps:  []registry.EntryLike{PuncturedDef, PrincipalSymbolDef},
	Const: "ps_elliptic_symbol",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"int → " +
		"(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex) → " +
		"bool",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E F:projection_bundle_ops(A). " +
			"∀m:int. " +
			"∀σ:(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex). " +
			"    ps_elliptic_symbol(M, E, F, m, σ) ⇔ " +
			"    ps_principal_symbol(M, E, F, m, σ) ∧ " +
			"    (∀p:prod(A, prod(set(A), A → num → real) → num → real). " +
			"        p ∈ cotangent_punctured(M) ⇒ " +
			"        projection_invertible_at(projection_pullback(cotangent_manifold(M).topology, " +
			"                λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p), " +
			"                E), " +
			"            projection_pullback(cotangent_manifold(M).topology, " +
			"                λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p), " +
			"                F), " +
			"            σ, " +
			"            p))",
	},
})}

var SmoothingDef = smoothingDefThm{family.Define(registry.DefEntry{
	Name:  "SmoothingDef",
	Key:   "prop_78b36889bd8f2c27",
	Deps:  []registry.EntryLike{smoothModuleDef},
	Const: "ps_smoothing",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"sobolev_localization(A) → " +
		"((A → num → complex) → A → num → complex) → " +
		"bool",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E F:projection_bundle_ops(A). " +
			"∀L:sobolev_localization(A). " +
			"∀R:((A → num → complex) → A → num → complex). " +
			"    ps_smoothing(M, E, F, L, R) ⇔ " +
			"    module_homomorphism(complex_ring, ps_smooth_module(M, E), ps_smooth_module(M, F), R) ∧ " +
			"    (∀s t:int. ∃C:real. " +
			"        &0 ≤ C ∧ " +
			"        ∀f:(A → num → complex). " +
			"            smooth_projected_section(M, E, f) ⇒ " +
			"            localization_sequence_norm(M.dim, F.size, L.count, t)( " +
			"                localize_section(M.dim, F.size, L, R(f))) ≤ " +
			"            C * " +
			"            localization_sequence_norm(M.dim, E.size, L.count, s)( " +
			"                localize_section(M.dim, E.size, L, f)))",
	},
})}

var cutoffsDef = cutoffsDefThm{family.Define(registry.DefEntry{
	Name:  "cutoffsDef",
	Key:   "prop_a1d6550ab6d42b53",
	Const: "ps_chart_cutoffs",
	Type:  "manifold_ops(A) → sobolev_localization(A) → (num → A → real) → bool",
	Equations: []string{
		"∀M:manifold_ops(A). ∀L:sobolev_localization(A). ∀ψ:(num → A → real). " +
			"    ps_chart_cutoffs(M, L, ψ) ⇔ " +
			"    sobolev_localization_on(M, L) ∧ " +
			"    (∀i:num. " +
			"        i < L.count ⇒ " +
			"        smooth_manifold_function(M, ψ(i)) ∧ " +
			"        compact_in(M.topology, function_support(M.topology, &0, ψ(i))) ∧ " +
			"        function_support(M.topology, &0, ψ(i)) ⊆ fst(L.charts(i)) ∧ " +
			"        (∀x:A. x ∈ function_support(M.topology, &0, L.partition(i)) ⇒ ψ(i, x) = &1))",
	},
})}

var localSectionDef = localSectionDefThm{family.Define(registry.DefEntry{
	Name:  "localSectionDef",
	Key:   "prop_a940b102102c37d",
	Const: "ps_local_section",
	Type: "num → " +
		"prod(set(A), A → num → real) → " +
		"(A → real) → " +
		"(A → num → complex) → " +
		"num → " +
		"(num → real) → " +
		"complex",
	Equations: []string{
		"∀n:num. ∀c:prod(set(A), A → num → real). ∀ψ:(A → real). ∀f:(A → num → complex). ∀j:num. " +
			"    ps_local_section(n, c, ψ, f, j) = " +
			"    torus_periodize(n, " +
			"        λy:(num → real). " +
			"            COND(y ∈ image(snd(c), fst(c)), " +
			"                complex_of_real(ψ(inverse_on(fst(c), snd(c), y))) * " +
			"                f(inverse_on(fst(c), snd(c), y), j), " +
			"                complex_of_real(&0)))",
	},
})}

var localPrincipalDef = localPrincipalDefThm{family.Define(registry.DefEntry{
	Name:  "localPrincipalDef",
	Key:   "prop_2109a2285a222bdf",
	Const: "ps_local_principal",
	Type: "manifold_ops(A) → " +
		"prod(set(A), A → num → real) → " +
		"(A → real) → " +
		"(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex) → " +
		"num → " +
		"num → " +
		"(num → real) → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀ψ:(A → real). " +
			"∀σ:(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex). " +
			"∀i j:num. " +
			"∀z:(num → real). " +
			"    ps_local_principal(M, c, ψ, σ, i, j, z) = " +
			"    COND(vec⟨2 * M.dim⟩(&0, z), " +
			"        torus_periodize(M.dim, " +
			"            λy:(num → real). " +
			"                COND(y ∈ image(snd(c), fst(c)), " +
			"                    complex_of_real(ψ(inverse_on(fst(c), snd(c), y))) * " +
			"                    σ((inverse_on(fst(c), snd(c), y), " +
			"                            cotangent_from_chart(M, " +
			"                                c, " +
			"                                inverse_on(fst(c), snd(c), y), " +
			"                                ps_frequency(M.dim, z))), " +
			"                        i, " +
			"                        j), " +
			"                    complex_of_real(&0)), " +
			"            ps_base(M.dim, z)), " +
			"        complex_of_real(&0))",
	},
})}

var quantizationDef = quantizationDefThm{family.Define(registry.DefEntry{
	Name:  "quantizationDef",
	Key:   "prop_28f453b2fd964de6",
	Deps:  []registry.EntryLike{localSectionDef},
	Const: "ps_quantization_seed",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"sobolev_localization(A) → " +
		"(num → A → real) → " +
		"(num → (num → real) → num → num → complex) → " +
		"(A → num → complex) → " +
		"A → " +
		"num → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E F:projection_bundle_ops(A). " +
			"∀L:sobolev_localization(A). " +
			"∀ψ:(num → A → real). " +
			"∀a:(num → (num → real) → num → num → complex). " +
			"∀f:(A → num → complex). " +
			"∀x:A. " +
			"∀i:num. " +
			"    ps_quantization_seed(M, E, F, L, ψ, a, f, x, i) = " +
			"    COND(x ∈ ⋃M.topology ∧ i < F.size, " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {l:num | l < L.count}, " +
			"            λl:num. " +
			"                COND(x ∈ fst(L.charts(l)), " +
			"                    complex_of_real(L.partition(l, x)) * " +
			"                    module_sum(complex_add, " +
			"                        complex_of_real(&0), " +
			"                        {j:num | j < F.size}, " +
			"                        λj:num. " +
			"                            F.projection(x, i, j) * " +
			"                            module_sum(complex_add, " +
			"                                complex_of_real(&0), " +
			"                                {k:num | k < E.size}, " +
			"                                λk:num. " +
			"                                    torus_quantize(M.dim, " +
			"                                        λz:(num → real). a(l, z, j, k), " +
			"                                        torus_coefficients(M.dim, " +
			"                                            ps_local_section(M.dim, L.charts(l), ψ(l), f, k)), " +
			"                                        snd(L.charts(l))(x)))), " +
			"                    complex_of_real(&0))), " +
			"        complex_of_real(&0))",
	},
})}

var OperatorDef = operatorDefThm{family.Define(registry.DefEntry{
	Name: "OperatorDef",
	Key:  "prop_31799b44e06b64ea",
	Deps: []registry.EntryLike{
		PrincipalSymbolDef,
		SmoothingDef,
		cutoffsDef,
		localPrincipalDef,
		quantizationDef,
	},
	Const: "pseudo_differential_operator",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"int → " +
		"(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex) → " +
		"((A → num → complex) → A → num → complex) → " +
		"bool",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E F:projection_bundle_ops(A). " +
			"∀m:int. " +
			"∀σ:(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex). " +
			"∀D:((A → num → complex) → A → num → complex). " +
			"    pseudo_differential_operator(M, E, F, m, σ, D) ⇔ " +
			"    compact_in(M.topology, ⋃M.topology) ∧ " +
			"    ps_principal_symbol(M, E, F, m, σ) ∧ " +
			"    ∃L:sobolev_localization(A). " +
			"    ∃ψ:(num → A → real). " +
			"    ∃a:(num → (num → real) → num → num → complex). " +
			"    ∃R:((A → num → complex) → A → num → complex). " +
			"        ps_chart_cutoffs(M, L, ψ) ∧ " +
			"        (∀l i j:num. " +
			"            l < L.count ∧ i < F.size ∧ j < E.size ⇒ " +
			"            torus_principal_pair(M.dim, " +
			"                m, " +
			"                λz:(num → real). a(l, z, i, j), " +
			"                ps_local_principal(M, L.charts(l), ψ(l), σ, i, j))) ∧ " +
			"        ps_smoothing(M, E, F, L, R) ∧ " +
			"        (∀f:(A → num → complex). " +
			"            smooth_projected_section(M, E, f) ⇒ " +
			"            D(f) = (λx:A. λi:num. ps_quantization_seed(M, E, F, L, ψ, a, f, x, i) + R(f, x, i)))",
	},
})}

var RealizationDef = realizationDefThm{family.Define(registry.DefEntry{
	Name:  "RealizationDef",
	Key:   "prop_265e6f30ba82b4ac",
	Const: "ps_realization",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"sobolev_localization(A) → " +
		"int → " +
		"int → " +
		"((A → num → complex) → A → num → complex) → " +
		"(localization_index → complex) → " +
		"localization_index → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E F:projection_bundle_ops(A). " +
			"∀L:sobolev_localization(A). " +
			"∀m s:int. " +
			"∀D:((A → num → complex) → A → num → complex). " +
			"    ps_realization(M, E, F, L, m, s, D) = " +
			"    εT:((localization_index → complex) → localization_index → complex). " +
			"        T ∈ " +
			"        (operator_module(section_sobolev_module(M, E, L, s), " +
			"                localization_sequence_norm(M.dim, E.size, L.count, s), " +
			"                section_sobolev_module(M, F, L, s - m), " +
			"                localization_sequence_norm(M.dim, F.size, L.count, s - m))).carrier ∧ " +
			"        (∀f:(A → num → complex). " +
			"            smooth_projected_section(M, E, f) ⇒ " +
			"            T(localize_section(M.dim, E.size, L, f)) = localize_section(M.dim, F.size, L, D(f)))",
	},
})}

var AdjointDef = adjointDefThm{family.Define(registry.DefEntry{
	Name:  "AdjointDef",
	Key:   "prop_7fd23ee92955049e",
	Deps:  []registry.EntryLike{smoothModuleDef},
	Const: "ps_formal_adjoint",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"sobolev_localization(A) → " +
		"((A → num → complex) → A → num → complex) → " +
		"(A → num → complex) → " +
		"A → " +
		"num → " +
		"complex",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E F:projection_bundle_ops(A). " +
			"∀L:sobolev_localization(A). " +
			"∀D:((A → num → complex) → A → num → complex). " +
			"    ps_formal_adjoint(M, E, F, L, D) = " +
			"    εT:((A → num → complex) → A → num → complex). " +
			"        module_homomorphism(complex_ring, ps_smooth_module(M, F), ps_smooth_module(M, E), T) ∧ " +
			"        (∀f g:(A → num → complex). " +
			"            smooth_projected_section(M, E, f) ∧ smooth_projected_section(M, F, g) ⇒ " +
			"            localization_sequence_inner(M.dim, " +
			"                F.size, " +
			"                L.count, " +
			"                int_of_num(0), " +
			"                localize_section(M.dim, F.size, L, D(f)), " +
			"                localize_section(M.dim, F.size, L, g)) = " +
			"            localization_sequence_inner(M.dim, " +
			"                E.size, " +
			"                L.count, " +
			"                int_of_num(0), " +
			"                localize_section(M.dim, E.size, L, f), " +
			"                localize_section(M.dim, E.size, L, T(g))))",
	},
})}
