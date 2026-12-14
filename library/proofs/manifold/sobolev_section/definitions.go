package sobolev_section

import "github.com/euc-ai/xugo/library/registry"

var sectionClassDef = sectionClassDefThm{family.Define(registry.DefEntry{
	Name:  "sectionClassDef",
	Key:   "prop_e3f272b9f6483b76",
	Const: "projected_section_class",
	Type:  "manifold_ops(A) → projection_bundle_ops(A) → num → (A → num → complex) → bool",
	Equations: []string{
		"∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀k:num. ∀f:(A → num → complex). " +
			"    projected_section_class(M, E, k, f) ⇔ " +
			"    smooth_manifold_on(M) ∧ " +
			"    (∀x:A. ∀j:num. x ∉ ⋃M.topology ∨ E.size ≤ j ⇒ f(x, j) = complex_of_real(&0)) ∧ " +
			"    (∀x:A. ∀j:num. " +
			"        x ∈ ⋃M.topology ∧ j < E.size ⇒ " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {l:num | l < E.size}, " +
			"            λl:num. E.projection(x, j, l) * f(x, l)) = " +
			"        f(x, j)) ∧ " +
			"    (∀c:prod(set(A), A → num → real). ∀j:num. " +
			"        compatible_chart(M, c) ∧ j < E.size ⇒ " +
			"        vec_continuously_differentiable_on⟨M.dim⟩(image(snd(c), fst(c)), " +
			"            k, " +
			"            λy:(num → real). re(f(inverse_on(fst(c), snd(c), y), j))) ∧ " +
			"        vec_continuously_differentiable_on⟨M.dim⟩(image(snd(c), fst(c)), " +
			"            k, " +
			"            λy:(num → real). im(f(inverse_on(fst(c), snd(c), y), j))))",
	},
})}

var SmoothSectionDef = smoothSectionDefThm{family.Define(registry.DefEntry{
	Name:  "SmoothSectionDef",
	Key:   "prop_e6dc16c9157c167d",
	Const: "smooth_projected_section",
	Type:  "manifold_ops(A) → projection_bundle_ops(A) → (A → num → complex) → bool",
	Deps:  []registry.EntryLike{sectionClassDef},
	Equations: []string{
		"∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀f:(A → num → complex). " +
			"    smooth_projected_section(M, E, f) ⇔ ∀k:num. projected_section_class(M, E, k, f)",
	},
})}

var LocalizationDataDef = localizationDataDefThm{family.Define(registry.DefEntry{
	Name:  "LocalizationDataDef",
	Key:   "prop_3681f1824659198a",
	Const: "sobolev_localization_on",
	Type:  "manifold_ops(A) → sobolev_localization(A) → bool",
	Deps: []registry.EntryLike{
		SobolevLocalizationData.Fields[0],
		SobolevLocalizationData.Fields[1],
		SobolevLocalizationData.Fields[2],
	},
	Equations: []string{
		"∀M:manifold_ops(A). ∀D:sobolev_localization(A). " +
			"    sobolev_localization_on(M, D) ⇔ " +
			"    smooth_manifold_on(M) ∧ " +
			"    compact_in(M.topology, ⋃M.topology) ∧ " +
			"    (∀i:num. " +
			"        i < D.count ⇒ " +
			"        compatible_chart(M, D.charts(i)) ∧ " +
			"        image(snd(D.charts(i)), fst(D.charts(i))) ⊆ torus_small_box(M.dim) ∧ " +
			"        smooth_manifold_function(M, D.partition(i)) ∧ " +
			"        (∀x:A. &0 ≤ D.partition(i, x)) ∧ " +
			"        compact_in(M.topology, function_support(M.topology, &0, D.partition(i))) ∧ " +
			"        function_support(M.topology, &0, D.partition(i)) ⊆ fst(D.charts(i))) ∧ " +
			"    (∀i:num. D.count ≤ i ⇒ D.partition(i) = (λx:A. &0)) ∧ " +
			"    (∀x:A. x ∈ ⋃M.topology ⇒ real_sum({i:num | i < D.count}, λi:num. D.partition(i, x)) = &1)",
	},
})}

var localizationIndicesDef = localizationIndicesDefThm{family.Define(registry.DefEntry{
	Name:  "localizationIndicesDef",
	Key:   "prop_9741087cb5ddeaa0",
	Const: "localization_indices",
	Type:  "num → num → num → set(localization_index)",
	Deps: []registry.EntryLike{
		LocalizationIndexData.Fields[0],
		LocalizationIndexData.Fields[1],
		LocalizationIndexData.Fields[2],
	},
	Equations: []string{
		"∀n r N:num. " +
			"    localization_indices(n, r, N) = " +
			"    {z:localization_index | z.chart < N ∧ z.fiber < r ∧ z.freq ∈ fourier_lattice(n)}",
	},
})}

var localizationModuleDef = localizationModuleDefThm{family.Define(registry.DefEntry{
	Name:  "localizationModuleDef",
	Key:   "prop_7ccbc4e3b4cc2fe3",
	Const: "localization_sequence_module",
	Type:  "num → num → num → int → module_ops(complex, localization_index → complex)",
	Deps:  []registry.EntryLike{localizationIndicesDef, LocalizationIndexData.Fields[2]},
	Equations: []string{
		"∀n r N:num. ∀s:int. " +
			"    localization_sequence_module(n, r, N, s) = " +
			"    weighted_sequence_module(localization_indices(n, r, N), " +
			"        λz:localization_index. sobolev_weight(n, s, z.freq))",
	},
})}

var LocalizationInnerDef = localizationInnerDefThm{family.Define(registry.DefEntry{
	Name:  "LocalizationInnerDef",
	Key:   "prop_7bb0c6a3fac60271",
	Const: "localization_sequence_inner",
	Type: "num → " +
		"num → " +
		"num → " +
		"int → " +
		"(localization_index → complex) → " +
		"(localization_index → complex) → " +
		"complex",
	Deps: []registry.EntryLike{localizationIndicesDef, LocalizationIndexData.Fields[2]},
	Equations: []string{
		"∀n r N:num. ∀s:int. " +
			"    localization_sequence_inner(n, r, N, s) = " +
			"    weighted_sequence_inner(localization_indices(n, r, N), " +
			"        λz:localization_index. sobolev_weight(n, s, z.freq))",
	},
})}

var LocalizationNormDef = localizationNormDefThm{family.Define(registry.DefEntry{
	Name:  "LocalizationNormDef",
	Key:   "prop_44fa32073242484d",
	Const: "localization_sequence_norm",
	Type:  "num → num → num → int → (localization_index → complex) → real",
	Deps:  []registry.EntryLike{LocalizationInnerDef},
	Equations: []string{
		"∀n r N:num. ∀s:int. " +
			"    localization_sequence_norm(n, r, N, s) = " +
			"    hilbert_norm(localization_sequence_inner(n, r, N, s))",
	},
})}

var LocalizeSectionDef = localizeSectionDefThm{family.Define(registry.DefEntry{
	Name:  "LocalizeSectionDef",
	Key:   "prop_ba36aee0b8c4380f",
	Const: "localize_section",
	Type: "num → " +
		"num → " +
		"sobolev_localization(A) → " +
		"(A → num → complex) → " +
		"localization_index → " +
		"complex",
	Deps: []registry.EntryLike{
		SobolevLocalizationData.Fields[0],
		SobolevLocalizationData.Fields[1],
		SobolevLocalizationData.Fields[2],
		LocalizationIndexData.Fields[0],
		LocalizationIndexData.Fields[1],
		LocalizationIndexData.Fields[2],
	},
	Equations: []string{
		"∀n r:num. ∀D:sobolev_localization(A). ∀f:(A → num → complex). ∀z:localization_index. " +
			"    localize_section(n, r, D, f, z) = " +
			"    COND(z.chart < D.count ∧ z.fiber < r, " +
			"        torus_coefficients(n, " +
			"            torus_periodize(n, " +
			"                λy:(num → real). " +
			"                    COND(y ∈ image(snd(D.charts(z.chart)), fst(D.charts(z.chart))), " +
			"                        complex_of_real(D.partition(z.chart, " +
			"                                inverse_on(fst(D.charts(z.chart)), " +
			"                                    snd(D.charts(z.chart)), " +
			"                                    y))) * " +
			"                        f(inverse_on(fst(D.charts(z.chart)), snd(D.charts(z.chart)), y), " +
			"                            z.fiber), " +
			"                        complex_of_real(&0))), " +
			"            z.freq), " +
			"        complex_of_real(&0))",
	},
})}

var SectionSobolevModuleDef = sectionSobolevModuleDefThm{family.Define(registry.DefEntry{
	Name:  "SectionSobolevModuleDef",
	Key:   "prop_53af8b5188dfd7e2",
	Const: "section_sobolev_module",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"sobolev_localization(A) → " +
		"int → " +
		"module_ops(complex, localization_index → complex)",
	Deps: []registry.EntryLike{
		localizationModuleDef,
		LocalizationNormDef,
		LocalizeSectionDef,
		SmoothSectionDef,
		SobolevLocalizationData.Fields[0],
		SobolevLocalizationData.Fields[1],
		SobolevLocalizationData.Fields[2],
	},
	Equations: []string{
		"∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀D:sobolev_localization(A). ∀s:int. " +
			"    section_sobolev_module(M, E, D, s) = " +
			"    restrict_module(localization_sequence_module(M.dim, E.size, D.count, s), " +
			"        closure(norm_topology(localization_sequence_module(M.dim, E.size, D.count, s), " +
			"                localization_sequence_norm(M.dim, E.size, D.count, s)), " +
			"            image(localize_section(M.dim, E.size, D), " +
			"                {f:(A → num → complex) | smooth_projected_section(M, E, f)})))",
	},
})}

var sectionChangeDef = sectionChangeDefThm{family.Define(registry.DefEntry{
	Name:  "sectionChangeDef",
	Key:   "prop_d5971361afd4585a",
	Const: "section_coordinate_change",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"sobolev_localization(A) → " +
		"sobolev_localization(A) → " +
		"int → " +
		"(localization_index → complex) → " +
		"(localization_index → complex)",
	Deps: []registry.EntryLike{
		SectionSobolevModuleDef,
		LocalizeSectionDef,
		SmoothSectionDef,
		LocalizationNormDef,
		SobolevLocalizationData.Fields[0],
		SobolevLocalizationData.Fields[1],
		SobolevLocalizationData.Fields[2],
	},
	Equations: []string{
		"∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀D₁ D₂:sobolev_localization(A). ∀s:int. " +
			"    section_coordinate_change(M, E, D₁, D₂, s) = " +
			"    εL:((localization_index → complex) → localization_index → complex). " +
			"        L ∈ " +
			"        (operator_module(section_sobolev_module(M, E, D₁, s), " +
			"                localization_sequence_norm(M.dim, E.size, D₁.count, s), " +
			"                section_sobolev_module(M, E, D₂, s), " +
			"                localization_sequence_norm(M.dim, E.size, D₂.count, s))).carrier ∧ " +
			"        ∀f:(A → num → complex). " +
			"            smooth_projected_section(M, E, f) ⇒ " +
			"            L(localize_section(M.dim, E.size, D₁, f)) = localize_section(M.dim, E.size, D₂, f)",
	},
})}

var sectionMultiplyDef = sectionMultiplyDefThm{family.Define(registry.DefEntry{
	Name:  "sectionMultiplyDef",
	Key:   "prop_4683e9b1e5ecb626",
	Const: "section_sobolev_multiply",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"sobolev_localization(A) → " +
		"int → " +
		"(A → complex) → " +
		"(localization_index → complex) → " +
		"(localization_index → complex)",
	Deps: []registry.EntryLike{
		SectionSobolevModuleDef,
		LocalizationNormDef,
		SmoothSectionDef,
		LocalizeSectionDef,
		SobolevLocalizationData.Fields[0],
		SobolevLocalizationData.Fields[1],
		SobolevLocalizationData.Fields[2],
	},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀D:sobolev_localization(A). " +
			"∀s:int. " +
			"∀a:(A → complex). " +
			"    section_sobolev_multiply(M, E, D, s, a) = " +
			"    εL:((localization_index → complex) → localization_index → complex). " +
			"        L ∈ " +
			"        (operator_module(section_sobolev_module(M, E, D, s), " +
			"                localization_sequence_norm(M.dim, E.size, D.count, s), " +
			"                section_sobolev_module(M, E, D, s), " +
			"                localization_sequence_norm(M.dim, E.size, D.count, s))).carrier ∧ " +
			"        ∀f:(A → num → complex). " +
			"            smooth_projected_section(M, E, f) ⇒ " +
			"            L(localize_section(M.dim, E.size, D, f)) = " +
			"            localize_section(M.dim, E.size, D, λx:A. λj:num. a(x) * f(x, j))",
	},
})}

var sectionMatrixActionDef = sectionMatrixActionDefThm{family.Define(registry.DefEntry{
	Name:  "sectionMatrixActionDef",
	Key:   "prop_a1485b9b741e7c36",
	Const: "section_matrix_action",
	Type:  "num → num → (A → num → num → complex) → (A → num → complex) → A → num → complex",
	Equations: []string{
		"∀r t:num. ∀B:(A → num → num → complex). ∀f:(A → num → complex). ∀x:A. ∀i:num. " +
			"    section_matrix_action(r, t, B, f, x, i) = " +
			"    COND(i < t, " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {j:num | j < r}, " +
			"            λj:num. B(x, i, j) * f(x, j)), " +
			"        complex_of_real(&0))",
	},
})}

var componentSmoothDef = componentSmoothDefThm{family.Define(registry.DefEntry{
	Name:  "componentSmoothDef",
	Key:   "prop_9121a9a1bee5b246",
	Const: "torus_component_smooth",
	Type:  "num → num → ((num → real) → num → complex) → bool",
	Equations: []string{
		"∀n r:num. ∀f:((num → real) → num → complex). " +
			"    torus_component_smooth(n, r, f) ⇔ " +
			"    (∀j:num. j < r ⇒ torus_smooth(n, λx:(num → real). f(x, j))) ∧ " +
			"    (∀j:num. r ≤ j ⇒ ∀x:(num → real). f(x, j) = complex_of_real(&0))",
	},
})}

var componentCodeDef = componentCodeDefThm{family.Define(registry.DefEntry{
	Name:  "componentCodeDef",
	Key:   "prop_2d7a92b6be9f1dad",
	Const: "torus_component_code",
	Type:  "num → num → ((num → real) → num → complex) → localization_index → complex",
	Deps: []registry.EntryLike{
		LocalizationIndexData.Fields[0],
		LocalizationIndexData.Fields[1],
		LocalizationIndexData.Fields[2],
	},
	Equations: []string{
		"∀n r:num. ∀f:((num → real) → num → complex). ∀z:localization_index. " +
			"    torus_component_code(n, r, f, z) = " +
			"    COND(z.chart = 0 ∧ z.fiber < r, " +
			"        torus_coefficients(n, λx:(num → real). f(x, z.fiber), z.freq), " +
			"        complex_of_real(&0))",
	},
})}

var chartExtensionSeedDef = chartExtensionSeedDefThm{family.Define(registry.DefEntry{
	Name:  "chartExtensionSeedDef",
	Key:   "prop_1d8a435dbab13f1f",
	Const: "chart_extension_seed",
	Type: "projection_bundle_ops(A) → " +
		"prod(set(A), A → num → real) → " +
		"(A → real) → " +
		"((num → real) → num → complex) → " +
		"A → " +
		"num → " +
		"complex",
	Equations: []string{
		"∀E:projection_bundle_ops(A). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀χ:(A → real). " +
			"∀f:((num → real) → num → complex). " +
			"∀x:A. " +
			"∀j:num. " +
			"    chart_extension_seed(E, c, χ, f, x, j) = " +
			"    COND(x ∈ fst(c) ∧ j < E.size, " +
			"        complex_of_real(χ(x)) * " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {l:num | l < E.size}, " +
			"            λl:num. E.projection(x, j, l) * f(snd(c)(x), l)), " +
			"        complex_of_real(&0))",
	},
})}

var chartExtensionDef = chartExtensionDefThm{family.Define(registry.DefEntry{
	Name:  "chartExtensionDef",
	Key:   "prop_5e2213b05fef8bf",
	Const: "section_chart_extension",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"sobolev_localization(A) → " +
		"int → " +
		"prod(set(A), A → num → real) → " +
		"(A → real) → " +
		"(localization_index → complex) → " +
		"(localization_index → complex)",
	Deps: []registry.EntryLike{
		componentSmoothDef,
		componentCodeDef,
		chartExtensionSeedDef,
		SectionSobolevModuleDef,
		LocalizationNormDef,
		LocalizeSectionDef,
		SobolevLocalizationData.Fields[0],
		SobolevLocalizationData.Fields[1],
		SobolevLocalizationData.Fields[2],
	},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀D:sobolev_localization(A). " +
			"∀s:int. " +
			"∀c:prod(set(A), A → num → real). " +
			"∀χ:(A → real). " +
			"    section_chart_extension(M, E, D, s, c, χ) = " +
			"    εL:((localization_index → complex) → localization_index → complex). " +
			"        L ∈ " +
			"        (operator_module(localization_sequence_module(M.dim, E.size, 1, s), " +
			"                localization_sequence_norm(M.dim, E.size, 1, s), " +
			"                section_sobolev_module(M, E, D, s), " +
			"                localization_sequence_norm(M.dim, E.size, D.count, s))).carrier ∧ " +
			"        ∀f:((num → real) → num → complex). " +
			"            torus_component_smooth(M.dim, E.size, f) ⇒ " +
			"            L(torus_component_code(M.dim, E.size, f)) = " +
			"            localize_section(M.dim, E.size, D, chart_extension_seed(E, c, χ, f))",
	},
})}

var chartRestrictionDef = chartRestrictionDefThm{family.Define(registry.DefEntry{
	Name:  "chartRestrictionDef",
	Key:   "prop_5f775e11a3c48f88",
	Const: "section_chart_restriction",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"sobolev_localization(A) → " +
		"int → " +
		"prod(set(A), A → num → real) → " +
		"(A → real) → " +
		"(localization_index → complex) → " +
		"(localization_index → complex)",
	Deps: []registry.EntryLike{
		SectionSobolevModuleDef,
		LocalizationNormDef,
		LocalizeSectionDef,
		SmoothSectionDef,
		SobolevLocalizationData.Fields[0],
		SobolevLocalizationData.Fields[1],
		SobolevLocalizationData.Fields[2],
	},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀D:sobolev_localization(A). " +
			"∀s:int. " +
			"∀c:prod(set(A), A → num → real). " +
			"∀χ:(A → real). " +
			"    section_chart_restriction(M, E, D, s, c, χ) = " +
			"    εL:((localization_index → complex) → localization_index → complex). " +
			"        L ∈ " +
			"        (operator_module(section_sobolev_module(M, E, D, s), " +
			"                localization_sequence_norm(M.dim, E.size, D.count, s), " +
			"                localization_sequence_module(M.dim, E.size, 1, s), " +
			"                localization_sequence_norm(M.dim, E.size, 1, s))).carrier ∧ " +
			"        ∀f:(A → num → complex). " +
			"            smooth_projected_section(M, E, f) ⇒ " +
			"            L(localize_section(M.dim, E.size, D, f)) = " +
			"            localize_section(M.dim, " +
			"                E.size, " +
			"                sobolev_localization_data(1, λi:num. c, λi:num. χ), " +
			"                f)",
	},
})}
