package sobolev_section

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/hilbert_space"
	"github.com/euc-ai/xugo/library/proofs/analysis/sequence_hilbert"
	"github.com/euc-ai/xugo/library/proofs/analysis/torus_sobolev"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var LocalizationExists = localizationExistsThm{family.Add(registry.ProofEntry{
	Name: "LocalizationExists",
	Key:  "prop_7e8767d3e975cbdf",
	Deps: []registry.EntryLike{
		smooth_manifold.PartitionOfUnity,
		smooth_manifold.PartitionOfUnityDef,
		smooth_manifold.AtlasDef,
		smooth_manifold.AtlasMemberCompatible,
		smooth_manifold.ChartRestrict,
		smooth_manifold.CompatibleChartDef,
		vec_smooth.SmoothMapCompose,
		vec_smooth.LinearSmoothMap,
		continuous.HomeomorphismCompose,
	},
	Build: family.Card(
		Statement{
			Binders:    "∀M:smooth_manifold_on(A).",
			Hypotheses: []string{"compact_in(M.topology, ⋃M.topology)"},
			Conclusion: "∃D:sobolev_localization(A). sobolev_localization_on(M, D)",
		},
		"Around each point restrict a compatible atlas chart to a small ball and rescale it affinely "+
			"into torus_small_box — the filler's promotion: a compatible chart restricted to an open "+
			"subdomain and post-composed with a Euclidean diffeomorphism of its image stays compatible "+
			"(ChartRestrict, CompatibleChartDef, SmoothMapCompose, LinearSmoothMap, HomeomorphismCompose). "+
			"PartitionOfUnity over K = ⋃M.topology and these chart domains gives finitely many smooth "+
			"weights, each supported in one domain, summing to one on ⋃M.topology (PartitionOfUnityDef). "+
			"Choose a chart for each weight and set the partition entries to zero at and past the count."),
})}

var FiniteRankSequenceNorm = finiteRankSequenceNormThm{family.Add(registry.ProofEntry{
	Name: "FiniteRankSequenceNorm",
	Key:  "prop_a73f7d0a247050f9",
	Deps: []registry.EntryLike{sequence_hilbert.NormSquaredFiniteSup},
	Build: family.Card(
		Statement{
			Binders:    "∀n r N:num. ∀s:int. ∀u:(localization_index → complex).",
			Hypotheses: []string{"u ∈ (localization_sequence_module(n, r, N, s)).carrier"},
			Conclusion: "real_pow(localization_sequence_norm(n, r, N, s, u), 2) = " +
				"real_sum({i:num | i < N}, " +
				"    λi:num. " +
				"        real_sum({j:num | j < r}, " +
				"            λj:num. real_pow(sobolev_norm(n, s, λk:(num → int). u(mk_loc_index(i, j, k))), 2)))",
		},
		"A finite sum over chart and fibre indices commutes with the nonnegative finite-frequency sum."),
})}

var SmoothLocalization = smoothLocalizationThm{family.Add(registry.ProofEntry{
	Name: "SmoothLocalization",
	Key:  "prop_7b57a9904711f9af",
	Deps: []registry.EntryLike{
		torus_sobolev.PeriodizedZeroExtensionSmooth,
		torus_sobolev.RapidIffAllSobolev,
	},
	Build: family.Card(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀E:projection_bundle_ops(A). " +
				"∀D:sobolev_localization(A). " +
				"∀s:int. " +
				"∀f:(A → num → complex).",
			Hypotheses: []string{
				"smooth_projection_bundle(M, E)",
				"sobolev_localization_on(M, D)",
				"smooth_projected_section(M, E, f)",
			},
			Conclusion: "localize_section(M.dim, E.size, D, f) ∈ (section_sobolev_module(M, E, D, s)).carrier",
		},
		"Each cutoff component extends smoothly by zero and periodically; its Fourier sequence "+
			"is rapidly decreasing and hence belongs to every integer-order weighted space."),
})}

var SectionHilbert = sectionHilbertThm{family.Add(registry.ProofEntry{
	Name: "SectionHilbert",
	Key:  "prop_d1416212f6abc85a",
	Reading: "The vectors are normalized frequency arrays in the closure of the localized " +
		"smooth image. This statement does not give pointwise representatives at low or " +
		"negative regularity. Empty bases and zero projections give the zero Hilbert space.",
	Deps: []registry.EntryLike{
		SmoothLocalization,
		sequence_hilbert.WeightedHilbert,
		hilbert_space.ClosedSubspace,
	},
	Build: family.Card(
		Statement{
			Binders: "∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀D:sobolev_localization(A). ∀s:int.",
			Hypotheses: []string{
				"smooth_projection_bundle(M, E)",
				"sobolev_localization_on(M, D)",
			},
			Conclusion: "complex_hilbert_space(section_sobolev_module(M, E, D, s), " +
				"    localization_sequence_inner(M.dim, E.size, D.count, s))",
		},
		"Smooth localized sections form a vector subspace of a finite-component "+
			"weighted Hilbert space; its closure is a closed Hilbert subspace."),
})}

var SectionSmoothDense = sectionSmoothDenseThm{family.Add(registry.ProofEntry{
	Name: "SectionSmoothDense",
	Key:  "prop_5279331f55eba85",
	Deps: []registry.EntryLike{SectionHilbert},
	Build: family.Card(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀E:projection_bundle_ops(A). " +
				"∀D:sobolev_localization(A). " +
				"∀s:int. " +
				"∀u:(localization_index → complex). " +
				"∀ε:real.",
			Hypotheses: []string{
				"&0 < ε",
				"smooth_projection_bundle(M, E)",
				"sobolev_localization_on(M, D)",
				"u ∈ (section_sobolev_module(M, E, D, s)).carrier",
			},
			Conclusion: "∃f:(A → num → complex). " +
				"    smooth_projected_section(M, E, f) ∧ " +
				"    localization_sequence_norm(M.dim, " +
				"        E.size, " +
				"        D.count, " +
				"        s, " +
				"        λz:localization_index. u(z) - localize_section(M.dim, E.size, D, f, z)) < " +
				"    ε",
		},
		"Membership in the closure means every norm ball meets the localized smooth section subspace."),
})}

var SectionNormEquivalence = sectionNormEquivalenceThm{family.Add(registry.ProofEntry{
	Name: "SectionNormEquivalence",
	Key:  "prop_5a457c294ada5fac",
	Deps: []registry.EntryLike{
		torus_sobolev.LocalPullback,
		torus_sobolev.SmoothMultiplier,
		FiniteRankSequenceNorm,
	},
	Build: family.Card(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀E:projection_bundle_ops(A). " +
				"∀D₁ D₂:sobolev_localization(A). " +
				"∀s:int.",
			Hypotheses: []string{
				"smooth_projection_bundle(M, E)",
				"sobolev_localization_on(M, D₁)",
				"sobolev_localization_on(M, D₂)",
			},
			Conclusion: "∃C:real. " +
				"    &0 < C ∧ " +
				"    ∀f:(A → num → complex). " +
				"        smooth_projected_section(M, E, f) ⇒ " +
				"        localization_sequence_norm(M.dim, " +
				"            E.size, " +
				"            D₂.count, " +
				"            s, " +
				"            localize_section(M.dim, E.size, D₂, f)) ≤ " +
				"        C * " +
				"        localization_sequence_norm(M.dim, " +
				"            E.size, " +
				"            D₁.count, " +
				"            s, " +
				"            localize_section(M.dim, E.size, D₁, f))",
		},
		"Insert the source partition into each target chart. Every overlap is a compactly supported "+
			"change of coordinates, and the finite sum of local pullback bounds gives the norm comparison."),
})}

var SectionCoordinateIsomorphism = sectionCoordinateIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "SectionCoordinateIsomorphism",
	Key:  "prop_cba73c384c57b221",
	Deps: []registry.EntryLike{SectionNormEquivalence, SectionSmoothDense, SectionHilbert},
	Build: family.Card(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀E:projection_bundle_ops(A). " +
				"∀D₁ D₂:sobolev_localization(A). " +
				"∀s:int.",
			Hypotheses: []string{
				"smooth_projection_bundle(M, E)",
				"sobolev_localization_on(M, D₁)",
				"sobolev_localization_on(M, D₂)",
			},
			Conclusion: "bounded_operator(section_sobolev_module(M, E, D₁, s), " +
				"    localization_sequence_norm(M.dim, E.size, D₁.count, s), " +
				"    section_sobolev_module(M, E, D₂, s), " +
				"    localization_sequence_norm(M.dim, E.size, D₂.count, s), " +
				"    section_coordinate_change(M, E, D₁, D₂, s)) ∧ " +
				"(∀f:(A → num → complex). " +
				"    smooth_projected_section(M, E, f) ⇒ " +
				"    section_coordinate_change(M, E, D₁, D₂, s)(localize_section(M.dim, E.size, D₁, f)) = " +
				"    localize_section(M.dim, E.size, D₂, f)) ∧ " +
				"(∀u:(localization_index → complex). " +
				"    u ∈ (section_sobolev_module(M, E, D₁, s)).carrier ⇒ " +
				"    section_coordinate_change(M, E, D₂, D₁, s)(section_coordinate_change(M, E, D₁, D₂, s)(u)) = " +
				"    u)",
		},
		"The two norm comparisons extend the identity on smooth sections "+
			"in both directions; density makes their composites the identity."),
})}

var SectionOrderInclusion = sectionOrderInclusionThm{family.Add(registry.ProofEntry{
	Name: "SectionOrderInclusion",
	Key:  "prop_9df50ce3c457d514",
	Deps: []registry.EntryLike{
		torus_sobolev.SobolevInclusion,
		SectionSmoothDense,
		FiniteRankSequenceNorm,
	},
	Build: family.Card(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀E:projection_bundle_ops(A). " +
				"∀D:sobolev_localization(A). " +
				"∀s t:int.",
			Hypotheses: []string{
				"smooth_projection_bundle(M, E)",
				"sobolev_localization_on(M, D)",
				"s ≤ t",
			},
			Conclusion: "bounded_operator(section_sobolev_module(M, E, D, t), " +
				"    localization_sequence_norm(M.dim, E.size, D.count, t), " +
				"    section_sobolev_module(M, E, D, s), " +
				"    localization_sequence_norm(M.dim, E.size, D.count, s), " +
				"    λu:(localization_index → complex). u)",
		},
		"The ambient sequence inclusion is bounded and sends "+
			"the dense smooth image into the weaker closed subspace."),
})}

var SectionRellich = sectionRellichThm{family.Add(registry.ProofEntry{
	Name: "SectionRellich",
	Key:  "prop_46898ca1b7ec2f6b",
	Deps: []registry.EntryLike{
		torus_sobolev.Rellich,
		SectionOrderInclusion,
		SectionHilbert,
		FiniteRankSequenceNorm,
	},
	Build: family.Card(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀E:projection_bundle_ops(A). " +
				"∀D:sobolev_localization(A). " +
				"∀s t:int.",
			Hypotheses: []string{
				"smooth_projection_bundle(M, E)",
				"sobolev_localization_on(M, D)",
				"s < t",
			},
			Conclusion: "compact_operator(section_sobolev_module(M, E, D, t), " +
				"    localization_sequence_norm(M.dim, E.size, D.count, t), " +
				"    section_sobolev_module(M, E, D, s), " +
				"    localization_sequence_norm(M.dim, E.size, D.count, s), " +
				"    λu:(localization_index → complex). u)",
		},
		"Finite chart and fibre sums of torus Rellich inclusions are compact; restriction to "+
			"the closed section subspaces and the order-inclusion theorem give the global result."),
})}

var SectionSobolevEmbedding = sectionSobolevEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "SectionSobolevEmbedding",
	Key:  "prop_78d3c05e21731fc4",
	Reading: "Uniqueness is pointwise because k is nonnegative and the partition " +
		"sums to one on the manifold. Zero values outside the base carrier and " +
		"beyond the ambient fibre dimension are part of the section predicate.",
	Deps: []registry.EntryLike{torus_sobolev.SobolevEmbedding, SectionSmoothDense},
	Build: family.Card(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀E:projection_bundle_ops(A). " +
				"∀D:sobolev_localization(A). " +
				"∀s:int. " +
				"∀k:num. " +
				"∀u:(localization_index → complex).",
			Hypotheses: []string{
				"smooth_projection_bundle(M, E)",
				"sobolev_localization_on(M, D)",
				"int_of_num(M.dim + 2 * k) < int_of_num(2) * s",
				"u ∈ (section_sobolev_module(M, E, D, s)).carrier",
			},
			Conclusion: "∃!f:(A → num → complex). " +
				"    projected_section_class(M, E, k, f) ∧ localize_section(M.dim, E.size, D, f) = u",
		},
		"Apply finite-component Sobolev embedding in each chart, pass the projection and "+
			"overlap identities to the uniform limits, then reassemble with the partition."),
})}

var SectionSmoothRegularity = sectionSmoothRegularityThm{family.Add(registry.ProofEntry{
	Name: "SectionSmoothRegularity",
	Key:  "prop_efb206acf6c27edf",
	Deps: []registry.EntryLike{SectionSobolevEmbedding, SmoothLocalization},
	Build: family.Card(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀E:projection_bundle_ops(A). " +
				"∀D:sobolev_localization(A). " +
				"∀u:(localization_index → complex).",
			Hypotheses: []string{
				"smooth_projection_bundle(M, E)",
				"sobolev_localization_on(M, D)",
			},
			Conclusion: "(∀s:int. u ∈ (section_sobolev_module(M, E, D, s)).carrier) ⇔ " +
				"∃f:(A → num → complex). " +
				"    smooth_projected_section(M, E, f) ∧ localize_section(M.dim, E.size, D, f) = u",
		},
		"All orders supply arbitrarily many derivatives of the same compatible local "+
			"realization; conversely smooth localizations have rapid Fourier decay."),
})}

var SectionSmoothMultiplier = sectionSmoothMultiplierThm{family.Add(registry.ProofEntry{
	Name: "SectionSmoothMultiplier",
	Key:  "prop_9cfcc92dadeee808",
	Deps: []registry.EntryLike{torus_sobolev.SmoothMultiplier, SectionSmoothDense, SectionHilbert},
	Build: family.Card(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀E:projection_bundle_ops(A). " +
				"∀D:sobolev_localization(A). " +
				"∀s:int. " +
				"∀a:(A → complex).",
			Hypotheses: []string{
				"smooth_projection_bundle(M, E)",
				"sobolev_localization_on(M, D)",
				"smooth_manifold_function(M, λx:A. re(a(x)))",
				"smooth_manifold_function(M, λx:A. im(a(x)))",
			},
			Conclusion: "bounded_operator(section_sobolev_module(M, E, D, s), " +
				"    localization_sequence_norm(M.dim, E.size, D.count, s), " +
				"    section_sobolev_module(M, E, D, s), " +
				"    localization_sequence_norm(M.dim, E.size, D.count, s), " +
				"    section_sobolev_multiply(M, E, D, s, a)) ∧ " +
				"(∀f:(A → num → complex). " +
				"    smooth_projected_section(M, E, f) ⇒ " +
				"    section_sobolev_multiply(M, E, D, s, a, localize_section(M.dim, E.size, D, f)) = " +
				"    localize_section(M.dim, E.size, D, λx:A. λj:num. a(x) * f(x, j)))",
		},
		"Cut off the scalar function in each chart and apply the torus multiplier "+
			"bound; extend by density. This includes every smooth partition cutoff."),
})}

var SectionBundleIsomorphism = sectionBundleIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "SectionBundleIsomorphism",
	Key:  "prop_352bad89ef538f01",
	Deps: []registry.EntryLike{torus_sobolev.SmoothMultiplier, SectionSmoothDense, SectionHilbert},
	Build: family.Card(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀E F:projection_bundle_ops(A). " +
				"∀D:sobolev_localization(A). " +
				"∀s:int. " +
				"∀B C:(A → num → num → complex).",
			Hypotheses: []string{
				"smooth_projection_bundle(M, E)",
				"sobolev_localization_on(M, D)",
				"smooth_projection_bundle(M, F)",
				"smooth_projection_map(M, E, F, B)",
				"smooth_projection_map(M, F, E, C)",
				"∀x:A. ∀i j:num. " +
					"    x ∈ ⋃M.topology ∧ i < E.size ∧ j < E.size ⇒ " +
					"    module_sum(complex_add, " +
					"        complex_of_real(&0), " +
					"        {l:num | l < F.size}, " +
					"        λl:num. C(x, i, l) * B(x, l, j)) = " +
					"    E.projection(x, i, j)",
				"∀x:A. ∀i j:num. " +
					"    x ∈ ⋃M.topology ∧ i < F.size ∧ j < F.size ⇒ " +
					"    module_sum(complex_add, " +
					"        complex_of_real(&0), " +
					"        {l:num | l < E.size}, " +
					"        λl:num. B(x, i, l) * C(x, l, j)) = " +
					"    F.projection(x, i, j)",
			},
			Conclusion: "∃L R:((localization_index → complex) → localization_index → complex). " +
				"    bounded_operator(section_sobolev_module(M, E, D, s), " +
				"        localization_sequence_norm(M.dim, E.size, D.count, s), " +
				"        section_sobolev_module(M, F, D, s), " +
				"        localization_sequence_norm(M.dim, F.size, D.count, s), " +
				"        L) ∧ " +
				"    bounded_operator(section_sobolev_module(M, F, D, s), " +
				"        localization_sequence_norm(M.dim, F.size, D.count, s), " +
				"        section_sobolev_module(M, E, D, s), " +
				"        localization_sequence_norm(M.dim, E.size, D.count, s), " +
				"        R) ∧ " +
				"    (∀f:(A → num → complex). " +
				"        smooth_projected_section(M, E, f) ⇒ " +
				"        L(localize_section(M.dim, E.size, D, f)) = " +
				"        localize_section(M.dim, F.size, D, section_matrix_action(E.size, F.size, B, f))) ∧ " +
				"    (∀f:(A → num → complex). " +
				"        smooth_projected_section(M, F, f) ⇒ " +
				"        R(localize_section(M.dim, F.size, D, f)) = " +
				"        localize_section(M.dim, E.size, D, section_matrix_action(F.size, E.size, C, f))) ∧ " +
				"    (∀u:(localization_index → complex). " +
				"        u ∈ (section_sobolev_module(M, E, D, s)).carrier ⇒ R(L(u)) = u) ∧ " +
				"    (∀u:(localization_index → complex). " +
				"        u ∈ (section_sobolev_module(M, F, D, s)).carrier ⇒ L(R(u)) = u)",
		},
		"Each finite matrix entry acts as a smooth local multiplier. The pointwise "+
			"inverse identities extend by density, so different projection presentations "+
			"of an identified bundle give boundedly isomorphic Sobolev spaces."),
})}

var ComponentFourierDense = componentFourierDenseThm{family.Add(registry.ProofEntry{
	Name: "ComponentFourierDense",
	Key:  "prop_647c479e47bf12c6",
	Deps: []registry.EntryLike{sequence_hilbert.FiniteSupportDense, FiniteRankSequenceNorm},
	Build: family.Card(
		Statement{
			Binders:    "∀n r:num. ∀s:int. ∀u:(localization_index → complex). ∀ε:real.",
			Hypotheses: []string{"&0 < ε", "u ∈ (localization_sequence_module(n, r, 1, s)).carrier"},
			Conclusion: "∃f:((num → real) → num → complex). " +
				"    torus_component_smooth(n, r, f) ∧ " +
				"    localization_sequence_norm(n, " +
				"        r, " +
				"        1, " +
				"        s, " +
				"        λz:localization_index. u(z) - torus_component_code(n, r, f, z)) < " +
				"    ε",
		},
		"Truncate the finitely many component sequences and synthesize their finite "+
			"Fourier series; the finite-component norm identity combines the errors."),
})}

var SectionChartExtension = sectionChartExtensionThm{family.Add(registry.ProofEntry{
	Name: "SectionChartExtension",
	Key:  "prop_a9eb5e780cfba7ce",
	Reading: "The source contains arbitrary local vector-valued Sobolev sequences, " +
		"including negative orders. The extension is fixed by its action on dense smooth " +
		"data; compact chart support makes the cutoff and zero extension compatible.",
	Deps: []registry.EntryLike{
		torus_sobolev.LocalPullback,
		torus_sobolev.SmoothMultiplier,
		ComponentFourierDense,
		SectionHilbert,
	},
	Build: family.Card(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀E:projection_bundle_ops(A). " +
				"∀D:sobolev_localization(A). " +
				"∀s:int. " +
				"∀c:prod(set(A), A → num → real). " +
				"∀χ:(A → real).",
			Hypotheses: []string{
				"smooth_projection_bundle(M, E)",
				"sobolev_localization_on(M, D)",
				"compatible_chart(M, c)",
				"image(snd(c), fst(c)) ⊆ torus_small_box(M.dim)",
				"smooth_manifold_function(M, χ)",
				"compact_in(M.topology, function_support(M.topology, &0, χ))",
				"function_support(M.topology, &0, χ) ⊆ fst(c)",
			},
			Conclusion: "bounded_operator(localization_sequence_module(M.dim, E.size, 1, s), " +
				"    localization_sequence_norm(M.dim, E.size, 1, s), " +
				"    section_sobolev_module(M, E, D, s), " +
				"    localization_sequence_norm(M.dim, E.size, D.count, s), " +
				"    section_chart_extension(M, E, D, s, c, χ)) ∧ " +
				"(∀f:((num → real) → num → complex). " +
				"    torus_component_smooth(M.dim, E.size, f) ⇒ " +
				"    section_chart_extension(M, E, D, s, c, χ)(torus_component_code(M.dim, E.size, f)) = " +
				"    localize_section(M.dim, E.size, D, chart_extension_seed(E, c, χ, f)))",
		},
		"Cut off and project a smooth local vector function, then extend it by zero in the "+
			"chart. Finite overlap pullback and smooth matrix-multiplier bounds give a bound at "+
			"every integer order, so density extends the map to arbitrary local Sobolev data."),
})}

var SectionChartRestriction = sectionChartRestrictionThm{family.Add(registry.ProofEntry{
	Name: "SectionChartRestriction",
	Key:  "prop_75017d9c32c29f13",
	Deps: []registry.EntryLike{
		torus_sobolev.LocalPullback,
		torus_sobolev.SmoothMultiplier,
		SectionSmoothDense,
		sequence_hilbert.WeightedHilbert,
	},
	Build: family.Card(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀E:projection_bundle_ops(A). " +
				"∀D:sobolev_localization(A). " +
				"∀s:int. " +
				"∀c:prod(set(A), A → num → real). " +
				"∀χ:(A → real).",
			Hypotheses: []string{
				"smooth_projection_bundle(M, E)",
				"sobolev_localization_on(M, D)",
				"compatible_chart(M, c)",
				"image(snd(c), fst(c)) ⊆ torus_small_box(M.dim)",
				"smooth_manifold_function(M, χ)",
				"compact_in(M.topology, function_support(M.topology, &0, χ))",
				"function_support(M.topology, &0, χ) ⊆ fst(c)",
			},
			Conclusion: "bounded_operator(section_sobolev_module(M, E, D, s), " +
				"    localization_sequence_norm(M.dim, E.size, D.count, s), " +
				"    localization_sequence_module(M.dim, E.size, 1, s), " +
				"    localization_sequence_norm(M.dim, E.size, 1, s), " +
				"    section_chart_restriction(M, E, D, s, c, χ)) ∧ " +
				"(∀f:(A → num → complex). " +
				"    smooth_projected_section(M, E, f) ⇒ " +
				"    section_chart_restriction(M, E, D, s, c, χ)(localize_section(M.dim, E.size, D, f)) = " +
				"    localize_section(M.dim, E.size, sobolev_localization_data(1, λi:num. c, λi:num. χ), f))",
		},
		"Insert the global partition into the cutoff chart expression and bound each overlap "+
			"pullback. Extend the resulting local Fourier data from the dense smooth global sections."),
})}

var SectionCoordinateOrderCompatible = sectionCoordinateOrderCompatibleThm{family.Add(registry.ProofEntry{
	Name: "SectionCoordinateOrderCompatible",
	Key:  "prop_f9634ec25a7a0f49",
	Deps: []registry.EntryLike{
		SectionCoordinateIsomorphism,
		SectionOrderInclusion,
		SectionSmoothDense,
	},
	Build: family.Card(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀E:projection_bundle_ops(A). " +
				"∀D₁ D₂:sobolev_localization(A). " +
				"∀s t:int. " +
				"∀u:(localization_index → complex).",
			Hypotheses: []string{
				"smooth_projection_bundle(M, E)",
				"sobolev_localization_on(M, D₁)",
				"sobolev_localization_on(M, D₂)",
				"s ≤ t",
				"u ∈ (section_sobolev_module(M, E, D₁, t)).carrier",
			},
			Conclusion: "section_coordinate_change(M, E, D₁, D₂, s, u) = " +
				"section_coordinate_change(M, E, D₁, D₂, t, u)",
		},
		"Both coordinate changes agree on the common dense smooth "+
			"subspace and are continuous into the weaker target order."),
})}
