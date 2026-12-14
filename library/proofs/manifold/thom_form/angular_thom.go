package thom_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/riemannian"
	"github.com/euc-ai/xugo/library/proofs/vector/angular_form"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_integral"
	"github.com/euc-ai/xugo/library/registry"
)

var AngularRepresentativeExistsUnique = angularRepresentativeExistsUniqueThm{family.Add(registry.ProofEntry{
	Name: "AngularRepresentativeExistsUnique",
	Key:  "prop_b055345d9e474657",
	Deps: []registry.EntryLike{
		localAngularDef,
		angularRepresentativeDef,
		riemannian.PositiveFrameExists,
		riemannian.LocalIsometryFrameChange,
		riemannian.LocalIsometryConnection,
		differential_form.FormAtlasExtension,
		vec_form.PfaffianCurvatureClosed,
	},
	Build: family.Card(
		Statement{
			Binders: "∀M:oriented_manifold_on(A). " +
				"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
				"∀m:num.",
			Hypotheses: []string{
				"riemannian_metric_on(M, g)",
				"M.dim = 2 * m + 2",
			},
			Conclusion: "∃ψ:(prod(set(prod(A, prod(set(A), A → num → real) → num → real)), " +
				"            prod(A, prod(set(A), A → num → real) → num → real) → num → real) → " +
				"        (num → real) → " +
				"        (num → num → real) → " +
				"        real). " +
				"    riemannian_angular_representative(M, g, ψ) ∧ " +
				"    (∀χ:(prod(set(prod(A, prod(set(A), A → num → real) → num → real)), " +
				"                prod(A, prod(set(A), A → num → real) → num → real) → num → real) → " +
				"            (num → real) → " +
				"            (num → num → real) → " +
				"            real). " +
				"        riemannian_angular_representative(M, g, χ) ⇒ χ = ψ)",
		},
		"In positive orthonormal tangent charts form B + tα and apply K to its normalized curvature "+
			"Pfaffian. Gauge covariance via LocalIsometryFrameChange and LocalIsometryConnection glues "+
			"these local forms by FormAtlasExtension; chartwise form extensionality gives uniqueness."),
})}

var AngularFormDerivative = angularFormDerivativeThm{family.Add(registry.ProofEntry{
	Name: "AngularFormDerivative",
	Key:  "prop_eaba2d89d38872fd",
	Deps: []registry.EntryLike{
		AngularRepresentativeExistsUnique,
		vec_form.PfaffianCurvatureClosed,
		vec_form.PfaffianUnitKernel,
		de_rham.HomotopyOperator,
	},
	Build: family.Card(
		Statement{
			Binders: "∀M:oriented_manifold_on(A). " +
				"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
				"∀m:num.",
			Hypotheses: []string{
				"riemannian_metric_on(M, g)",
				"M.dim = 2 * m + 2",
			},
			Conclusion: "manifold_exterior_derivative(«punctured manifold», " +
				"    M.dim - 1, " +
				"    riemannian_angular_form(M, g)) = " +
				"(λc:prod(set(prod(A, prod(set(A), A → num → real) → num → real)), " +
				"        prod(A, prod(set(A), A → num → real) → num → real) → num → real). " +
				"λy:(num → real). " +
				"λP:(num → num → real). " +
				"    -manifold_form_pullback(«punctured manifold», " +
				"        M, " +
				"        M.dim, " +
				"        (λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p)), " +
				"        riemannian_euler_form(M, g))(c, y, P))",
		},
		"The homotopy formula gives the endpoint Pfaffian difference. The initial endpoint is π * "+
			"e; at the final endpoint u is parallel, hence curvature kills u and its Pfaffian vanishes."),
})}

var AngularFormFiberIntegral = angularFormFiberIntegralThm{family.Add(registry.ProofEntry{
	Name: "AngularFormFiberIntegral",
	Key:  "prop_f663021a3ece93ff",
	Deps: []registry.EntryLike{
		AngularRepresentativeExistsUnique,
		frameFiberDef,
		angular_form.AngularVolumeDef,
	},
	Reading: "This is the explicit fiber identity, stronger than a sphere-integral assertion. " +
		"The first matrix column is radial; for rank two it gives (y₀dy₁−y₁dy₀)/(2π|y|²).",
	Build: family.Card(
		Statement{
			Binders: "∀M:oriented_manifold_on(A). " +
				"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
				"∀m:num. " +
				"∀c:prod(set(A), A → num → real). " +
				"∀E:((num → real) → num → num → real). " +
				"∀x:A.",
			Hypotheses: []string{
				"riemannian_metric_on(M, g)",
				"M.dim = 2 * m + 2",
				"positive_manifold_chart(M, c)",
				"riemannian_positive_frame(M, g, c, E)",
				"x ∈ fst(c)",
			},
			Conclusion: "manifold_form_pullback( " +
				"    euclidean_open_manifold(M.dim, {y:(num → real) | vec⟨M.dim⟩(y) ∧ y ≠ (λi:num. &0)}), " +
				"    «punctured manifold», " +
				"    M.dim - 1, " +
				"    thom_frame_fiber(M, c, E, x), " +
				"    riemannian_angular_form(M, g))( " +
				"    ({y:(num → real) | vec⟨M.dim⟩(y) ∧ y ≠ (λi:num. &0)}, λy:(num → real). y)) = " +
				"even_angular_volume(m)",
		},
		"On a fiber B vanishes and α=u(du)^T−(du)u^T. Expanding the matching Pfaffian of tα and "+
			"integrating its dt coefficient gives factorial(m)/(2π^(m + 1)) times det[y, P]/|y|^(2m + 2)."),
})}

var ThomRepresentativeExistsUnique = thomRepresentativeExistsUniqueThm{family.Add(registry.ProofEntry{
	Name: "ThomRepresentativeExistsUnique",
	Key:  "prop_87bb83c2141ade68",
	Deps: []registry.EntryLike{
		ThomFormDef,
		thomRepresentativeDef,
		AngularFormDerivative,
		differential_form.FormGlue,
		differential_form.WeightForm,
		differential_form.ExteriorDerivativeForm,
		differential_form.PullbackForm,
		differential_form.RestrictionExteriorDerivative,
		differential_form.RestrictionPullback,
		riemannian.EulerForm,
		riemannian.PairingChart,
		angular_form.RadialCutoffDef,
	},
	Build: family.Card(
		Statement{
			Binders: "∀M:oriented_manifold_on(A). " +
				"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
				"∀m:num. " +
				"∀a b:real. " +
				"∀ρ:(real → real).",
			Hypotheses: []string{
				"riemannian_metric_on(M, g)",
				"M.dim = 2 * m + 2",
				"radial_cutoff(a, b, ρ)",
			},
			Conclusion: "riemannian_thom_representative(M, g, a, ρ, riemannian_thom_form(M, g, a, ρ)) ∧ " +
				"(∀V:(prod(set(prod(A, prod(set(A), A → num → real) → num → real)), " +
				"            prod(A, prod(set(A), A → num → real) → num → real) → num → real) → " +
				"        (num → real) → " +
				"        (num → num → real) → " +
				"        real). " +
				"    riemannian_thom_representative(M, g, a, ρ, V) ⇒ V = riemannian_thom_form(M, g, a, ρ))",
		},
		"The punctured tangent bundle and the inner squared-norm disk {g(v,v) < a} are open sets "+
			"covering TM. On their overlap ρ = -1 is constant, so d(ρψ) = -dψ = π*e by "+
			"AngularFormDerivative, RestrictionExteriorDerivative, and RestrictionPullback. "+
			"differential_form.FormGlue directly identifies the glued family riemannian_thom_form(M, "+
			"g, a, ρ) as the unique global M.dim-form restricting to d(ρψ) and π*e."),
})}

var ThomClosed = thomClosedThm{family.Add(registry.ProofEntry{
	Name: "ThomClosed",
	Key:  "prop_6ce2c25701564e45",
	Deps: []registry.EntryLike{
		ThomRepresentativeExistsUnique,
		riemannian.EulerClosed,
		differential_form.ExteriorDerivativeSquareZero,
	},
	Build: family.Card(
		Statement{
			Binders: "∀M:oriented_manifold_on(A). " +
				"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
				"∀m:num. " +
				"∀a b:real. " +
				"∀ρ:(real → real).",
			Hypotheses: []string{
				"riemannian_metric_on(M, g)",
				"M.dim = 2 * m + 2",
				"radial_cutoff(a, b, ρ)",
			},
			Conclusion: "riemannian_thom_form(M, g, a, ρ) ∈ " +
				"cocycles(de_rham_complex(tangent_manifold(M)), M.dim)",
		},
		"Away from the zero section d²=0; on the inner disk use closedness "+
			"of e and pullback. Locality supplies the global closed form."),
})}

var ThomSupport = thomSupportThm{family.Add(registry.ProofEntry{
	Name: "ThomSupport",
	Key:  "prop_9b5e55c2e21924d3",
	Deps: []registry.EntryLike{ThomRepresentativeExistsUnique, differential_form.SupportDef},
	Build: family.Card(
		Statement{
			Binders: "∀M:oriented_manifold_on(A). " +
				"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
				"∀m:num. " +
				"∀a b:real. " +
				"∀ρ:(real → real).",
			Hypotheses: []string{
				"riemannian_metric_on(M, g)",
				"M.dim = 2 * m + 2",
				"radial_cutoff(a, b, ρ)",
			},
			Conclusion: "manifold_form_support(tangent_manifold(M), riemannian_thom_form(M, g, a, ρ)) ⊆ " +
				"{p:prod(A, prod(set(A), A → num → real) → num → real) | " +
				"    p ∈ tangent_bundle(M) ∧ riemannian_pairing(M, g, fst(p), snd(p), snd(p)) ≤ b}",
		},
		"Outside the outer squared radius both ρ and dρ vanish. "+
			"The closed disk contains the closure of the nonzero set."),
})}

var ThomCompactSupport = thomCompactSupportThm{family.Add(registry.ProofEntry{
	Name: "ThomCompactSupport",
	Key:  "prop_a38eee967f5e29cc",
	Deps: []registry.EntryLike{ThomSupport, riemannian.PairingDef},
	Build: family.Card(
		Statement{
			Binders: "∀M:oriented_manifold_on(A). " +
				"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
				"∀m:num. " +
				"∀a b:real. " +
				"∀ρ:(real → real).",
			Hypotheses: []string{
				"riemannian_metric_on(M, g)",
				"M.dim = 2 * m + 2",
				"radial_cutoff(a, b, ρ)",
				"compact_in(M.topology, ⋃M.topology)",
			},
			Conclusion: "compact_in(tangent_manifold(M).topology, " +
				"    manifold_form_support(tangent_manifold(M), riemannian_thom_form(M, g, a, ρ)))",
		},
		"A finite cover by relatively compact bundle charts and positive definiteness bound "+
			"the metric disk in each trivialization. Its closed subset supporting U is compact."),
})}

var ThomFiberIntegral = thomFiberIntegralThm{family.Add(registry.ProofEntry{
	Name: "ThomFiberIntegral",
	Key:  "prop_5cc72e907bd7e990",
	Deps: []registry.EntryLike{
		AngularFormFiberIntegral,
		ThomRepresentativeExistsUnique,
		vec_integral.EvenRadialIntegral,
	},
	Build: family.Card(
		Statement{
			Binders: "∀M:oriented_manifold_on(A). " +
				"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
				"∀m:num. " +
				"∀a b:real. " +
				"∀ρ:(real → real). " +
				"∀c:prod(set(A), A → num → real). " +
				"∀E:((num → real) → num → num → real). " +
				"∀x:A.",
			Hypotheses: []string{
				"riemannian_metric_on(M, g)",
				"M.dim = 2 * m + 2",
				"radial_cutoff(a, b, ρ)",
				"positive_manifold_chart(M, c)",
				"riemannian_positive_frame(M, g, c, E)",
				"x ∈ fst(c)",
			},
			Conclusion: "manifold_form_integral(euclidean_manifold(M.dim), " +
				"    manifold_form_pullback(euclidean_manifold(M.dim), " +
				"        tangent_manifold(M), " +
				"        M.dim, " +
				"        thom_frame_fiber(M, c, E, x), " +
				"        riemannian_thom_form(M, g, a, ρ))) = " +
				"&1",
		},
		"Insert the angular fiber identity into dρ∧ψ. EvenRadialIntegral cancels the radial "+
			"power and sphere-volume coefficient, leaving the endpoint difference ρ(∞)−ρ(0)=1."),
})}

var ThomZeroSection = thomZeroSectionThm{family.Add(registry.ProofEntry{
	Name: "ThomZeroSection",
	Key:  "prop_e02033e1bc1150d1",
	Deps: []registry.EntryLike{ThomRepresentativeExistsUnique, differential_form.PullbackCompose},
	Build: family.Card(
		Statement{
			Binders: "∀M:oriented_manifold_on(A). " +
				"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
				"∀m:num. " +
				"∀a b:real. " +
				"∀ρ:(real → real).",
			Hypotheses: []string{
				"riemannian_metric_on(M, g)",
				"M.dim = 2 * m + 2",
				"radial_cutoff(a, b, ρ)",
			},
			Conclusion: "manifold_form_pullback(M, " +
				"    tangent_manifold(M), " +
				"    M.dim, " +
				"    tangent_zero_section, " +
				"    riemannian_thom_form(M, g, a, ρ)) = " +
				"riemannian_euler_form(M, g)",
		},
		"The zero section lies in the inner disk, where U=π*e and π∘s₀=id."),
})}

var ThomSupportInEmbeddedDisk = thomSupportInEmbeddedDiskThm{family.Add(registry.ProofEntry{
	Name: "ThomSupportInEmbeddedDisk",
	Key:  "prop_ea2b4e05a77af83c",
	Deps: []registry.EntryLike{ThomSupport, riemannian.PairingDef},
	Build: family.Card(
		Statement{
			Binders: "∀M:oriented_manifold_on(A). " +
				"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
				"∀m:num. " +
				"∀N:num. " +
				"∀i:(A → num → real). " +
				"∀δ:real.",
			Hypotheses: []string{
				"riemannian_metric_on(M, g)",
				"M.dim = 2 * m + 2",
				"compact_in(M.topology, ⋃M.topology)",
				"smooth_manifold_map(M, euclidean_manifold(N), i)",
				"&0 < δ",
			},
			Conclusion: "∃a b:real. " +
				"    &0 < a ∧ " +
				"    a < b ∧ " +
				"    (∀ρ:(real → real). " +
				"        radial_cutoff(a, b, ρ) ⇒ " +
				"        manifold_form_support(tangent_manifold(M), riemannian_thom_form(M, g, a, ρ)) ⊆ " +
				"        embedded_tangent_disk(M, N, i, δ))",
		},
		"Compactness gives a uniform positive upper bound for |di(v)|² relative to g(v, v). "+
			"Choose b strictly below δ² divided by this bound, then any a between zero and b works."),
})}
