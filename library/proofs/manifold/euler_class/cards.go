package euler_class

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_betti"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_comparison"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/form_integral"
	"github.com/euc-ai/xugo/library/proofs/manifold/riemannian"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/manifold/tangent"
	"github.com/euc-ai/xugo/library/proofs/manifold/thom_form"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/registry"
)

var EulerMetricIndependent = eulerMetricIndependentThm{family.Add(registry.ProofEntry{
	Name: "EulerMetricIndependent",
	Key:  "prop_690e65c3a0073a2c",
	Deps: []registry.EntryLike{
		vec_form.PfaffianCurvatureClosed,
		de_rham.HomotopyOperator,
		riemannian.EulerZeroDimension,
	},
	Reading: "The cylinder carries the pullback of TM. Its rank remains " +
		"M.dim throughout the interpolation, even on a noncompact manifold.",
	Build: family.Card(
		Statement{
			Binders: "∀M:oriented_manifold_on(A). " +
				"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
				"∀m:num. " +
				"∀h:(prod(set(A), A → num → real) → (num → real) → num → num → real).",
			Hypotheses: []string{
				"riemannian_metric_on(M, g)",
				"M.dim = 2 * m",
				"riemannian_metric_on(M, h)",
			},
			Conclusion: "de_rham_class(M, M.dim, riemannian_euler_form(M, g)) = " +
				"de_rham_class(M, M.dim, riemannian_euler_form(M, h))",
		},
		"Interpolate the positive metrics and compare their orthonormal frame connections on "+
			"the cylinder. The curvature Pfaffian is closed there, so the homotopy operator gives "+
			"an exact difference of the endpoint Euler forms. In rank zero both forms are the unit."),
})}

var EulerClassRepresentative = eulerClassRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "EulerClassRepresentative",
	Key:  "prop_4acfdd3d14535fe",
	Deps: []registry.EntryLike{
		EulerClassDef,
		riemannian.RiemannianMetricExists,
		EulerMetricIndependent,
		riemannian.EulerOdd,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real).",
		Hypotheses: []string{"riemannian_metric_on(M, g)"},
		Conclusion: "de_rham_class(M, M.dim, riemannian_euler_form(M, g)) = tangent_euler_class(M)",
	},
		"Metric existence validates the choice in the definition. Compare the two classes by "+
			"metric independence in even dimension and by vanishing of both forms in odd dimension."),
})}

var EulerClassIn = eulerClassInThm{family.Add(registry.ProofEntry{
	Name: "EulerClassIn",
	Key:  "prop_27821ab94634e691",
	Deps: []registry.EntryLike{
		riemannian.RiemannianMetricExists,
		EulerClassDef,
		riemannian.EulerForm,
		riemannian.EulerClosed,
		de_rham.CocycleClosedForm,
		cochain_complex.CocycleOwnClass,
		cochain_complex.CohomologyClassCarrier,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:oriented_manifold_on(A).",
		Conclusion: "tangent_euler_class(M) ∈ de_rham_cohomology_module(M, M.dim).carrier",
	},
		"Use the metric chosen in the definition. Its closed Euler form is a "+
			"cocycle of top degree, so its coset belongs to the cohomology module."),
})}

var EulerClassOdd = eulerClassOddThm{family.Add(registry.ProofEntry{
	Name: "EulerClassOdd",
	Key:  "prop_6e0bfd7b5672f48c",
	Deps: []registry.EntryLike{
		riemannian.RiemannianMetricExists,
		EulerClassDef,
		riemannian.EulerOdd,
		cochain_complex.CohomologyClassCarrier,
	},
	Reading: "The coefficients are real. This makes no assertion about torsion in integral cohomology.",
	Build: family.Card(Statement{
		Binders:    "∀M:oriented_manifold_on(A).",
		Hypotheses: []string{"¬nat_even(M.dim)"},
		Conclusion: "tangent_euler_class(M) = de_rham_cohomology_module(M, M.dim).zero",
	},
		"The chosen metric has vanishing odd-order Pfaffian. "+
			"The class of the zero form is the zero of the quotient."),
})}

var EulerClassZeroDimension = eulerClassZeroDimensionThm{family.Add(registry.ProofEntry{
	Name: "EulerClassZeroDimension",
	Key:  "prop_5b6555ed42074c43",
	Deps: []registry.EntryLike{
		riemannian.RiemannianMetricExists,
		EulerClassDef,
		form_integral.OrientedZeroDimension,
		riemannian.EulerZeroDimension,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A).",
		Hypotheses: []string{"M.dim = 0"},
		Conclusion: "tangent_euler_class(M) = de_rham_class(M, 0, manifold_form_unit(M))",
	},
		"Every zero-dimensional atlas is oriented. For any metric the empty Pfaffian gives the unit form."),
})}

var EulerClassNaturality = eulerClassNaturalityThm{family.Add(registry.ProofEntry{
	Name: "EulerClassNaturality",
	Key:  "prop_a225714f40f1e32",
	Deps: []registry.EntryLike{
		form_integral.OrientedDiffeomorphismDef,
		riemannian.RiemannianMetricExists,
		riemannian.LocalIsometryCurvaturePfaffian,
		riemannian.EulerPositiveChart,
		riemannian.EulerClosed,
		EulerClassRepresentative,
		de_rham.PullbackCochain,
		cochain_complex.CohomologyMapCoset,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B).",
		Hypotheses: []string{"oriented_diffeomorphism(M, N, f)"},
		Conclusion: "de_rham_pullback(M, N, M.dim, f, tangent_euler_class(N)) = tangent_euler_class(M)",
	},
		"Pull a metric on N back along the diffeomorphism. In positive frames the local isometry formula "+
			"has determinant factor one, so the Euler forms agree under pullback. Pass to their classes."),
})}

var EulerClassOrientationReversal = eulerClassOrientationReversalThm{family.Add(registry.ProofEntry{
	Name: "EulerClassOrientationReversal",
	Key:  "prop_13d2d663aa066759",
	Deps: []registry.EntryLike{
		form_integral.ReflectedAtlas,
		de_rham.DeRhamComplexChartInvariant,
		riemannian.RiemannianMetricExists,
		riemannian.MetricAtlasInvariant,
		riemannian.LocalIsometryCurvaturePfaffian,
		riemannian.EulerPositiveChart,
		EulerClassRepresentative,
		cochain_complex.CohomologyClassOperations,
	},
	Reading: "Reflection changes the sign in positive dimension. " +
		"In dimension zero the atlas has only the positive orientation.",
	Build: family.Card(Statement{
		Binders:    "∀M:oriented_manifold_on(A).",
		Hypotheses: []string{"0 < M.dim"},
		Conclusion: "tangent_euler_class(reflected_manifold(M)) = " +
			"de_rham_cohomology_module(M, M.dim).neg(tangent_euler_class(M))",
	},
		"Reflection preserves the compatible charts, the metric and the de Rham "+
			"complex. The change between the two positive frames reverses orientation, "+
			"so the Pfaffian changes sign. Read negation on representatives."),
})}

var EulerClassZeroSection = eulerClassZeroSectionThm{family.Add(registry.ProofEntry{
	Name: "EulerClassZeroSection",
	Key:  "prop_65f183d6c80bce1d",
	Deps: []registry.EntryLike{
		thom_form.ThomClosed,
		thom_form.ThomZeroSection,
		tangent.TangentZeroSection,
		de_rham.PullbackCochain,
		cochain_complex.CohomologyMapCoset,
		EulerClassRepresentative,
	},
	Reading: "The Thom form is read in ordinary cohomology after forgetting " +
		"its support. The angular construction uses positive even rank.",
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀m:num. " +
			"∀a b:real. " +
			"∀ρ:(real → real).",
		Hypotheses: []string{"riemannian_metric_on(M, g)", "M.dim = 2 * m + 2", "radial_cutoff(a, b, ρ)"},
		Conclusion: "de_rham_pullback(M, " +
			"    tangent_manifold(M), " +
			"    M.dim, " +
			"    tangent_zero_section, " +
			"    de_rham_class(tangent_manifold(M), M.dim, riemannian_thom_form(M, g, a, ρ))) = " +
			"tangent_euler_class(M)",
	},
		"Pull the closed Thom form back along the smooth zero section. Its "+
			"pullback is the Euler form of g, which represents the Euler class."),
})}

var EulerClassDiagonal = eulerClassDiagonalThm{family.Add(registry.ProofEntry{
	Name: "EulerClassDiagonal",
	Key:  "prop_f12297d13b1311a6",
	Deps: []registry.EntryLike{
		riemannian.RiemannianMetricExists,
		thom_form.DiagonalEulerForm,
		thom_form.DiagonalFormDef,
		smooth_manifold.SmoothMapIdentity,
		smooth_manifold.SmoothProductPair,
		de_rham.PullbackCochain,
		cochain_complex.CohomologyMapCoset,
		EulerClassRepresentative,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:oriented_manifold_on(A). ∀m:num.",
		Hypotheses: []string{"compact_in(M.topology, ⋃M.topology)", "M.dim = 2 * m + 2"},
		Conclusion: "∃η:(prod(set(prod(A, A)), prod(A, A) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real). " +
			"    manifold_diagonal_form(M, η) ∧ " +
			"    de_rham_pullback(M, " +
			"        product_manifold(M, M), " +
			"        M.dim, " +
			"        (λx:A. (x, x)), " +
			"        de_rham_class(product_manifold(M, M), M.dim, η)) = " +
			"    tangent_euler_class(M)",
	},
		"Choose a metric and the diagonal form with its prescribed Euler "+
			"pullback. The diagonal is a smooth pair of identity maps, so its "+
			"cohomology map takes the class of that form to the Euler class."),
})}

var EulerClassPuncturedPullback = eulerClassPuncturedPullbackThm{family.Add(registry.ProofEntry{
	Name: "EulerClassPuncturedPullback",
	Key:  "prop_9607b64279b08db5",
	Deps: []registry.EntryLike{
		tangent.TangentManifold,
		tangent.TangentProjection,
		smooth_manifold.OpenSubmanifold,
		riemannian.RiemannianMetricExists,
		thom_form.AngularRepresentativeExistsUnique,
		thom_form.AngularFormDerivative,
		EulerClassRepresentative,
		EulerClassOdd,
		de_rham.EmptyCohomology,
		de_rham.PullbackCochain,
		de_rham.DeRhamCocyclesCoboundaries,
		cochain_complex.CohomologyMapCoset,
		cochain_complex.CohomologyMapZero,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A).",
		Conclusion: "de_rham_pullback(«punctured», M, M.dim, fst, tangent_euler_class(M)) = " +
			"de_rham_cohomology_module(«punctured», M.dim).zero",
	},
		"Tangent charts exhibit the nonzero vectors as an open set. In positive even dimension the "+
			"pullback of an Euler representative is the derivative of the negative angular form. In odd "+
			"dimension the class already vanishes, and in dimension zero the punctured bundle is empty."),
})}

var EulerClassNowhereZeroSection = eulerClassNowhereZeroSectionThm{family.Add(registry.ProofEntry{
	Name: "EulerClassNowhereZeroSection",
	Key:  "prop_3f65b33940ee3d82",
	Deps: []registry.EntryLike{
		EulerClassPuncturedPullback,
		EulerClassIn,
		tangent.TangentProjection,
		de_rham.PullbackCochain,
		cochain_complex.CohomologyMapZero,
		cochain_complex.CohomologyMapCoset,
		differential_form.PullbackCompose,
		differential_form.PullbackIdentity,
		differential_form.PullbackOnMapDomain,
		differential_form.FormExt,
	},
	Reading: "A smooth section into the punctured bundle is a nowhere-zero " +
		"field. The section equation is required only at points of the manifold.",
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀s:(A → prod(A, prod(set(A), A → num → real) → num → real)).",
		Hypotheses: []string{
			"smooth_manifold_map(M, «punctured», s)",
			"∀x:A. x ∈ ⋃M.topology ⇒ fst(s(x)) = x",
		},
		Conclusion: "tangent_euler_class(M) = de_rham_cohomology_module(M, M.dim).zero",
	},
		"Pull the zero class on the punctured tangent bundle back along s. On "+
			"representatives the two pullbacks compose to pullback by the identity on M."),
})}

var EulerNumberRepresentative = eulerNumberRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "EulerNumberRepresentative",
	Key:  "prop_19a64a65fe8018e4",
	Deps: []registry.EntryLike{
		EulerNumberDef,
		equivalence.InducedMapDef,
		EulerClassIn,
		cochain_complex.CohomologyClassOfMember,
		cochain_complex.CohomologyClassDifference,
		de_rham.DeRhamCocyclesCoboundaries,
		form_integral.CompactManifoldStokes,
		form_integral.IntegralAdd,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{"compact_in(M.topology, ⋃M.topology)", "ω ∈ tangent_euler_class(M)"},
		Conclusion: "manifold_form_integral(M, ω) = tangent_euler_number(M)",
	},
		"Two representatives differ by a coboundary. In degree zero they agree, and "+
			"in positive degree their difference integrates to zero by Stokes. Thus the "+
			"representative chosen by the induced map gives the same integral as ω."),
})}

var EulerNumberMetricIndependent = eulerNumberMetricIndependentThm{family.Add(registry.ProofEntry{
	Name: "EulerNumberMetricIndependent",
	Key:  "prop_dc49152b765ce53",
	Deps: []registry.EntryLike{
		EulerClassRepresentative,
		EulerNumberRepresentative,
		riemannian.EulerForm,
		riemannian.EulerClosed,
		de_rham.CocycleClosedForm,
		cochain_complex.CocycleOwnClass,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real).",
		Hypotheses: []string{"compact_in(M.topology, ⋃M.topology)", "riemannian_metric_on(M, g)"},
		Conclusion: "manifold_form_integral(M, riemannian_euler_form(M, g)) = tangent_euler_number(M)",
	},
		"The Euler form is closed and belongs to its own class. Every metric represents "+
			"the tangent Euler class, so its integral computes the same Euler number."),
})}

var GaussBonnetChernZero = gaussBonnetChernZeroThm{family.Add(registry.ProofEntry{
	Name: "GaussBonnetChernZero",
	Key:  "prop_41e12e79bd8bdaf3",
	Deps: []registry.EntryLike{
		riemannian.EulerZeroDimension,
		form_integral.IntegralZeroDimension,
		de_rham_betti.EulerZeroDimension,
	},
	Build: family.Card(
		Statement{
			Binders: "∀M:oriented_manifold_on(A). " +
				"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real).",
			Hypotheses: []string{
				"M.dim = 0",
				"riemannian_metric_on(M, g)",
				"compact_in(M.topology, ⋃M.topology)",
			},
			Conclusion: "manifold_form_integral(M, riemannian_euler_form(M, g)) = de_rham_euler(M)",
		},
		"A compact zero-manifold is a finite discrete set. The empty Pfaffian is one at each "+
			"point, and only degree-zero cohomology contributes, with dimension the number of points."),
})}

var GaussBonnetChern = gaussBonnetChernThm{family.Add(registry.ProofEntry{
	Name: "GaussBonnetChern",
	Key:  "prop_96831c4470b34297",
	Deps: []registry.EntryLike{
		thom_form.DiagonalEulerForm,
		thom_form.DiagonalTrace,
		GaussBonnetChernZero,
	},
	Build: family.Card(
		Statement{
			Binders: "∀M:oriented_manifold_on(A). " +
				"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
				"∀m:num.",
			Hypotheses: []string{
				"riemannian_metric_on(M, g)",
				"M.dim = 2 * m",
				"compact_in(M.topology, ⋃M.topology)",
			},
			Conclusion: "manifold_form_integral(M, riemannian_euler_form(M, g)) = de_rham_euler(M)",
		},
		"For m=0 use the finite zero-manifold calculation. In positive even "+
			"dimension take the diagonal Euler form and apply its trace identity."),
})}

var TopologicalGaussBonnetChern = topologicalGaussBonnetChernThm{family.Add(registry.ProofEntry{
	Name: "TopologicalGaussBonnetChern",
	Key:  "prop_d3f7265038303d30",
	Deps: []registry.EntryLike{GaussBonnetChern, de_rham_comparison.EulerComparison},
	Build: family.Card(
		Statement{
			Binders: "∀M:oriented_manifold_on(A). " +
				"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
				"∀m:num.",
			Hypotheses: []string{
				"compact_in(M.topology, ⋃M.topology)",
				"riemannian_metric_on(M, g)",
				"M.dim = 2 * m",
			},
			Conclusion: "manifold_form_integral(M, riemannian_euler_form(M, g)) = " +
				"singular_euler(M.topology, M.dim)",
		},
		"Combine Gauss–Bonnet–Chern with EulerComparison. The metric is arbitrary, "+
			"and the zero-dimensional branch is already included in the geometric theorem."),
})}

var EulerNumberEulerCharacteristic = eulerNumberEulerCharacteristicThm{family.Add(registry.ProofEntry{
	Name: "EulerNumberEulerCharacteristic",
	Key:  "prop_fe26ebcd2099f9e1",
	Deps: []registry.EntryLike{
		riemannian.RiemannianMetricExists,
		EulerNumberMetricIndependent,
		GaussBonnetChern,
		riemannian.EulerOdd,
		form_integral.IntegralZero,
		thom_form.OddEulerZero,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:oriented_manifold_on(A).",
		Hypotheses: []string{"compact_in(M.topology, ⋃M.topology)"},
		Conclusion: "tangent_euler_number(M) = de_rham_euler(M)",
	},
		"Compute the Euler number with a metric. In even dimension use "+
			"Gauss–Bonnet–Chern. In odd dimension the Euler form vanishes and "+
			"Poincaré duality pairs the Betti numbers with opposite signs."),
})}

var EulerCharacteristicNowhereZeroField = eulerCharacteristicNowhereZeroFieldThm{family.Add(registry.ProofEntry{
	Name: "EulerCharacteristicNowhereZeroField",
	Key:  "prop_386ab7d3b5d5c89",
	Deps: []registry.EntryLike{
		EulerClassNowhereZeroSection,
		EulerNumberRepresentative,
		cochain_complex.CohomologyClassCarrier,
		form_integral.IntegralZero,
		EulerNumberEulerCharacteristic,
		de_rham_comparison.EulerComparison,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀s:(A → prod(A, prod(set(A), A → num → real) → num → real)).",
		Hypotheses: []string{
			"compact_in(M.topology, ⋃M.topology)",
			"smooth_manifold_map(M, «punctured», s)",
			"∀x:A. x ∈ ⋃M.topology ⇒ fst(s(x)) = x",
		},
		Conclusion: "de_rham_euler(M) = &0 ∧ singular_euler(M.topology, M.dim) = &0",
	},
		"The section kills the Euler class, so the zero form represents it and the Euler number "+
			"vanishes. Identify this number with the de Rham Euler characteristic and apply Euler comparison."),
})}
