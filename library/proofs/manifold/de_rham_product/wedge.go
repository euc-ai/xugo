// The wedge of closed forms descends to a unital graded-commutative product on cohomology.

package de_rham_product

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/registry"
)

var WedgeClassCongruence = wedgeClassCongruenceThm{family.Add(registry.ProofEntry{
	Name: "WedgeClassCongruence",
	Key:  "prop_163f15d8fe00dc26",
	Reading: "Both factors must be closed. A class equality in degree zero is literal equality of " +
		"its closed form representatives; truncating a primitive degree would give the wrong argument.",
	Deps: []registry.EntryLike{
		de_rham.Complex,
		de_rham.ClassDef,
		de_rham.DeRhamCocyclesCoboundaries,
		cochain_complex.CohomologyClassDifference,
		cochain_complex.DegreeZeroClassSingleton,
		cochain_complex.CoboundariesSucc,
		differential_form.WedgeForm,
		differential_form.WedgeBilinear,
		differential_form.ExteriorDerivativeLeibniz,
		differential_form.ExteriorDerivativeLinear,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀p q:num. " +
			"∀α α' β β':(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on(M, p, α)",
			"manifold_exterior_derivative(M, p, α) = de_rham_complex(M).zero",
			"manifold_form_on(M, p, α')",
			"manifold_exterior_derivative(M, p, α') = de_rham_complex(M).zero",
			"manifold_form_on(M, q, β)",
			"manifold_exterior_derivative(M, q, β) = de_rham_complex(M).zero",
			"manifold_form_on(M, q, β')",
			"manifold_exterior_derivative(M, q, β') = de_rham_complex(M).zero",
			"de_rham_class(M, p, α) = de_rham_class(M, p, α')",
			"de_rham_class(M, q, β) = de_rham_class(M, q, β')",
		},
		Conclusion: "de_rham_class(M, p + q, manifold_form_wedge(M, p, q, α, β)) = " +
			"de_rham_class(M, p + q, manifold_form_wedge(M, p, q, α', β'))",
	},
		"Change one representative at a time. In positive first degree CohomologyClassDifference "+
			"and DeRhamCocyclesCoboundaries write α−α'=dη and d(η∧β)=dη∧β; in positive second degree "+
			"use the primitive (-1)^p α'∧θ for α'∧dθ. In degree zero DegreeZeroClassSingleton gives "+
			"equal forms, so no negative-degree primitive is used."),
})}

var WedgeClass = wedgeClassThm{family.Add(registry.ProofEntry{
	Name: "WedgeClass",
	Key:  "prop_c079555c58c13bd4",
	Deps: []registry.EntryLike{
		WedgeDef,
		WedgeClassCongruence,
		equivalence.InducedMapDef,
		de_rham.Complex,
		de_rham.ClassDef,
		de_rham.DeRhamCocyclesCoboundaries,
		cochain_complex.CocycleOwnClass,
		cochain_complex.CohomologyClassOfMember,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀p q:num. " +
			"∀α β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on(M, p, α)",
			"manifold_exterior_derivative(M, p, α) = de_rham_complex(M).zero",
			"manifold_form_on(M, q, β)",
			"manifold_exterior_derivative(M, q, β) = de_rham_complex(M).zero",
		},
		Conclusion: "de_rham_wedge(M, p, q, de_rham_class(M, p, α), de_rham_class(M, q, β)) = " +
			"de_rham_class(M, p + q, manifold_form_wedge(M, p, q, α, β))",
	},
		"Each closed form lies in its own class (CocycleOwnClass), so induced_map picks "+
			"members of the two cosets; CohomologyClassOfMember makes those members closed "+
			"forms with the same classes. WedgeClassCongruence replaces both choices by α and β."),
})}

var WedgeBilinear = wedgeBilinearThm{family.Add(registry.ProofEntry{
	Name: "WedgeBilinear",
	Key:  "prop_50ee14f152e3b2e4",
	Reading: "Bilinearity is on the two degree carriers, with target " +
		"degree p+q. In particular multiplication by either zero class " +
		"vanishes, including empty manifolds and degrees above dimension.",
	Deps: []registry.EntryLike{
		WedgeClass,
		de_rham.Complex,
		de_rham.CohomologyModuleDef,
		de_rham.ClassDef,
		de_rham.DeRhamCocyclesCoboundaries,
		cochain_complex.CohomologyModuleOn,
		cochain_complex.CohomologyClassRepresentative,
		cochain_complex.CocycleOwnClass,
		cochain_complex.InCohomology,
		cochain_complex.CohomologyClassOperations,
		differential_form.WedgeBilinear,
		differential_form.ExteriorDerivativeLeibniz,
		module_homomorphism.BilinearMapOfClauses,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀p q:num.",
		Conclusion: "bilinear_map(real_ring, " +
			"    de_rham_cohomology_module(M, p), " +
			"    de_rham_cohomology_module(M, q), " +
			"    de_rham_cohomology_module(M, p + q), " +
			"    de_rham_wedge(M, p, q))",
	},
		"Choose closed representatives via CohomologyClassRepresentative and "+
			"DeRhamCocyclesCoboundaries. The Leibniz rule makes their wedge closed; pointwise "+
			"wedge bilinearity and CohomologyClassOperations descend to the quotient. "+
			"BilinearMapOfClauses packages carrier preservation and linearity in both arguments."),
})}

var WedgeAssociative = wedgeAssociativeThm{family.Add(registry.ProofEntry{
	Name: "WedgeAssociative",
	Key:  "prop_7166b6128cff2343",
	Deps: []registry.EntryLike{
		WedgeClass,
		de_rham.Complex,
		de_rham.CohomologyModuleDef,
		de_rham.ClassDef,
		de_rham.DeRhamCocyclesCoboundaries,
		cochain_complex.CohomologyClassRepresentative,
		differential_form.WedgeAssociative,
		differential_form.WedgeForm,
		differential_form.ExteriorDerivativeLeibniz,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀p q r:num. " +
			"∀s t u:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"s ∈ de_rham_cohomology_module(M, p).carrier",
			"t ∈ de_rham_cohomology_module(M, q).carrier",
			"u ∈ de_rham_cohomology_module(M, r).carrier",
		},
		Conclusion: "de_rham_wedge(M, p + q, r, de_rham_wedge(M, p, q, s, t), u) = " +
			"de_rham_wedge(M, p, q + r, s, de_rham_wedge(M, q, r, t, u))",
	},
		"Choose closed representatives of all three classes via "+
			"CohomologyClassRepresentative and DeRhamCocyclesCoboundaries. Their intermediate "+
			"wedges are closed forms, so WedgeClass applies twice on either side. Form-level "+
			"associativity and equality of the total degrees give the result."),
})}

var WedgeGradedCommutative = wedgeGradedCommutativeThm{family.Add(registry.ProofEntry{
	Name:    "WedgeGradedCommutative",
	Key:     "prop_d5c0f08f603fa9c0",
	Reading: "The sign depends on the form degrees, not the manifold dimension or an orientation.",
	Deps: []registry.EntryLike{
		WedgeClass,
		de_rham.Complex,
		de_rham.CohomologyModuleDef,
		de_rham.ClassDef,
		de_rham.DeRhamCocyclesCoboundaries,
		cochain_complex.CohomologyClassRepresentative,
		cochain_complex.CohomologyClassOperations,
		differential_form.WedgeGradedCommutative,
		differential_form.WedgeForm,
		differential_form.ExteriorDerivativeLeibniz,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀p q:num. " +
			"∀s t:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"s ∈ de_rham_cohomology_module(M, p).carrier",
			"t ∈ de_rham_cohomology_module(M, q).carrier",
		},
		Conclusion: "de_rham_wedge(M, p, q, s, t) = " +
			"de_rham_cohomology_module(M, p + q).smul((-&1)^(p * q), de_rham_wedge(M, q, p, t, s))",
	},
		"Apply the shuffle sign (-1)^(pq) to closed representatives and pass scalar multiplication "+
			"through CohomologyClassOperations. Degree addition identifies the two target modules."),
})}

var WedgeUnit = wedgeUnitThm{family.Add(registry.ProofEntry{
	Name: "WedgeUnit",
	Key:  "prop_63cf3552f4570042",
	Reading: "On an empty manifold the unit form is zero and its cohomology " +
		"unit equals the zero class. The statement does not assert a nonzero unit.",
	Deps: []registry.EntryLike{
		WedgeClass,
		de_rham.Complex,
		de_rham.CohomologyModuleDef,
		de_rham.ClassDef,
		de_rham.DeRhamCocyclesCoboundaries,
		cochain_complex.CohomologyClassRepresentative,
		cochain_complex.InCohomology,
		differential_form.FormModule,
		differential_form.WedgeUnit,
		differential_form.ExteriorDerivativeForm,
		differential_form.ExteriorDerivativeLeibniz,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀k:num. " +
			"∀s:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"s ∈ de_rham_cohomology_module(M, k).carrier",
		},
		Conclusion: "de_rham_class(M, 0, manifold_form_unit(M)) ∈ " +
			"de_rham_cohomology_module(M, 0).carrier ∧ " +
			"de_rham_wedge(M, 0, k, de_rham_class(M, 0, manifold_form_unit(M)), s) = s ∧ " +
			"de_rham_wedge(M, k, 0, s, de_rham_class(M, 0, manifold_form_unit(M))) = s",
	},
		"The normalized form unit is a zero-form. Differentiating 1∧1=1 with Leibniz and the two "+
			"unit laws gives d1=d1+d1, hence d1=0. Its class is therefore defined in degree zero "+
			"(InCohomology and DeRhamCocyclesCoboundaries), and the form unit laws descend by WedgeClass."),
})}

var PullbackWedge = pullbackWedgeThm{family.Add(registry.ProofEntry{
	Name: "PullbackWedge",
	Key:  "prop_534bafc9a72f6bad",
	Deps: []registry.EntryLike{
		WedgeClass,
		de_rham.Complex,
		de_rham.PullbackCochain,
		de_rham.PullbackDef,
		de_rham.CohomologyModuleDef,
		de_rham.ClassDef,
		de_rham.DeRhamCocyclesCoboundaries,
		cochain_complex.CohomologyClassRepresentative,
		cochain_complex.CohomologyMapCoset,
		differential_form.PullbackWedge,
		differential_form.PullbackForm,
		differential_form.PullbackExteriorDerivative,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀p q:num. " +
			"∀f:(A → B). " +
			"∀s t:set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"s ∈ de_rham_cohomology_module(N, p).carrier",
			"t ∈ de_rham_cohomology_module(N, q).carrier",
		},
		Conclusion: "de_rham_pullback(M, N, p + q, f)(de_rham_wedge(N, p, q, s, t)) = " +
			"de_rham_wedge(M, p, q, de_rham_pullback(M, N, p, f)(s), de_rham_pullback(M, N, q, f)(t))",
	},
		"Choose closed target representatives via CohomologyClassRepresentative and "+
			"DeRhamCocyclesCoboundaries. Smooth pullback preserves their form degrees and closedness, "+
			"so CohomologyMapCoset and WedgeClass reduce the equation to form-level PullbackWedge."),
})}

var PullbackUnit = pullbackUnitThm{family.Add(registry.ProofEntry{
	Name: "PullbackUnit",
	Key:  "prop_22a6e76c90a996f3",
	Reading: "Source and target may have different dimensions or be empty. The " +
		"smooth-map condition includes both manifold structures and carrier containment.",
	Deps: []registry.EntryLike{
		WedgeUnit,
		de_rham.Complex,
		de_rham.PullbackCochain,
		de_rham.PullbackDef,
		de_rham.ClassDef,
		de_rham.DeRhamCocyclesCoboundaries,
		cochain_complex.CohomologyModuleOn,
		cochain_complex.CohomologyMapCoset,
		differential_form.PullbackCoordinate,
		differential_form.UnitDef,
		differential_form.ExteriorDerivativeLeibniz,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B).",
		Hypotheses: []string{"smooth_manifold_map(M, N, f)"},
		Conclusion: "de_rham_pullback(M, N, 0, f)(de_rham_class(N, 0, manifold_form_unit(N))) = " +
			"de_rham_class(M, 0, manifold_form_unit(M))",
	},
		"The unit is closed by the Leibniz and unit identities. In each compatible "+
			"source chart its degree-zero pullback has coefficient one on the coordinate "+
			"domain, since the smooth map lands in the target carrier; normalization "+
			"gives zero elsewhere. CohomologyMapCoset gives the asserted equality."),
})}
