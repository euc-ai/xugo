package de_rham_thom

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/compact_de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/projection_geometry"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_integral"
	"github.com/euc-ai/xugo/library/registry"
)

var ThomForm = thomFormThm{family.Add(registry.ProofEntry{
	Name: "ThomForm",
	Key:  "prop_9f8ff8391951d33",
	Deps: []registry.EntryLike{projection_geometry.FiberIntegralExistsUnique},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀r:num.",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
		},
		Conclusion: "manifold_form_on(projection_total_manifold(M, E, r), " +
			"    2 * r, " +
			"    projection_thom_form(M, E, r)) ∧ " +
			"projection_fiber_proper(M, E, r, projection_thom_form(M, E, r)) ∧ " +
			"manifold_exterior_derivative(projection_total_manifold(M, E, r), " +
			"    2 * r, " +
			"    projection_thom_form(M, E, r)) = " +
			"(λc:prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real). " +
			"λy:(num → real). " +
			"λV:(num → num → real). " +
			"    &0) ∧ " +
			"projection_fiber_integral(M, E, r, 0, projection_thom_form(M, E, r)) = manifold_form_unit(M)",
	},
		"Choose normalized radial compact forms in local unitary frames. The relative de Rham "+
			"gluing construction corrects their differences by compact fibre primitives and gives "+
			"a closed global form; proper support is controlled over each compact base subset."),
})}

var ThomHomomorphism = thomHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "ThomHomomorphism",
	Key:  "prop_9a889323229b8623",
	Deps: []registry.EntryLike{
		ThomForm,
		compact_de_rham.Complex,
		compact_de_rham.CompactCocyclesCoboundaries,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀r k:num.",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
		},
		Conclusion: "module_homomorphism(real_ring, " +
			"    compact_de_rham_module(M, k), " +
			"    compact_de_rham_module(projection_total_manifold(M, E, r), k + 2 * r), " +
			"    compact_de_rham_thom(M, E, r, k))",
	},
		"The wedge has support in the fibre-proper Thom support over a compact base "+
			"support. Closedness and Leibniz make the map descend through compact coboundaries "+
			"(compact_de_rham.Complex, compact_de_rham.CompactCocyclesCoboundaries)."),
})}

var FiberHomomorphism = fiberHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "FiberHomomorphism",
	Key:  "prop_78e83276184e892f",
	Deps: []registry.EntryLike{
		projection_geometry.FiberIntegralCompact,
		projection_geometry.FiberIntegralDifferential,
		projection_geometry.FiberIntegralStokes,
		compact_de_rham.Complex,
		compact_de_rham.CompactCocyclesCoboundaries,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀r k:num.",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
		},
		Conclusion: "module_homomorphism(real_ring, " +
			"    compact_de_rham_module(projection_total_manifold(M, E, r), k + 2 * r), " +
			"    compact_de_rham_module(M, k), " +
			"    compact_de_rham_fiber(M, E, r, k))",
	},
		"Fibre integration commutes with d in even fibre dimension and sends compact support "+
			"to compact support. At degree zero a coboundary has a primitive of degree one below "+
			"the fibre dimension, whose fibre integral vanishes by FiberIntegralStokes; "+
			"compact_de_rham.Complex and CompactCocyclesCoboundaries identify the quotient."),
})}

var ThomLeftInverse = thomLeftInverseThm{family.Add(registry.ProofEntry{
	Name: "ThomLeftInverse",
	Key:  "prop_24562e9077b4336d",
	Deps: []registry.EntryLike{ThomHomomorphism, FiberHomomorphism, FiberProjectionFormula},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀a:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"a ∈ compact_de_rham_module(M, k).carrier",
		},
		Conclusion: "compact_de_rham_fiber(M, E, r, k, compact_de_rham_thom(M, E, r, k, a)) = a",
	},
		"The projection formula reduces the integral to the "+
			"original form multiplied by the fibre integral one."),
})}

var ThomRightInverse = thomRightInverseThm{family.Add(registry.ProofEntry{
	Name: "ThomRightInverse",
	Key:  "prop_7563bfbca426982f",
	Deps: []registry.EntryLike{ThomHomomorphism, FiberHomomorphism},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀a:set(prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real).",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"a ∈ compact_de_rham_module(projection_total_manifold(M, E, r), k + 2 * r).carrier",
		},
		Conclusion: "compact_de_rham_thom(M, E, r, k, compact_de_rham_fiber(M, E, r, k, a)) = a",
	},
		"On a trivialization, the compact Poincare homotopy leaves only the top fibre integral. "+
			"Glue the relative homotopies over a finite cover of the projected compact support."),
})}

var LowerDegreeZero = lowerDegreeZeroThm{family.Add(registry.ProofEntry{
	Name: "LowerDegreeZero",
	Key:  "prop_4fa67a0899b60606",
	Deps: []registry.EntryLike{ThomRightInverse},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀a:set(prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real).",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"k < 2 * r",
			"a ∈ compact_de_rham_module(projection_total_manifold(M, E, r), k).carrier",
		},
		Conclusion: "a = compact_de_rham_module(projection_total_manifold(M, E, r), k).zero",
	}, "The same compact fibre homotopy has no top-fibre component below the fibre dimension."),
})}

var ThomFormIndependent = thomFormIndependentThm{family.Add(registry.ProofEntry{
	Name: "ThomFormIndependent",
	Key:  "prop_efd8ffcbe537f143",
	Deps: []registry.EntryLike{ThomRightInverse, ThomLeftInverse, FiberProjectionFormula},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀τ:(prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"manifold_form_on(projection_total_manifold(M, E, r), 2 * r, τ) ∧ " +
				"projection_fiber_proper(M, E, r, τ) ∧ " +
				"manifold_exterior_derivative(projection_total_manifold(M, E, r), 2 * r, τ) = " +
				"(λc:prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real). " +
				"λy:(num → real). " +
				"λV:(num → num → real). " +
				"    &0) ∧ " +
				"projection_fiber_integral(M, E, r, 0, τ) = manifold_form_unit(M)",
			"manifold_form_on(M, k, ω)",
			"compact_in(M.topology, manifold_form_support(M, ω))",
			"manifold_exterior_derivative(M, k, ω) = " +
				"(λc:prod(set(A), A → num → real). λy:(num → real). λV:(num → num → real). &0)",
		},
		Conclusion: "compact_de_rham_class(projection_total_manifold(M, E, r), " +
			"    k + 2 * r, " +
			"    manifold_form_wedge(projection_total_manifold(M, E, r), " +
			"        k, " +
			"        2 * r, " +
			"        manifold_form_pullback(projection_total_manifold(M, E, r), " +
			"            M, " +
			"            k, " +
			"            λp:prod(A, num → complex). fst(p), " +
			"            ω), " +
			"        τ)) = " +
			"compact_de_rham_thom(M, E, r, k, compact_de_rham_class(M, k, ω))",
	},
		"Both compact classes have the same fibre integral by the projection formula "+
			"and normalization. The two-sided Thom inverse therefore identifies them."),
})}

var FiberProjectionFormula = fiberProjectionFormulaThm{family.Add(registry.ProofEntry{
	Name: "FiberProjectionFormula",
	Key:  "prop_6772a2fd2f221271",
	Deps: []registry.EntryLike{
		projection_geometry.FiberIntegralExistsUnique,
		projection_geometry.FiberIntegrandCompact,
		projection_geometry.TotalManifold,
		differential_form.PullbackForm,
		differential_form.PullbackCoordinate,
		differential_form.WedgeForm,
		differential_form.WedgeSupport,
		differential_form.SupportClosed,
		compact.CompactInterClosed,
		smooth_manifold.AtlasMemberCompatible,
		vec_integral.CcRapid,
		vec_integral.IntegralSum,
		vec_integral.IntegralScale,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k l:num. " +
			"∀α:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀ω:(prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real).",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"manifold_form_on(M, k, α)",
			"manifold_form_on(projection_total_manifold(M, E, r), l + 2 * r, ω)",
			"projection_fiber_proper(M, E, r, ω)",
		},
		Conclusion: "projection_fiber_integral(M, " +
			"    E, " +
			"    r, " +
			"    k + l, " +
			"    manifold_form_wedge(projection_total_manifold(M, E, r), " +
			"        k, " +
			"        l + 2 * r, " +
			"        manifold_form_pullback(projection_total_manifold(M, E, r), " +
			"            M, " +
			"            k, " +
			"            λp:prod(A, num → complex). fst(p), " +
			"            α), " +
			"        ω)) = " +
			"manifold_form_wedge(M, k, l, α, projection_fiber_integral(M, E, r, l, ω))",
	},
		"The wedge ξ of the pulled-back α with ω is a form of degree k + l + 2r (TotalManifold, "+
			"PullbackForm, WedgeForm), fibre-proper since its support lies in ω's (WedgeSupport, "+
			"SupportClosed, CompactInterClosed); by the uniqueness half of FiberIntegralExistsUnique "+
			"it suffices that α wedged with the fibre integral of ω satisfies ξ's local formula in "+
			"each framed chart. There the pulled-back α reads the base coordinates only and vanishes "+
			"on a vertical column (PullbackCoordinate), so only the shuffles giving α base columns "+
			"survive, and the 2r vertical columns stay last in ω's block, so each sign is the (k, "+
			"l)-shuffle's. The integrands are «Cc» by FiberIntegrandCompact, hence rapid (CcRapid), "+
			"and IntegralSum and IntegralScale move the fibre integral inside the finite sum and "+
			"past α's factor, which is constant along the fibre."),
})}
