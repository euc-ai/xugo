package thom_form

import (
	"github.com/euc-ai/xugo/library/registry"
)

var puncturedDef = puncturedDefThm{family.Define(registry.DefEntry{
	Name:  "puncturedDef",
	Key:   "prop_ef98db8f2f0ecc87",
	Const: "tangent_punctured",
	Type:  "manifold_ops(A) → set(prod(A, prod(set(A), A → num → real) → num → real))",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"    tangent_punctured(M) = " +
			"    {p:prod(A, prod(set(A), A → num → real) → num → real) | " +
			"        p ∈ tangent_bundle(M) ∧ snd(p) ≠ (λc:prod(set(A), A → num → real). λi:num. &0)}",
	},
})}

var frameChartDef = frameChartDefThm{family.Define(registry.DefEntry{
	Name:  "frameChartDef",
	Key:   "prop_e38cf432b807d0bf",
	Const: "thom_frame_chart",
	Type: "manifold_ops(A) → " +
		"(prod(set(A), A → num → real) → (num → real) → num → num → real) → " +
		"prod(set(A), A → num → real) → " +
		"((num → real) → num → num → real) → " +
		"prod(set(prod(A, prod(set(A), A → num → real) → num → real)), " +
		"    prod(A, prod(set(A), A → num → real) → num → real) → num → real)",
	Deps: []registry.EntryLike{puncturedDef},
	Reading: "The fiber coordinates are EᵀGv in a positive orthonormal " +
		"frame. This chart is restricted to the complement of the zero section.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀E:((num → real) → num → num → real). " +
			"    thom_frame_chart(M, g, c, E) = " +
			"    ({p:prod(A, prod(set(A), A → num → real) → num → real) | " +
			"            p ∈ tangent_punctured(M) ∧ fst(p) ∈ fst(c)}, " +
			"        (λp:prod(A, prod(set(A), A → num → real) → num → real). λi:num. " +
			"            COND(i < M.dim, " +
			"                snd(c)(fst(p), i), " +
			"                COND(i < 2 * M.dim, " +
			"                    matrix_act⟨M.dim⟩(matrix_product(real_ring, " +
			"                            M.dim, " +
			"                            transpose(E(snd(c)(fst(p)))), " +
			"                            g(c, snd(c)(fst(p)))), " +
			"                        snd(p)(c))(i - M.dim), " +
			"                    &0))))",
	},
})}

var localAngularDef = localAngularDefThm{family.Define(registry.DefEntry{
	Name:  "localAngularDef",
	Key:   "prop_d794887ef15f01e4",
	Const: "riemannian_local_angular",
	Type: "manifold_ops(A) → " +
		"(prod(set(A), A → num → real) → (num → real) → num → num → real) → " +
		"prod(set(A), A → num → real) → " +
		"((num → real) → num → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Deps: []registry.EntryLike{frameChartDef},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀E:((num → real) → num → num → real). " +
			"    riemannian_local_angular(M, g, c, E) = " +
			"    angular_transgression⟨2 * M.dim⟩( " +
			"        image(snd(thom_frame_chart(M, g, c, E)), fst(thom_frame_chart(M, g, c, E))), " +
			"        M.dim, " +
			"        vec_form_matrix_pullback⟨2 * M.dim, M.dim⟩( " +
			"            image(snd(thom_frame_chart(M, g, c, E)), fst(thom_frame_chart(M, g, c, E))), " +
			"            1, " +
			"            M.dim, " +
			"            M.dim, " +
			"            «first coordinates», " +
			"            riemannian_connection⟨M.dim⟩(image(snd(c), fst(c)), g(c), E)), " +
			"        (λi:num. λz:(num → real). " +
			"            COND(i < M.dim, «fiber coordinates»(z)(i) / ‖«fiber coordinates»(z)‖_(M.dim), &0)))",
	},
})}

var angularRepresentativeDef = angularRepresentativeDefThm{family.Define(registry.DefEntry{
	Name:  "angularRepresentativeDef",
	Key:   "prop_27f2fd62ce709598",
	Const: "riemannian_angular_representative",
	Type: "manifold_ops(A) → " +
		"(prod(set(A), A → num → real) → (num → real) → num → num → real) → " +
		"(prod(set(prod(A, prod(set(A), A → num → real) → num → real)), " +
		"        prod(A, prod(set(A), A → num → real) → num → real) → num → real) → " +
		"    (num → real) → " +
		"    (num → num → real) → " +
		"    real) → " +
		"bool",
	Deps: []registry.EntryLike{localAngularDef, puncturedDef},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀ψ:(prod(set(prod(A, prod(set(A), A → num → real) → num → real)), " +
			"            prod(A, prod(set(A), A → num → real) → num → real) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real). " +
			"    riemannian_angular_representative(M, g, ψ) ⇔ " +
			"    oriented_manifold_on(M) ∧ " +
			"    riemannian_metric_on(M, g) ∧ " +
			"    manifold_form_on(«punctured manifold», M.dim - 1, ψ) ∧ " +
			"    (∀c:prod(set(A), A → num → real). ∀E:((num → real) → num → num → real). " +
			"        positive_manifold_chart(M, c) ∧ riemannian_positive_frame(M, g, c, E) ⇒ " +
			"        ψ(thom_frame_chart(M, g, c, E)) = riemannian_local_angular(M, g, c, E))",
	},
})}

var angularFormDef = angularFormDefThm{family.Define(registry.DefEntry{
	Name:  "angularFormDef",
	Key:   "prop_e7d504d092431389",
	Const: "riemannian_angular_form",
	Type: "manifold_ops(A) → " +
		"(prod(set(A), A → num → real) → (num → real) → num → num → real) → " +
		"prod(set(prod(A, prod(set(A), A → num → real) → num → real)), " +
		"    prod(A, prod(set(A), A → num → real) → num → real) → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Deps: []registry.EntryLike{angularRepresentativeDef},
	Reading: "Existence and uniqueness are asserted for positive even rank. " +
		"Outside those hypotheses this Hilbert choice has no geometric specification.",
	Equations: []string{
		"∀M:manifold_ops(A). ∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"    riemannian_angular_form(M, g) = " +
			"    (εψ:(prod(set(prod(A, prod(set(A), A → num → real) → num → real)), " +
			"                prod(A, prod(set(A), A → num → real) → num → real) → num → real) → " +
			"            (num → real) → " +
			"            (num → num → real) → " +
			"            real). " +
			"        riemannian_angular_representative(M, g, ψ))",
	},
})}

var frameFiberDef = frameFiberDefThm{family.Define(registry.DefEntry{
	Name:  "frameFiberDef",
	Key:   "prop_f4ed8e417d99c6d7",
	Const: "thom_frame_fiber",
	Type: "manifold_ops(A) → " +
		"prod(set(A), A → num → real) → " +
		"((num → real) → num → num → real) → " +
		"A → " +
		"(num → real) → " +
		"prod(A, prod(set(A), A → num → real) → num → real)",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀E:((num → real) → num → num → real). " +
			"∀x:A. " +
			"∀y:(num → real). " +
			"    thom_frame_fiber(M, c, E, x)(y) = " +
			"    (x, tangent_from_chart(M, c, x, matrix_act⟨M.dim⟩(E(snd(c)(x)), y)))",
	},
})}

var thomRepresentativeDef = thomRepresentativeDefThm{family.Define(registry.DefEntry{
	Name:  "thomRepresentativeDef",
	Key:   "prop_2e351d024e4c270a",
	Const: "riemannian_thom_representative",
	Type: "manifold_ops(A) → " +
		"(prod(set(A), A → num → real) → (num → real) → num → num → real) → " +
		"real → " +
		"(real → real) → " +
		"(prod(set(prod(A, prod(set(A), A → num → real) → num → real)), " +
		"        prod(A, prod(set(A), A → num → real) → num → real) → num → real) → " +
		"    (num → real) → " +
		"    (num → num → real) → " +
		"    real) → " +
		"bool",
	Deps: []registry.EntryLike{angularFormDef},
	Reading: "This is the gluing specification: d(ρψ) off the zero " +
		"section, π*e where the squared norm is below a. No closedness, " +
		"support or fiber-integral conclusion is built into this predicate.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀a:real. " +
			"∀ρ:(real → real). " +
			"∀U:(prod(set(prod(A, prod(set(A), A → num → real) → num → real)), " +
			"            prod(A, prod(set(A), A → num → real) → num → real) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real). " +
			"    riemannian_thom_representative(M, g, a, ρ, U) ⇔ " +
			"    manifold_form_on(tangent_manifold(M), M.dim, U) ∧ " +
			"    manifold_form_restrict(tangent_manifold(M), tangent_punctured(M), U) = " +
			"    manifold_exterior_derivative(«punctured manifold», " +
			"        M.dim - 1, " +
			"        manifold_form_weight(«punctured manifold», " +
			"            (λp:prod(A, prod(set(A), A → num → real) → num → real). " +
			"                ρ(riemannian_pairing(M, g, fst(p), snd(p), snd(p)))), " +
			"            riemannian_angular_form(M, g))) ∧ " +
			"    manifold_form_restrict(tangent_manifold(M), «inner disk»(g, a), U) = " +
			"    manifold_form_pullback(open_submanifold(tangent_manifold(M), «inner disk»(g, a)), " +
			"        M, " +
			"        M.dim, " +
			"        (λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p)), " +
			"        riemannian_euler_form(M, g))",
	},
})}

var ThomFormDef = thomFormDefThm{family.Define(registry.DefEntry{
	Name:  "ThomFormDef",
	Key:   "prop_bd57b23f7941b9b7",
	Const: "riemannian_thom_form",
	Type: "manifold_ops(A) → " +
		"(prod(set(A), A → num → real) → (num → real) → num → num → real) → " +
		"real → " +
		"(real → real) → " +
		"prod(set(prod(A, prod(set(A), A → num → real) → num → real)), " +
		"    prod(A, prod(set(A), A → num → real) → num → real) → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Deps: []registry.EntryLike{angularFormDef},
	Reading: "Defined explicitly by two-open gluing (no Hilbert choice): d(ρψ) on the punctured " +
		"tangent bundle and π*e on the inner squared-norm disk {g(v,v) < a}. For a positive-even " +
		"oriented Riemannian manifold and a radial cutoff ρ, ThomRepresentativeExistsUnique shows via " +
		"differential_form.FormGlue that this glued family is the unique Thom representative.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀a:real. " +
			"∀ρ:(real → real). " +
			"    riemannian_thom_form(M, g, a, ρ) = " +
			"    manifold_form_glue(tangent_manifold(M), " +
			"        tangent_punctured(M), " +
			"        «inner disk»(g, a), " +
			"        manifold_exterior_derivative(«punctured manifold», " +
			"            M.dim - 1, " +
			"            manifold_form_weight(«punctured manifold», " +
			"                (λp:prod(A, prod(set(A), A → num → real) → num → real). " +
			"                    ρ(riemannian_pairing(M, g, fst(p), snd(p), snd(p)))), " +
			"                riemannian_angular_form(M, g))), " +
			"        manifold_form_pullback(open_submanifold(tangent_manifold(M), «inner disk»(g, a)), " +
			"            M, " +
			"            M.dim, " +
			"            (λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p)), " +
			"            riemannian_euler_form(M, g)))",
	},
})}
