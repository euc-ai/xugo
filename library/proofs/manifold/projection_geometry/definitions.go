package projection_geometry

import (
	"github.com/euc-ai/xugo/library/registry"
)

var FrameDef = frameDefThm{family.Define(registry.DefEntry{
	Name:  "FrameDef",
	Key:   "prop_ade3d139f33e5f1e",
	Const: "smooth_projection_frame",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"num → " +
		"set(A) → " +
		"(A → num → num → complex) → " +
		"bool",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r:num. " +
			"∀U:set(A). " +
			"∀F:(A → num → num → complex). " +
			"    smooth_projection_frame(M, E, r, U, F) ⇔ " +
			"    smooth_projection_bundle(M, E) ∧ " +
			"    U ∈ M.topology ∧ " +
			"    (∀i j:num. " +
			"        i < E.size ∧ j < r ⇒ " +
			"        smooth_manifold_function(open_submanifold(M, U), λx:A. re(F(x, i, j))) ∧ " +
			"        smooth_manifold_function(open_submanifold(M, U), λx:A. im(F(x, i, j)))) ∧ " +
			"    (∀x:A. ∀i j:num. " +
			"        x ∈ U ⇒ " +
			"        (F(x, i, j) = COND(i < E.size ∧ j < r, F(x, i, j), complex_of_real(&0))) ∧ " +
			"        (i < r ∧ j < r ⇒ " +
			"            module_sum(complex_add, " +
			"                complex_of_real(&0), " +
			"                {l:num | l < E.size}, " +
			"                λl:num. complex_conj(F(x, l, i)) * F(x, l, j)) = " +
			"            COND(i = j, complex_of_real(&1), complex_of_real(&0))) ∧ " +
			"        (i < E.size ∧ j < E.size ⇒ " +
			"            module_sum(complex_add, " +
			"                complex_of_real(&0), " +
			"                {l:num | l < r}, " +
			"                λl:num. F(x, i, l) * complex_conj(F(x, j, l))) = " +
			"            E.projection(x, i, j)))",
	},
})}

var chartDef = chartDefThm{family.Define(registry.DefEntry{
	Name:  "chartDef",
	Key:   "prop_4044a80a5a824712",
	Const: "projection_total_chart",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"num → " +
		"prod(set(A), A → num → real) → " +
		"(A → num → num → complex) → " +
		"prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real)",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r:num. " +
			"∀c:prod(set(A), A → num → real). " +
			"∀F:(A → num → num → complex). " +
			"    projection_total_chart(M, E, r, c, F) = " +
			"    ({p:prod(A, num → complex) | p ∈ projection_total_space(M.topology, E) ∧ fst(p) ∈ fst(c)}, " +
			"        λp:prod(A, num → complex). λi:num. " +
			"            COND(i < M.dim, " +
			"                snd(c)(fst(p), i), " +
			"                COND(i < M.dim + 2 * r, " +
			"                    COND(nat_mod(i - M.dim, 2) = 0, " +
			"                        re(module_sum(complex_add, " +
			"                                complex_of_real(&0), " +
			"                                {j:num | j < E.size}, " +
			"                                λj:num. " +
			"                                    complex_conj(F(fst(p), j, nat_div(i - M.dim, 2))) * " +
			"                                    snd(p)(j))), " +
			"                        im(module_sum(complex_add, " +
			"                                complex_of_real(&0), " +
			"                                {j:num | j < E.size}, " +
			"                                λj:num. " +
			"                                    complex_conj(F(fst(p), j, nat_div(i - M.dim, 2))) * " +
			"                                    snd(p)(j)))), " +
			"                    &0)))",
	},
})}

var TotalManifoldDef = totalManifoldDefThm{family.Define(registry.DefEntry{
	Name:  "TotalManifoldDef",
	Key:   "prop_15c56559bb47c87",
	Deps:  []registry.EntryLike{FrameDef, chartDef},
	Const: "projection_total_manifold",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"num → " +
		"manifold_ops(prod(A, num → complex))",
	Equations: []string{
		"∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀r:num. " +
			"    projection_total_manifold(M, E, r) = " +
			"    mk_manifold(M.dim + 2 * r, " +
			"        projection_total_topology(M.topology, E), " +
			"        {e:prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real) | " +
			"            ∃c:prod(set(A), A → num → real). ∃F:(A → num → num → complex). " +
			"                compatible_chart(M, c) ∧ " +
			"                smooth_projection_frame(M, E, r, fst(c), F) ∧ " +
			"                e = projection_total_chart(M, E, r, c, F)})",
	},
})}

var OrientedManifoldDef = orientedManifoldDefThm{family.Define(registry.DefEntry{
	Name:  "OrientedManifoldDef",
	Key:   "prop_3df720d1ef2f2e0a",
	Deps:  []registry.EntryLike{FrameDef, chartDef},
	Const: "projection_oriented_manifold",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"num → " +
		"manifold_ops(prod(A, num → complex))",
	Equations: []string{
		"∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀r:num. " +
			"    projection_oriented_manifold(M, E, r) = " +
			"    mk_manifold(M.dim + 2 * r, " +
			"        projection_total_topology(M.topology, E), " +
			"        {e:prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real) | " +
			"            ∃c:prod(set(A), A → num → real). ∃F:(A → num → num → complex). " +
			"                positive_manifold_chart(M, c) ∧ " +
			"                smooth_projection_frame(M, E, r, fst(c), F) ∧ " +
			"                e = projection_total_chart(M, E, r, c, F)})",
	},
})}

var FiberProperSupportDef = fiberProperSupportDefThm{family.Define(registry.DefEntry{
	Name:  "FiberProperSupportDef",
	Key:   "prop_f41262643f5f08f0",
	Deps:  []registry.EntryLike{TotalManifoldDef},
	Const: "projection_fiber_proper",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"num → " +
		"(prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real) → " +
		"    (num → real) → " +
		"    (num → num → real) → " +
		"    real) → " +
		"bool",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r:num. " +
			"∀ω:(prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real). " +
			"    projection_fiber_proper(M, E, r, ω) ⇔ " +
			"    ∀K:set(A). " +
			"        compact_in(M.topology, K) ⇒ " +
			"        compact_in(projection_total_manifold(M, E, r).topology, " +
			"            manifold_form_support(projection_total_manifold(M, E, r), ω) ∩ " +
			"            {p:prod(A, num → complex) | fst(p) ∈ K})",
	},
})}

var hasFiberIntegralDef = hasFiberIntegralDefThm{family.Define(registry.DefEntry{
	Name:  "hasFiberIntegralDef",
	Key:   "prop_405697081326756a",
	Deps:  []registry.EntryLike{FrameDef, chartDef},
	Const: "projection_has_fiber_integral",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"num → " +
		"num → " +
		"(prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real) → " +
		"    (num → real) → " +
		"    (num → num → real) → " +
		"    real) → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀ω:(prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real). " +
			"∀β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    projection_has_fiber_integral(M, E, r, k, ω, β) ⇔ " +
			"    manifold_form_on(M, k, β) ∧ " +
			"    (∀c:prod(set(A), A → num → real). " +
			"    ∀F:(A → num → num → complex). " +
			"    ∀y:(num → real). " +
			"    ∀V:(num → num → real). " +
			"        compatible_chart(M, c) ∧ " +
			"        smooth_projection_frame(M, E, r, fst(c), F) ∧ " +
			"        y ∈ image(snd(c), fst(c)) ⇒ " +
			"        β(c, y, V) = " +
			"        vec_integral⟨2 * r⟩(λz:(num → real). " +
			"                ω(projection_total_chart(M, E, r, c, F), " +
			"                    (λi:num. COND(i < M.dim, y(i), COND(i < M.dim + 2 * r, z(i - M.dim), &0))), " +
			"                    (λi:num. λj:num. " +
			"                        COND(i < M.dim ∧ j < k, " +
			"                            V(i, j), " +
			"                            COND(M.dim ≤ i ∧ " +
			"                                i < M.dim + 2 * r ∧ " +
			"                                k ≤ j ∧ " +
			"                                j < k + 2 * r ∧ " +
			"                                i - M.dim = j - k, " +
			"                                &1, " +
			"                                &0))))))",
	},
})}

var FiberIntegralDef = fiberIntegralDefThm{family.Define(registry.DefEntry{
	Name:  "FiberIntegralDef",
	Key:   "prop_1c5b240793f155ef",
	Deps:  []registry.EntryLike{hasFiberIntegralDef},
	Const: "projection_fiber_integral",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"num → " +
		"num → " +
		"(prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real) → " +
		"    (num → real) → " +
		"    (num → num → real) → " +
		"    real) → " +
		"prod(set(A), A → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀ω:(prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real). " +
			"    projection_fiber_integral(M, E, r, k, ω) = " +
			"    εβ:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"        projection_has_fiber_integral(M, E, r, k, ω, β)",
	},
})}
