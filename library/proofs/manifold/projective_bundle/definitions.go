package projective_bundle

import (
	"github.com/euc-ai/xugo/library/registry"
)

var SpaceDef = spaceDefThm{family.Define(registry.DefEntry{
	Name:  "SpaceDef",
	Key:   "prop_cd39ca3d0edec8da",
	Const: "projective_space",
	Type:  "set(set(A)) → projection_bundle_ops(A) → set(prod(A, num → num → complex))",
	Equations: []string{
		"∀T:set(set(A)). ∀E:projection_bundle_ops(A). " +
			"    projective_space(T, E) = " +
			"    {p:prod(A, num → num → complex) | " +
			"        fst(p) ∈ ⋃T ∧ " +
			"        (∀i j:num. " +
			"            snd(p)(i, j) = " +
			"            COND(i < E.size ∧ j < E.size, complex_conj(snd(p)(j, i)), complex_of_real(&0))) ∧ " +
			"        (∀i j:num. " +
			"            i < E.size ∧ j < E.size ⇒ " +
			"            module_sum(complex_add, " +
			"                complex_of_real(&0), " +
			"                {l:num | l < E.size}, " +
			"                λl:num. snd(p)(i, l) * snd(p)(l, j)) = " +
			"            snd(p)(i, j) ∧ " +
			"            module_sum(complex_add, " +
			"                complex_of_real(&0), " +
			"                {l:num | l < E.size}, " +
			"                λl:num. E.projection(fst(p), i, l) * snd(p)(l, j)) = " +
			"            snd(p)(i, j)) ∧ " +
			"        module_sum(complex_add, " +
			"            complex_of_real(&0), " +
			"            {l:num | l < E.size}, " +
			"            λl:num. snd(p)(l, l)) = " +
			"        complex_of_real(&1)}",
	},
})}

var topologyDef = topologyDefThm{family.Define(registry.DefEntry{
	Name:  "topologyDef",
	Key:   "prop_a156ed237334ef7c",
	Deps:  []registry.EntryLike{SpaceDef},
	Const: "projective_topology",
	Type:  "set(set(A)) → projection_bundle_ops(A) → set(set(prod(A, num → num → complex)))",
	Equations: []string{
		"∀T:set(set(A)). ∀E:projection_bundle_ops(A). " +
			"    projective_topology(T, E) = " +
			"    subtopology(product_topology(T, " +
			"            indexed_product_topology({i:num | i < E.size}, " +
			"                λi:num. (λj:num. complex_of_real(&0)), " +
			"                λi:num. complex_coordinate_topology(E.size))), " +
			"        projective_space(T, E))",
	},
})}

var frameEntryDef = frameEntryDefThm{family.Define(registry.DefEntry{
	Name:  "frameEntryDef",
	Key:   "prop_9ffca2cfa7ff5f2",
	Const: "projective_frame_entry",
	Type:  "(A → num → num → complex) → prod(A, num → num → complex) → num → num → num → complex",
	Equations: []string{
		"∀F:(A → num → num → complex). ∀p:prod(A, num → num → complex). ∀N i j:num. " +
			"    projective_frame_entry(F, p, N, i, j) = " +
			"    module_sum(complex_add, " +
			"        complex_of_real(&0), " +
			"        {a:num | a < N}, " +
			"        λa:num. " +
			"            module_sum(complex_add, " +
			"                complex_of_real(&0), " +
			"                {b:num | b < N}, " +
			"                λb:num. complex_conj(F(fst(p), a, i)) * snd(p)(a, b) * F(fst(p), b, j)))",
	},
})}

var chartDef = chartDefThm{family.Define(registry.DefEntry{
	Name:  "chartDef",
	Key:   "prop_4949cf667db8b89",
	Deps:  []registry.EntryLike{SpaceDef, frameEntryDef},
	Const: "projective_chart",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"num → " +
		"prod(set(A), A → num → real) → " +
		"(A → num → num → complex) → " +
		"num → " +
		"prod(set(prod(A, num → num → complex)), prod(A, num → num → complex) → num → real)",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r:num. " +
			"∀c:prod(set(A), A → num → real). " +
			"∀F:(A → num → num → complex). " +
			"∀l:num. " +
			"    projective_chart(M, E, r, c, F, l) = " +
			"    ({p:prod(A, num → num → complex) | " +
			"            p ∈ projective_space(M.topology, E) ∧ " +
			"            fst(p) ∈ fst(c) ∧ " +
			"            &0 < re(projective_frame_entry(F, p, E.size, l, l))}, " +
			"        λp:prod(A, num → num → complex). λi:num. " +
			"            COND(i < M.dim, " +
			"                snd(c)(fst(p), i), " +
			"                COND(i < M.dim + 2 * (r - 1), " +
			"                    COND(nat_mod(i - M.dim, 2) = 0, " +
			"                        re(projective_frame_entry(F, " +
			"                                p, " +
			"                                E.size, " +
			"                                COND(nat_div(i - M.dim, 2) < l, " +
			"                                    nat_div(i - M.dim, 2), " +
			"                                    suc(nat_div(i - M.dim, 2))), " +
			"                                l) / " +
			"                            projective_frame_entry(F, p, E.size, l, l)), " +
			"                        im(projective_frame_entry(F, " +
			"                                p, " +
			"                                E.size, " +
			"                                COND(nat_div(i - M.dim, 2) < l, " +
			"                                    nat_div(i - M.dim, 2), " +
			"                                    suc(nat_div(i - M.dim, 2))), " +
			"                                l) / " +
			"                            projective_frame_entry(F, p, E.size, l, l))), " +
			"                    &0)))",
	},
})}

var ManifoldDef = manifoldDefThm{family.Define(registry.DefEntry{
	Name:  "ManifoldDef",
	Key:   "prop_f9a90b3b14751a94",
	Deps:  []registry.EntryLike{topologyDef, chartDef},
	Const: "projective_bundle_manifold",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"num → " +
		"manifold_ops(prod(A, num → num → complex))",
	Equations: []string{
		"∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀r:num. " +
			"    projective_bundle_manifold(M, E, r) = " +
			"    mk_manifold(M.dim + 2 * (r - 1), " +
			"        projective_topology(M.topology, E), " +
			"        {e:prod(set(prod(A, num → num → complex)), prod(A, num → num → complex) → num → real) | " +
			"            ∃c:prod(set(A), A → num → real). ∃F:(A → num → num → complex). ∃l:num. " +
			"                compatible_chart(M, c) ∧ " +
			"                smooth_projection_frame(M, E, r, fst(c), F) ∧ " +
			"                l < r ∧ " +
			"                e = projective_chart(M, E, r, c, F, l)})",
	},
})}

var TautologicalDef = tautologicalDefThm{family.Define(registry.DefEntry{
	Name:  "TautologicalDef",
	Key:   "prop_6e9974f6d441df6e",
	Deps:  []registry.EntryLike{SpaceDef},
	Const: "projective_tautological",
	Type: "set(set(A)) → " +
		"projection_bundle_ops(A) → " +
		"projection_bundle_ops(prod(A, num → num → complex))",
	Equations: []string{
		"∀T:set(set(A)). ∀E:projection_bundle_ops(A). " +
			"    projective_tautological(T, E) = " +
			"    mk_projection_bundle(E.size, " +
			"        λp:prod(A, num → num → complex). λi:num. λj:num. " +
			"            COND(p ∈ projective_space(T, E), snd(p)(i, j), complex_of_real(&0)))",
	},
})}

var complementDef = complementDefThm{family.Define(registry.DefEntry{
	Name:  "complementDef",
	Key:   "prop_9184fe46f82bd5d7",
	Deps:  []registry.EntryLike{SpaceDef},
	Const: "projective_complement",
	Type: "set(set(A)) → " +
		"projection_bundle_ops(A) → " +
		"projection_bundle_ops(prod(A, num → num → complex))",
	Equations: []string{
		"∀T:set(set(A)). ∀E:projection_bundle_ops(A). " +
			"    projective_complement(T, E) = " +
			"    mk_projection_bundle(E.size, " +
			"        λp:prod(A, num → num → complex). λi:num. λj:num. " +
			"            COND(p ∈ projective_space(T, E), " +
			"                E.projection(fst(p), i, j) - snd(p)(i, j), " +
			"                complex_of_real(&0)))",
	},
})}

var modelManifoldDef = modelManifoldDefThm{family.Define(registry.DefEntry{
	Name:  "modelManifoldDef",
	Key:   "prop_eb965a4127f1fbb5",
	Deps:  []registry.EntryLike{ManifoldDef},
	Const: "projective_model_manifold",
	Type:  "num → manifold_ops(prod(bool, num → num → complex))",
	Equations: []string{
		"∀r:num. " +
			"    projective_model_manifold(r) = " +
			"    projective_bundle_manifold( " +
			"        mk_manifold(0, {U:set(bool) | U ⊆ {⊤}}, {({⊤}, λb:bool. λi:num. &0)}), " +
			"        projection_trivial({U:set(bool) | U ⊆ {⊤}}, r), " +
			"        r)",
	},
})}

var trivializationDef = trivializationDefThm{family.Define(registry.DefEntry{
	Name:  "trivializationDef",
	Key:   "prop_c5d9783c7227c2b1",
	Const: "projective_frame_map",
	Type: "num → " +
		"(A → num → num → complex) → " +
		"prod(A, prod(bool, num → num → complex)) → " +
		"prod(A, num → num → complex)",
	Equations: []string{
		"∀r:num. ∀F:(A → num → num → complex). ∀p:prod(A, prod(bool, num → num → complex)). " +
			"    projective_frame_map(r, F, p) = " +
			"    (fst(p), " +
			"        λi:num. λj:num. " +
			"            module_sum(complex_add, " +
			"                complex_of_real(&0), " +
			"                {a:num | a < r}, " +
			"                λa:num. " +
			"                    module_sum(complex_add, " +
			"                        complex_of_real(&0), " +
			"                        {b:num | b < r}, " +
			"                        λb:num. " +
			"                            F(fst(p), i, a) * " +
			"                            snd(snd(p))(a, b) * " +
			"                            complex_conj(F(fst(p), j, b)))))",
	},
})}

var fiberIntegralDef = fiberIntegralDefThm{family.Define(registry.DefEntry{
	Name: "fiberIntegralDef",
	Key:  "prop_26e5f42bb0e13576",
	Deps: []registry.EntryLike{
		ManifoldDef,
		modelManifoldDef,
		trivializationDef,
	},
	Const: "projective_fiber_integral",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"num → " +
		"num → " +
		"(prod(set(prod(A, num → num → complex)), prod(A, num → num → complex) → num → real) → " +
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
			"∀ω:(prod(set(prod(A, num → num → complex)), prod(A, num → num → complex) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real). " +
			"    projective_fiber_integral(M, E, r, k, ω) = " +
			"    εβ:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"        manifold_form_on(M, k, β) ∧ " +
			"        (∀U:set(A). ∀F:(A → num → num → complex). " +
			"            smooth_projection_frame(M, E, r, U, F) ⇒ " +
			"            manifold_form_restrict(M, U, β) = " +
			"            manifold_fiber_integral(open_submanifold(M, U), " +
			"                projective_model_manifold(r), " +
			"                k, " +
			"                manifold_form_pullback( " +
			"                    product_manifold(open_submanifold(M, U), projective_model_manifold(r)), " +
			"                    projective_bundle_manifold(M, E, r), " +
			"                    k + 2 * (r - 1), " +
			"                    projective_frame_map(r, F), " +
			"                    ω)))",
	},
})}

var fiberClassDef = fiberClassDefThm{family.Define(registry.DefEntry{
	Name:  "fiberClassDef",
	Key:   "prop_db2bdd55f66b4c8d",
	Deps:  []registry.EntryLike{fiberIntegralDef},
	Const: "projective_fiber_class",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"num → " +
		"num → " +
		"set(prod(set(prod(A, num → num → complex)), prod(A, num → num → complex) → num → real) → " +
		"    (num → real) → " +
		"    (num → num → real) → " +
		"    real) → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀a:set(prod(set(prod(A, num → num → complex)), prod(A, num → num → complex) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real). " +
			"    projective_fiber_class(M, E, r, k, a) = " +
			"    induced_map(λω:(prod(set(prod(A, num → num → complex)), " +
			"                    prod(A, num → num → complex) → num → real) → " +
			"                (num → real) → " +
			"                (num → num → real) → " +
			"                real). " +
			"            de_rham_class(M, k, projective_fiber_integral(M, E, r, k, ω)), " +
			"        a)",
	},
})}

var hyperplanePowerDef = hyperplanePowerDefThm{family.Define(registry.DefEntry{
	Name:  "hyperplanePowerDef",
	Key:   "prop_b6e12bc1e112c285",
	Deps:  []registry.EntryLike{ManifoldDef, TautologicalDef},
	Const: "projective_hyperplane_power",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"num → " +
		"num → " +
		"prod(set(prod(A, num → num → complex)), prod(A, num → num → complex) → num → real) → " +
		"(num → real) → " +
		"(num → num → real) → " +
		"real",
	Equations: []string{
		"∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀r:num. " +
			"    projective_hyperplane_power(M, E, r, 0) = " +
			"    manifold_form_unit(projective_bundle_manifold(M, E, r))",
		"∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀r k:num. " +
			"    projective_hyperplane_power(M, E, r, suc(k)) = " +
			"    manifold_form_wedge(projective_bundle_manifold(M, E, r), " +
			"        2 * k, " +
			"        2, " +
			"        projective_hyperplane_power(M, E, r, k), " +
			"        (λc:prod(set(prod(A, num → num → complex)), prod(A, num → num → complex) → num → real). " +
			"        λy:(num → real). " +
			"        λV:(num → num → real). " +
			"            -chern_character_form(projective_bundle_manifold(M, E, r), " +
			"                projective_tautological(M.topology, E), " +
			"                (λi:num. " +
			"                λj:num. " +
			"                λc:prod(set(prod(A, num → num → complex)), " +
			"                        prod(A, num → num → complex) → num → real). " +
			"                λy:(num → real). " +
			"                λV:(num → num → real). " +
			"                    complex_of_real(&0)), " +
			"                1, " +
			"                c, " +
			"                y, " +
			"                V)))",
	},
})}

var compactFiberClassDef = compactFiberClassDefThm{family.Define(registry.DefEntry{
	Name:  "compactFiberClassDef",
	Key:   "prop_e07a1b110b2155d",
	Deps:  []registry.EntryLike{fiberIntegralDef},
	Const: "projective_compact_fiber_class",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"num → " +
		"num → " +
		"set(prod(set(prod(A, num → num → complex)), prod(A, num → num → complex) → num → real) → " +
		"    (num → real) → " +
		"    (num → num → real) → " +
		"    real) → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀a:set(prod(set(prod(A, num → num → complex)), prod(A, num → num → complex) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real). " +
			"    projective_compact_fiber_class(M, E, r, k, a) = " +
			"    induced_map(λω:(prod(set(prod(A, num → num → complex)), " +
			"                    prod(A, num → num → complex) → num → real) → " +
			"                (num → real) → " +
			"                (num → num → real) → " +
			"                real). " +
			"            compact_de_rham_class(M, k, projective_fiber_integral(M, E, r, k, ω)), " +
			"        a)",
	},
})}
