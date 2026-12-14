package smooth_singular

import (
	"github.com/euc-ai/xugo/library/registry"
)

// simplexExtensionDef — `smooth_simplex_extension(M, k, σ, e)`: the pair e,
// a domain U and a map ε, is a smooth extension of the k-simplex σ — U is
// open in ℝᵏ⁺¹ and holds Δᵏ, ε is a smooth map of U into M, and ε agrees with
// σ on Δᵏ. A structure on e: its four clauses are its axioms, read at an
// extension in hand (ExtensionDomainOpen, ExtensionHoldsSimplex,
// ExtensionSmooth, ExtensionAgrees).
var simplexExtensionDef = simplexExtensionDefThm{family.DefineStructure(registry.DefEntry{
	Name:    "simplexExtensionDef",
	Key:     "prop_c5e24742e76538c0",
	Const:   "smooth_simplex_extension",
	Subject: "e",
	Type: "manifold_ops(A) → " +
		"num → " +
		"((num → real) → A) → " +
		"prod(set(num → real), (num → real) → A) → " +
		"bool",
	Reading: "The extension is on an open neighbourhood in R^(k + 1), and " +
		"agreement is required only on the simplex. This is equivalent to smooth " +
		"extension in its affine hyperplane by composing with an affine retraction.",
	Equations: []string{
		"∀M:manifold_ops(A). ∀k:num. ∀σ:((num → real) → A). ∀e:prod(set(num → real), (num → real) → A). " +
			"    smooth_simplex_extension(M, k, σ, e) ⇔ " +
			"    fst(e) ∈ euclidean_topology(k + 1) ∧ " +
			"    euclidean_simplex(k) ⊆ fst(e) ∧ " +
			"    smooth_manifold_map(euclidean_open_manifold(k + 1, fst(e)), M, snd(e)) ∧ " +
			"    (∀y:(num → real). y ∈ euclidean_simplex(k) ⇒ snd(e)(y) = σ(y))",
	},
})}

var simplicesDef = simplicesDefThm{family.Define(registry.DefEntry{
	Name:  "simplicesDef",
	Key:   "prop_88a3a63a2552fb04",
	Const: "smooth_singular_simplices",
	Type:  "manifold_ops(A) → num → set((num → real) → A)",
	Deps:  []registry.EntryLike{simplexExtensionDef},
	Reading: "Normalization to junk outside the simplex is inherited from singular_simplices. " +
		"Smoothness is asserted of an extension, not of that discontinuously normalized total map.",
	Equations: []string{
		"∀M:manifold_ops(A). ∀k:num. " +
			"    smooth_singular_simplices(M, k) = " +
			"    {σ:((num → real) → A) | " +
			"        σ ∈ singular_simplices(M.topology, k) ∧ " +
			"        (∃e:prod(set(num → real), (num → real) → A). smooth_simplex_extension(M, k, σ, e))}",
	},
})}

var SingularSetDef = singularSetDefThm{family.Define(registry.DefEntry{
	Name:  "SingularSetDef",
	Key:   "prop_b8f920dabe3cdb22",
	Const: "smooth_singular_set",
	Type:  "manifold_ops(A) → simplicial_ops((num → real) → A)",
	Deps:  []registry.EntryLike{simplicesDef},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"    smooth_singular_set(M) = " +
			"    mk_simplicial(smooth_singular_simplices(M), " +
			"        singular_set(M.topology).d, " +
			"        singular_set(M.topology).s)",
	},
})}

var ChainComplexDef = chainComplexDefThm{family.Define(registry.DefEntry{
	Name:  "ChainComplexDef",
	Key:   "prop_d8ce31cc0978dc97",
	Const: "smooth_singular_complex",
	Type:  "manifold_ops(A) → complex_ops(real, ((num → real) → A) → real)",
	Deps:  []registry.EntryLike{SingularSetDef},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"    smooth_singular_complex(M) = simplicial_chain_complex(real_ring, smooth_singular_set(M))",
	},
})}

var CohomologyModuleDef = cohomologyModuleDefThm{family.Define(registry.DefEntry{
	Name:  "CohomologyModuleDef",
	Key:   "prop_968dfd9d60498b8e",
	Const: "smooth_singular_cohomology_module",
	Type:  "manifold_ops(A) → num → module_ops(real, set(((num → real) → A) → real))",
	Deps:  []registry.EntryLike{SingularSetDef},
	Equations: []string{
		"∀M:manifold_ops(A). ∀k:num. " +
			"    smooth_singular_cohomology_module(M, k) = " +
			"    cohomology_module(singular_cochain_complex_of(smooth_singular_set(M)), k)",
	},
})}

var CohomologyPullbackDef = cohomologyPullbackDefThm{family.Define(registry.DefEntry{
	Name:  "CohomologyPullbackDef",
	Key:   "prop_12573b723ccb0080",
	Const: "smooth_singular_cohomology_pullback",
	Type: "manifold_ops(A) → " +
		"(A → B) → " +
		"num → " +
		"set(((num → real) → B) → real) → " +
		"set(((num → real) → A) → real)",
	Deps: []registry.EntryLike{SingularSetDef},
	Equations: []string{
		"∀M:manifold_ops(A). ∀f:(A → B). " +
			"    smooth_singular_cohomology_pullback(M, f) = " +
			"    cohomology_map(singular_cochain_complex_of(smooth_singular_set(M)), " +
			"        singular_cochain_pullback_of(smooth_singular_set(M), f))",
	},
})}

var simplexIntegralDef = simplexIntegralDefThm{family.Define(registry.DefEntry{
	Name:  "simplexIntegralDef",
	Key:   "prop_ec27a72672dea22f",
	Const: "smooth_simplex_integral",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"((num → real) → A) → " +
		"real",
	Deps: []registry.EntryLike{simplicesDef},
	Reading: "The integrand is the coefficient of the pullback in the oriented affine simplex " +
		"chart, extended by zero outside the closed simplex. Its discontinuity at the boundary is " +
		"harmless for the iterated Lebesgue integral. Degree zero evaluates the form at the single vertex.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀σ:((num → real) → A). " +
			"    smooth_simplex_integral(M, k, ω, σ) = " +
			"    COND(σ ∈ smooth_singular_simplices(M, k), " +
			"        vec_integral⟨k⟩(λx:(num → real). " +
			"                COND(vec⟨k⟩(x) ∧ simplex_affine_coordinates(k, x) ∈ euclidean_simplex(k), " +
			"                    manifold_form_pullback(euclidean_open_manifold(k + 1, " +
			"                            fst((εe:prod(set(num → real), (num → real) → A). " +
			"                                    smooth_simplex_extension(M, k, σ, e)))), " +
			"                        M, " +
			"                        k, " +
			"                        snd((εe:prod(set(num → real), (num → real) → A). " +
			"                                smooth_simplex_extension(M, k, σ, e))), " +
			"                        ω)((fst((εe:prod(set(num → real), (num → real) → A). " +
			"                                    smooth_simplex_extension(M, k, σ, e))), " +
			"                            identity_map), " +
			"                        simplex_affine_coordinates(k, x), " +
			"                        (λi:num. λj:num. " +
			"                            COND(j < k, COND(i = 0, -&1, COND(i = j + 1, &1, &0)), &0))), " +
			"                    &0)), " +
			"        &0)",
	},
})}

var IntegrationDef = integrationDefThm{family.Define(registry.DefEntry{
	Name:  "IntegrationDef",
	Key:   "prop_11b3e3fdeaf8797a",
	Const: "de_rham_integration_cochain",
	Type: "manifold_ops(A) → " +
		"num → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"((num → real) → A) → " +
		"real",
	Deps: []registry.EntryLike{simplexIntegralDef},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    de_rham_integration_cochain(M, k, ω) = smooth_simplex_integral(M, k, ω)",
	},
})}

var IntegrationClassDef = integrationClassDefThm{family.Define(registry.DefEntry{
	Name:  "IntegrationClassDef",
	Key:   "prop_7bad694d3c5cbdeb",
	Const: "de_rham_integration_class",
	Type: "manifold_ops(A) → " +
		"num → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"set(((num → real) → A) → real)",
	Deps: []registry.EntryLike{IntegrationDef, SingularSetDef},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"    de_rham_integration_class(M) = " +
			"    cohomology_map(singular_cochain_complex_of(smooth_singular_set(M)), " +
			"        de_rham_integration_cochain(M))",
	},
})}
