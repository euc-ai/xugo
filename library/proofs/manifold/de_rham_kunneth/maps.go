// The comparison is linear and natural in its first factor.

package de_rham_kunneth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_product"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/registry"
)

var KunnethMapHom = kunnethMapHomThm{family.Add(registry.ProofEntry{
	Name: "KunnethMapHom",
	Key:  "prop_d96a924762ce7edd",
	Reading: "The tagged classes need only be valid and finite in " +
		"number; their independence and spanning are not needed for linearity.",
	Deps: []registry.EntryLike{
		KunnethMapDef,
		KunnethCoefficientModule,
		de_rham_product.ExternalProductBilinear,
		function_module.IndexedProductSumHom,
		module_homomorphism.ModuleHomomorphismDef,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀N:smooth_manifold_on(B). " +
			"∀k:num. " +
			"∀E:set(prod(num, set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real))).",
		Hypotheses: []string{
			"finite(E)",
			"∀e:prod(num, set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real)). " +
				"    e ∈ E ⇒ snd(e) ∈ de_rham_cohomology_module(N, fst(e)).carrier",
		},
		Conclusion: "module_homomorphism(real_ring, " +
			"    de_rham_kunneth_module(M, k, E), " +
			"    de_rham_cohomology_module(product_manifold(M, N), k), " +
			"    de_rham_kunneth_map(M, N, k, E))",
	},
		"At each active degree, fix the second argument of ExternalProductBilinear; "+
			"the degree sum equals k. Above k use the zero map out of the zero summand. "+
			"IndexedProductSumHom sums these homomorphisms over E."),
})}

var KunnethNaturality = kunnethNaturalityThm{family.Add(registry.ProofEntry{
	Name: "KunnethNaturality",
	Key:  "prop_614c1e4cb9165a26",
	Reading: "The coefficient pullback is specified on its carrier by the " +
		"component equations. Both families belong to their coefficient modules, " +
		"which forces zero values for negative summands and fixes all values outside E.",
	Deps: []registry.EntryLike{
		KunnethMapDef,
		KunnethMapHom,
		de_rham_product.ExternalProductNaturality,
		de_rham.Complex,
		de_rham.PullbackCochain,
		de_rham.PullbackDef,
		differential_form.PullbackIdentity,
		cochain_complex.CohomologyMapHom,
		cochain_complex.CohomologyMapIdentity,
		module_homomorphism.HomSum,
		smooth_manifold.SmoothMapIdentity,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:smooth_manifold_on(B). " +
			"∀L:manifold_ops(C). " +
			"∀k:num. " +
			"∀E:set(prod(num, " +
			"            set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real))). " +
			"∀f:(C → A). " +
			"∀a:(prod(num, set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real)) → " +
			"        set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)). " +
			"∀b:(prod(num, set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real)) → " +
			"        set(prod(set(C), C → num → real) → (num → real) → (num → num → real) → real)).",
		Hypotheses: []string{
			"smooth_manifold_map(L, M, f)",
			"finite(E)",
			"∀e:prod(num, set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real)). " +
				"    e ∈ E ⇒ snd(e) ∈ de_rham_cohomology_module(N, fst(e)).carrier",
			"a ∈ de_rham_kunneth_module(M, k, E).carrier",
			"b ∈ de_rham_kunneth_module(L, k, E).carrier",
			"∀e:prod(num, set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real)). " +
				"    e ∈ E ∧ fst(e) ≤ k ⇒ b(e) = de_rham_pullback(L, M, k - fst(e), f)(a(e))",
		},
		Conclusion: "de_rham_pullback(product_manifold(L, N), " +
			"    product_manifold(M, N), " +
			"    k, " +
			"    (λz:prod(C, B). (f(fst(z)), snd(z))))(de_rham_kunneth_map(M, N, k, E)(a)) = " +
			"de_rham_kunneth_map(L, N, k, E)(b)",
	},
		"Pullback is a module homomorphism (PullbackCochain, CohomologyMapHom) and preserves "+
			"the finite sum (HomSum). ExternalProductNaturality with the identity on the second "+
			"factor gives the equality term by term at every permitted degree; above k both terms "+
			"are zero. The prescribed normalization determines the inactive coefficient coordinates."),
})}
