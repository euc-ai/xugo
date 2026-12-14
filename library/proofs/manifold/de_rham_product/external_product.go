// External products are bilinear, natural, and compatible with the graded multiplication and diagonal.

package de_rham_product

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/registry"
)

var ExternalProductClass = externalProductClassThm{family.Add(registry.ProofEntry{
	Name: "ExternalProductClass",
	Key:  "prop_366d90d59b9e97ae",
	Reading: "The product form puts first-factor columns before second-factor columns. " +
		"No compactness or orientation is required, and empty factors are included.",
	Deps: []registry.EntryLike{
		ExternalProductDef,
		WedgeClass,
		de_rham.Complex,
		de_rham.PullbackCochain,
		de_rham.PullbackDef,
		de_rham.ClassDef,
		de_rham.DeRhamCocyclesCoboundaries,
		cochain_complex.CohomologyMapCoset,
		differential_form.PullbackForm,
		differential_form.PullbackExteriorDerivative,
		smooth_manifold.SmoothProductProjections,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀p q:num. " +
			"∀α:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀β:(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"manifold_form_on(M, p, α)",
			"manifold_exterior_derivative(M, p, α) = de_rham_complex(M).zero",
			"manifold_form_on(N, q, β)",
			"manifold_exterior_derivative(N, q, β) = de_rham_complex(N).zero",
		},
		Conclusion: "de_rham_external_product(M, " +
			"    N, " +
			"    p, " +
			"    q, " +
			"    de_rham_class(M, p, α), " +
			"    de_rham_class(N, q, β)) = " +
			"de_rham_class(product_manifold(M, N), " +
			"    p + q, " +
			"    manifold_form_wedge(product_manifold(M, N), " +
			"        p, " +
			"        q, " +
			"        manifold_form_pullback(product_manifold(M, N), M, p, fst, α), " +
			"        manifold_form_pullback(product_manifold(M, N), N, q, snd, β)))",
	},
		"Both projections are smooth. CohomologyMapCoset and DeRhamCocyclesCoboundaries "+
			"identify the two pulled-back classes with their pulled-back closed forms, and "+
			"WedgeClass gives the displayed class of the product form."),
})}

var ExternalProductBilinear = externalProductBilinearThm{family.Add(registry.ProofEntry{
	Name: "ExternalProductBilinear",
	Key:  "prop_c99234f11a5b13f5",
	Deps: []registry.EntryLike{
		ExternalProductDef,
		WedgeBilinear,
		de_rham.Complex,
		de_rham.PullbackCochain,
		de_rham.PullbackDef,
		de_rham.CohomologyModuleDef,
		cochain_complex.CohomologyMapHom,
		smooth_manifold.ProductManifold,
		smooth_manifold.SmoothProductProjections,
		module_homomorphism.BilinearMapOfClauses,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀N:smooth_manifold_on(B). ∀p q:num.",
		Conclusion: "bilinear_map(real_ring, " +
			"    de_rham_cohomology_module(M, p), " +
			"    de_rham_cohomology_module(N, q), " +
			"    de_rham_cohomology_module(product_manifold(M, N), p + q), " +
			"    de_rham_external_product(M, N, p, q))",
	},
		"Projection pullbacks are linear into the two product cohomology degrees "+
			"(CohomologyMapHom). Compose each with the corresponding linear slice of WedgeBilinear; "+
			"carrier preservation and the two linearity laws give the external-product bilinear map."),
})}

var ExternalProductNaturality = externalProductNaturalityThm{family.Add(registry.ProofEntry{
	Name: "ExternalProductNaturality",
	Key:  "prop_249e6a75498a00a5",
	Reading: "All four point types and dimensions may differ. Equalities of composite " +
		"maps are used on their source carriers; no inverse or embedding hypotheses are needed.",
	Deps: []registry.EntryLike{
		ExternalProductDef,
		PullbackWedge,
		de_rham.Complex,
		de_rham.PullbackCochain,
		de_rham.PullbackDef,
		de_rham.CohomologyModuleDef,
		differential_form.PullbackCompose,
		differential_form.PullbackCoordinate,
		cochain_complex.CohomologyMapCompose,
		cochain_complex.CohomologyMapCongruence,
		smooth_manifold.SmoothProductPair,
		smooth_manifold.SmoothProductProjections,
		smooth_manifold.SmoothMapCompose,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:manifold_ops(B). " +
			"∀L:manifold_ops(C). " +
			"∀K:manifold_ops(D). " +
			"∀p q:num. " +
			"∀f:(A → C). " +
			"∀g:(B → D). " +
			"∀s:set(prod(set(C), C → num → real) → (num → real) → (num → num → real) → real). " +
			"∀t:set(prod(set(D), D → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_manifold_map(M, L, f)",
			"smooth_manifold_map(N, K, g)",
			"s ∈ de_rham_cohomology_module(L, p).carrier",
			"t ∈ de_rham_cohomology_module(K, q).carrier",
		},
		Conclusion: "de_rham_pullback(product_manifold(M, N), " +
			"    product_manifold(L, K), " +
			"    p + q, " +
			"    (λz:prod(A, B). (f(fst(z)), g(snd(z)))))(de_rham_external_product(L, K, p, q, s, t)) = " +
			"de_rham_external_product(M, " +
			"    N, " +
			"    p, " +
			"    q, " +
			"    de_rham_pullback(M, L, p, f)(s), " +
			"    de_rham_pullback(N, K, q, g)(t))",
	},
		"Build f×g using smooth projection compositions and pairing. PullbackWedge "+
			"separates its pullback of the product, and CohomologyMapCompose with the "+
			"projection identities identifies each factor with the required pullback."),
})}

var ExternalProductSwap = externalProductSwapThm{family.Add(registry.ProofEntry{
	Name: "ExternalProductSwap",
	Key:  "prop_f4a6161a20aaebc1",
	Reading: "The sign uses cohomological degrees p and q, not the dimensions " +
		"M.dim and N.dim. The equality lives on the reversed product point type B×A.",
	Deps: []registry.EntryLike{
		ExternalProductDef,
		PullbackWedge,
		WedgeGradedCommutative,
		de_rham.Complex,
		de_rham.PullbackCochain,
		de_rham.PullbackDef,
		de_rham.CohomologyModuleDef,
		differential_form.PullbackCompose,
		differential_form.PullbackCoordinate,
		cochain_complex.CohomologyMapCompose,
		cochain_complex.CohomologyMapCongruence,
		smooth_manifold.SmoothProductPair,
		smooth_manifold.SmoothProductProjections,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀N:smooth_manifold_on(B). " +
			"∀p q:num. " +
			"∀s:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀t:set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"s ∈ de_rham_cohomology_module(M, p).carrier",
			"t ∈ de_rham_cohomology_module(N, q).carrier",
		},
		Conclusion: "de_rham_pullback(product_manifold(N, M), " +
			"    product_manifold(M, N), " +
			"    p + q, " +
			"    (λz:prod(B, A). (snd(z), fst(z))))(de_rham_external_product(M, N, p, q, s, t)) = " +
			"de_rham_cohomology_module(product_manifold(N, M), p + q).smul((-&1)^(p * q), " +
			"    de_rham_external_product(N, M, q, p, t, s))",
	},
		"The swap is smooth by projections and pairing. Pullback interchanges the two "+
			"projection factors, and graded commutativity reverses their wedge with sign (-1)^(pq)."),
})}

var ExternalProductMultiplicative = externalProductMultiplicativeThm{family.Add(registry.ProofEntry{
	Name: "ExternalProductMultiplicative",
	Key:  "prop_613f3cbead2635ad",
	Reading: "The Koszul sign is (-1)^(q*r): only the second-factor class " +
		"of the first pair crosses the first-factor class of the second pair.",
	Deps: []registry.EntryLike{
		ExternalProductDef,
		WedgeAssociative,
		WedgeGradedCommutative,
		WedgeBilinear,
		PullbackWedge,
		de_rham.Complex,
		de_rham.PullbackCochain,
		de_rham.PullbackDef,
		de_rham.CohomologyModuleDef,
		cochain_complex.CohomologyMapHom,
		smooth_manifold.SmoothProductProjections,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀N:smooth_manifold_on(B). " +
			"∀p q r h:num. " +
			"∀s u:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀t v:set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"s ∈ de_rham_cohomology_module(M, p).carrier",
			"t ∈ de_rham_cohomology_module(N, q).carrier",
			"u ∈ de_rham_cohomology_module(M, r).carrier",
			"v ∈ de_rham_cohomology_module(N, h).carrier",
		},
		Conclusion: "de_rham_wedge(product_manifold(M, N), " +
			"    p + q, " +
			"    r + h, " +
			"    de_rham_external_product(M, N, p, q, s, t), " +
			"    de_rham_external_product(M, N, r, h, u, v)) = " +
			"de_rham_cohomology_module(product_manifold(M, N), p + q + (r + h)).smul((-&1)^(q * r), " +
			"    de_rham_external_product(M, " +
			"        N, " +
			"        p + r, " +
			"        q + h, " +
			"        de_rham_wedge(M, p, r, s, u), " +
			"        de_rham_wedge(N, q, h, t, v)))",
	},
		"Expand the two external products as wedges of projection pullbacks. Associate the "+
			"four factors, commute the middle degrees q and r, and combine like projection "+
			"factors with PullbackWedge. Bilinearity carries the sign to the full product."),
})}

var ExternalProductUnit = externalProductUnitThm{family.Add(registry.ProofEntry{
	Name: "ExternalProductUnit",
	Key:  "prop_d2e8dcac414f5783",
	Reading: "Each unit law asks membership of its own class " +
		"only, so either is used without a class of the other factor.",
	Deps: []registry.EntryLike{
		ExternalProductDef,
		PullbackUnit,
		WedgeUnit,
		de_rham.Complex,
		de_rham.PullbackCochain,
		de_rham.PullbackDef,
		de_rham.CohomologyModuleDef,
		cochain_complex.CohomologyMapHom,
		smooth_manifold.SmoothProductProjections,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀N:smooth_manifold_on(B). ∀k:num.",
		Conclusion: "(∀s:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    s ∈ de_rham_cohomology_module(M, k).carrier ⇒ " +
			"    de_rham_external_product(M, N, k, 0, s, de_rham_class(N, 0, manifold_form_unit(N))) = " +
			"    de_rham_pullback(product_manifold(M, N), M, k, fst)(s)) ∧ " +
			"(∀t:set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real). " +
			"    t ∈ de_rham_cohomology_module(N, k).carrier ⇒ " +
			"    de_rham_external_product(M, N, 0, k, de_rham_class(M, 0, manifold_form_unit(M)), t) = " +
			"    de_rham_pullback(product_manifold(M, N), N, k, snd)(t))",
	},
		"PullbackUnit takes either factor’s unit class to the product unit. The right and left "+
			"WedgeUnit laws then reduce the two external products to the corresponding projection pullbacks."),
})}

var ExternalProductDiagonal = externalProductDiagonalThm{family.Add(registry.ProofEntry{
	Name: "ExternalProductDiagonal",
	Key:  "prop_506501f5dfaf705d",
	Reading: "The diagonal need not be an open inclusion. Only smoothness and the two " +
		"projection identities enter; empty and zero-dimensional manifolds are allowed.",
	Deps: []registry.EntryLike{
		ExternalProductDef,
		PullbackWedge,
		de_rham.Complex,
		de_rham.PullbackCochain,
		de_rham.PullbackDef,
		de_rham.CohomologyModuleDef,
		differential_form.PullbackCompose,
		differential_form.PullbackIdentity,
		differential_form.PullbackCoordinate,
		cochain_complex.CohomologyMapCompose,
		cochain_complex.CohomologyMapIdentity,
		cochain_complex.CohomologyMapCongruence,
		smooth_manifold.SmoothProductPair,
		smooth_manifold.SmoothProductProjections,
		smooth_manifold.SmoothMapIdentity,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀p q:num. " +
			"∀s t:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"s ∈ de_rham_cohomology_module(M, p).carrier",
			"t ∈ de_rham_cohomology_module(M, q).carrier",
		},
		Conclusion: "de_rham_pullback(M, product_manifold(M, M), p + q, (λx:A. (x, x)))( " +
			"    de_rham_external_product(M, M, p, q, s, t)) = " +
			"de_rham_wedge(M, p, q, s, t)",
	},
		"The diagonal pairs two smooth identity maps. Pull its external "+
			"product back using PullbackWedge; each projection composed with "+
			"the diagonal is the identity, so the two factors become s and t."),
})}
