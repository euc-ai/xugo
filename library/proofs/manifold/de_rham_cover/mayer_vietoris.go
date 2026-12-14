// The cover cohomology is the product of the two cohomologies via ProductCochainCohomologyIso,
// making the Mayer–Vietoris long exact sequence explicit.

package de_rham_cover

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/registry"
)

var ConnectingClass = connectingClassThm{family.Add(registry.ProofEntry{
	Name: "ConnectingClass",
	Key:  "prop_cb2ce1ee5d1093d7",
	Reading: "The formula applies to every valid lift, so it also " +
		"proves independence from any weights used to choose the lift.",
	Deps: []registry.EntryLike{
		ConnectingDef,
		de_rham.ClassDef,
		cohomology_long_exact.CoconnectingHomCoset,
		cochain_complex.CochainCoboundaryTwice,
		cohomology_long_exact.ShortExactCochainDegreewise,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀k:num. " +
			"∀U V:set(A). " +
			"∀ω η:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀z:prod(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real, " +
			"        prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"«cover exact»",
			"ω ∈ «open complex»(U ∩ V).terms(k)",
			"«open complex»(U ∩ V).d(k)(ω) = «open complex»(U ∩ V).zero",
			"z ∈ de_rham_cover_complex(M, U, V).terms(k)",
			"de_rham_cover_difference(M, U, V)(z) = ω",
			"η ∈ de_rham_complex(M).terms(k + 1)",
			"de_rham_cover_restriction(M, U, V)(η) = de_rham_cover_complex(M, U, V).d(k)(z)",
		},
		Conclusion: "de_rham_complex(M).d(k + 1)(η) = de_rham_complex(M).zero ∧ " +
			"de_rham_connecting(M, U, V)(k, de_rham_class(open_submanifold(M, U ∩ V), k, ω)) = " +
			"de_rham_class(M, k + 1, η)",
	},
		"The derivative of z lies in the kernel of the difference and so glues to η. Its next "+
			"derivative restricts to zero on both opens, hence is zero by injectivity. The generic "+
			"coconnecting coset formula computes the class of η for this particular lift and preimage."),
})}

var MayerVietorisMaps = mayerVietorisMapsThm{family.Add(registry.ProofEntry{
	Name: "MayerVietorisMaps",
	Key:  "prop_683b59b8d7ac2a02",
	Reading: "All three maps are linear on the stated quotient " +
		"carriers. No equality on arbitrary sets of forms is asserted.",
	Deps: []registry.EntryLike{
		CoverComplexDef,
		CoverCochain,
		ConnectingDef,
		de_rham.Complex,
		de_rham.PullbackCochain,
		de_rham.PullbackDef,
		de_rham.CohomologyModuleDef,
		smooth_manifold.OpenSubmanifold,
		smooth_manifold.SmoothOpenInclusion,
		cochain_complex.ProductCochainComplex,
		cochain_complex.ProductCochainCohomologyIso,
		cochain_complex.CohomologyMapHom,
		cohomology_long_exact.CoconnectingHom,
		module_homomorphism.HomDiff,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀k:num. ∀U V:set(A).",
		Hypotheses: []string{"U ∈ M.topology", "V ∈ M.topology", "U ∪ V = ⋃M.topology", "«cover exact»"},
		Conclusion: "module_homomorphism(real_ring, " +
			"    de_rham_cohomology_module(M, k), " +
			"    product_module(«open cohomology»(U, k), «open cohomology»(V, k)), " +
			"    «cohomology restriction»(k)) ∧ " +
			"module_homomorphism(real_ring, " +
			"    product_module(«open cohomology»(U, k), «open cohomology»(V, k)), " +
			"    «open cohomology»(U ∩ V, k), " +
			"    «cohomology difference»(k)) ∧ " +
			"module_homomorphism(real_ring, " +
			"    «open cohomology»(U ∩ V, k), " +
			"    de_rham_cohomology_module(M, k + 1), " +
			"    de_rham_connecting(M, U, V)(k))",
	},
		"Transport the maps of the short exact sequence through ProductCochainCohomologyIso "+
			"applied to de_rham_cover_complex(M, U, V) (CoverComplexDef, ProductCochainComplex). On "+
			"representative pairs the maps are the two open-inclusion pullbacks (PullbackCochain, "+
			"CohomologyMapHom) and their difference (HomDiff); CoconnectingHom supplies linearity of δ."),
})}

var MayerVietorisExact = mayerVietorisExactThm{family.Add(registry.ProofEntry{
	Name: "MayerVietorisExact",
	Key:  "prop_6f2229ed6251f921",
	Reading: "The last exactness assertion is at degree k+1, avoiding any truncated " +
		"negative degree. The middle zero is a pair of coboundary cosets, not a set of pairs.",
	Deps: []registry.EntryLike{
		CoverComplexDef,
		CoverCochain,
		ConnectingDef,
		de_rham.Complex,
		de_rham.CohomologyModuleDef,
		smooth_manifold.OpenSubmanifold,
		cochain_complex.ProductCochainComplex,
		cochain_complex.ProductCochainCohomologyIso,
		cohomology_long_exact.CoLongExactMiddle,
		cohomology_long_exact.CoLongExactQuotient,
		cohomology_long_exact.CoLongExactSub,
		module_homomorphism.ExactAtIsomorphism,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀k:num. ∀U V:set(A).",
		Hypotheses: []string{"U ∈ M.topology", "V ∈ M.topology", "U ∪ V = ⋃M.topology", "«cover exact»"},
		Conclusion: "exact_at(«open cohomology»(U ∩ V, k).zero, " +
			"    de_rham_cohomology_module(M, k).carrier, " +
			"    product_module(«open cohomology»(U, k), «open cohomology»(V, k)).carrier, " +
			"    «cohomology restriction»(k), " +
			"    «cohomology difference»(k)) ∧ " +
			"exact_at(de_rham_cohomology_module(M, k + 1).zero, " +
			"    product_module(«open cohomology»(U, k), «open cohomology»(V, k)).carrier, " +
			"    «open cohomology»(U ∩ V, k).carrier, " +
			"    «cohomology difference»(k), " +
			"    de_rham_connecting(M, U, V)(k)) ∧ " +
			"exact_at(product_module(«open cohomology»(U, k + 1), «open cohomology»(V, k + 1)).zero, " +
			"    «open cohomology»(U ∩ V, k).carrier, " +
			"    de_rham_cohomology_module(M, k + 1).carrier, " +
			"    de_rham_connecting(M, U, V)(k), " +
			"    «cohomology restriction»(k + 1))",
	},
		"Apply the three generic cohomology exactness theorems to the cover sequence. Identify its "+
			"middle cohomology with the product of open cohomologies by ProductCochainCohomologyIso "+
			"(CoverComplexDef, ProductCochainComplex) and transport images and kernels across this "+
			"isomorphism via ExactAtIsomorphism; representative formulas identify the maps and zeros."),
})}

var MayerVietorisStart = mayerVietorisStartThm{family.Add(registry.ProofEntry{
	Name: "MayerVietorisStart",
	Key:  "prop_999d2adc0ce112c7",
	Deps: []registry.EntryLike{
		CoverComplexDef,
		CoverCochain,
		de_rham.Complex,
		de_rham.CohomologyModuleDef,
		smooth_manifold.OpenSubmanifold,
		cochain_complex.ProductCochainComplex,
		cochain_complex.ProductCochainCohomologyIso,
		cohomology_long_exact.CoLongExactStart,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀U V:set(A).",
		Hypotheses: []string{"U ∈ M.topology", "V ∈ M.topology", "U ∪ V = ⋃M.topology", "«cover exact»"},
		Conclusion: "injective_on(de_rham_cohomology_module(M, 0).carrier, «cohomology restriction»(0))",
	},
		"Degree-zero coboundaries are zero forms. CoLongExactStart makes the first map of the long "+
			"exact sequence injective; composing with ProductCochainCohomologyIso preserves injectivity."),
})}
