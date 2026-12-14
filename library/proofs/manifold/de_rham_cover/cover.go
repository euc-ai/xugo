// Local agreement glues forms; a subordinate pair of scalar weights supplies the final surjection.

package de_rham_cover

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cohomology_long_exact"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var CoverGluing = coverGluingThm{family.Add(registry.ProofEntry{
	Name: "CoverGluing",
	Key:  "prop_43c17ce48b89ee",
	Reading: "Components of a chart meeting both opens are reconstructed from " +
		"its two restricted charts. Simply choosing α(c) or β(c) would be wrong: " +
		"both can vanish at an ambient chart whose whole domain lies in neither open.",
	Deps: []registry.EntryLike{
		de_rham.ComplexDef,
		CoverRestrictionDef,
		differential_form.FormExt,
		differential_form.FormRestrict,
		smooth_manifold.OpenCompatibleChart,
		vec_smooth.SmoothLocal,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀k:num. " +
			"∀U V:set(A). " +
			"∀α β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"V ∈ M.topology",
			"U ∪ V = ⋃M.topology",
			"α ∈ «open complex»(U).terms(k)",
			"β ∈ «open complex»(V).terms(k)",
			"«open restriction»(U, U ∩ V, α) = «open restriction»(V, U ∩ V, β)",
		},
		Conclusion: "∃ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    ω ∈ de_rham_complex(M).terms(k) ∧ " +
			"    de_rham_cover_restriction(M, U, V)(ω) = (α, β) ∧ " +
			"    (∀η:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"        η ∈ de_rham_complex(M).terms(k) ∧ de_rham_cover_restriction(M, U, V)(η) = (α, β) ⇒ η = ω)",
	}, "For each ambient compatible chart, use its restrictions to U and V to read the two "+
		"local coefficients. The overlap equality and chart transition laws identify them; local "+
		"smoothness glues these values on the coordinate image. Normalize outside that image and at "+
		"incompatible charts; the same local argument gives all transition equations and uniqueness."),
})}

var CoverCochain = coverCochainThm{family.Add(registry.ProofEntry{
	Name:    "CoverCochain",
	Key:     "prop_bbf0437a223d7e4a",
	Reading: "No covering or partition is required for these maps to be cochain maps.",
	Deps: []registry.EntryLike{
		de_rham.Complex,
		CoverComplexDef,
		CoverRestrictionDef,
		CoverDifferenceDef,
		de_rham.PullbackCochain,
		differential_form.PullbackOpenInclusion,
		differential_form.RestrictionExteriorDerivative,
		differential_form.ExteriorDerivativeLinear,
		smooth_manifold.OpenSubmanifold,
		cochain_complex.ProductCochainComplex,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀U V:set(A).",
		Hypotheses: []string{"U ∈ M.topology", "V ∈ M.topology"},
		Conclusion: "cochain_complex(real_ring, de_rham_cover_complex(M, U, V)) ∧ " +
			"cochain_map(real_ring, " +
			"    de_rham_complex(M), " +
			"    de_rham_cover_complex(M, U, V), " +
			"    (λq:num. de_rham_cover_restriction(M, U, V))) ∧ " +
			"cochain_map(real_ring, " +
			"    de_rham_cover_complex(M, U, V), " +
			"    «open complex»(U ∩ V), " +
			"    (λq:num. de_rham_cover_difference(M, U, V)))",
	},
		"OpenSubmanifold and de_rham.Complex make the two open de Rham complexes cochain "+
			"complexes, so ProductCochainComplex makes de_rham_cover_complex(M, U, V) a "+
			"cochain complex. Open-inclusion pullback gives linear restrictions commuting "+
			"with d; subtraction preserves both properties, giving the two cochain maps."),
})}

var CoverDifferenceSurjective = coverDifferenceSurjectiveThm{family.Add(registry.ProofEntry{
	Name: "CoverDifferenceSurjective",
	Key:  "prop_af81505e081e698e",
	Reading: "The weights need not be nonnegative or compactly supported. Closed " +
		"scalar support contained in its designated open is essential; the support of " +
		"a form merely closed in the intersection would not justify either extension. " +
		"For ψω its intersection-relative support lies in the U-closed set U ∩ " +
		"supp(ψ), itself contained in U ∩ V; hence the form support is closed in U.",
	Deps: []registry.EntryLike{
		CoverCochain,
		CoverDifferenceDef,
		differential_form.WeightForm,
		differential_form.WeightSupport,
		differential_form.ExtendZeroForm,
		differential_form.ExtendZeroRestrict,
		smooth_manifold.FunctionRestrict,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀k:num. ∀U V:set(A). ∀φ ψ:(A → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"V ∈ M.topology",
			"U ∪ V = ⋃M.topology",
			"smooth_manifold_function(M, φ)",
			"smooth_manifold_function(M, ψ)",
			"function_support(M.topology, &0, φ) ⊆ U",
			"function_support(M.topology, &0, ψ) ⊆ V",
			"∀x:A. x ∈ ⋃M.topology ⇒ φ(x) + ψ(x) = &1",
		},
		Conclusion: "image(de_rham_cover_difference(M, U, V), de_rham_cover_complex(M, U, V).terms(k)) = " +
			"«open complex»(U ∩ V).terms(k)",
	},
		"For an intersection form ω, extend ψω by zero into U and extend −φω by "+
			"zero into V. The scalar support of ψ lies in V and is closed in the "+
			"ambient manifold, so its intersection with U controls the first extension; "+
			"the other is symmetric. Their difference on the intersection is (ψ+φ)ω = ω."),
})}

var MayerVietoris = mayerVietorisThm{family.Add(registry.ProofEntry{
	Name: "MayerVietoris",
	Key:  "prop_74e75612bfe3a56b",
	Reading: "The scalar partition is supplied explicitly. No " +
		"general partition theorem on a noncompact manifold is assumed.",
	Deps: []registry.EntryLike{
		CoverCochain,
		CoverGluing,
		CoverDifferenceSurjective,
		cohomology_long_exact.ShortExactCochainComplexes,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀U V:set(A). ∀φ ψ:(A → real).",
		Hypotheses: []string{
			"U ∈ M.topology",
			"V ∈ M.topology",
			"U ∪ V = ⋃M.topology",
			"smooth_manifold_function(M, φ)",
			"smooth_manifold_function(M, ψ)",
			"function_support(M.topology, &0, φ) ⊆ U",
			"function_support(M.topology, &0, ψ) ⊆ V",
			"∀x:A. x ∈ ⋃M.topology ⇒ φ(x) + ψ(x) = &1",
		},
		Conclusion: "«cover exact»",
	},
		"The paired restrictions are injective by unique gluing, and their image is precisely the pairs "+
			"with equal intersection restrictions. The difference is surjective by the subordinate scalar "+
			"weights. Together with the two cochain-map laws this is the short exact sequence of complexes."),
})}

var EuclideanProductMayerVietoris = euclideanProductMayerVietorisThm{family.Add(registry.ProofEntry{
	Name: "EuclideanProductMayerVietoris",
	Key:  "prop_6250252a301fc373",
	Reading: "Neither factor need be compact or oriented. Supports are closed in " +
		"(U∪V)×N, not necessarily in M×N. Empty opens and an empty second factor are allowed.",
	Deps: []registry.EntryLike{
		MayerVietoris,
		smooth_manifold.OpenSubmanifold,
		smooth_manifold.ProductManifold,
		smooth_manifold.SmoothProductProjections,
		smooth_manifold.LocallyFiniteSmoothPartition,
		smooth_manifold.FunctionLocal,
		smooth_manifold.FunctionConstant,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀N:smooth_manifold_on(B). ∀U V:set(A).",
		Hypotheses: []string{"U ∈ M.topology", "V ∈ M.topology"},
		Conclusion: "short_exact_cochain_complexes(real_ring, " +
			"    de_rham_complex(product_manifold(open_submanifold(M, U ∪ V), N)), " +
			"    de_rham_cover_complex(product_manifold(open_submanifold(M, U ∪ V), N), " +
			"        set_cross(U, ⋃N.topology), " +
			"        set_cross(V, ⋃N.topology)), " +
			"    de_rham_complex(open_submanifold(product_manifold(open_submanifold(M, U ∪ V), N), " +
			"            set_cross(U, ⋃N.topology) ∩ set_cross(V, ⋃N.topology))), " +
			"    (λq:num. " +
			"        de_rham_cover_restriction(product_manifold(open_submanifold(M, U ∪ V), N), " +
			"            set_cross(U, ⋃N.topology), " +
			"            set_cross(V, ⋃N.topology))), " +
			"    (λq:num. " +
			"        de_rham_cover_difference(product_manifold(open_submanifold(M, U ∪ V), N), " +
			"            set_cross(U, ⋃N.topology), " +
			"            set_cross(V, ⋃N.topology))))",
	},
		"Apply LocallyFiniteSmoothPartition on open_submanifold(M, U ∪ V) (OpenSubmanifold) to "+
			"the two-open cover {U, V} (taking constant 1 and 0 if U = V) to obtain smooth weights "+
			"φ, ψ summing to 1 with supports closed in U ∪ V and contained in U and V. Compose "+
			"each weight with the first projection of product_manifold(open_submanifold(M, U ∪ V), "+
			"N) and apply MayerVietoris on the product."),
})}
