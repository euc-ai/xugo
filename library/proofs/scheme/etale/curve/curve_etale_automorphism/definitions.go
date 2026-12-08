// definitions.go — the action of an automorphism of the ambient field on
// the étale site of a curve held by two charts: the transport of a
// triple of rings along a map of the field, and the functor of the site
// it induces.

package curve_etale_automorphism

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/category/category"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// EtaleChartImageDef — The transport of a triple of rings along a map of the field: the triple of the images.
var EtaleChartImageDef = etaleChartImageDefThm{family.Define(registry.DefEntry{
	Name:  "EtaleChartImageDef",
	Key:   "prop_23769ee466cf4124",
	Const: "etale_chart_image",
	Type:  "(A → A) → prod(set(A), prod(set(A), set(A))) → prod(set(A), prod(set(A), set(A)))",
	Equations: []string{
		"∀τ:(A → A). ∀U:prod(set(A), prod(set(A), set(A))). " +
			"    etale_chart_image(τ, U) = (image(τ, fst(U)), image(τ, fst(snd(U))), image(τ, snd(snd(U))))",
	},
	Reading: "For a field automorphism that maps each ring of the base onto " +
		"itself the transport of an object is an object. Nothing is asked of τ here.",
})}

// CurveEtaleAutomorphismDef — The functor of the étale site that an automorphism of the ambient field induces by transport.
var CurveEtaleAutomorphismDef = curveEtaleAutomorphismDefThm{family.Define(registry.DefEntry{
	Name:  "CurveEtaleAutomorphismDef",
	Key:   "prop_bfda58b180163b33",
	Const: "curve_etale_automorphism",
	Type: "field_ops(A) → " +
		"permutation(A) → " +
		"functor_ops(prod(set(A), prod(set(A), set(A))), " +
		"    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
		"    prod(set(A), prod(set(A), set(A))), " +
		"    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))",
	Equations: []string{
		"∀F:field_ops(A). ∀p:permutation(A). " +
			"    curve_etale_automorphism(F, p) = " +
			"    mk_functor(λU:prod(set(A), prod(set(A), set(A))). etale_chart_image(permutation_map(p), U), " +
			"        λf:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"            mk_morphism(etale_chart_image(permutation_map(p), f.source), " +
			"                etale_chart_image(permutation_map(p), f.target), " +
			"                normalize_on( " +
			"                    etale_chart_field(F, etale_chart_image(permutation_map(p), f.target)), " +
			"                    F.zero, " +
			"                    permutation_map(p) ∘ f.map ∘ permutation_map(permutation_inverse(p)))))",
	},
	Deps: []registry.EntryLike{EtaleChartImageDef},
	Reading: "An object goes to the triple of the images of its rings, and a morphism " +
		"with map σ to the morphism with map p ∘ σ ∘ p⁻¹ between the images. The record is not " +
		"cut down to the objects and morphisms of a site, and it is a functor of the site over " +
		"a base when p is an automorphism of F that maps each ring of the base onto itself.",
})}
