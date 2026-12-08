// definitions.go — the functor from the étale site of a curve held by two
// charts to the étale site of its function field: an object to its
// function field, a morphism to its map of functions.

package curve_etale_site

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/category/category"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/etale/field_etale_site"
	"github.com/euc-ai/xugo/library/registry"
)

// EtaleGenericFibreDef — The functor from the étale site over a base to the étale site of its function field: an object to its function field, a morphism to its map of functions.
var EtaleGenericFibreDef = etaleGenericFibreDefThm{family.Define(registry.DefEntry{
	Name:  "EtaleGenericFibreDef",
	Key:   "prop_9c9c287820159e9c",
	Const: "etale_generic_fibre",
	Type: "field_ops(A) → " +
		"functor_ops(prod(set(A), prod(set(A), set(A))), " +
		"    morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
		"    set(A), " +
		"    morphism_triple(set(A), A → A))",
	Equations: []string{
		"∀F:field_ops(A). " +
			"    etale_generic_fibre(F) = " +
			"    mk_functor(λU:prod(set(A), prod(set(A), set(A))). etale_chart_field(F, U), " +
			"        λf:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"            field_etale_morphism(etale_chart_field(F, f.source), " +
			"                etale_chart_field(F, f.target), " +
			"                f.map))",
	},
	Reading: "The map of functions of a morphism of the curve's site is zero off the " +
		"function field of its target; field_etale_morphism normalizes it again, to the value " +
		"the field's site keeps there. The functor forgets the chart rings: two objects with one " +
		"function field, an object and a basic open of it, go to one object of the field's site.",
})}
