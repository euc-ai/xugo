// definitions.go — the unit of the Godement resolution: the class of the
// family of germs of a section.

package godement_terms

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/category/category"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GodementUnitDef — The class of the family of germs of a section: the
// augmentation of the resolution.
var GodementUnitDef = godementUnitDefThm{family.Define(registry.DefEntry{
	Name:  "GodementUnitDef",
	Key:   "prop_439bc0ac64719372",
	Const: "godement_unit",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"A → " +
		"D → " +
		"set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀s:D. " +
			"    godement_unit(R, C, X, P, a, F, res, U, s) = " +
			"    godement_class(R, " +
			"        C, " +
			"        X, " +
			"        P, " +
			"        a, " +
			"        F, " +
			"        res, " +
			"        0, " +
			"        U, " +
			"        λc:prod(num, num → prod(I, Z)). (U, snd(snd(c, 0)), s))",
	},
	Reading: "The tree of degree 0 that gives every lift x to U the representative (U, " +
		"x, s): the germ of s at each lift of each point. It is read for s a section over U.",
})}
