// definitions.go — the sheaf of families of germs of a presheaf of
// modules along a family of points, with its restrictions, and the
// presheaves without Čech cohomology in positive degrees.

package godement_germ_families

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/carrier"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/category/category"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// CechAcyclicDef — A presheaf of modules with no Čech cohomology in positive
// degrees on any covering family of any object.
var CechAcyclicDef = cechAcyclicDefThm{family.Define(registry.DefEntry{
	Name:  "CechAcyclicDef",
	Key:   "prop_fec105fc6c2546be",
	Const: "cech_acyclic",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"(A → set(set(M))) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"bool",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"    cech_acyclic(R, C, J, F, res) ⇔ " +
			"    (∀U:A. ∀S:set(M). ∀n:num. " +
			"        U ∈ C.objects ∧ S ∈ J(U) ∧ 0 < n ⇒ " +
			"        cocycles(site_cech_complex(R, C, F, res, S), n) = " +
			"        coboundaries(site_cech_complex(R, C, F, res, S), n))",
	},
	Reading: "The Čech complex is cech_complex's, of all common refinements of the " +
		"members of the covering family. The condition is on every covering family of every " +
		"object, which is what Cartan's criterion asks. It reads the points of the site nowhere.",
})}

// GodementSheafDef — The sheaf of families of germs of a presheaf of modules:
// over an object, the product of the stalks over the lifts of the points.
var GodementSheafDef = godementSheafDefThm{family.Define(registry.DefEntry{
	Name:  "GodementSheafDef",
	Key:   "prop_e73919e15a60433",
	Const: "godement_sheaf",
	Type: "category_ops(A, M) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"A → " +
		"module_ops(B, prod(I, Z) → set(prod(A, prod(Z, D))))",
	Equations: []string{
		"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀W:A. " +
			"    godement_sheaf(C, X, P, a, F, res, W) = " +
			"    indexed_product_module(godement_lifts(X, P, W), " +
			"        λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F, res))",
	},
	Reading: "A section over W gives every lift of every point of the family a germ at that point, " +
		"with no condition between the germs. The host type is the functions from lifts to germs, " +
		"another type than that of the presheaf; the resolution iterates this functor without leaving " +
		"one host type by its trees. The module of classes of degree 0 over W is isomorphic to this one.",
})}

// GodementSheafRestrictionDef — The restriction of families of germs:
// composition with the push-forward of lifts.
var GodementSheafRestrictionDef = godementSheafRestrictionDefThm{family.Define(registry.DefEntry{
	Name:  "GodementSheafRestrictionDef",
	Key:   "prop_a333ccda02067416",
	Const: "godement_sheaf_restriction",
	Type: "category_ops(A, M) → " +
		"set(I) → " +
		"(I → A → set(Z)) → " +
		"(I → M → Z → Z) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"M → " +
		"(prod(I, Z) → set(prod(A, prod(Z, D)))) → " +
		"prod(I, Z) → " +
		"set(prod(A, prod(Z, D)))",
	Equations: []string{
		"∀C:category_ops(A, M). " +
			"∀X:set(I). " +
			"∀P:(I → A → set(Z)). " +
			"∀a:(I → M → Z → Z). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"    godement_sheaf_restriction(C, X, P, a, F, res) = " +
			"    copresheaf_pullback(C, " +
			"        λW:A. godement_lifts(X, P, W), " +
			"        λf:M. λq:prod(I, Z). (fst(q), a(fst(q), f, snd(q))), " +
			"        λq:prod(I, Z). site_stalk(C, P(fst(q)), a(fst(q)), F, res))",
	},
	Reading: "The family over the source of f takes at a lift the germ the family over the " +
		"target has at the image of the lift, and the zero germ off the lifts. It is " +
		"pointed_presheaf's restriction of functions on the sets of a covariant functor, at the lifts " +
		"of the points with the stalks as modules, so the acyclicity proved there applies as stated.",
})}
