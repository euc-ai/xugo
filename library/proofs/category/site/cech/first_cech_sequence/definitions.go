// definitions.go — the connecting map from the sections of the quotient of
// a short exact sequence of sheaves to the first Čech cohomology of its
// kernel.

package first_cech_sequence

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/category/category"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/site"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	_ "github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SiteConnectingMapDef — The connecting map of a short exact sequence of sheaves, from the sections of the quotient to the first cohomology of the kernel.
var SiteConnectingMapDef = siteConnectingMapDefThm{family.Define(registry.DefEntry{
	Name:  "SiteConnectingMapDef",
	Key:   "prop_fa9fda741df1e8b5",
	Const: "site_connecting_map",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"(A → set(set(M))) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"(A → module_ops(B, E)) → " +
		"(M → E → E) → " +
		"(A → module_ops(B, H)) → " +
		"(M → H → H) → " +
		"(A → D → E) → " +
		"(A → E → H) → " +
		"A → " +
		"H → " +
		"set(prod(set(M), prod(num, num → prod(M, M)) → D))",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F':(A → module_ops(B, D)). " +
			"∀res':(M → D → D). " +
			"∀F:(A → module_ops(B, E)). " +
			"∀res:(M → E → E). " +
			"∀F'':(A → module_ops(B, H)). " +
			"∀res'':(M → H → H). " +
			"∀i:(A → D → E). " +
			"∀p:(A → E → H). " +
			"∀U:A. " +
			"∀s:H. " +
			"    site_connecting_map(R, C, J, F', res', F, res, F'', res'', i, p, U, s) = " +
			"    ⋃{site_cech_class(R, C, J, F', res', U, S, c):set( " +
			"            prod(set(M), prod(num, num → prod(M, M)) → D)) | " +
			"        S:set(M), " +
			"        c:prod(num, num → prod(M, M)) → D | " +
			"        S ∈ J(U) ∧ " +
			"        c ∈ cocycles(site_cech_complex(R, C, F', res', S), 1) ∧ " +
			"        (∃b:(prod(num, num → prod(M, M)) → E). " +
			"            b ∈ site_cech_complex(R, C, F, res, S).terms(0) ∧ " +
			"            site_cech_map(C, F'', S, p, b) = site_cech_augmentation(C, F'', res'', S, s) ∧ " +
			"            site_cech_map(C, F, S, i, c) = site_cech_complex(R, C, F, res, S).d(0, b))}",
	},
	Reading: "The sequence is 0 → F' → F → F'' → 0 with maps i and p. A section s of F'' " +
		"over U lifts over the members of some covering family S to a 0-cochain b of F; the " +
		"differential of b is the image of a 1-cocycle c of F', and the class of c is the value. " +
		"The sign is the one of chain_complex's coconnecting_hom: i(c) = d(b) and p(b) = s.",
})}
