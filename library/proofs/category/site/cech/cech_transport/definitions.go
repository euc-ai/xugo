// definitions.go — first Čech cohomology carried along a transport of a
// presheaf of modules over an isomorphism of sites.

package cech_transport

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

// SiteFirstCohomologyTransportDef — The map an isomorphism of sites with presheaves induces on first Čech cohomology.
var SiteFirstCohomologyTransportDef = siteFirstCohomologyTransportDefThm{family.Define(registry.DefEntry{
	Name:  "SiteFirstCohomologyTransportDef",
	Key:   "prop_e91cc537f0e7e838",
	Const: "site_first_cohomology_transport",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"category_ops(A, M) → " +
		"(A → set(set(M))) → " +
		"(A → module_ops(B, E)) → " +
		"(M → E → E) → " +
		"functor_ops(A, M, A, M) → " +
		"(A → D → E) → " +
		"A → " +
		"set(prod(set(M), prod(num, num → prod(M, M)) → D)) → " +
		"set(prod(set(M), prod(num, num → prod(M, M)) → E))",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C C':category_ops(A, M). " +
			"∀J':(A → set(set(M))). " +
			"∀F':(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀Θ:functor_ops(A, M, A, M). " +
			"∀θ:(A → D → E). " +
			"∀U:A. " +
			"∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → D)). " +
			"    site_first_cohomology_transport(R, C, C', J', F', res', Θ, θ, U, γ) = " +
			"    ⋃{site_cech_class(R, C', J', F', res', Θ.obj(U), image(Θ.map, S), c'):set( " +
			"            prod(set(M), prod(num, num → prod(M, M)) → E)) | " +
			"        S:set(M), " +
			"        c:prod(num, num → prod(M, M)) → D, " +
			"        c':prod(num, num → prod(M, M)) → E | " +
			"        (S, c) ∈ γ ∧ " +
			"        c' ∈ cocycles(site_cech_complex(R, C', F', res', image(Θ.map, S)), 1) ∧ " +
			"        (∀t:prod(num, num → prod(M, M)). " +
			"            t ∈ overlap_tuples(C, S, 1) ⇒ " +
			"            c'(overlap_image(Θ, t)) = θ(overlap_source(C, t), c(t)))}",
	},
	Reading: "A class of the first site at U goes to the class, at the image of U, of " +
		"the cocycle on the image family whose value at the image of a tuple is the image " +
		"of the value. The definition reads the target's site and presheaf and the source's " +
		"category; of the source's presheaf it reads only the cocycles in the class.",
})}
