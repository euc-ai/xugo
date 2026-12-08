// definitions.go — the first Čech cohomology of an object as the colimit
// over its covering families: the class of a covering cocycle, the module
// of classes, and the map a map of presheaves induces on it.

package first_cech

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

// SiteCechClassDef — The class of a 1-cocycle on a covering family in the colimit over the covering families of an object.
var SiteCechClassDef = siteCechClassDefThm{family.Define(registry.DefEntry{
	Name:  "SiteCechClassDef",
	Key:   "prop_fae41abc33e98281",
	Const: "site_cech_class",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"(A → set(set(M))) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"A → " +
		"set(M) → " +
		"(prod(num, num → prod(M, M)) → D) → " +
		"set(prod(set(M), prod(num, num → prod(M, M)) → D))",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"∀S:set(M). " +
			"∀c:(prod(num, num → prod(M, M)) → D). " +
			"    site_cech_class(R, C, J, F, res, U, S, c) = " +
			"    {(S', c'):prod(set(M), prod(num, num → prod(M, M)) → D) | " +
			"        S':set(M), " +
			"        c':prod(num, num → prod(M, M)) → D | " +
			"        S' ∈ J(U) ∧ " +
			"        c' ∈ cocycles(site_cech_complex(R, C, F, res, S'), 1) ∧ " +
			"        (∃S'':set(M). ∃ρ ρ':(M → prod(M, M)). " +
			"            S'' ∈ J(U) ∧ " +
			"            site_refinement(C, S, S'', ρ) ∧ " +
			"            site_refinement(C, S', S'', ρ') ∧ " +
			"            site_cech_complex(R, C, F, res, S'').add(site_cech_refinement(C, F, S'', ρ, c), " +
			"                site_cech_complex(R, C, F, res, S'').neg( " +
			"                    site_cech_refinement(C, F, S'', ρ', c'))) ∈ " +
			"            coboundaries(site_cech_complex(R, C, F, res, S''), 1))}",
	},
	Reading: "Two cocycles on two covering families of U have one class when their " +
		"pullbacks to some covering family refining both differ by a coboundary. On a coverage " +
		"the covering families of an object are directed under refinement and the map a " +
		"refinement induces on cohomology does not depend on the choice, so the relation is an " +
		"equivalence and the classes are the colimit of the first Čech cohomology groups.",
})}

// SiteFirstCohomologyDef — The first Čech cohomology of an object: the module of classes of 1-cocycles on its covering families.
var SiteFirstCohomologyDef = siteFirstCohomologyDefThm{family.Define(registry.DefEntry{
	Name:  "SiteFirstCohomologyDef",
	Key:   "prop_52bc62d5e99160ec",
	Const: "site_first_cohomology",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"(A → set(set(M))) → " +
		"(A → module_ops(B, D)) → " +
		"(M → D → D) → " +
		"A → " +
		"module_ops(B, set(prod(set(M), prod(num, num → prod(M, M)) → D)))",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀F:(A → module_ops(B, D)). " +
			"∀res:(M → D → D). " +
			"∀U:A. " +
			"    site_first_cohomology(R, C, J, F, res, U) = " +
			"    mk_module(λγ:set(prod(set(M), prod(num, num → prod(M, M)) → D)). " +
			"        λδ:set(prod(set(M), prod(num, num → prod(M, M)) → D)). " +
			"            ⋃{ " +
			"                «class»(S'', «cech»(S'').add(site_cech_refinement(C, F, S'', ρ, c), site_cech_refinement(C, F, S'', ρ', c'))):set( " +
			"                    prod(set(M), prod(num, num → prod(M, M)) → D)) | " +
			"                S:set(M), " +
			"                c:prod(num, num → prod(M, M)) → D, " +
			"                S':set(M), " +
			"                c':prod(num, num → prod(M, M)) → D, " +
			"                S'':set(M), " +
			"                ρ:M → prod(M, M), " +
			"                ρ':M → prod(M, M) | " +
			"                (S, c) ∈ γ ∧ " +
			"                (S', c') ∈ δ ∧ " +
			"                S'' ∈ J(U) ∧ " +
			"                site_refinement(C, S, S'', ρ) ∧ " +
			"                site_refinement(C, S', S'', ρ')}, " +
			"        ⋃{«class»(S, «cech»(S).zero):set(prod(set(M), prod(num, num → prod(M, M)) → D)) | " +
			"            S:set(M) | " +
			"            S ∈ J(U)}, " +
			"        λγ:set(prod(set(M), prod(num, num → prod(M, M)) → D)). " +
			"            ⋃{«class»(S, «cech»(S).neg(c)):set(prod(set(M), prod(num, num → prod(M, M)) → D)) | " +
			"                S:set(M), " +
			"                c:prod(num, num → prod(M, M)) → D | " +
			"                (S, c) ∈ γ}, " +
			"        λr:B. λγ:set(prod(set(M), prod(num, num → prod(M, M)) → D)). " +
			"            ⋃{«class»(S, «cech»(S).smul(r, c)):set( " +
			"                    prod(set(M), prod(num, num → prod(M, M)) → D)) | " +
			"                S:set(M), " +
			"                c:prod(num, num → prod(M, M)) → D | " +
			"                (S, c) ∈ γ}, " +
			"        {«class»(S, c):set(prod(set(M), prod(num, num → prod(M, M)) → D)) | " +
			"            S:set(M), " +
			"            c:prod(num, num → prod(M, M)) → D | " +
			"            S ∈ J(U) ∧ c ∈ cocycles(«cech»(S), 1)})",
	},
	Deps: []registry.EntryLike{SiteCechClassDef},
	Reading: "Two classes are added on a covering family refining both of their families; the " +
		"zero is the class of the zero cocycle of every covering family. Each operation is a union of " +
		"the classes computed from the representatives, which on a coverage is one class. In degree " +
		"one this colimit is the cohomology of a sheaf, so no resolution is needed to define it.",
})}

// SiteFirstCohomologyMapDef — The map a map of presheaves induces on first Čech cohomology.
var SiteFirstCohomologyMapDef = siteFirstCohomologyMapDefThm{family.Define(registry.DefEntry{
	Name:  "SiteFirstCohomologyMapDef",
	Key:   "prop_61bda85950175d05",
	Const: "site_first_cohomology_map",
	Type: "ring_ops(B) → " +
		"category_ops(A, M) → " +
		"(A → set(set(M))) → " +
		"(A → module_ops(B, E)) → " +
		"(M → E → E) → " +
		"A → " +
		"(A → D → E) → " +
		"set(prod(set(M), prod(num, num → prod(M, M)) → D)) → " +
		"set(prod(set(M), prod(num, num → prod(M, M)) → E))",
	Equations: []string{
		"∀R:ring_ops(B). " +
			"∀C:category_ops(A, M). " +
			"∀J:(A → set(set(M))). " +
			"∀G:(A → module_ops(B, E)). " +
			"∀res':(M → E → E). " +
			"∀U:A. " +
			"∀φ:(A → D → E). " +
			"∀γ:set(prod(set(M), prod(num, num → prod(M, M)) → D)). " +
			"    site_first_cohomology_map(R, C, J, G, res', U, φ, γ) = " +
			"    ⋃{site_cech_class(R, C, J, G, res', U, S, site_cech_map(C, G, S, φ, c)):set( " +
			"            prod(set(M), prod(num, num → prod(M, M)) → E)) | " +
			"        S:set(M), " +
			"        c:prod(num, num → prod(M, M)) → D | " +
			"        (S, c) ∈ γ}",
	},
	Deps: []registry.EntryLike{SiteCechClassDef},
	Reading: "The class, in the target presheaf G, of the " +
		"image of each representative under the map of Čech cochains.",
})}
