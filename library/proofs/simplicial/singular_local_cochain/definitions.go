// definitions.go — the singular cochains on an open set that vanish on the
// simplices small for some open cover, and the map from singular cohomology
// to the Godement cohomology of the locally constant real functions that the
// quotient by them gives.

package singular_local_cochain

import (
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/acyclic_resolution"
	_ "github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	_ "github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/registry"
)

// The chapter's Go types: a singular simplex of the space, a cochain on such
// simplices, and an inclusion of open sets, a morphism of the open site.
type (
	singularSimplex = Fun[Fun[Nat, Real], A]
	singularCochain = Fun[singularSimplex, Real]
	openInclusion   = category.MorphismTriple[Set[A], Bool]
)

// SingularLocalZeroDef — `singular_local_zero(T, K, U, q)`: the q-cochains of K
// over U that vanish on every simplex lying in a member of some open cover of U.
var SingularLocalZeroDef = singularLocalZeroDefThm{family.Define(registry.DefEntry{
	Name:  "SingularLocalZeroDef",
	Key:   "prop_bf35ad1f772e5b05",
	Const: "singular_local_zero",
	Type: "set(set(A)) → " +
		"simplicial_ops((num → real) → A) → " +
		"set(A) → " +
		"num → " +
		"set(((num → real) → A) → real)",
	Equations: []string{
		"∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A). ∀U:set(A). ∀q:num. " +
			"    singular_local_zero(T, K, U, q) = " +
			"    {c:((num → real) → A) → real | " +
			"        c ∈ singular_cochain_complex_of(singular_restricted_set(K, U)).terms(q) ∧ " +
			"        (∃𝒰:set(set(A)). " +
			"            𝒰 ⊆ T ∧ " +
			"            U ⊆ ⋃𝒰 ∧ " +
			"            singular_cochain_restriction(singular_small_set(singular_restricted_set(K, U), 𝒰), " +
			"                q, " +
			"                c) = " +
			"            (λσ:((num → real) → A). &0))}",
	},
	Reading: "A cochain over U is read on the simplices of K inside U; it is locally " +
		"zero when some open cover of U makes every simplex small for it a zero of the cochain.",
})}

// SingularSheafComparisonDef — `singular_sheaf_comparison(T, K, U, k)`: the map b
// from the degree-k cohomology of the cochains of K over U to the Godement
// cohomology over U of the locally constant real functions.
var SingularSheafComparisonDef = singularSheafComparisonDefThm{family.Define(registry.DefEntry{
	Name:  "SingularSheafComparisonDef",
	Key:   "prop_7a4ffea20916f565",
	Const: "singular_sheaf_comparison",
	Type: "set(set(A)) → " +
		"simplicial_ops((num → real) → A) → " +
		"set(A) → " +
		"num → " +
		"set(((num → real) → A) → real) → " +
		"set(num → set(prod(num, num → prod(A, bool)) → prod(set(A), prod(bool, A → real))))",
	Equations: []string{
		"∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A). ∀U:set(A). ∀k:num. " +
			"    singular_sheaf_comparison(T, K, U, k) = " +
			"    sheaf_resolution_comparison(real_ring, " +
			"        open_site(T), " +
			"        ⋃T, " +
			"        open_site_lifts, " +
			"        «push», " +
			"        «constants», " +
			"        «constantRestrict», " +
			"        «localQuotient», " +
			"        «quotientRestrict», " +
			"        «vertexAugmentation», " +
			"        U, " +
			"        k) ∘ " +
			"    cohomology_map(«localQuotient»(U), «localClass»(U), k)",
	},
	Deps: []registry.EntryLike{SingularLocalZeroDef},
	Reading: "A singular class over U goes to its class modulo the locally zero " +
		"cochains, and the quotients, a sheaf of complexes on the open sets, resolve the " +
		"locally constant functions; the resolution's comparison takes it on. With K the " +
		"singular set of T this is β, with K the smooth singular set of a manifold the map " +
		"the integration comparison runs through. That it is an isomorphism needs both the " +
		"small-simplex theorem and a partition of unity, so it is stated for manifolds.",
})}
