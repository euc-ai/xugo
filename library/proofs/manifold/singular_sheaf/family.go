// family.go — the singular_sheaf family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=singular_sheaf.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=manifold/singular_sheaf go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package singular_sheaf

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed singular_sheaf.cnf.pb
var familyCNF []byte

// family is the family handle. Its table specializes open_site's and
// singular_local_cochain's notation to the manifold topology M.topology: the
// points of the open site, the constant sheaf of locally constant real
// functions with its restriction, the cochains of K over an open set, their
// local quotient with its class map and restriction, and the vertex
// augmentation.
var family = registry.NewFamily("manifold/singular_sheaf", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithAbbrev(Abbrev{
		{Name: "push", Text: "λx:A. λf:morphism_triple(set(A), bool). λu:bool. u"},
		{Name: "constants", Text: "locally_constant_sheaf(M.topology, regular_module(real_ring))"},
		{Name: "constantRestrict", Text: "λf:morphism_triple(set(A), bool). λs:(A → real). λx:A. " +
			"    COND(x ∈ f.source, s(x), regular_module(real_ring).zero)"},
		{Name: "localCochains", Text: "λU:set(A). " +
			"    singular_cochain_complex_of(singular_restricted_set(K, U))"},
		{Name: "localQuotient", Text: "λU:set(A). " +
			"    quotient_complex(«localCochains»(U), singular_local_zero(M.topology, K, U))"},
		{Name: "localClass", Text: "λU:set(A). λm:num. " +
			"    quotient_complex_class(«localCochains»(U), singular_local_zero(M.topology, K, U), m)"},
		{Name: "restrictTo", Text: "λV:set(A). λm:num. " +
			"    singular_cochain_restriction(singular_restricted_set(K, V), m)"},
		{Name: "quotientRestrict", Text: "λq:num. λf:morphism_triple(set(A), bool). " +
			"    quotient_complex_map(«localCochains»(f.source), " +
			"        singular_local_zero(M.topology, K, f.source), " +
			"        «restrictTo»(f.source), " +
			"        q)"},
		{Name: "vertexAugmentation", Text: "λU:set(A). λs:(A → real). " +
			"    «localClass»(U, " +
			"        0, " +
			"        λσ:((num → real) → A). " +
			"            COND(σ ∈ singular_restricted_set(K, U).simplices(0), s(σ(basis_vector(0))), &0))"},
		{Name: "quotientTerm", Text: "λq:num. λW:set(A). complex_module(«localQuotient»(W), q)"},
		{Name: "vertex", Text: "λx:A. normalize_on(euclidean_simplex(0), junk, λt:(num → real). x)"},
		{Name: "constantCocycles", Text: "λS:simplicial_ops((num → real) → A). " +
			"∀u:(((num → real) → A) → real). " +
			"∀σ τ:((num → real) → A). " +
			"    u ∈ cocycles(singular_cochain_complex_of(S), 0) ∧ σ ∈ S.simplices(0) ∧ τ ∈ S.simplices(0) ⇒ " +
			"    u(σ) = u(τ)"},
		{Name: "pointCochains", Text: "λS:simplicial_ops((num → real) → A). " +
			"    «constantCocycles»(S) ∧ (∀j:num. cochain_exact_at(singular_cochain_complex_of(S), j + 1))"},
		{Name: "chartBall", Text: "compatible_chart(M, c) ∧ " +
			"B ∈ M.topology ∧ " +
			"B ⊆ fst(c) ∧ " +
			"convex(image(snd(c), B))"},
		{Name: "cone", Text: "λb:(num → real). λG:((num → real) → num → real). λt:(num → real). " +
			"    COND(t(0) = &1, b, t(0) • b + (&1 - t(0)) • G(λr:num. t(r + 1) / (&1 - t(0))))"},
		{Name: "coneOver", Text: "λm:num. λτ:((num → real) → A). " +
			"    normalize_on(euclidean_simplex(m + 1), junk, g ∘ «cone»(a, f ∘ τ))"},
		{Name: "support", Text: "λf:morphism_triple(set(A), bool). " +
			"    function_support(subtopology(M.topology, U), &0, φ(f.source))"},
		{Name: "weight", Text: "λf:morphism_triple(set(A), bool). " +
			"λW:set(A). " +
			"λc:(((num → real) → A) → real). " +
			"λσ:((num → real) → A). " +
			"    COND(σ ∈ singular_restricted_set(K, W ∩ f.source).simplices(q), " +
			"        φ(f.source, σ(basis_vector(0))) * c(σ), " +
			"        &0)"},
		{Name: "scaledBy", Text: "λm:num. λc:(((num → real) → A) → real). λσ:((num → real) → A). " +
			"    COND(σ ∈ singular_restricted_set(K, W ∩ V).simplices(m), ψ(σ(basis_vector(0))) * c(σ), &0)"},
	})
