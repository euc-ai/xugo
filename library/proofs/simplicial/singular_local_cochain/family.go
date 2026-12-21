// family.go — the singular_local_cochain family manifest: the registry
// handle every member registers into, the chapter's table of the terms its
// statements share, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=singular_local_cochain.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=simplicial/singular_local_cochain go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package singular_local_cochain

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/category/site/open_site"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed singular_local_cochain.cnf.pb
var familyCNF []byte

// family is the family handle. K is a simplicial set of singular simplices
// of T (the continuous ones, or the smooth ones of a manifold). The chapter
// reads under the open site's table: the action of an inclusion on the
// points, and the sheaf of locally constant real functions with its
// restriction. Its own table names the cochains of K over an open set U and
// their restriction along an inclusion, their quotient by the locally zero
// ones with the class map onto it, its restriction along an inclusion, and
// the augmentation that reads a function as the cochain of its values at the
// vertex basis_vector(0) of the standard 0-simplex; then, for a simplicial
// subset K' of K over an open set W, the cochains of K', their local
// quotient with its class map, and the restriction of the cochains of K to
// those of K' with its passage to the quotients.
var family = registry.NewFamily("simplicial/singular_local_cochain", familyCNF).
	WithInstance(comm_ring.CommRing, real_ring.CommRing).
	WithCoerceDomain(RealDomain).
	WithOuterAbbrev(open_site.ChapterAbbrev).
	WithAbbrev(Abbrev{
		{Name: "localCochains", Text: "λU:set(A). " +
			"    singular_cochain_complex_of(singular_restricted_set(K, U))"},
		{Name: "restrictCochain", Text: "λm:num. λf:morphism_triple(set(A), bool). " +
			"    singular_cochain_restriction(singular_restricted_set(K, f.source), m)"},
		{Name: "localQuotient", Text: "λU:set(A). " +
			"    quotient_complex(«localCochains»(U), singular_local_zero(T, K, U))"},
		{Name: "localClass", Text: "λU:set(A). λm:num. " +
			"    quotient_complex_class(«localCochains»(U), singular_local_zero(T, K, U), m)"},
		{Name: "quotientRestrict", Text: "λq:num. λf:morphism_triple(set(A), bool). " +
			"    quotient_complex_map(«localCochains»(f.source), " +
			"        singular_local_zero(T, K, f.source), " +
			"        λm:num. singular_cochain_restriction(singular_restricted_set(K, f.source), m), " +
			"        q)"},
		{Name: "vertexAugmentation", Text: "λU:set(A). λs:(A → real). " +
			"    «localClass»(U, " +
			"        0, " +
			"        λσ:((num → real) → A). " +
			"            COND(σ ∈ singular_restricted_set(K, U).simplices(0), s(σ(basis_vector(0))), &0))"},
		{Name: "subCochains", Text: "λW:set(A). " +
			"    singular_cochain_complex_of(singular_restricted_set(K', W))"},
		{Name: "subQuotient", Text: "λW:set(A). " +
			"    quotient_complex(«subCochains»(W), singular_local_zero(T, K', W))"},
		{Name: "subClass", Text: "λW:set(A). λm:num. " +
			"    quotient_complex_class(«subCochains»(W), singular_local_zero(T, K', W), m)"},
		{Name: "toSub", Text: "λW:set(A). λm:num. " +
			"    singular_cochain_restriction(singular_restricted_set(K', W), m)"},
		{Name: "toSubQuotient", Text: "λj:num. λW:set(A). " +
			"    quotient_complex_map(«subCochains»(W), singular_local_zero(T, K', W), «toSub»(W), j)"},
	})

// ChapterAbbrev is the chapter's table, for the families that state over local singular cochains.
var ChapterAbbrev = family.ChapterAbbrev()
