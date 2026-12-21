// family.go — the acyclic_resolution family manifest: the registry handle
// every member registers into, the chapter's table of the terms its
// statements share, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=acyclic_resolution.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/acyclic_resolution go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package acyclic_resolution

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/site"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed acyclic_resolution.cnf.pb
var familyCNF []byte

// family is the family handle. A sheaf of complexes E has restrictions
// r(j) in each degree, and a resolution adds an augmentation ε of F into
// degree 0. The chapter reads site's table, which names the degree-j sheaf
// of E and of a second sheaf of complexes E' and the sheaf of the cocycles
// of E. Its own table names the complexes of sections of their Godement
// resolutions over U and of F's, the maps of those complexes the tower of
// the rows runs on, and the class in degree-0 Godement cohomology of a
// section of F and of a cocycle.
var family = registry.NewFamily("category/site/acyclic_resolution", familyCNF).WithOuterAbbrev(
	site.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "GF", Text: "godement_complex(R, C, X, P, a, F, res, U)"},
	{Name: "GE", Text: "λj:num. godement_complex(R, C, X, P, a, «complexTerm»(j), r(j), U)"},
	{Name: "GZ", Text: "λj:num. godement_complex(R, C, X, P, a, «resCycles»(j), r(j), U)"},
	{Name: "resInclusion", Text: "λj:num. λm:num. " +
		"    godement_complex_map(R, C, X, P, a, «complexTerm»(j), r(j), U, λW:A. λv:H. v)"},
	{Name: "resProjection", Text: "λj:num. λm:num. " +
		"    godement_complex_map(R, C, X, P, a, «resCycles»(j + 1), r(j + 1), U, λW:A. E(W).d(j))"},
	{Name: "resUnit", Text: "λm:num. " +
		"    godement_complex_map(R, C, X, P, a, «complexTerm»(0), r(0), U, ε)"},
	{Name: "sectionClass", Text: "godement_section_class(R, C, X, P, a, F, res, U)"},
	{Name: "cycleClass", Text: "λj:num. " +
		"    godement_section_class(R, C, X, P, a, «resCycles»(j), r(j), U)"},
})

// ChapterAbbrev is the chapter's table, for the families that state over a resolution.
var ChapterAbbrev = family.ChapterAbbrev()
