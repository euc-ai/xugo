// family.go — the cech_complex family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=cech_complex.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/cech/cech_complex go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package cech_complex

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cech_complex.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// cech_complex/cech_complex.cnf.pb from the name's basename, and the
// registered entry prefix is `cech_complex.<Member>`.
var family = registry.NewFamily("category/site/cech/cech_complex", familyCNF).WithAbbrev(Abbrev{
	{Name: "coordinates", Text: "indexed_product_module( " +
		"    {t:prod(num, num → prod(M, M)) | t ∈ overlap_tuples(C, S, fst(t))}, " +
		"    λt:prod(num, num → prod(M, M)). F(overlap_source(C, t)))"},
	{Name: "coface", Text: "λn:num. " +
		"λi:num. " +
		"λα:(prod(num, num → prod(M, M)) → D). " +
		"λt:prod(num, num → prod(M, M)). " +
		"    COND(t ∈ overlap_tuples(C, S, n + 1), α(overlap_delete(t, i)), F(overlap_source(C, t)).zero)"},
	{Name: "cech", Text: "site_cech_complex(R, C, F, res)"},
	{Name: "single", Text: "λp:prod(M, M). (0, tuple_single(p))"},
	{Name: "leg tuple", Text: "λf:M. λg:M. «single»((f, g))"},
	{Name: "identity tuple", Text: "λf:M. «leg tuple»(f, C.identity(C.source(f)))"},
	{Name: "edge", Text: "λp:prod(M, M). λq:prod(M, M). (1, family_cons(p, tuple_single(q)))"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
