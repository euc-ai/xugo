// family.go — the cech_refinement family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=cech_refinement.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/cech/cech_refinement go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package cech_refinement

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/cech/cech_complex"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cech_refinement.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// cech_refinement/cech_refinement.cnf.pb from the name's basename, and the
// registered entry prefix is `cech_refinement.<Member>`.
//
// The chapter reads cech_complex's table under its own.
var family = registry.NewFamily("category/site/cech/cech_refinement", familyCNF).WithOuterAbbrev(
	cech_complex.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "leg of", Text: "λT:set(M). λp:prod(M, M). " +
		"    fst(p) ∈ T ∧ snd(p) ∈ C.morphisms ∧ C.target(snd(p)) = C.source(fst(p))"},
	{Name: "leg composite", Text: "λp:prod(M, M). C.compose(fst(p), snd(p))"},
	{Name: "pull leg", Text: "λp:prod(M, M). λk:M. (fst(p), C.compose(snd(p), k))"},
	{Name: "triangle", Text: "λp:prod(M, M). λq:prod(M, M). λr:prod(M, M). " +
		"    (2, family_cons(p, family_cons(q, tuple_single(r))))"},
	{Name: "identity refinement", Text: "λf:M. (f, C.identity(C.source(f)))"},
	{Name: "refined leg", Text: "λp:prod(M, M). (fst(ρ(fst(p))), C.compose(snd(ρ(fst(p))), snd(p)))"},
	{Name: "cechRefined", Text: "site_cech_complex(R, C, F, res, S)"},
	{Name: "cechRefining", Text: "site_cech_complex(R, C, F, res, S')"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
