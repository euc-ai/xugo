// family.go — the sheaf_cech_comparison family manifest: the registry handle every member registers
// into, the chapter's table of the terms its statements share, and the family's ONE shared recorded
// CNF cache.
//
//	XUGO_RECORD_FAMILY_CNF=sheaf_cech_comparison.<Name> go test -run TestRecordFamilyCNF ./library/integrity/gates/
//	XUGO_FAMILY_CNF_GC=category/site/sheaf_cech_comparison go test -run TestRecordFamilyCNF ./library/integrity/gates/

package sheaf_cech_comparison

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed sheaf_cech_comparison.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// sheaf_cech_comparison/sheaf_cech_comparison.cnf.pb from the name's basename, and the registered
// entry prefix is `sheaf_cech_comparison.<Member>`. The chapter reads godement_complex's table
// under its own. The table names the witness of the first Godement–Čech comparison.
var family = registry.NewFamily("category/site/sheaf_cech_comparison", familyCNF).WithOuterAbbrev(
	godement_complex.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "comparisonWitness", Text: "λβ:(num → " +
		"        set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
		"λS:set(M). " +
		"λb:(prod(num, num → prod(M, M)) → set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)))). " +
		"λc:(prod(num, num → prod(M, M)) → D). " +
		"    b ∈ site_cech_complex(R, C, «godementTerm»(0), «godementRestriction»(0), S).terms(0) ∧ " +
		"    (∀t:prod(num, num → prod(M, M)). " +
		"        t ∈ overlap_tuples(C, S, 0) ⇒ " +
		"        «godementDifferential»(0, overlap_source(C, t), b(t)) = " +
		"        «godementRestriction»(1, C.compose(fst(snd(t, 0)), snd(snd(t, 0))), β(1))) ∧ " +
		"    (∀t:prod(num, num → prod(M, M)). " +
		"        t ∈ overlap_tuples(C, S, 1) ⇒ " +
		"        godement_unit(R, C, X, P, a, F, res, overlap_source(C, t), c(t)) = " +
		"        «godementTerm»(0, overlap_source(C, t)).neg( " +
		"            site_cech_complex(R, C, «godementTerm»(0), «godementRestriction»(0), S).d(0, b, t)))"},
})
