// family.go — the godement_complex family manifest: the registry handle every member registers
// into, the chapter's table of the terms its statements share, and the family's ONE shared recorded
// CNF cache.
//
//	XUGO_RECORD_FAMILY_CNF=godement_complex.<Name> go test -run TestRecordFamilyCNF ./library/integrity/gates/
//	XUGO_FAMILY_CNF_GC=category/site/godement/godement_complex go test -run TestRecordFamilyCNF ./library/integrity/gates/

package godement_complex

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_terms"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed godement_complex.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives godement_complex/godement_complex.cnf.pb from
// the name's basename, and the registered entry prefix is `godement_complex.<Member>`. The chapter
// reads godement_terms's table under its own. The table names the Godement differential and trees
// of F at the points of X, the coface on classes, and the coface acting on the representatives of
// classes.
var family = registry.NewFamily(
	"category/site/godement/godement_complex", familyCNF).WithOuterAbbrev(
	godement_terms.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "godementDifferential", Text: "godement_differential(R, C, X, P, a, F, res)"},
	{Name: "godementTrees", Text: "godement_trees(C, X, P, F)"},
	{Name: "classCoface", Text: "λk:num. " +
		"λj:num. " +
		"λV:A. " +
		"λγ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
		"    ⋃{«godementClass»(k + 1, V, godement_coface(V, j, t)):set( " +
		"            prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))) | " +
		"        t:prod(num, num → prod(I, Z)) → prod(A, prod(Z, D)) | " +
		"        t ∈ γ}"},
	// The coface i on classes of degree k acts on representatives: it sends
	// the class of a tree to the class of the coface tree.
	{Name: "cofaceOnTrees", Text: "λk:num. " +
		"λi:num. " +
		"∀V:A. " +
		"∀t:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
		"    V ∈ C.objects ∧ t ∈ «godementTrees»(k, V) ⇒ " +
		"    «classCoface»(k, i, V, «godementClass»(k, V, t)) = " +
		"    «godementClass»(k + 1, V, godement_coface(V, i, t))"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
