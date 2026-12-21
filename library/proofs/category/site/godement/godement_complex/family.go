// family.go — the godement_complex family manifest: the registry handle every member registers
// into, the chapter's table of the terms its statements share, and the family's ONE shared recorded
// CNF cache.
//
//	XUGO_RECORD_FAMILY=godement_complex.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/godement/godement_complex go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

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
// reads godement_terms's table under its own. The table names the Godement differential, the cycle
// sheaves and their inclusion, and the trees of F at the points of X, the coface on classes, and the
// coface acting on the representatives of classes.
var family = registry.NewFamily(
	"category/site/godement/godement_complex", familyCNF).WithOuterAbbrev(
	godement_terms.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "godementDifferential", Text: "godement_differential(R, C, X, P, a, F, res)"},
	// The cycle sheaf of degree n: over each object the kernel of the
	// differential of degree n, a sheaf under the restriction of the term of
	// degree n; «include» is its inclusion into that term.
	{Name: "godementCycles", Text: "λn:num. λW:A. " +
		"    group_kernel(«godementTerm»(n + 1, W).zero, " +
		"        «godementTerm»(n, W).carrier, " +
		"        «godementDifferential»(n, W))"},
	{Name: "godementCycleSheaf", Text: "λn:num. λW:A. " +
		"    restrict_module(«godementTerm»(n, W), «godementCycles»(n, W))"},
	{Name: "include", Text: "λV:A. λs:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). s"},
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
