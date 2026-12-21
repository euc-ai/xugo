// family.go — the godement_terms family manifest: the registry handle every member registers into,
// the chapter's table of the terms its statements share, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=godement_terms.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/godement/godement_terms go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package godement_terms

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed godement_terms.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives godement_terms/godement_terms.cnf.pb from the
// name's basename, and the registered entry prefix is `godement_terms.<Member>`. The chapter reads
// godement_trees's table under its own. The table names the Godement terms, classes and
// restrictions of F at the points of X, and a tree of degree n + 1 read as a tree of degree 0 of
// classes of degree n.
var family = registry.NewFamily("category/site/godement/godement_terms", familyCNF).WithOuterAbbrev(
	godement_trees.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "godementTerm", Text: "godement_module(R, C, X, P, a, F, res)"},
	{Name: "godementClass", Text: "godement_class(R, C, X, P, a, F, res)"},
	{Name: "godementRestriction", Text: "godement_restriction(R, C, X, P, a, F, res)"},
	// The successor identification reads a tree of degree n + 1 as a tree of
	// degree 0 whose sections are classes of degree n, «flatten»: at a chain
	// it keeps the object and the lift the tree chooses, and puts in place of
	// the section the class of «subtree», the subtree after the chain's first
	// lift. A tree of degree 0 of classes is rebuilt by choosing a
	// representative of each class and grafting it under its leaf.
	{Name: "flatten", Text: "λt:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
		"λc:prod(num, num → prod(I, Z)). " +
		"    (fst(t(c)), fst(snd(t(c))), «godementClass»(n, fst(t(c)), «subtree»(t, snd(c, 0))))"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
