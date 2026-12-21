// family.go — the godement_trees family manifest: the registry handle every member registers into,
// the chapter's table of the terms its statements share, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=godement_trees.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/godement/godement_trees go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package godement_trees

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed godement_trees.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives godement_trees/godement_trees.cnf.pb from the
// name's basename, and the registered entry prefix is `godement_trees.<Member>`. The table names
// the chain of one lift, a lift put in front of a chain, the tail of a chain (a chain is its length
// and its entries, and these three act on the entries by carrier's tuple operations), a nonempty
// chain (its entries a tuple of its positive length), a lift pushed forward along an arrow by the
// point functors a, the hypothesis that each index of the family X names a point of its site, the
// subtree after a chain's first lift, and two trees agreeing in all that a class of degree n reads
// of them.
var family = registry.NewFamily(
	"category/site/godement/godement_trees", familyCNF).WithAbbrev(Abbrev{
	{Name: "singlePath", Text: "λq:prod(I, Z). (1, tuple_single(q))"},
	{Name: "prependLift", Text: "λq:prod(I, Z). λc:prod(num, num → prod(I, Z)). " +
		"    (fst(c) + 1, family_cons(q, snd(c)))"},
	{Name: "pathTail", Text: "λc:prod(num, num → prod(I, Z)). (fst(c) - 1, tuple_drop(1, snd(c)))"},
	{Name: "nonemptyChain", Text: "λc:prod(num, num → prod(I, Z)). 0 < fst(c) ∧ tuple(fst(c), snd(c))"},
	{Name: "pushLift", Text: "λf:M. λq:prod(I, Z). (fst(q), a(fst(q), f, snd(q)))"},
	{Name: "sitePoints", Text: "∀i:I. i ∈ X ⇒ site_point(C, J, P(i), a(i))"},
	// «subtree» is the subtree of a tree after a chain's first lift.
	{Name: "subtree", Text: "λt:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
		"λq:prod(I, Z). " +
		"λc:prod(num, num → prod(I, Z)). " +
		"    t(«prependLift»(q, c))"},
	// Two trees agree in degree n when at every nonempty chain they choose the
	// same object and lift, and at the chains of length n + 1 the same
	// section: all that a class of degree n reads of a tree.
	{Name: "agreeAtDegree", Text: "λs:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
		"λt:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
		"∀c:prod(num, num → prod(I, Z)). " +
		"    «nonemptyChain»(c) ⇒ " +
		"    fst(s(c)) = fst(t(c)) ∧ " +
		"    fst(snd(s(c))) = fst(snd(t(c))) ∧ " +
		"    (fst(c) = n + 1 ⇒ snd(snd(s(c))) = snd(snd(t(c))))"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
