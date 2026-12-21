// family.go — the godement_coefficients family manifest: the registry handle every member registers
// into, the chapter's table of the terms its statements share, and the family's ONE shared recorded
// CNF cache.
//
//	XUGO_RECORD_FAMILY=godement_coefficients.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/godement/godement_coefficients go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package godement_coefficients

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed godement_coefficients.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// godement_coefficients/godement_coefficients.cnf.pb from the name's basename, and the registered
// entry prefix is `godement_coefficients.<Member>`. The chapter reads godement_complex's table
// under its own. The table names, for a map of coefficients φ from F to G, a tree with its sections
// mapped by φ, the class of that tree, the map of classes the cochain map of φ induces, and the
// terms of the resolution of G.
var family = registry.NewFamily(
	"category/site/godement/godement_coefficients", familyCNF).WithOuterAbbrev(
	godement_complex.ChapterAbbrev).WithAbbrev(Abbrev{
	// A map of coefficients φ from F to G acts on trees by mapping their
	// sections: «treeImage» is the tree τ with its sections mapped by φ,
	// «imageClass» the class of degree k over W of that tree, «classMap»
	// the map of classes of degree k over W the cochain map of φ induces,
	// and «targetTerm» the terms of the resolution of G.
	{Name: "treeImage", Text: "λτ:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
		"λc:prod(num, num → prod(I, Z)). " +
		"    (fst(τ(c)), fst(snd(τ(c))), φ(fst(τ(c)), snd(snd(τ(c)))))"},
	{Name: "imageClass", Text: "λk:num. " +
		"λW:A. " +
		"λt:(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
		"    godement_class(R, C, X, P, a, G, res', k, W, «treeImage»(t))"},
	{Name: "classMap", Text: "λk:num. " +
		"λW:A. " +
		"λσ:set(prod(num, num → prod(I, Z)) → prod(A, prod(Z, D))). " +
		"    godement_complex_map(R, " +
		"        C, " +
		"        X, " +
		"        P, " +
		"        a, " +
		"        G, " +
		"        res', " +
		"        W, " +
		"        φ, " +
		"        λm:num. COND(m = k, σ, «godementTerm»(m, W).zero), " +
		"        k)"},
	{Name: "targetTerm", Text: "godement_module(R, C, X, P, a, G, res')"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
