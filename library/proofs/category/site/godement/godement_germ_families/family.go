// family.go — the godement_germ_families family manifest: the registry handle every member
// registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=godement_germ_families.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/godement/godement_germ_families go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package godement_germ_families

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_trees"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed godement_germ_families.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// godement_germ_families/godement_germ_families.cnf.pb from the name's basename, and the registered
// entry prefix is `godement_germ_families.<Member>`. The chapter reads godement_trees's table under
// its own.
var family = registry.NewFamily(
	"category/site/godement/godement_germ_families", familyCNF).WithOuterAbbrev(
	godement_trees.ChapterAbbrev)
