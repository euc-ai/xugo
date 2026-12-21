// family.go — the godement_acyclic family manifest: the registry handle every member registers
// into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=godement_acyclic.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/godement/godement_acyclic go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package godement_acyclic

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_complex"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed godement_acyclic.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives godement_acyclic/godement_acyclic.cnf.pb from
// the name's basename, and the registered entry prefix is `godement_acyclic.<Member>`. The chapter
// reads godement_complex's table under its own.
var family = registry.NewFamily(
	"category/site/godement/godement_acyclic", familyCNF).WithOuterAbbrev(
	godement_complex.ChapterAbbrev)
