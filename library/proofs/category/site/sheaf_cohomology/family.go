// family.go — the sheaf_cohomology family manifest: the registry handle every member registers
// into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=sheaf_cohomology.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=category/site/sheaf_cohomology go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package sheaf_cohomology

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/proofs/category/site/godement/godement_coefficients"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed sheaf_cohomology.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives sheaf_cohomology/sheaf_cohomology.cnf.pb from
// the name's basename, and the registered entry prefix is `sheaf_cohomology.<Member>`. The chapter
// reads godement_coefficients's table under its own.
var family = registry.NewFamily("category/site/sheaf_cohomology", familyCNF).WithOuterAbbrev(
	godement_coefficients.ChapterAbbrev)
