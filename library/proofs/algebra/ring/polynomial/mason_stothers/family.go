// family.go — the mason_stothers family manifest: the registry handle
// every member registers into, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=mason_stothers.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/ring/polynomial/mason_stothers go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package mason_stothers

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial_division"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed mason_stothers.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// mason_stothers/mason_stothers.cnf.pb from the name's basename, and the
// registered entry prefix is `mason_stothers.<Member>`.
var family = registry.NewFamily(
	"algebra/ring/polynomial/mason_stothers", familyCNF).WithOuterAbbrev(
	polynomial_division.ChapterAbbrev)
