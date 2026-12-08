// family.go — the curve_lefschetz family manifest: the registry handle
// every member registers into, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY_CNF=curve_lefschetz.<Name> go test -run TestRecordFamilyCNF ./library/integrity/gates/
//	XUGO_FAMILY_CNF_GC=scheme/etale/curve_lefschetz go test -run TestRecordFamilyCNF ./library/integrity/gates/

package curve_lefschetz

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_cohomology"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed curve_lefschetz.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// curve_lefschetz/curve_lefschetz.cnf.pb from the name's basename, and
// the registered entry prefix is `curve_lefschetz.<Member>`. The
// statements read under curve_etale_cohomology's table: the curve is
// bound once as X.
var family = registry.NewFamily("scheme/etale/curve_lefschetz", familyCNF).WithOuterAbbrev(
	curve_etale_cohomology.ChapterAbbrev)
