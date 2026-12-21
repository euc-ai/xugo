// family.go — the signed_power family manifest: the registry handle
// every member registers into, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=signed_power.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/ring/signed_power go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package signed_power

import (
	_ "embed"

	// The chapter whose constant the statements spell, initialized
	// before them.
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed signed_power.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// signed_power/signed_power.cnf.pb from the name's basename, and
// the registered entry prefix is `signed_power.<Member>`.
var family = registry.NewFamily("algebra/ring/signed_power", familyCNF)
