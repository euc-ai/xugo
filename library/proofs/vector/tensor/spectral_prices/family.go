// family.go — the spectral_prices family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=spectral_prices.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=tensor/spectral_prices go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package spectral_prices

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed spectral_prices.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// spectral_prices/spectral_prices.cnf.pb from the name's basename, and the registered entry
// prefix is `spectral_prices.<Member>`.
var family = registry.NewFamily("vector/tensor/spectral_prices", familyCNF)
