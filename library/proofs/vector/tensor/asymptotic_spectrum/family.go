// family.go — the asymptotic_spectrum family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=asymptotic_spectrum.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=tensor/asymptotic_spectrum go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package asymptotic_spectrum

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed asymptotic_spectrum.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// asymptotic_spectrum/asymptotic_spectrum.cnf.pb from the name's basename, and the registered entry
// prefix is `asymptotic_spectrum.<Member>`.
var family = registry.NewFamily("vector/tensor/asymptotic_spectrum", familyCNF)
