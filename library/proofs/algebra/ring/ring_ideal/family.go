// family.go — the ring_ideal family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF
// cache.
//
//	XUGO_RECORD_FAMILY=ring_ideal.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/ring/ring_ideal go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package ring_ideal

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed ring_ideal.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives ring_ideal/ring_ideal.cnf.pb
// from the name's basename, and the registered entry prefix is
// `ring_ideal.<Member>`.
var family = registry.NewFamily("algebra/ring/ring_ideal", familyCNF)
