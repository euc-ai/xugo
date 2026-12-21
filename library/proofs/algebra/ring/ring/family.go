// family.go — the ring family manifest: the registry handle every member
// registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=ring.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/ring/ring go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package ring

import (
	_ "embed"

	// nat_prime mints the primality the prime characteristic's definition
	// spells.
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed ring.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives ring/ring.cnf.pb from
// the name's basename, and the registered entry prefix is `ring.<Member>`.
var family = registry.NewFamily("algebra/ring/ring", familyCNF)
