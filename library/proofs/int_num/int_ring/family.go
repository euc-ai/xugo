// family.go — the int_ring family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
// Proof files carry entry vars (`var AddLeftIdentity = family.Add(...)`); they
// never call InstallCNFCache — the replay harness installs familyCNF
// env-side before every member's Build.
//
// pb maintenance (recipes in gates/record_family_test.go's header):
//
//	XUGO_RECORD_FAMILY=int_ring.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=int_num/int_ring go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//
// The two envs take DIFFERENT forms: XUGO_RECORD_FAMILY takes the full
// registered entry name (registry.ByName is keyed on it; a bare entry
// name reports "not in proof registry"), while XUGO_FAMILY_GC takes the
// family's own Name — the whole domain path — and rejects the bare
// basename with "no such family".

package int_ring

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed int_ring.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// int_ring/int_ring.cnf.pb from the name's basename.
var family = registry.NewFamily("int_num/int_ring", familyCNF).WithVocabSpec(vocab)
