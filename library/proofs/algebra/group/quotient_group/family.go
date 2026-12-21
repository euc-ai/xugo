// family.go — the quotient_group family manifest: the registry handle
// every member registers into, and the family's ONE shared recorded CNF
// cache. Proof files carry entry vars; they never call
// InstallCNFCache — the replay harness installs familyCNF env-side
// before every member's Build.
//
// pb maintenance (recipes in gates/record_family_test.go's header):
//
//	XUGO_RECORD_FAMILY=quotient_group.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/group/quotient_group go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//
// The two envs take DIFFERENT forms: XUGO_RECORD_FAMILY takes the full
// registered entry name, XUGO_FAMILY_GC the family's own Name — the whole
// domain path.

package quotient_group

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed quotient_group.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// quotient_group/quotient_group.cnf.pb from the name's basename. The
// chapter's statements spell only minted constants — its own, the
// group's, the homomorphism's and the set constructors' — so it
// declares no vocabulary.
var family = registry.NewFamily("algebra/group/quotient_group", familyCNF)
