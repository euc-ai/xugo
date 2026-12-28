// family.go — the port_surgery family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
// Proof files carry entry vars; they never call InstallCNFCache — the
// replay harness installs familyCNF env-side before every member's Build.
//
// pb maintenance (recipes in gates/record_family_test.go's header):
//
//	XUGO_RECORD_FAMILY=port_surgery.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=graph/port_map/port_surgery go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package port_surgery

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed port_surgery.cnf.pb
var familyCNF []byte

// portDart is a dart of a port map: a vertex and one of its four ports.
type portDart = Prod[Nat, Nat]

// family is the family handle. The chapter's numbers are reals: an `&`
// no operand anchors is ℝ's embedding, by the declaration on the handle.
var family = registry.NewFamily("graph/port_map/port_surgery", familyCNF).WithCoerceDomain(
	RealDomain)
