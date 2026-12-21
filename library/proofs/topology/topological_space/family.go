// family.go — the topological_space family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF
// cache. Proof files carry entry vars; they never call
// InstallCNFCache — the replay harness installs familyCNF env-side
// before every member's Build.
//
// pb maintenance (recipes in gates/record_family_test.go's header):
//
//	XUGO_RECORD_FAMILY=topological_space.<Member> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=topology/topological_space go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//
// The two envs take DIFFERENT forms: XUGO_RECORD_FAMILY takes the registered
// member name, which carries the family's BASE name; XUGO_FAMILY_GC takes the
// family's FULL domain path.

package topological_space

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed topological_space.cnf.pb
var familyCNF []byte

// family is the family handle. Its name is the full domain path: the
// recorder locates topology/topological_space/topological_space.cnf.pb from it, and the
// registered entry prefix is the name's last segment (`topological_space.<Member>`).
// The chapter has no vocabulary of its own: every name its statements
// spell — the set constructors and the constants this chapter mints —
// resolves through its mint.
var family = registry.NewFamily("topology/topological_space", familyCNF)
