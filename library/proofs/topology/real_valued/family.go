// family.go — the real_valued family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF
// cache. Proof files carry entry vars; they never call
// InstallCNFCache — the replay harness installs familyCNF env-side
// before every member's Build.
//
// pb maintenance (recipes in gates/record_family_test.go's header):
//
//	XUGO_RECORD_FAMILY=real_valued.<Member> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=topology/real_valued go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//
// The two envs take DIFFERENT forms: XUGO_RECORD_FAMILY takes the registered
// member name, which carries the family's BASE name; XUGO_FAMILY_GC takes the
// family's FULL domain path.

package real_valued

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed real_valued.cnf.pb
var familyCNF []byte

// family is the family handle. Its name is the full domain path: the
// recorder locates topology/real_valued/real_valued.cnf.pb from it, and the
// registered entry prefix is the name's last segment (`real_valued.<Member>`).
// The chapter has no vocabulary of its own: every name its statements
// spell — the set constructors, ℝ's order and arithmetic, the line's
// topology and the topology chapters' constants — resolves through its
// mint.
// An unanchored numeral `&k` is a real one: the chapter's numbers are
// reals.
var family = registry.NewFamily("topology/real_valued", familyCNF).
	WithCoerceDomain(RealDomain)
