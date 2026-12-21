// family.go — the real_trigonometry family manifest: the registry
// handle every member registers into, and the family's ONE shared
// recorded CNF cache. Proof files carry entry vars; they never call
// InstallCNFCache — the replay harness installs familyCNF env-side
// before every member's Build.
//
// pb maintenance (recipes in gates/record_family_test.go's header):
//
//	XUGO_RECORD_FAMILY=real_trigonometry.<Member> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=real/real_trigonometry go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//
// Note the two spellings: XUGO_RECORD_FAMILY takes the registered member name,
// which carries the family's BASE name; XUGO_FAMILY_GC takes the family's FULL
// domain path.

package real_trigonometry

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed real_trigonometry.cnf.pb
var familyCNF []byte

// family is the family handle. Its name is the full domain path: the
// recorder locates real/real_trigonometry/real_trigonometry.cnf.pb from
// it, and the registered entry prefix is the name's last segment
// (`real_trigonometry.<Member>`). The vocabulary (vocab.go) declares the
// chapter's numeric domain and is installed into every member's
// ParseScope. The chapter mints three constants, real_sin, real_cos and
// pi; every other name a statement spells resolves through its mint.
var family = registry.NewFamily("real/real_trigonometry", familyCNF).WithVocabSpec(vocab)
