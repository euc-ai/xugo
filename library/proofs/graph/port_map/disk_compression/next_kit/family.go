// family.go — the next_kit family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
// Proof files carry entry vars; they never call InstallCNFCache — the
// replay harness installs familyCNF env-side before every member's Build.
//
// pb maintenance (recipes in gates/record_family_test.go's header):
//
//	XUGO_RECORD_FAMILY=next_kit.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=graph/port_map/disk_compression/next_kit go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package next_kit

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed next_kit.cnf.pb
var familyCNF []byte

// family is the family handle. The chapter's numbers are reals: an `&`
// no operand anchors is ℝ's embedding, by the declaration on the handle. It reads the disk
// compression's chapter table (disk_knit's): the schedule terms of a round.
var family = registry.NewFamily(
	"graph/port_map/disk_compression/next_kit", familyCNF).WithCoerceDomain(
	RealDomain).WithOuterAbbrev(disk_knit.ChapterAbbrev)
