package disk_bundle_round

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed disk_bundle_round.cnf.pb
var familyCNF []byte

// family is the family handle; it reads the chapter's table of disk_knit (the schedule and the
// kit's configurations, accepted tuples and bundle).
var family = registry.NewFamily(
	"graph/port_map/disk_compression/disk_bundle_round", familyCNF).WithCoerceDomain(
	RealDomain).WithOuterAbbrev(disk_knit.ChapterAbbrev)
