package catalog_round

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed catalog_round.cnf.pb
var familyCNF []byte

// family is the chapter's handle. It reads the disk compression's table under its own
// (disk_knit.ChapterAbbrev): the schedule «q», «damage», «density», «wide», «factor», «low», «high»
// and «buffer» at the weight a, the vertex bound K and the margin M that its statements bind.
var family = registry.NewFamily(
	"graph/port_map/disk_compression/catalog_round", familyCNF).WithCoerceDomain(
	RealDomain).WithOuterAbbrev(disk_knit.ChapterAbbrev)
