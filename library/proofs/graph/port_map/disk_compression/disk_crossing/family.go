package disk_crossing

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed disk_crossing.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"graph/port_map/disk_compression/disk_crossing", familyCNF).WithCoerceDomain(
	RealDomain)
