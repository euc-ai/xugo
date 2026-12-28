package polygon_web

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed polygon_web.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"graph/port_map/disk_compression/polygon_web", familyCNF).WithCoerceDomain(
	RealDomain)
