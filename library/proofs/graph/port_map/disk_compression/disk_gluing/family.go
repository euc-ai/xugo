package disk_gluing

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed disk_gluing.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"graph/port_map/disk_compression/disk_gluing", familyCNF).WithCoerceDomain(
	RealDomain)
