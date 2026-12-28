package knit_window

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed knit_window.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"graph/port_map/disk_compression/knit_window", familyCNF).WithCoerceDomain(
	RealDomain)
