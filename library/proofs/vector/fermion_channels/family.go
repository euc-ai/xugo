package fermion_channels

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed fermion_channels.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("vector/fermion_channels", familyCNF)
