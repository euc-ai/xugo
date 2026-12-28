package diagonal_scale

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/registry"
)

//go:embed diagonal_scale.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("nat_num/diagonal_scale", familyCNF)
