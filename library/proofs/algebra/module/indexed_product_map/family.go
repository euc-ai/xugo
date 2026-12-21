package indexed_product_map

import (
	_ "embed"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed indexed_product_map.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("algebra/module/indexed_product_map", familyCNF)
