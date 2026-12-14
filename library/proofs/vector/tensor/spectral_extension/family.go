package spectral_extension

import (
	_ "embed"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed spectral_extension.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("vector/tensor/spectral_extension", familyCNF)
