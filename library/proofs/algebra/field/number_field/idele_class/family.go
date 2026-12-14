package idele_class

import (
	_ "embed"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_zpow"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed idele_class.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("algebra/field/number_field/idele_class", familyCNF)
