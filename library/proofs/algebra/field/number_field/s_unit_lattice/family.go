package s_unit_lattice

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed s_unit_lattice.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"algebra/field/number_field/s_unit_lattice", familyCNF).WithCoerceDomain(
	RealDomain)
