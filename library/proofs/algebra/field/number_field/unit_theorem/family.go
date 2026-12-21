package unit_theorem

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/topological_index"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed unit_theorem.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"algebra/field/number_field/unit_theorem", familyCNF).WithCoerceDomain(
	RealDomain)
