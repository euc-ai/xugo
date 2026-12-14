package hecke_analysis

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/complex/residue"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_series"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed hecke_analysis.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"algebra/field/number_field/hecke_analysis", familyCNF).WithCoerceDomain(
	RealDomain)
