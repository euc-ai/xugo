package residue_points

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed residue_points.cnf.pb
var familyCNF []byte

// family is the family handle. The statements read a subring S of the field
// M with a subfield k inside it, and a maximal ideal m of S: the table names
// S as a ring, k as its scalars, S/m as a k-module and its dimension, the
// degree of m over k, and the points of S in M over k, the ring maps from S
// to M fixing k.
var family = registry.NewFamily("algebra/field/residue_points", familyCNF).WithAbbrev(Abbrev{
	{Name: "source", Text: "restrict_ring(field_ring(M), S)"},
	{Name: "scalars", Text: "restrict_ring(field_ring(M), k)"},
	{Name: "residues", Text: "quotient_module(restrict_module(regular_module(field_ring(M)), S), m)"},
	{Name: "degree", Text: "module_dim(«scalars», «residues»)"},
	{Name: "points", Text: "algebra_points(«source», field_ring(M), k, λx:A. x)"},
})
