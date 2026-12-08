package int_lattice

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed int_lattice.cnf.pb
var familyCNF []byte

var family = registry.NewFamily("algebra/module/int_lattice", familyCNF).WithAbbrev(Abbrev{
	{Name: "ℤⁿ", Text: "free_module_record(int_ring, {i:num | i < n})"},
	{Name: "difference", Text: "λp:A. " +
		"    free_module_record(int_ring, T).add(delta_at(int_ring.zero, int_ring.one, p), " +
		"        free_module_record(int_ring, T).neg(delta_at(int_ring.zero, int_ring.one, b)))"},
})
