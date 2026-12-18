package number_field_lattice

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/fractional_ideal"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ideal_class_group"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	_ "github.com/euc-ai/xugo/library/proofs/vector/convex"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed number_field_lattice.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"algebra/field/number_field/number_field_lattice", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "dual", Text: "λX:set(complex). " +
		"    trace_dual(K, rational_image(K), X, integer_image(field_ring(K)))"},
	{Name: "D", Text: "«dual»(ring_of_integers(field_ring(K)))"},
})
