package dedekind_zeta

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed dedekind_zeta.cnf.pb
var familyCNF []byte

var family = registry.NewFamily(
	"algebra/field/number_field/dedekind_zeta", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "dual", Text: "λX:set(complex). " +
		"    trace_dual(K, rational_image(K), X, integer_image(field_ring(K)))"},
	{Name: "idealClass", Text: "λI:set(complex). " +
		"    ideal_class(field_ring(K), nf_integers(K).carrier, I)"},
	{Name: "idealInvertible", Text: "λI:set(complex). " +
		"    invertible_fractional(field_ring(K), nf_integers(K).carrier, I)"},
	{Name: "invertibles", Text: "invertible_ideals(field_ring(K), nf_integers(K).carrier)"},
})
