// family.go — the quasi_closed_field family manifest: the registry
// handle every member registers into, and the family's ONE shared
// recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=quasi_closed_field.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/field/quasi_closed_field go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package quasi_closed_field

import (
	_ "embed"
	"github.com/euc-ai/xugo/library/proofs/scheme/algebraic_curve"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed quasi_closed_field.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// quasi_closed_field/quasi_closed_field.cnf.pb from the name's
// basename, and the registered entry prefix is
// `quasi_closed_field.<Member>`. The table is the norm's vocabulary, for a
// finite extension L of K with a basis e of length m: the scalars K, the
// vectors L, the basis, the vector with coordinates x, the coordinate at
// e(k), and the polynomials over K in the variables up to m with their
// evaluation.
var family = registry.NewFamily("algebra/field/quasi_closed_field", familyCNF).WithOuterAbbrev(
	algebraic_curve.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "normScalars", Text: "restrict_ring(field_ring(L), K)"},
	{Name: "normSpace", Text: "regular_module(field_ring(L))"},
	{Name: "normRows", Text: "{i:num | i < m}"},
	{Name: "normBasis", Text: "{e(i) | i:num | i < m}"},
	{Name: "normSum", Text: "λx:(num → A). " +
		"    module_sum(«normSpace».add, " +
		"        «normSpace».zero, " +
		"        «normRows», " +
		"        λi:num. «normSpace».smul(x(i), e(i)))"},
	{Name: "basisCoordinate", Text: "λk:num. λv:A. " +
		"    module_basis_coordinates(«normScalars», «normSpace», «normBasis», v, e(k))"},
	{Name: "normPolyRing", Text: "polynomial_algebra_ring(«normScalars», {i:num | i ≤ m})"},
	{Name: "normEval", Text: "λx:(num → A). λQ:((num → num) → A). " +
		"    polynomial_algebra_eval(«normScalars», «normScalars», λa:A. a, x, Q)"},
})
