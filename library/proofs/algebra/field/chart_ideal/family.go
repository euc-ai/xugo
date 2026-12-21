// family.go — the chart_ideal family manifest: the registry handle every
// member registers into, and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=chart_ideal.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=algebra/field/chart_ideal go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package chart_ideal

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed chart_ideal.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// chart_ideal/chart_ideal.cnf.pb from the name's basename, and the
// registered entry prefix is `chart_ideal.<Member>`.
//
// The chapter's table is written over the binders its statements share:
// the field L, its subfield k of constants, the transcendental t, the
// chart S and its basis E over the line k[t], and, for the statements
// with parameters, their number n and the slot x the first one is read
// from in an environment.
var family = registry.NewFamily("algebra/field/chart_ideal", familyCNF).WithAbbrev(Abbrev{
	// The line k[t] inside L as a set and as a ring; the chart S as a ring
	// and as a module over itself.
	{Name: "line", Text: "polynomial_image(field_ring(L), k, t)"},
	{Name: "lineRing", Text: "restrict_ring(field_ring(L), «line»)"},
	{Name: "chart", Text: "restrict_ring(field_ring(L), S)"},
	{Name: "chartModule", Text: "restrict_module(regular_module(field_ring(L)), S)"},
	// The constants as a ring, the polynomials over them, evaluation at t
	// and its inverse on the line.
	{Name: "constants", Text: "restrict_ring(field_ring(L), k)"},
	{Name: "polynomials", Text: "polynomial_ring(«constants»)"},
	{Name: "eval", Text: "λp:(num → A). polynomial_eval(p, t)"},
	{Name: "lift", Text: "inverse_on(«polynomials».carrier, «eval»)"},
	// A polynomial over the constants with no coefficient from degree m on.
	{Name: "short", Text: "λm:num. λp:(num → A). polynomial_over(L.zero, k, p) ∧ vec⟨m⟩(L.zero, p)"},
	// The coordinates in the basis E over the line.
	{Name: "coords", Text: "module_basis_coordinates(«lineRing», «chartModule», E)"},
	// The parameters, and the tuple of them an environment decodes to.
	{Name: "vars", Text: "{i:num | i < n}"},
	{Name: "decoded", Text: "λρ:(num → A). decode_tuple(«constants», n, x, ρ)"},
})
