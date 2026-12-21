// family.go — the curve_etale_sheaves family manifest: the registry
// handle every member registers into, the chapter's abbreviation table,
// and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=curve_etale_sheaves.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=scheme/etale/curve/curve_etale_sheaves go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package curve_etale_sheaves

import (
	_ "embed"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_automorphism"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed curve_etale_sheaves.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// curve_etale_sheaves/curve_etale_sheaves.cnf.pb from the name's
// basename, and the registered entry prefix is
// `curve_etale_sheaves.<Member>`.
//
// The statements read under curve_etale_site's table, for the site of the
// geometric curve: the curve is bound once as X. The table adds the
// restrictions of sheaves of functions and of divisors, the l-th power
// and the condition that n is not zero in the field, the divisors of the
// curve and the closed points a morphism hits, the extensions of the
// Frobenius, and the automorphism of the site that an automorphism of the
// separable closure induces.
var family = registry.NewFamily(
	"scheme/etale/curve/curve_etale_sheaves", familyCNF).WithOuterAbbrev(
	curve_etale_automorphism.ChapterAbbrev).WithAbbrev(Abbrev{
	// The restriction of a sheaf of functions along a morphism: its map of functions.
	{Name: "pullback", Text: "λf:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). f.map"},
	// The restriction of divisors: the pullback along the map of closed points.
	{Name: "divisorPullback", Text: "copresheaf_pullback(«etaleSite», " +
		"    λW:prod(set(A), prod(set(A), set(A))). etale_chart_points(«separableField», W), " +
		"    etale_point_image, " +
		"    λQ:prod(set(A), set(A)). regular_module(int_ring))"},
	// The l-th power as a map of sheaves of units, and the condition that n is not zero in the field.
	{Name: "powerMap", Text: "λl:num. λU:prod(set(A), prod(set(A), set(A))). λu:A. " +
		"    monoid_pow(X.ambient.mul, X.ambient.one, u, l)"},
	{Name: "primeToCharacteristic", Text: "λn:num. " +
		"    monoid_pow(X.ambient.add, X.ambient.zero, X.ambient.one, n) ≠ X.ambient.zero"},
	// The divisors of the geometric curve as an object of its site, and the closed points a morphism
	// hits: the images of the closed points of its source.
	{Name: "baseDivisors", Text: "etale_divisors(«separableField», «geometricBase»)"},
	{Name: "hit", Text: "λf:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
		"    image(etale_point_image(f), etale_chart_points(«separableField», f.source))"},
	// An automorphism of the separable closure of the geometric function field that extends the Frobenius.
	{Name: "frobeniusExtends", Text: "λp:permutation(A). " +
		"    p ∈ field_automorphisms(X.ambient, ∅, separable_closure(X.ambient, «geometricField»)) ∧ " +
		"    (∀x:A. " +
		"        x ∈ «geometricField» ⇒ " +
		"        permutation_map(p, x) = " +
		"        permutation_map(geometric_frobenius(X.ambient, X.functions, X.constants), x))"},
	// The automorphism of the étale site such an automorphism induces.
	{Name: "transport", Text: "λp:permutation(A). curve_etale_automorphism(«separableField», p)"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
