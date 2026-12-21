// family.go — the curve_etale_first_cohomology family manifest: the registry
// handle every member registers into, the chapter's abbreviation table,
// and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=curve_etale_first_cohomology.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=scheme/etale/curve/curve_etale_first_cohomology go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package curve_etale_first_cohomology

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed curve_etale_first_cohomology.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// curve_etale_first_cohomology/curve_etale_first_cohomology.cnf.pb from
// the name's basename, and the registered entry prefix is
// `curve_etale_first_cohomology.<Member>`.
//
// The statements read under curve_etale_site's table, for the site of the
// geometric curve, and curve_etale_sheaves': the curve is bound once as X.
// The table adds the first Čech cohomology of a sheaf of functions at the
// curve and the Frobenius on it; an entry that depends on a sheaf, a level
// or an automorphism is a function of it.
var family = registry.NewFamily(
	"scheme/etale/curve/curve_etale_first_cohomology", familyCNF).WithOuterAbbrev(
	curve_etale_site.ChapterAbbrev,
	curve_etale_sheaves.ChapterAbbrev).WithAbbrev(Abbrev{
	// The first Čech cohomology of a sheaf of functions G over an object U.
	{Name: "firstCohomology", Text: "λG:(prod(set(A), prod(set(A), set(A))) → module_ops(int, A)). " +
		"λU:prod(set(A), prod(set(A), set(A))). " +
		"    site_first_cohomology(int_ring, «etaleSite», «etaleCovers», G, «pullback», U)"},
	// The sheaf of the l^j-th roots of unity.
	{Name: "roots", Text: "λl:num. λj:num. etale_roots_of_unity(«separableField», l ^ j)"},
	// The first Čech cohomology of the units at the curve.
	{Name: "unitsFirst", Text: "«firstCohomology»(etale_units(«separableField»), «geometricBase»)"},
	// The connecting map of the divisor sequence at the curve, from divisors to the first cohomology of the units.
	{Name: "divisorConnecting", Text: "site_connecting_map(int_ring, " +
		"    «etaleSite», " +
		"    «etaleCovers», " +
		"    etale_units(«separableField»), " +
		"    «pullback», " +
		"    etale_rational_units(«separableField»), " +
		"    «pullback», " +
		"    etale_divisors(«separableField»), " +
		"    «divisorPullback», " +
		"    λU:prod(set(A), prod(set(A), set(A))). λu:A. u, " +
		"    etale_divisor_map(«separableField»), " +
		"    «geometricBase»)"},
	// The units on the field's site and their restrictions, their Čech complex on a family T of that
	// site, and the Čech complex of the rational units on a family S of the curve's site.
	{Name: "fieldUnits", Text: "λE:set(A). " +
		"    group_integer_module(field_units(restrict_field(X.ambient, E)))"},
	{Name: "fieldRestriction", Text: "λg:morphism_triple(set(A), A → A). g.map"},
	{Name: "fieldCech", Text: "λT:set(morphism_triple(set(A), A → A)). " +
		"    site_cech_complex(int_ring, «fieldSite», «fieldUnits», «fieldRestriction», T)"},
	{Name: "rationalCech", Text: "λS:set( " +
		"        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)). " +
		"    site_cech_complex(int_ring, " +
		"        «etaleSite», " +
		"        etale_rational_units(«separableField»), " +
		"        «pullback», " +
		"        S)"},
	// The action of such an automorphism on the first Čech cohomology of G at the curve, by transport.
	{Name: "transportOnFirst", Text: "λp:permutation(A). " +
		"λG:(prod(set(A), prod(set(A), set(A))) → module_ops(int, A)). " +
		"    site_first_cohomology_transport(int_ring, " +
		"        «etaleSite», " +
		"        «etaleSite», " +
		"        «etaleCovers», " +
		"        G, " +
		"        «pullback», " +
		"        «transport»(p), " +
		"        λU:prod(set(A), prod(set(A), set(A))). permutation_map(p), " +
		"        «geometricBase»)"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
