// family.go — the curve_etale_first_cohomology family manifest: the registry
// handle every member registers into, the chapter's abbreviation table,
// and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY_CNF=curve_etale_first_cohomology.<Name> go test -run TestRecordFamilyCNF ./library/integrity/gates/
//	XUGO_FAMILY_CNF_GC=scheme/etale/curve/curve_etale_first_cohomology go test -run TestRecordFamilyCNF ./library/integrity/gates/

package curve_etale_first_cohomology

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_tate_module"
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
// geometric curve, curve_tate_module's, for the classes of degree zero,
// the Kummer classes and the Tate module, and curve_etale_sheaves': the
// curve is bound once as X. The table adds the first Čech cohomology of a
// sheaf of functions at the curve, the Frobenius on it, and its ℓ-adic
// limit; an entry that depends on a sheaf, a level or an automorphism is
// a function of it.
var family = registry.NewFamily(
	"scheme/etale/curve/curve_etale_first_cohomology", familyCNF).WithOuterAbbrev(
	curve_etale_site.ChapterAbbrev,
	curve_tate_module.ChapterAbbrev,
	curve_etale_sheaves.ChapterAbbrev).WithAbbrev(Abbrev{
	// The first Čech cohomology of a sheaf of functions G over an object U.
	{Name: "firstCohomology", Text: "λG:(prod(set(A), prod(set(A), set(A))) → module_ops(int, A)). " +
		"λU:prod(set(A), prod(set(A), set(A))). " +
		"    site_first_cohomology(int_ring, «etaleSite», «etaleCovers», G, «pullback», U)"},
	// The sheaf of the l^j-th roots of unity.
	{Name: "roots", Text: "λl:num. λj:num. etale_roots_of_unity(«separableField», l ^ j)"},
	// The first Čech cohomology of the l^j-th roots of unity, and the map the l-th power induces on it.
	{Name: "cechLevel", Text: "λl:num. λj:num. «firstCohomology»(«roots»(l, j), «geometricBase»)"},
	{Name: "cechStep", Text: "λl:num. λj:num. " +
		"    site_first_cohomology_map(int_ring, " +
		"        «etaleSite», " +
		"        «etaleCovers», " +
		"        «roots»(l, j), " +
		"        «pullback», " +
		"        «geometricBase», " +
		"        «powerMap»(l))"},
	// The first Čech cohomology of the units at the curve.
	{Name: "unitsFirst", Text: "«firstCohomology»(etale_units(«separableField»), «geometricBase»)"},
	// The maps the inclusion of the roots of unity in the units and the l-th power of the units induce
	// on the first Čech cohomology of the units.
	{Name: "inclusionOnFirst", Text: "site_first_cohomology_map(int_ring, " +
		"    «etaleSite», " +
		"    «etaleCovers», " +
		"    etale_units(«separableField»), " +
		"    «pullback», " +
		"    «geometricBase», " +
		"    λU:prod(set(A), prod(set(A), set(A))). λu:A. u)"},
	{Name: "powerOnFirst", Text: "λl:num. " +
		"    site_first_cohomology_map(int_ring, " +
		"        «etaleSite», " +
		"        «etaleCovers», " +
		"        etale_units(«separableField»), " +
		"        «pullback», " +
		"        «geometricBase», " +
		"        «powerMap»(l))"},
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
	// The inverse limit over j of the first Čech cohomology of the l^j-th roots of unity, and the automorphism on it.
	{Name: "adicFirst", Text: "λl:num. adic_limit_module(«cechLevel»(l), «cechStep»(l))"},
	{Name: "transportOnAdicFirst", Text: "λp:permutation(A). " +
		"λl:num. " +
		"λs:(num → " +
		"        set(prod(set(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A)), " +
		"                prod(num, " +
		"                    num → " +
		"                    prod(morphism_triple(prod(set(A), prod(set(A), set(A))), A → A), " +
		"                        morphism_triple(prod(set(A), prod(set(A), set(A))), A → A))) → " +
		"                A))). " +
		"λj:num. " +
		"    «transportOnFirst»(p, «roots»(l, j), s(j))"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
