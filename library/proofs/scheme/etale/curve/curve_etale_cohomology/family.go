// family.go — the curve_etale_cohomology family manifest: the registry
// handle every member registers into, the chapter's abbreviation table,
// and the family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY_CNF=curve_etale_cohomology.<Name> go test -run TestRecordFamilyCNF ./library/integrity/gates/
//	XUGO_FAMILY_CNF_GC=scheme/etale/curve/curve_etale_cohomology go test -run TestRecordFamilyCNF ./library/integrity/gates/

package curve_etale_cohomology

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_tate_module"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_first_cohomology"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_sheaves"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed curve_etale_cohomology.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// curve_etale_cohomology/curve_etale_cohomology.cnf.pb from the name's
// basename, and the registered entry prefix is
// `curve_etale_cohomology.<Member>`.
//
// The statements read under curve_etale_site's table, for the site of the
// geometric curve, curve_tate_module's, for the classes of degree zero,
// the Kummer classes and the Tate module, and the tables of the curve
// families below it: the curve is bound once as X. The table adds the
// cohomology of a sheaf of functions at the curve in every degree, the
// Frobenius on it, and its ℓ-adic limits; an entry that depends on a
// sheaf, a level or an automorphism is a function of it.
var family = registry.NewFamily(
	"scheme/etale/curve/curve_etale_cohomology", familyCNF).WithOuterAbbrev(
	curve_etale_site.ChapterAbbrev,
	curve_tate_module.ChapterAbbrev,
	curve_etale_sheaves.ChapterAbbrev,
	curve_etale_first_cohomology.ChapterAbbrev).WithAbbrev(Abbrev{
	// The complex of sections over U of the Godement resolution of G along the geometric points.
	{Name: "godement", Text: "λG:(prod(set(A), prod(set(A), set(A))) → module_ops(int, A)). " +
		"λU:prod(set(A), prod(set(A), set(A))). " +
		"    godement_complex(int_ring, " +
		"        «etaleSite», " +
		"        «places», " +
		"        «placeLifts», " +
		"        «liftImage», " +
		"        G, " +
		"        «pullback», " +
		"        U)"},
	// The cohomology of G in degree n over an object U, and at the curve, the terminal object.
	{Name: "cohomologyAt", Text: "λG:(prod(set(A), prod(set(A), set(A))) → module_ops(int, A)). " +
		"λU:prod(set(A), prod(set(A), set(A))). " +
		"λn:num. " +
		"    sheaf_cohomology(int_ring, " +
		"        «etaleSite», " +
		"        «places», " +
		"        «placeLifts», " +
		"        «liftImage», " +
		"        G, " +
		"        «pullback», " +
		"        U, " +
		"        n)"},
	{Name: "cohomology", Text: "λG:(prod(set(A), prod(set(A), set(A))) → module_ops(int, A)). " +
		"λn:num. " +
		"    «cohomologyAt»(G, «geometricBase», n)"},
	// The cohomology in degree d of the l^j-th roots of unity, and the map the l-th power induces on it
	// from level j + 1 to level j.
	{Name: "godementLevel", Text: "λl:num. λd:num. λj:num. «cohomology»(«roots»(l, j), d)"},
	{Name: "godementStep", Text: "λl:num. λd:num. λj:num. " +
		"    cohomology_map(«godement»(«roots»(l, j), «geometricBase»), " +
		"        λm:num. " +
		"            godement_complex_map(int_ring, " +
		"                «etaleSite», " +
		"                «places», " +
		"                «placeLifts», " +
		"                «liftImage», " +
		"                «roots»(l, j), " +
		"                «pullback», " +
		"                «geometricBase», " +
		"                «powerMap»(l)), " +
		"        d)"},
	// The comparison of the first Godement and Čech cohomology of G at the curve, and the comparisons
	// level by level on sequences of classes of the l^j-th roots of unity.
	{Name: "comparison", Text: "λG:(prod(set(A), prod(set(A), set(A))) → module_ops(int, A)). " +
		"    sheaf_cech_comparison(int_ring, " +
		"        «etaleSite», " +
		"        «etaleCovers», " +
		"        «places», " +
		"        «placeLifts», " +
		"        «liftImage», " +
		"        G, " +
		"        «pullback», " +
		"        «geometricBase»)"},
	{Name: "comparisons", Text: "λl:num. " +
		"λs:(num → " +
		"        set(num → " +
		"            set(prod(num, num → prod(set(A), A → A)) → " +
		"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))). " +
		"λj:num. " +
		"    «comparison»(«roots»(l, j), s(j))"},
	// The class in degree zero of the Godement cochain a section of G over the curve augments to.
	{Name: "sectionClass", Text: "λG:(prod(set(A), prod(set(A), set(A))) → module_ops(int, A)). " +
		"    coset_map(«godement»(G, «geometricBase»).add, " +
		"        coboundaries(«godement»(G, «geometricBase»), 0)) ∘ " +
		"    (λs:A. λm:num. " +
		"        COND(m = 0, " +
		"            godement_unit(int_ring, " +
		"                «etaleSite», " +
		"                «places», " +
		"                «placeLifts», " +
		"                «liftImage», " +
		"                G, " +
		"                «pullback», " +
		"                «geometricBase», " +
		"                s), " +
		"            godement_module(int_ring, " +
		"                «etaleSite», " +
		"                «places», " +
		"                «placeLifts», " +
		"                «liftImage», " +
		"                G, " +
		"                «pullback», " +
		"                m, " +
		"                «geometricBase»).zero))"},
	// The cohomology of the units at the curve in degree n.
	{Name: "unitsCohomology", Text: "λn:num. «cohomology»(etale_units(«separableField»), n)"},
	// The maps of Godement complexes at the curve the Kummer sequence of level n induces, and its
	// connecting map from the first cohomology of the units to the second of the roots of unity.
	{Name: "kummerInclusion", Text: "λd:num. " +
		"    godement_complex_map(int_ring, " +
		"        «etaleSite», " +
		"        «places», " +
		"        «placeLifts», " +
		"        «liftImage», " +
		"        etale_units(«separableField»), " +
		"        «pullback», " +
		"        «geometricBase», " +
		"        λU:prod(set(A), prod(set(A), set(A))). λu:A. u)"},
	{Name: "kummerPower", Text: "λn:num. λd:num. " +
		"    godement_complex_map(int_ring, " +
		"        «etaleSite», " +
		"        «places», " +
		"        «placeLifts», " +
		"        «liftImage», " +
		"        etale_units(«separableField»), " +
		"        «pullback», " +
		"        «geometricBase», " +
		"        «powerMap»(n))"},
	{Name: "connecting", Text: "λn:num. " +
		"    coconnecting_hom(«godement»(etale_roots_of_unity(«separableField», n), «geometricBase»), " +
		"        «godement»(etale_units(«separableField»), «geometricBase»), " +
		"        «kummerInclusion», " +
		"        «kummerPower»(n), " +
		"        1)"},
	// Its action on the Godement complex of G at the curve, degree by degree, and on the cohomology
	// of G in degree n.
	{Name: "cochainTransport", Text: "λp:permutation(A). " +
		"λG:(prod(set(A), prod(set(A), set(A))) → module_ops(int, A)). " +
		"λm:num. " +
		"    godement_complex_transport(int_ring, " +
		"        «etaleSite», " +
		"        «places», " +
		"        «placeLifts», " +
		"        «liftImage», " +
		"        G, " +
		"        «pullback», " +
		"        «places», " +
		"        «placeLifts», " +
		"        «transport»(p), " +
		"        λU:prod(set(A), prod(set(A), set(A))). permutation_map(p), " +
		"        λV:set(A). image(permutation_map(p), V), " +
		"        λV:set(A). λW:prod(set(A), prod(set(A), set(A))). λι:(A → A). " +
		"            permutation_map(p) ∘ ι ∘ permutation_map(permutation_inverse(p)), " +
		"        «geometricBase»)"},
	{Name: "transportOnCohomology", Text: "λp:permutation(A). " +
		"λG:(prod(set(A), prod(set(A), set(A))) → module_ops(int, A)). " +
		"λn:num. " +
		"    cohomology_map(«godement»(G, «geometricBase»), «cochainTransport»(p, G), n)"},
	// The inverse limit over j of the cohomology in degree n of the l^j-th roots of unity, and the automorphism on it.
	{Name: "adicCohomology", Text: "λl:num. λn:num. " +
		"    adic_limit_module(«godementLevel»(l, n), «godementStep»(l, n))"},
	{Name: "frobeniusOnAdicCohomology", Text: "λp:permutation(A). " +
		"λl:num. " +
		"λn:num. " +
		"λs:(num → " +
		"        set(num → " +
		"            set(prod(num, num → prod(set(A), A → A)) → " +
		"                prod(prod(set(A), prod(set(A), set(A))), prod(A → A, A))))). " +
		"λj:num. " +
		"    «transportOnCohomology»(p, «roots»(l, j), n, s(j))"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
