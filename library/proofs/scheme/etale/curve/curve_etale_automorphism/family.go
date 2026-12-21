// family.go — the curve_etale_automorphism family manifest: the registry handle
// every member registers into, the chapter's abbreviation table, and the
// family's ONE shared recorded CNF cache.
//
//	XUGO_RECORD_FAMILY=curve_etale_automorphism.<Name> go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/
//	XUGO_FAMILY_GC=scheme/etale/curve/curve_etale_automorphism go test -count=1 -v -run '^TestRecordFamily$' ./library/integrity/gates/

package curve_etale_automorphism

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_places"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_site"
	"github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed curve_etale_automorphism.cnf.pb
var familyCNF []byte

// family is the family handle. The recorder derives
// curve_etale_automorphism/curve_etale_automorphism.cnf.pb from the
// name's basename, and the registered entry prefix is
// `curve_etale_automorphism.<Member>`.
//
// The statements read under curve_etale_site's table, for the étale site
// of the geometric curve: the curve is bound once as X. The table adds
// the covering families over a general base and the map of the inverse of
// a permutation.
var family = registry.NewFamily(
	"scheme/etale/curve/curve_etale_automorphism", familyCNF).WithOuterAbbrev(
	geometric_curve.ChapterAbbrev,
	curve_etale_objects.ChapterAbbrev,
	curve_etale_places.ChapterAbbrev,
	curve_etale_site.ChapterAbbrev).WithAbbrev(Abbrev{
	// Over a general base, a field F with two charts A₀ and A₁ glued at t: the covering families of
	// its étale site.
	{Name: "covers", Text: "curve_etale_coverage(F, t, A₀, A₁)"},
	// The map of the inverse of a permutation p of the field.
	{Name: "τ", Text: "permutation_map(permutation_inverse(p))"},
	// An automorphism of the separable closure of the geometric function field that maps each
	// geometric chart onto itself.
	{Name: "chartAutomorphism", Text: "λp:permutation(A). " +
		"    p ∈ field_automorphisms(X.ambient, ∅, separable_closure(X.ambient, «geometricField»)) ∧ " +
		"    image(permutation_map(p), «geometricChart0») = «geometricChart0» ∧ " +
		"    image(permutation_map(p), «geometricChart1») = «geometricChart1»"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
