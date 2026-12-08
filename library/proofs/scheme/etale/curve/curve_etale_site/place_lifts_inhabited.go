// place_lifts_inhabited.go — every place has a lift: the inclusion of the
// geometric function field is a lift to the base.

package curve_etale_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_places"
	"github.com/euc-ai/xugo/library/registry"
)

// PlaceLiftsInhabited — every place has a lift: the inclusion of the geometric function field is a lift to the base, a place holding one of the base's charts.
var PlaceLiftsInhabited = placeLiftsInhabitedThm{family.Add(registry.ProofEntry{
	Name: "PlaceLiftsInhabited",
	Key:  "prop_681b8bd1f6074388",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀O:set(A).",
		Hypotheses: []string{
			"O ∈ «places»",
		},
		Conclusion: "∃U:prod(set(A), prod(set(A), set(A))). ∃x:(A → A). " +
			"    U ∈ «etaleSite».objects ∧ x ∈ «placeLifts»(O, U)",
	}, func(
		a *Argument,
		x Fact,
		O *Expr[Set[A]],
		isPlace Fact,
	) {
		base := a.TermAs[etaleChart]("«geometricBase»")
		isObject := a.Have(
			"the geometric curve is an object of its site",
			"«geometricBase» ∈ «etaleSite».objects",
			By(CurveEtaleSite.Read(x)))
		place := a.Have(
			"a place is a valuation ring",
			"etale_place(«separableField», «geometricChart0», «geometricChart1», O)",
			BySets(isPlace))
		holds := a.Have(
			"a place holds one of the base's charts",
			"fst(«geometricBase») ⊆ O ∨ fst(snd(«geometricBase»)) ⊆ O",
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(a.Unfolded(place, curve_etale_objects.EtalePlaceDef)))
		lift := a.Have(
			"the inclusion of the geometric function field is a lift of the place to the base",
			"normalize_on(etale_chart_field(«separableField», «geometricBase»), "+
				"    «separableField».zero, "+
				"    λa:A. a) ∈ "+
				"«placeLifts»(O, «geometricBase»)",
			By(isObject, holds, curve_etale_places.PlaceInclusionLift.Read(x).At(base, O)))
		a.Take(base)
		a.Take(a.TermAs[Fun[A, A]](
			"normalize_on(etale_chart_field(«separableField», «geometricBase»), " +
				"    «separableField».zero, " +
				"    λa:A. a)"))
		a.Show(
			"the base with its inclusion",
			By(isObject, lift))
	}),
})}
