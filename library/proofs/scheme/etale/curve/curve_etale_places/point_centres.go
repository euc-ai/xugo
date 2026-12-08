// point_centres.go — the ideal of a closed point of an object on a chart
// it lies on is the centre of a place to which the inclusion of the
// object's function field lifts.

package curve_etale_places

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/registry"
)

// ChartIdealPlace — a maximal ideal p of a chart ring R of an object is the centre of a place to which the inclusion of the object's function field lifts: a valuation ring of the ambient field holds R with no member of p a unit (ValuationRingDominates); the non-units of it in R are an ideal of R without one that holds p, so they are p; and it holds a chart of the base, held by R.
var ChartIdealPlace = chartIdealPlaceThm{family.Add(registry.ProofEntry{
	Name: "ChartIdealPlace",
	Key:  "prop_9f175659243586f1",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀W:prod(set(A), prod(set(A), set(A))). ∀R p:set(A).",
		Hypotheses: []string{
			"W ∈ «etaleSite».objects",
			"R = fst(W) ∨ R = fst(snd(W))",
			"maximal_ideal(restrict_ring(field_ring(«separableField»), R), p)",
		},
		Conclusion: "∃O:set(A). " +
			"    O ∈ «places» ∧ «embed» ∈ «placeLifts»(O, W) ∧ R ⊆ O ∧ p = R ∩ «nonUnits»(O)",
		Abbrev: Abbrev{
			// The inclusion of the function field of W in the ambient field, zero off it.
			{Name: "embed", Text: "normalize_on(etale_chart_field(«separableField», W), " +
				"    «separableField».zero, " +
				"    λa:A. a)"},
			// The non-units of a subring V of the ambient field.
			{Name: "nonUnits", Text: "λV:set(A). " +
				"    {x:A | x ∈ V ∧ ¬ring_unit(restrict_ring(field_ring(«separableField»), V), x)}"},
		},
	}, func(
		a *Argument,
		curveFact Fact,
		W *Expr[etaleChart],
		isObject Fact,
		R, p *Expr[Set[A]],
		onChart, maximal Fact,
	) {
		fieldRing := a.TermAs[RingOps[A]]("field_ring(«separableField»)")
		ringR := a.TermAs[RingOps[A]]("restrict_ring(field_ring(«separableField»), R)")
		ambient := a.Have(
			"the ambient field is a field",
			"field_on(«separableField»)",
			By(curve_etale_objects.SeparableFieldOn.Read(curveFact)))
		chart := a.Conjuncts(
			a.Have(
				"R is a subring of the ambient field holding one of the base's charts",
				"subring(field_ring(«separableField»), R) ∧ («geometricChart0» ⊆ R ∨ «geometricChart1» ⊆ R)",
				By(isObject, onChart, curve_etale_objects.PlaceChartRings.Read(curveFact).At(W))),
			"R is a subring",
			"holding one of the base's charts")
		subR := chart[0]
		ideal := a.Conjuncts(
			a.Unfolded(maximal, ring_ideal.MaximalIdealDef),
			"p is an ideal of R",
			"not holding one",
			"with no proper ideal of R above it")
		O, dominating := a.UnpackAs[Set[A]](
			GroupPremises(
				subR, ideal[0], ideal[1], valuation_ring.ValuationRingDominates.Read(ambient).At(R, p)),
			"O")
		place := a.Conjuncts(
			dominating,
			"O is a subring of the ambient field",
			"that holds R",
			"of a nonzero member of the field or its inverse one lies in O",
			"and no member of p is a unit of O")
		nonUnits := a.TermAs[Set[A]]("«nonUnits»(O)")
		nonUnitIdeal := a.Conjuncts(
			a.Unfolded(
				a.Have(
					"the non-units of O are a prime ideal of O",
					"prime_ideal(restrict_ring(field_ring(«separableField»), O), «nonUnits»(O))",
					By(place[0], place[2], Read(valuation_ring.ValuationNonUnitsPrime, ambient).At(O))),
				ring_ideal.PrimeIdealDef),
			"the non-units of O are an ideal of O",
			"not holding one",
			"holding a factor of each product they hold")
		inside := a.Have(
			"p lies among the non-units of O in R",
			"p ⊆ R ∩ «nonUnits»(O)",
			BySets(ideal[0], place[1], place[3], ring_ideal.IdealSubset.At(ringR, p)))
		centred := a.Have(
			"the non-units of O in R are an ideal of R without one that holds p, so they are p",
			"p = R ∩ «nonUnits»(O)",
			BySets(
				maximal,
				inside,
				nonUnitIdeal[1],
				subR,
				place[1],
				nonUnitIdeal[0],
				ring_ideal.IdealContraction.At(fieldRing, R, O, nonUnits),
				ring_ideal.MaximalIdealMaximal.At(ringR, p, a.TermAs[Set[A]]("R ∩ «nonUnits»(O)"))))
		isPlace := a.Have(
			"O is a valuation ring holding one of the base's charts, a place",
			"O ∈ «places»",
			BySets(
				a.Have(
					"O is a place",
					"etale_place(«separableField», «geometricChart0», «geometricChart1», O)",
					Unfold(curve_etale_objects.EtalePlaceDef),
					BySets(place[0], place[2], chart[1], place[1]))))
		a.Take(O)
		a.Show(
			"O is a place holding R, centred at p, with the inclusion as a lift",
			By(isPlace, place[1], centred, isObject, onChart, PlaceInclusionLift.Read(curveFact).At(W, O)))
	}),
})}
