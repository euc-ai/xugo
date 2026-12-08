// object_over_chart.go — objects of the étale site that lie over the
// first chart alone: a tower over the first chart with the parameter
// inverted for its second ring and its overlap ring.

package curve_etale_basis

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/etale_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/registry"
)

// ObjectOverFirstChart — over a base of two charts A₀ and A₁ glued at t, a
// tower B₀ over the first chart with t inverted, B₀₁ = B₀[1/t], is an object
// (B₀, B₀₁, B₀₁) of the étale site when B₀₁ is a tower over the second chart,
// and its function field is the field of fractions of B₀₁. It is the object
// two towers make (ObjectFromTowers), B₀₁ serving as the second: B₀₁ with
// 1/t inverted is itself, 1/t being a unit there with inverse t.
var ObjectOverFirstChart = objectOverFirstChartThm{family.Add(registry.ProofEntry{
	Name: "ObjectOverFirstChart",
	Key:  "prop_8040b2e5c715bbd2",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀t:A. ∀A₀ A₁ B₀ B₀₁:set(A).",
		Hypotheses: []string{
			"t ∈ A₀",
			"F.inv(t) ∈ A₁",
			"t ≠ F.zero",
			"standard_etale_tower(F, A₀, B₀)",
			"standard_etale_tower(F, A₁, B₀₁)",
			"B₀₁ = ring_away(field_ring(F), B₀, t)",
		},
		Conclusion: "(B₀, B₀₁, B₀₁) ∈ curve_etale_category(F, t, A₀, A₁).objects ∧ " +
			"etale_chart_field(F, (B₀, B₀₁, B₀₁)) = field_adjoin(F, B₀₁, ∅)",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		t *Expr[A],
		A0, A1, B0, B01 *Expr[Set[A]],
		tIn, inverseIn, nonzero, firstTower, secondTower, overlapDef Fact,
	) {
		fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
		subrings := a.Have(
			"the two towers are subrings holding the charts they stand over",
			"subring(field_ring(F), B₀) ∧ A₀ ⊆ B₀ ∧ subring(field_ring(F), B₀₁) ∧ A₁ ⊆ B₀₁",
			By(
				firstTower,
				secondTower,
				etale_algebra.StandardEtaleTowerSubring.Read(F).At(A0, B0),
				etale_algebra.StandardEtaleTowerSubring.Read(F).At(A1, B01)))
		tm := a.MemberOf[on.F](t, a.Have(
			"t lies in B₀, so in the field",
			"t ∈ F.carrier",
			BySets(tIn, subrings, comm_ring.SubringSubset.At(fieldRing, B0))))
		units := a.Have(
			"t lies in B₀₁ = B₀[1/t], and so does 1/t, which lies in A₁",
			"t ∈ B₀₁ ∧ F.inv(t) ∈ B₀₁",
			BySets(
				field.RingOn.Read(F),
				overlapDef,
				tIn,
				inverseIn,
				subrings,
				ring_away.RingAwaySubring.At(fieldRing, B0, t)))
		itself := a.Have(
			"inverting 1/t, a unit of B₀₁ with inverse t, changes nothing",
			"B₀₁ = ring_away(field_ring(F), B₀₁, F.inv(t))",
			By(
				nonzero,
				subrings,
				units,
				field.MulLeftInverseOn.Read(F).At(tm),
				ring_away.AwayOfUnit.Read(F).At(B01, a.TermAs[A]("F.inv(t)"), t)))
		functions := a.Have(
			"its function field is the fractions of its overlap ring B₀₁",
			"etale_chart_field(F, (B₀, B₀₁, B₀₁)) = field_adjoin(F, B₀₁, ∅)",
			Simp(Fwd(curve_etale_objects.EtaleChartFieldDef), Fwd(pairs.Snd)),
			By(subrings, subring_localization.SubringLocalizationAtZero.Read(F).At(B01)))
		a.Show(
			"so it is the object the two towers make, B₀₁ serving as the second",
			By(
				tIn,
				inverseIn,
				nonzero,
				firstTower,
				secondTower,
				overlapDef,
				itself,
				functions,
				curve_etale_objects.ObjectFromTowers.Read(F).At(t, A0, A1, B0, B01, B01)))
	}),
})}
