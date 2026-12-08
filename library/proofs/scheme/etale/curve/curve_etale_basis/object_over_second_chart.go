// object_over_second_chart.go — an object of the étale site that lies over
// the second chart of the base alone, the mirror of ObjectOverFirstChart.

package curve_etale_basis

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/etale_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/etale/curve/curve_etale_objects"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// ObjectOverSecondChart — over a base of two charts A₀ and A₁ glued at t, a
// tower B₁ over the second chart with 1/t inverted, B₀₁ = B₁[1/t⁻¹], is an
// object (B₀₁, B₁, B₀₁) of the étale site when B₀₁ is a tower over the first
// chart, and its function field is the field of fractions of B₀₁. Read from
// the second chart, glued at 1/t, it is an object over the first chart
// (ObjectOverFirstChart); a biaffine triple read from its other chart is
// glued at t again (BiaffineFieldSwap), 1/(1/t) being t.
var ObjectOverSecondChart = objectOverSecondChartThm{family.Add(registry.ProofEntry{
	Name: "ObjectOverSecondChart",
	Key:  "prop_133c67083d1ce988",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀t:A. ∀A₀ A₁ B₁ B₀₁:set(A).",
		Hypotheses: []string{
			"t ∈ A₀",
			"F.inv(t) ∈ A₁",
			"t ≠ F.zero",
			"standard_etale_tower(F, A₁, B₁)",
			"standard_etale_tower(F, A₀, B₀₁)",
			"B₀₁ = ring_away(field_ring(F), B₁, F.inv(t))",
		},
		Conclusion: "(B₀₁, B₁, B₀₁) ∈ curve_etale_category(F, t, A₀, A₁).objects ∧ " +
			"etale_chart_field(F, (B₀₁, B₁, B₀₁)) = field_adjoin(F, B₀₁, ∅)",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		t *Expr[A],
		A0, A1, B1, B01 *Expr[Set[A]],
		tIn, inverseIn, nonzero, secondTower, firstTower, overlapDef Fact,
	) {
		ambient := a.TermAs[FieldOps[A]]("F")
		inverse := a.TermAs[A]("F.inv(t)")
		swapped := a.TermAs[etaleChart]("(B₁, B₀₁, B₀₁)")
		tm := a.MemberOf[on.F](t, a.Have(
			"t lies in F, as A₀ lies in the subring B₀₁",
			"t ∈ F.carrier",
			BySets(
				tIn,
				firstTower,
				etale_algebra.StandardEtaleTowerSubring.Read(F).At(A0, B01),
				comm_ring.SubringSubset.At(a.TermAs[RingOps[A]]("field_ring(F)"), B01))))
		inverted := a.Have(
			"1/t is nonzero and has inverse t",
			"F.inv(t) ≠ F.zero ∧ F.inv(F.inv(t)) = t",
			By(tm, nonzero, field.InvEqZeroOn.Read(F).At(tm), field.InvInvOn.Read(F).At(tm)))
		fromSecond := a.Have(
			"read from the second chart, glued at 1/t, the triple "+
				"(B₁, B₀₁, B₀₁) is an object over its first chart",
			"(B₁, B₀₁, B₀₁) ∈ curve_etale_category(F, F.inv(t), A₁, A₀).objects ∧ "+
				"etale_chart_field(F, (B₁, B₀₁, B₀₁)) = field_adjoin(F, B₀₁, ∅)",
			By(
				tIn,
				inverseIn,
				inverted,
				secondTower,
				firstTower,
				overlapDef,
				ObjectOverFirstChart.Read(F).At(inverse, A1, A0, B1, B01)))
		unfolded := a.Simplified(
			a.Have(
				"so it is a chart pair glued at 1/t, biaffine with B₀₁ in F",
				"etale_chart_pair(F, F.inv(t), A₁, A₀, (B₁, B₀₁, B₀₁))",
				By(fromSecond, curve_etale_objects.EtaleCategoryObjectIff.At(ambient, inverse, A1, A0, swapped))),
			Fwd(curve_etale_objects.EtaleChartPairDef),
			Fwd(pairs.Fst),
			Fwd(pairs.Snd))
		biaffine := a.Have(
			"read from the other chart it is biaffine at 1/(1/t) = t",
			"biaffine(restrict_ring(field_ring(F), B₀₁), B₀₁, B₁, t, F.inv(t))",
			By(
				Normalized,
				inverted,
				unfolded,
				smooth_curve.BiaffineFieldSwap.Read(F).At(B1, B01, B01, inverse)))
		object := a.Have(
			"a biaffine triple glued at t whose chart rings are towers is an object",
			"(B₀₁, B₁, B₀₁) ∈ curve_etale_category(F, t, A₀, A₁).objects",
			Simp(
				Fwd(curve_etale_objects.EtaleCategoryObjectIff),
				Fwd(curve_etale_objects.EtaleChartPairDef),
				Fwd(pairs.Fst),
				Fwd(pairs.Snd)),
			By(unfolded, biaffine, secondTower, firstTower))
		functions := a.Have(
			"its function field is the fractions of its overlap ring B₀₁",
			"etale_chart_field(F, (B₀₁, B₁, B₀₁)) = field_adjoin(F, B₀₁, ∅)",
			Simp(Fwd(curve_etale_objects.EtaleChartFieldDef), Fwd(pairs.Snd)),
			By(
				firstTower,
				etale_algebra.StandardEtaleTowerSubring.Read(F).At(A0, B01),
				subring_localization.SubringLocalizationAtZero.Read(F).At(B01)))
		a.Show(
			"the triple is an object with that function field",
			By(object, functions))
	}),
})}
