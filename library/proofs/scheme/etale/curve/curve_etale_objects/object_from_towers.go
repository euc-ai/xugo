// object_from_towers.go — an object of the étale site over any base made
// of towers over the base's charts: two towers that agree once the
// base's parameter is inverted.

package curve_etale_objects

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/etale_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/registry"
)

// ObjectFromTowers — over a base of two charts A₀ and A₁ glued at t, two
// towers B₀ over A₀ and B₁ over A₁ that become one ring B₀₁ when t is
// inverted in B₀ and 1/t in B₁ make an object (B₀, B₁, B₀₁) of the étale
// site. The triple is biaffine at t: inside B₀₁, which holds both towers
// and both t and 1/t, inverting t in B₀ or 1/t in B₁ is inverting it in
// the field.
var ObjectFromTowers = objectFromTowersThm{family.Add(registry.ProofEntry{
	Name: "ObjectFromTowers",
	Key:  "prop_82d73a639ed0c080",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀t:A. ∀A₀ A₁ B₀ B₁ B₀₁:set(A).",
		Hypotheses: []string{
			"t ∈ A₀",
			"F.inv(t) ∈ A₁",
			"t ≠ F.zero",
			"standard_etale_tower(F, A₀, B₀)",
			"standard_etale_tower(F, A₁, B₁)",
			"B₀₁ = ring_away(field_ring(F), B₀, t)",
			"B₀₁ = ring_away(field_ring(F), B₁, F.inv(t))",
		},
		Conclusion: "(B₀, B₁, B₀₁) ∈ curve_etale_category(F, t, A₀, A₁).objects",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		t *Expr[A],
		A0, A1, B0, B1, B01 *Expr[Set[A]],
		tIn, inverseIn, nonzero, firstTower, secondTower, firstIsAway, secondIsAway Fact,
	) {
		fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
		inverse := a.TermAs[A]("F.inv(t)")
		ring := field.RingOn.Read(F)
		subrings := a.Have(
			"the two towers are subrings holding the charts they stand over",
			"subring(field_ring(F), B₀) ∧ A₀ ⊆ B₀ ∧ subring(field_ring(F), B₁) ∧ A₁ ⊆ B₁",
			By(
				firstTower,
				secondTower,
				etale_algebra.StandardEtaleTowerSubring.Read(F).At(A0, B0),
				etale_algebra.StandardEtaleTowerSubring.Read(F).At(A1, B1)))
		placed := a.Have(
			"t lies in B₀ and its inverse in B₁, both rings inside the field",
			"t ∈ B₀ ∧ F.inv(t) ∈ B₁ ∧ B₀ ⊆ F.carrier ∧ B₁ ⊆ F.carrier",
			BySets(
				tIn,
				inverseIn,
				subrings,
				comm_ring.SubringSubset.At(fieldRing, B0),
				comm_ring.SubringSubset.At(fieldRing, B1)))
		tm := a.MemberOf[on.F](t, a.Have(
			"so t lies in the field",
			"t ∈ F.carrier",
			BySets(placed)))
		unit := a.Have(
			"t is a nonzero member of the field, a unit with inverse F.inv(t)",
			"t * F.inv(t) = F.one ∧ F.inv(t) * t = F.one",
			By(nonzero, field.MulRightInverseOn.Read(F).At(tm), field.MulLeftInverseOn.Read(F).At(tm)))
		firstAway := a.Conjuncts(
			GroupPremises(ring, subrings, placed, ring_away.RingAwaySubring.At(fieldRing, B0, t)),
			"B₀ lies in B₀ with t inverted",
			"which is a subring of the field",
			"and holds every inverse of t")
		secondAway := a.Conjuncts(
			GroupPremises(ring, subrings, placed, ring_away.RingAwaySubring.At(fieldRing, B1, inverse)),
			"B₁ lies in B₁ with 1/t inverted",
			"which is a subring of the field",
			"and holds every inverse of 1/t")
		inOverlap := a.Have(
			"so both towers lie in B₀₁, a subring of the field, and so do t and its inverse",
			"B₀ ⊆ B₀₁ ∧ B₁ ⊆ B₀₁ ∧ subring(field_ring(F), B₀₁) ∧ t ∈ B₀₁ ∧ F.inv(t) ∈ B₀₁",
			BySets(firstIsAway, secondIsAway, placed, firstAway[0], firstAway[1], secondAway[0], secondAway[1]))
		localizations := a.Have(
			"inside B₀₁, inverting t in B₀ or its inverse in B₁ gives B₀₁",
			"ring_away(restrict_ring(field_ring(F), B₀₁), B₀, t) = B₀₁ ∧ "+
				"ring_away(restrict_ring(field_ring(F), B₀₁), B₁, F.inv(t)) = B₀₁",
			By(
				Normalized,
				ring,
				firstIsAway,
				secondIsAway,
				inOverlap,
				unit,
				ring_away.RingAwayInSubring.At(fieldRing, B01, B0, t, inverse),
				ring_away.RingAwayInSubring.At(fieldRing, B01, B1, inverse, t)))
		biaffine := a.Have(
			"so the triple is biaffine at t inside B₀₁",
			"biaffine(restrict_ring(field_ring(F), B₀₁), B₀, B₁, t, F.inv(t))",
			By(
				localizations,
				inOverlap,
				unit,
				placed,
				subrings,
				comm_ring.SubringRingOn.Read(ring).At(B01),
				comm_ring.SubringRestrict.At(fieldRing, B0, B01),
				comm_ring.SubringRestrict.At(fieldRing, B1, B01),
				lattice_pair.BiaffineDef.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), B₀₁)"), B0, B1, t, inverse)))
		pair := a.Have(
			"a biaffine triple whose chart rings are towers over the base's charts is a chart pair",
			"etale_chart_pair(F, t, A₀, A₁, (B₀, B₁, B₀₁))",
			Simp(Fwd(EtaleChartPairDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			By(inOverlap, firstTower, secondTower, biaffine, comm_ring.SubringSubset.At(fieldRing, B01)))
		a.Show(
			"a chart pair is an object of the site",
			By(
				pair,
				EtaleCategoryObjectIff.At(
					a.TermAs[FieldOps[A]]("F"), t, A0, A1, a.TermAs[etaleChart]("(B₀, B₁, B₀₁)"))))
	}),
})}
