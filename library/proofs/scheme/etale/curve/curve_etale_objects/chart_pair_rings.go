// chart_pair_rings.go — the rings of an object of the étale site over a
// base: subrings of the field holding the base's charts, the chart rings
// inside the overlap ring, the overlap ring inside the function field,
// and the overlap ring each chart ring with t, or its inverse, inverted.

package curve_etale_objects

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/etale_algebra"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	"github.com/euc-ai/xugo/library/registry"
)

// EtaleChartPairRings — The rings of a chart pair over a base: the chart rings hold the base's charts; the three rings are subrings of the field, inside it; the chart rings lie in the overlap ring, which lies in the function field of the pair, and that in the field; and the overlap ring is each chart ring with t, or its inverse, inverted. The towers give the chart rings; the biaffine datum gives the gluing inside the overlap ring, read in the field because the overlap ring is a subring that holds t and its inverse; and a subring's members are fractions over one.
var EtaleChartPairRings = etaleChartPairRingsThm{family.Add(registry.ProofEntry{
	Name: "EtaleChartPairRings",
	Key:  "prop_6734e7c6fd17e545",
	Build: family.Theorem(Statement{
		Binders:    "∀F:field_on(A). ∀t:A. ∀A₀ A₁:set(A). ∀U:prod(set(A), prod(set(A), set(A))).",
		Hypotheses: []string{"etale_chart_pair(F, t, A₀, A₁, U)"},
		Conclusion: "A₀ ⊆ fst(U) ∧ " +
			"A₁ ⊆ fst(snd(U)) ∧ " +
			"subring(field_ring(F), fst(U)) ∧ " +
			"subring(field_ring(F), fst(snd(U))) ∧ " +
			"subring(field_ring(F), snd(snd(U))) ∧ " +
			"fst(U) ⊆ F.carrier ∧ " +
			"fst(snd(U)) ⊆ F.carrier ∧ " +
			"snd(snd(U)) ⊆ F.carrier ∧ " +
			"fst(U) ⊆ snd(snd(U)) ∧ " +
			"fst(snd(U)) ⊆ snd(snd(U)) ∧ " +
			"snd(snd(U)) ⊆ etale_chart_field(F, U) ∧ " +
			"fst(U) ∪ fst(snd(U)) ⊆ etale_chart_field(F, U) ∧ " +
			"etale_chart_field(F, U) ⊆ F.carrier ∧ " +
			"snd(snd(U)) = ring_away(field_ring(F), fst(U), t) ∧ " +
			"snd(snd(U)) = ring_away(field_ring(F), fst(snd(U)), F.inv(t))",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		t *Expr[A],
		A0, A1 *Expr[Set[A]],
		U *Expr[etaleChart],
		pair Fact,
	) {
		ringF := a.TermAs[RingOps[A]]("field_ring(F)")
		overlapRing := a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), snd(snd(U)))")
		first := a.TermAs[Set[A]]("fst(U)")
		second := a.TermAs[Set[A]]("fst(snd(U))")
		overlap := a.TermAs[Set[A]]("snd(snd(U))")
		inverse := a.TermAs[A]("F.inv(t)")
		parts := a.Conjuncts(
			a.Unfolded(pair, EtaleChartPairDef),
			"the overlap ring lies in the field",
			"the triple is biaffine at t",
			"the first ring is a tower over the base's first chart",
			"the second ring is a tower over the base's second chart")
		glue := a.Conjuncts(
			a.Unfolded(parts[1], lattice_pair.BiaffineDef),
			"the overlap ring is a commutative ring",
			"the first ring is a subring of the overlap ring",
			"the second ring is a subring of the overlap ring",
			"t lies in the first ring",
			"the inverse of t lies in the second ring",
			"t times its inverse is one",
			"the overlap ring is the first ring with t inverted",
			"the overlap ring is the second ring with the inverse of t inverted")
		towers := a.Have(
			"each chart ring is a subring of the field that holds the base's chart",
			"A₀ ⊆ fst(U) ∧ "+
				"A₁ ⊆ fst(snd(U)) ∧ "+
				"subring(field_ring(F), fst(U)) ∧ "+
				"subring(field_ring(F), fst(snd(U)))",
			By(
				parts[2],
				parts[3],
				etale_algebra.StandardEtaleTowerSubring.Read(F).At(A0, first),
				etale_algebra.StandardEtaleTowerSubring.Read(F).At(A1, second)))
		ring := a.Have(
			"the ring of the field is a commutative ring",
			"comm_ring_on(field_ring(F))",
			By(field.RingOn.Read(F)))
		overlapSubring := a.Have(
			"the overlap ring is a subring of the field",
			"subring(field_ring(F), snd(snd(U)))",
			By(parts[0], glue[0], comm_ring.SubringRingOn.Read(ring).At(overlap)))
		charts := a.Have(
			"the chart rings lie in the overlap ring",
			"fst(U) ⊆ snd(snd(U)) ∧ fst(snd(U)) ⊆ snd(snd(U))",
			By(
				glue[1],
				glue[2],
				comm_ring.SubringSubset.At(overlapRing, first),
				comm_ring.SubringSubset.At(overlapRing, second)))
		units := a.Have(
			"t and its inverse lie in the overlap ring",
			"t ∈ snd(snd(U)) ∧ F.inv(t) ∈ snd(snd(U))",
			BySets(glue[3], glue[4], charts))
		swapped := a.Have(
			"the inverse of t times t is one, the overlap ring being commutative",
			"F.inv(t) * t = F.one",
			ByArith(glue[0], units, glue[5]))
		firstAway := a.Have(
			"read in the field, the overlap ring is the first ring with t inverted",
			"snd(snd(U)) = ring_away(field_ring(F), fst(U), t)",
			By(
				glue[6],
				glue[5],
				ring,
				overlapSubring,
				charts,
				units,
				ring_away.RingAwayInSubring.At(ringF, overlap, first, t, inverse)))
		secondAway := a.Have(
			"and the second ring with the inverse of t inverted",
			"snd(snd(U)) = ring_away(field_ring(F), fst(snd(U)), F.inv(t))",
			By(
				glue[7],
				swapped,
				ring,
				overlapSubring,
				charts,
				units,
				ring_away.RingAwayInSubring.At(ringF, overlap, second, inverse, t)))
		fractions := a.Have(
			"the overlap ring, a subring of the field, lies in its field of fractions",
			"snd(snd(U)) ⊆ etale_chart_field(F, U)",
			By(overlapSubring, OverlapInFunctionField.Read(F).At(U)))
		inField := a.Have(
			"the fractions of the overlap ring are taken in the field",
			"etale_chart_field(F, U) ⊆ F.carrier",
			Simp(Fwd(EtaleChartFieldDef), Fwd(subring_localization.SubringLocalizationDef)),
			BySets())
		a.Show(
			"the chart rings lie in the field and in the function field through the overlap ring",
			BySets(towers, overlapSubring, parts[0], charts, fractions, inField, firstAway, secondAway))
	}),
})}
