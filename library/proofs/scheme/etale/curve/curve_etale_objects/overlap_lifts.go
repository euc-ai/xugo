// Morphisms of the étale site of the geometric curve read through the lifts
// of the generic point: the map of a morphism is a lift of its target, and
// the function field of an object lies in every subfield that holds its
// first chart ring.

package curve_etale_objects

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_away"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/subring_localization"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// EtaleArrowLift — the map of functions of a morphism of the étale site is a lift of the generic point to its target: an embedding of the target's function field in the ambient field that fixes the base's charts.
var EtaleArrowLift = etaleArrowLiftThm{family.Add(registry.ProofEntry{
	Name: "EtaleArrowLift",
	Key:  "prop_7d8d6037f764b8f3",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). " +
			"∀t:A. " +
			"∀X Y:set(A). " +
			"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
		Hypotheses: []string{"f ∈ curve_etale_category(F, t, X, Y).morphisms"},
		Conclusion: "f.map ∈ etale_place_lifts(F, X, Y, F.carrier, f.target)",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		t *Expr[A],
		X, Y *Expr[Set[A]],
		f *Expr[etaleArrow],
		arrow Fact,
	) {
		site := a.TermAs[FieldOps[A]]("F")
		source := a.TermAs[etaleChart]("f.source")
		embedding := a.Conjuncts(
			a.Unfolded(
				a.Have(
					"the source of a morphism is a chart pair and its map an embedding of function fields",
					"etale_chart_pair(F, t, X, Y, f.source) ∧ "+
						"etale_chart_embedding(F, X, Y, f.source, f.target, f.map)",
					By(arrow, EtaleSiteArrowIff.At(site, t, X, Y, f))),
				EtaleChartEmbeddingDef),
			"the source is a chart pair",
			"the map is zero off the function field of the target",
			"it is a ring homomorphism between the function fields",
			"it fixes the base's charts",
			"it maps the first chart ring of the target into that of the source",
			"and the second into the second")
		rings := a.Have(
			"the function field and the first chart ring of the source lie in the field",
			"etale_chart_field(F, f.source) ⊆ F.carrier ∧ fst(f.source) ⊆ F.carrier",
			By(F, embedding[0], EtaleChartPairRings.At(site, t, X, Y, source)))
		widened := a.Have(
			"so the map is a ring homomorphism into the field",
			"ring_homomorphism(restrict_ring(field_ring(F), etale_chart_field(F, f.target)), "+
				"    field_ring(F), "+
				"    f.map)",
			By(
				embedding[2],
				rings,
				field.RingOn.Read(F),
				ring_homomorphism.RingHomExtendTarget.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), etale_chart_field(F, f.target))"),
					a.TermAs[RingOps[A]]("field_ring(F)"),
					a.TermAs[Fun[A, A]]("f.map"),
					a.TermAs[Set[A]]("etale_chart_field(F, f.source)"))))
		a.Show(
			"a homomorphism of the target's function field into the field, zero off it, that fixes the charts",
			Simp(Fwd(EtalePlaceLiftsDef)),
			BySets(embedding[1], embedding[3], embedding[4], widened, rings))
	}),
})}

// EtaleChartFieldLeast — the function field of an object of the étale site lies in every subfield of the ambient field that holds its first chart ring: the overlap ring is that chart ring with t inverted, and the function field its fractions.
var EtaleChartFieldLeast = etaleChartFieldLeastThm{family.Add(registry.ProofEntry{
	Name: "EtaleChartFieldLeast",
	Key:  "prop_7f8f5fb4406c7806",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀U:prod(set(A), prod(set(A), set(A))). ∀E:set(A).",
		Hypotheses: []string{
			"U ∈ «etaleSite».objects",
			"subfield(«separableField», E)",
			"fst(U) ⊆ E",
		},
		Conclusion: "etale_chart_field(«separableField», U) ⊆ E",
	}, func(
		a *Argument,
		x Fact,
		U *Expr[etaleChart],
		E *Expr[Set[A]],
		object, subfield, holds Fact,
	) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, t := curveX.Ambient, curveX.Coordinate
		site := a.TermAs[FieldOps[A]]("«separableField»")
		first := a.TermAs[Set[A]]("fst(U)")
		rings := a.Have(
			"the ambient field is a field, the overlap ring of U is "+
				"its first chart ring with t inverted, and t is a unit",
			"field_on(«separableField») ∧ "+
				"snd(snd(U)) = ring_away(field_ring(«separableField»), fst(U), X.coordinate) ∧ "+
				"X.coordinate ∈ fst(U) ∧ "+
				"X.coordinate * X.ambient.inv(X.coordinate) = X.ambient.one",
			By(M, object, PlaceChartRings.Read(x).At(U)))
		unit := a.Have(
			"t lies in E, inside the ambient field, and is not zero, being a unit",
			"X.coordinate ∈ E ∧ "+
				"E ⊆ «separableField».carrier ∧ "+
				"X.coordinate ∈ «separableField».carrier ∧ "+
				"X.coordinate ≠ X.ambient.zero",
			BySets(
				rings,
				holds,
				subfield,
				field.SubfieldSubset.At(site, E),
				a.Have(
					"a unit is not zero",
					"X.coordinate ≠ X.ambient.zero",
					ByArith(M, rings))))
		overlap := a.Have(
			"so the overlap ring of U lies in E, which holds t and its inverse",
			"snd(snd(U)) ⊆ E",
			By(
				rings,
				unit,
				subfield,
				holds,
				field.SubfieldSubring.At(site, E),
				field.SubfieldInv.At(site, E, t),
				ring_away.RingAwayLeast.At(site, first, E, t)))
		a.Show(
			"and so do the fractions of the overlap ring, quotients in the subfield E",
			BySets(a.Have(
				"each fraction of the overlap ring lies in E",
				"∀x:A. x ∈ etale_chart_field(«separableField», U) ⇒ x ∈ E",
				Derive(func(b *Argument) {
					b.FixAs[A]("x")
					member := b.Assume()
					opened := b.Conjuncts(
						b.Unfolded(b.Unfolded(member, EtaleChartFieldDef), subring_localization.SubringLocalizationDef),
						"x lies in the ambient field",
						"x is a fraction of the overlap ring")
					num, den, fraction := b.Unpack2As[A, A](opened[1], "a", "b")
					parts := b.Have(
						"numerator and denominator lie in E, inside the ambient field, the denominator not zero",
						"a ∈ E ∧ b ∈ E ∧ a ∈ «separableField».carrier ∧ b ∈ «separableField».carrier ∧ b ≠ X.ambient.zero",
						BySets(fraction, overlap, unit))
					quotient := b.Have(
						"x is the numerator times the inverse of the denominator",
						"x = a * X.ambient.inv(b)",
						ByArith(rings, opened[0], parts, fraction))
					b.Show(
						"a product of members of the subfield E",
						By(
							quotient,
							parts,
							subfield,
							field.SubfieldInv.At(site, E, den),
							field.SubfieldMul.At(site, E, num, b.TermAs[A]("X.ambient.inv(b)"))))
				}))))
	}),
})}
