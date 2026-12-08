// The image of a closed point along a morphism keeps the ideals the point
// cuts out in the base's charts.

package curve_etale_objects

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/registry"
)

type etalePoint = Prod[Set[A], Set[A]]

// EtalePointImageBase — The image of a pair of ideals along a morphism cuts out, in the base's two charts, the ideals the pair cuts out.
var EtalePointImageBase = etalePointImageBaseThm{family.Add(registry.ProofEntry{
	Name: "EtalePointImageBase",
	Key:  "prop_b419a8ab81dafd2a",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). " +
			"∀t:A. " +
			"∀X Y:set(A). " +
			"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"∀x:prod(set(A), set(A)).",
		Hypotheses: []string{"f ∈ curve_etale_category(F, t, X, Y).morphisms"},
		Conclusion: "fst(etale_point_image(f, x)) ∩ X = fst(x) ∩ X ∧ " +
			"snd(etale_point_image(f, x)) ∩ Y = snd(x) ∩ Y",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		t *Expr[A],
		X, Y *Expr[Set[A]],
		f *Expr[etaleArrow],
		x *Expr[etalePoint],
		arrow Fact,
	) {
		ambient := a.TermAs[FieldOps[A]]("F")
		source := a.TermAs[etaleChart]("f.source")
		target := a.TermAs[etaleChart]("f.target")
		fn := a.TermAs[Fun[A, A]]("f.map")
		data := a.Have(
			"the target of f is a chart pair and its map an embedding",
			"etale_chart_pair(F, t, X, Y, f.target) ∧ "+
				"etale_chart_embedding(F, X, Y, f.source, f.target, f.map)",
			By(arrow, EtaleSiteArrowIff.At(ambient, t, X, Y, f)))
		fixed := a.Have(
			"the chart rings of the target hold the base's charts, which the map of f fixes",
			"X ⊆ fst(f.target) ∧ Y ⊆ fst(snd(f.target)) ∧ (∀u:A. u ∈ X ∪ Y ⇒ f.map(u) = u)",
			By(
				F,
				data,
				EtaleChartPairRings.At(ambient, t, X, Y, target),
				EtaleChartEmbeddingDef.At(ambient, X, Y, source, target, fn)))
		a.Show(
			"an element of a base chart lies in the image ideal exactly when it lies in the ideal",
			Simp(Fwd(EtalePointImageDef), Fwd(pairs.Fst), Fwd(pairs.Snd)),
			BySets(fixed))
	}),
})}
