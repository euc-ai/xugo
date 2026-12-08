// The image of a closed point is functorial: the image along a composite is
// the image of the image, and the image along an identity is the point.

package curve_etale_objects

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// EtalePointImageCompose — The image of a pair of ideals along a composite of morphisms is the image along the second of its image along the first.
var EtalePointImageCompose = etalePointImageComposeThm{family.Add(registry.ProofEntry{
	Name: "EtalePointImageCompose",
	Key:  "prop_56435eebf7b01b96",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). " +
			"∀t:A. " +
			"∀X Y:set(A). " +
			"∀f g:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"∀x:prod(set(A), set(A)).",
		Hypotheses: []string{
			"g ∈ curve_etale_category(F, t, X, Y).morphisms",
			"f.target = g.source",
		},
		Conclusion: "etale_point_image(curve_etale_category(F, t, X, Y).compose(g, f), x) = " +
			"etale_point_image(g, etale_point_image(f, x))",
	}, func(
		a *Argument,
		F *Expr[FieldOps[A]],
		t *Expr[A],
		X, Y *Expr[Set[A]],
		f, g *Expr[etaleArrow],
		x *Expr[etalePoint],
		arrow, composable Fact,
	) {
		embedding := a.Have(
			"the map of g is an embedding",
			"etale_chart_embedding(F, X, Y, g.source, g.target, g.map)",
			By(arrow, EtaleSiteArrowIff.At(F, t, X, Y, g)))
		unfolded := a.Unfolded(embedding, EtaleChartEmbeddingDef)
		a.Show(
			"the map of g carries the chart rings of its target into "+
				"those of its source, where the image along f is read",
			Simp(Fwd(EtaleCategoryOperations), Fwd(EtalePointImageDef)),
			Simp(Fwd(pairs.Fst), Fwd(pairs.Snd), Fwd(functions.ComposeApply)),
			Simp(Fwd(pairs.PairEq)),
			BySets(composable, unfolded, set_basic.InImage))
	}),
})}

// EtalePointImageIdentity — The image of a closed point of an object along the identity of the object is the point.
var EtalePointImageIdentity = etalePointImageIdentityThm{family.Add(registry.ProofEntry{
	Name: "EtalePointImageIdentity",
	Key:  "prop_91eee6a18ca32fc4",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). " +
			"∀t:A. " +
			"∀X Y:set(A). " +
			"∀U:prod(set(A), prod(set(A), set(A))). " +
			"∀x:prod(set(A), set(A)).",
		Hypotheses: []string{
			"etale_chart_pair(F, t, X, Y, U)",
			"x ∈ etale_chart_points(F, U)",
		},
		Conclusion: "etale_point_image(curve_etale_category(F, t, X, Y).identity(U), x) = x",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		t *Expr[A],
		X, Y *Expr[Set[A]],
		U *Expr[etaleChart],
		x *Expr[etalePoint],
		pair, point Fact,
	) {
		ambient := a.TermAs[FieldOps[A]]("F")
		firstRing := a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), fst(U))")
		secondRing := a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), fst(snd(U)))")
		firstIdeal := a.TermAs[Set[A]]("fst(x)")
		secondIdeal := a.TermAs[Set[A]]("snd(x)")
		closed := a.Have(
			"x is a closed point of the triple",
			"curve_closed_point(field_ring(F), fst(U), fst(snd(U)), snd(snd(U)), x)",
			BySets(point, EtaleChartPointsDef.At(ambient, U)))
		ideals := a.Have(
			"each ideal of x is its chart ring or a maximal ideal of it, and lies in it",
			"fst(x) ⊆ fst(U) ∧ snd(x) ⊆ fst(snd(U))",
			BySets(
				a.Unfolded(closed, smooth_curve.CurveClosedPointDef),
				ring_ideal.MaximalIdealIdeal.At(firstRing, firstIdeal),
				ring_ideal.MaximalIdealIdeal.At(secondRing, secondIdeal),
				ring_ideal.RingIdealDef.At(firstRing, firstIdeal),
				ring_ideal.RingIdealDef.At(secondRing, secondIdeal)))
		inField := a.Have(
			"the chart rings lie in the function field",
			"fst(U) ∪ fst(snd(U)) ⊆ etale_chart_field(F, U)",
			By(F, pair, EtaleChartPairRings.At(ambient, t, X, Y, U)))
		image := a.Have(
			"on a chart ring the identity of the object is the identity, so each image ideal is the ideal",
			"etale_point_image(curve_etale_category(F, t, X, Y).identity(U), x) = (fst(x), snd(x))",
			Simp(
				Fwd(EtaleCategoryOperations),
				Fwd(EtalePointImageDef),
				Fwd(functions.NormalizeOnDef),
				Fwd(pairs.PairEq)),
			BySets(inField, ideals))
		a.Show(
			"a pair is the pair of its components",
			By(image, pairs.PairEta.At(x)))
	}),
})}
