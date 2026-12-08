// place_lifts.go — the objects, morphisms and operations of the étale
// site read off its definition, and the lifts of a valuation ring to
// the objects as a covariant functor: a lift composed with the map of
// functions of a morphism is a lift of its target.

package curve_etale_objects

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// EtaleCategoryObjectIff — the objects of the étale site over a base are the triples that satisfy etale_chart_pair: the object set of the category built from hom sets.
var EtaleCategoryObjectIff = etaleCategoryObjectIffThm{family.Add(registry.ProofEntry{
	Name: "EtaleCategoryObjectIff",
	Key:  "prop_c03f5182d4ed84b9",
	Build: family.Theorem(Statement{
		Binders:    "∀F:field_ops(A). ∀t:A. ∀A₀ A₁:set(A). ∀U:prod(set(A), prod(set(A), set(A))).",
		Conclusion: "U ∈ curve_etale_category(F, t, A₀, A₁).objects ⇔ etale_chart_pair(F, t, A₀, A₁, U)",
	}, func(a *Argument, F *Expr[FieldOps[A]], t *Expr[A], A0, A1 *Expr[Set[A]], U *Expr[etaleChart]) {
		a.Show(
			"the objects of the category built from embeddings are the set of chart pairs",
			Simp(Fwd(CurveEtaleCategoryDef), Fwd(category.CategoryFromHomDef)),
			BySets())
	}),
})}

// EtaleCategoryMorphismIff — a morphism of the étale site is a triple of two objects and an embedding of the function field of its target in that of its source.
var EtaleCategoryMorphismIff = etaleCategoryMorphismIffThm{family.Add(registry.ProofEntry{
	Name: "EtaleCategoryMorphismIff",
	Key:  "prop_51aff26199233172",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). " +
			"∀t:A. " +
			"∀A₀ A₁:set(A). " +
			"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A).",
		Conclusion: "f ∈ curve_etale_category(F, t, A₀, A₁).morphisms ⇔ " +
			"f.source ∈ curve_etale_category(F, t, A₀, A₁).objects ∧ " +
			"f.target ∈ curve_etale_category(F, t, A₀, A₁).objects ∧ " +
			"etale_chart_embedding(F, A₀, A₁, f.source, f.target, f.map)",
	}, func(a *Argument, F *Expr[FieldOps[A]], t *Expr[A], A0, A1 *Expr[Set[A]], f *Expr[etaleArrow]) {
		a.Show(
			"the morphisms of the category built from embeddings are the triples with an embedding as map",
			Simp(Fwd(CurveEtaleCategoryDef), Fwd(category.CategoryFromHomDef)),
			BySets())
	}),
})}

// EtaleCategoryOperations — the source, target, identity and composition of the étale site: the identity of an object is the inclusion of its function field, and a composite has the composite of the maps of functions, taken in the opposite order.
var EtaleCategoryOperations = etaleCategoryOperationsThm{family.Add(registry.ProofEntry{
	Name: "EtaleCategoryOperations",
	Key:  "prop_eab660f22263c93f",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). " +
			"∀t:A. " +
			"∀A₀ A₁:set(A). " +
			"∀f g:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"∀U:prod(set(A), prod(set(A), set(A))).",
		Conclusion: "curve_etale_category(F, t, A₀, A₁).source(f) = f.source ∧ " +
			"curve_etale_category(F, t, A₀, A₁).target(f) = f.target ∧ " +
			"curve_etale_category(F, t, A₀, A₁).identity(U) = " +
			"mk_morphism(U, U, normalize_on(etale_chart_field(F, U), F.zero, λx:A. x)) ∧ " +
			"curve_etale_category(F, t, A₀, A₁).compose(g, f) = mk_morphism(f.source, g.target, f.map ∘ g.map)",
	}, func(
		a *Argument,
		F *Expr[FieldOps[A]],
		t *Expr[A],
		A0, A1 *Expr[Set[A]],
		f, g *Expr[etaleArrow],
		U *Expr[etaleChart],
	) {
		a.Show(
			"the four operations of the category built from embeddings, read at the site's hom sets",
			Simp(Fwd(CurveEtaleCategoryDef), Fwd(category.CategoryFromHomDef)),
			Basic())
	}),
})}

// PlaceLiftAlongMorphism — a lift of a valuation ring to the source of a morphism, composed with the map of functions of the morphism, is a lift to its target: the composite of ring homomorphisms is one, it is zero off the function field of the target because the map of the morphism is, and the chart ring it carries into the valuation ring is the one the lift does.
var PlaceLiftAlongMorphism = placeLiftAlongMorphismThm{family.Add(registry.ProofEntry{
	Name: "PlaceLiftAlongMorphism",
	Key:  "prop_db679911b115faa9",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(A). " +
			"∀t:A. " +
			"∀A₀ A₁ V:set(A). " +
			"∀f:morphism_triple(prod(set(A), prod(set(A), set(A))), A → A). " +
			"∀x:(A → A).",
		Hypotheses: []string{
			"f ∈ curve_etale_category(F, t, A₀, A₁).morphisms",
			"x ∈ etale_place_lifts(F, A₀, A₁, V, f.source)",
		},
		Conclusion: "x ∘ f.map ∈ etale_place_lifts(F, A₀, A₁, V, f.target)",
	}, func(
		a *Argument,
		F *Expr[FieldOps[A]],
		t *Expr[A],
		A0, A1, V *Expr[Set[A]],
		f *Expr[etaleArrow],
		x *Arrow[A, A],
		isMorphism, isLift Fact,
	) {
		embedding := a.Have(
			"the map of a morphism is an embedding of function fields",
			"etale_chart_embedding(F, A₀, A₁, f.source, f.target, f.map)",
			By(isMorphism, EtaleCategoryMorphismIff.At(F, t, A0, A1, f)))
		arrow := a.Conjuncts(
			a.Unfolded(embedding, EtaleChartEmbeddingDef),
			"the map of the morphism is zero off the function field of its target",
			"it is a ring homomorphism into the function field of its source",
			"it fixes the base's charts",
			"it carries the first chart ring of the target into that of the source",
			"it carries the second chart ring of the target into that of the source")
		lift := a.Conjuncts(
			a.Unfolded(isLift, EtalePlaceLiftsDef),
			"the lift is zero off the function field of the source",
			"it is a ring homomorphism into the ambient field",
			"it fixes the base's charts",
			"it carries a chart ring of the source into the valuation ring")
		hom := a.Have(
			"the composite is a ring homomorphism on the function field of the target",
			"ring_homomorphism(restrict_ring(field_ring(F), etale_chart_field(F, f.target)), "+
				"    field_ring(F), "+
				"    x ∘ f.map)",
			By(
				lift[1],
				arrow[1],
				ring_homomorphism.RingHomCompose.At(
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), etale_chart_field(F, f.target))"),
					a.TermAs[RingOps[A]]("restrict_ring(field_ring(F), etale_chart_field(F, f.source))"),
					a.TermAs[RingOps[A]]("field_ring(F)"),
					a.TermAs[Fun[A, A]]("f.map"),
					x),
				functions.ComposeApply))
		zero := a.Have(
			"a lift sends zero to zero",
			"x(F.zero) = F.zero",
			By(ring_homomorphism.MapZero.Read(lift[1])))
		normalized := a.Have(
			"off the function field of the target the composite is the lift at zero",
			"x ∘ f.map = normalize_on(etale_chart_field(F, f.target), F.zero, x ∘ f.map)",
			By(zero, arrow[0], functions.NormalizeOnDef, functions.ComposeApply))
		fixed := a.Have(
			"both maps fix the base's charts",
			"∀a:A. a ∈ A₀ ∪ A₁ ⇒ (x ∘ f.map)(a) = a",
			By(lift[2], arrow[2], functions.ComposeApply))
		centred := a.Have(
			"the chart ring of the source that the lift carries "+
				"into V receives the same chart ring of the target",
			"image(x ∘ f.map, fst(f.target)) ⊆ V ∨ image(x ∘ f.map, fst(snd(f.target))) ⊆ V",
			lift[3].SplitDisj(
				LeftHolds(
					"the first chart ring of the source goes into V, and that of the target goes into it",
					Given(func(b *Argument, first Fact) {
						b.Show(
							"the image of the first chart ring of the target lies in V",
							Simp(Fwd(functions.ComposeApply)),
							BySets(first, arrow[3]))
					})),
				RightHolds(
					"the second chart ring of the source goes into V, and that of the target goes into it",
					Given(func(b *Argument, second Fact) {
						b.Show(
							"the image of the second chart ring of the target lies in V",
							Simp(Fwd(functions.ComposeApply)),
							BySets(second, arrow[4]))
					}))))
		a.Show(
			"the four conditions of a lift to the target",
			Unfold(EtalePlaceLiftsDef),
			BySets(fixed, normalized, centred, hom))
	}),
})}
