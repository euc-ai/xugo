// Embeddings into the ambient field lift along arrows and admit common refinements.

package field_etale_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldEtaleLiftAlongArrow — an embedding of the target field into M extends
// across the field embedding represented by an arrow.
var FieldEtaleLiftAlongArrow = fieldEtaleLiftAlongArrowThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleLiftAlongArrow", Key: "prop_fe78bee5de8d0432",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K:set(A). ∀f:morphism_triple(set(A), A → A). ∀x:(A → A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"f ∈ field_etale_site(M, K).morphisms",
			"x ∈ field_etale_lifts(M, K, f.target)",
		},
		Conclusion: "∃y:(A → A). y ∈ field_etale_lifts(M, K, f.source) ∧ field_etale_push(f, y) = x",
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		f *Expr[MorphismTriple[Set[A], Fun[A, A]]],
		x *Arrow[A, A],
		closed, base, arrow, lift Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		source, target := a.TermAs[Set[A]]("f.source"), a.TermAs[Set[A]]("f.target")
		embedding := a.TermAs[Fun[A, A]]("f.map")
		data := a.Have(
			"the arrow is an embedding over K between two objects",
			"f.target ∈ field_etale_site(M, K).objects ∧ "+
				"f.source ∈ field_etale_site(M, K).objects ∧ "+
				"ring_homomorphism(«r»(f.target), «r»(f.source), f.map) ∧ "+
				"(∀a:A. a ∈ K ⇒ f.map(a) = a)",
			By(arrow, FieldEtaleArrowIff.At(M, K, f)))
		normalized := a.Have(
			"x is normalized on the target field",
			"normalize_on(f.target, junk, x) = x",
			BySets(a.Unfolded(lift, FieldEtaleLiftsDef)))
		y, extension := a.ObtainAs[Fun[A, A]](
			"extend x across the embedding of the target into the source",
			"∃y:(A → A). y ∈ field_etale_lifts(M, K, f.source) ∧ (∀a:A. a ∈ f.target ⇒ y(f.map(a)) = x(a))",
			By(
				ambient,
				closed,
				base,
				data,
				lift,
				FieldEtaleLiftEmbedding.Read(ambient).At(K, target, source, embedding, x)))
		a.Take(y)
		a.Show(
			"the pushed extension agrees with x throughout its target field",
			By(normalized, extension, FieldEtalePushEqIff.At(f, x, y)))
	}),
})}

// FieldEtalePointPair — two lifts factor through the inclusion of one finite
// separable extension containing their images.
var FieldEtalePointPair = fieldEtalePointPairThm{family.Add(registry.ProofEntry{
	Name: "FieldEtalePointPair", Key: "prop_ac6af013ea6bc0f9",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K U V:set(A). ∀x y:(A → A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"U ∈ field_etale_site(M, K).objects",
			"V ∈ field_etale_site(M, K).objects",
			"x ∈ field_etale_lifts(M, K, U)",
			"y ∈ field_etale_lifts(M, K, V)",
		},
		Conclusion: "∃g h:morphism_triple(set(A), A → A). ∃z:(A → A). " +
			"    g ∈ field_etale_site(M, K).morphisms ∧ " +
			"    h ∈ field_etale_site(M, K).morphisms ∧ " +
			"    g.source = h.source ∧ " +
			"    g.target = U ∧ " +
			"    h.target = V ∧ " +
			"    z ∈ field_etale_lifts(M, K, g.source) ∧ " +
			"    field_etale_push(g, z) = x ∧ " +
			"    field_etale_push(h, z) = y",
		Abbrev: Abbrev{

			{Name: "inc", Text: "λT:set(A). normalize_on(T, junk, λa:A. a)"},
		},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, U, V *Expr[Set[A]],
		x, y *Arrow[A, A],
		closed, base, uObject, vObject, xLift, yLift Fact,
	) {
		images := a.Have(
			"both image fields are objects",
			"image(x, U) ∈ field_etale_site(M, K).objects ∧ image(y, V) ∈ field_etale_site(M, K).objects",
			By(
				ambient,
				base,
				uObject,
				vObject,
				xLift,
				yLift,
				FieldEtaleImageObject.Read(ambient).At(K, U, x),
				FieldEtaleImageObject.Read(ambient).At(K, V, y)))
		W, contains := a.ObtainAs[Set[A]](
			"choose a finite separable field containing both images",
			"∃W:set(A). W ∈ field_etale_site(M, K).objects ∧ image(x, U) ⊆ W ∧ image(y, V) ⊆ W",
			By(
				ambient,
				closed,
				base,
				images,
				FieldEtaleCommonOverfield.Read(ambient).At(
					K, a.TermAs[Set[A]]("image(x, U)"), a.TermAs[Set[A]]("image(y, V)"))))
		g := a.TermAs[MorphismTriple[Set[A], Fun[A, A]]]("field_etale_morphism(W, U, x)")
		h := a.TermAs[MorphismTriple[Set[A], Fun[A, A]]]("field_etale_morphism(W, V, y)")
		fromU := a.Have(
			"the arrow into U carries the inclusion to x",
			"field_etale_morphism(W, U, x) ∈ field_etale_site(M, K).morphisms ∧ "+
				"field_etale_morphism(W, U, x).source = W ∧ "+
				"field_etale_morphism(W, U, x).target = U ∧ "+
				"field_etale_push(field_etale_morphism(W, U, x), «inc»(W)) = x",
			By(ambient, uObject, xLift, contains, FieldEtaleLiftArrow.Read(ambient).At(K, U, W, x)))
		fromV := a.Have(
			"the arrow into V carries the inclusion to y",
			"field_etale_morphism(W, V, y) ∈ field_etale_site(M, K).morphisms ∧ "+
				"field_etale_morphism(W, V, y).source = W ∧ "+
				"field_etale_morphism(W, V, y).target = V ∧ "+
				"field_etale_push(field_etale_morphism(W, V, y), «inc»(W)) = y",
			By(ambient, vObject, yLift, contains, FieldEtaleLiftArrow.Read(ambient).At(K, V, W, y)))
		inclusion := a.Have(
			"the inclusion of W is itself a lift",
			"«inc»(W) ∈ field_etale_lifts(M, K, W)",
			By(ambient, contains, FieldEtaleInclusionLift.Read(ambient).At(K, W)))
		a.Take(g)
		a.Take(h)
		a.Take(a.TermAs[Fun[A, A]]("«inc»(W)"))
		a.Show(
			"these two arrows push the same lift to the given pair",
			By(fromU, fromV, inclusion))
	}),
})}
