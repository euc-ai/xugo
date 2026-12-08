// The arrows of the field site read off their triples: the ends and the
// composite through category_from_hom's operations, the map of an arrow as
// an embedding over K, and the arrow of an inclusion of objects.

package field_etale_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

type fieldEtaleArrow = MorphismTriple[Set[A], Fun[A, A]]

// FieldEtaleEndpoints — the source and target of an arrow of the field site
// are the two fields its triple records.
var FieldEtaleEndpoints = fieldEtaleEndpointsThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleEndpoints", Key: "prop_5a73438e9c974e71",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_ops(A). ∀K:set(A). ∀f:morphism_triple(set(A), A → A).",
		Conclusion: "field_etale_site(M, K).source(f) = f.source ∧ " +
			"field_etale_site(M, K).target(f) = f.target",
	}, func(a *Argument, M *Expr[FieldOps[A]], K *Expr[Set[A]], f *Expr[fieldEtaleArrow]) {
		a.Show(
			"the site is assembled from hom data, whose ends are the frame's",
			Simp(Fwd(FieldEtaleSiteDef), Fwd(category.CategoryFromHomOperations)),
			BySets())
	}),
})}

// FieldEtaleArrowEmbedding — the map of an arrow is a lift on its target
// whose image lies in its source.
var FieldEtaleArrowEmbedding = fieldEtaleArrowEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleArrowEmbedding", Key: "prop_2f94b14d27496c10",
	Build: family.Theorem(Statement{
		Binders:    "∀M:field_on(A). ∀K:set(A). ∀f:morphism_triple(set(A), A → A).",
		Hypotheses: []string{"f ∈ field_etale_site(M, K).morphisms"},
		Conclusion: "f.map ∈ field_etale_lifts(M, K, f.target) ∧ image(f.map, f.target) ⊆ f.source",
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K *Expr[Set[A]],
		f *Expr[fieldEtaleArrow],
		arrow Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		source := a.TermAs[Set[A]]("f.source")
		fn := a.TermAs[Fun[A, A]]("f.map")
		hom := a.Have(
			"the field map is normalized, fixes K, and lands in the source field",
			"subfield(M, f.source) ∧ "+
				"ring_homomorphism(«r»(f.target), «r»(f.source), f.map) ∧ "+
				"normalize_on(f.target, junk, f.map) = f.map ∧ "+
				"(∀x:A. x ∈ K ⇒ f.map(x) = x)",
			By(arrow, FieldEtaleArrowIff.At(M, K, f), FieldEtaleObjectIff.At(M, K, source)))
		extended := a.Have(
			"including the values into M gives a ring map",
			"ring_homomorphism(«r»(f.target), field_ring(M), f.map)",
			By(
				hom,
				field.RingOn.Read(ambient),
				field.SubfieldSubset.At(M, source),
				ring_homomorphism.RingHomExtendTarget.At(
					a.TermAs[RingOps[A]]("«r»(f.target)"), a.TermAs[RingOps[A]]("field_ring(M)"), fn, source)))
		into := a.Have(
			"each image value lies in the source",
			"∀x:A. x ∈ f.target ⇒ f.map(x) ∈ f.source",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				inTarget := b.Assume()
				b.Show(
					"apply the carrier condition of the field map",
					By(
						hom,
						inTarget,
						ring_homomorphism.MapIn.At(
							b.TermAs[RingOps[A]]("«r»(f.target)"), b.TermAs[RingOps[A]]("«r»(f.source)"), fn, x)))
			}))
		a.Show(
			"the map is a lift on the target whose image lies in the source",
			Simp(Fwd(FieldEtaleLiftsDef)),
			BySets(hom, extended, into, set_basic.InImage))
	}),
})}

// fieldEtaleMorphismParts — the arrow an embedding names has the given
// source and target, and the embedding normalized off its domain as map.
var fieldEtaleMorphismParts = fieldEtaleMorphismPartsThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleMorphismParts", Key: "prop_329ed32664c7e996",
	Build: family.Theorem(Statement{
		Binders: "∀V U:set(A). ∀x:(A → A).",
		Conclusion: "field_etale_morphism(V, U, x).source = V ∧ " +
			"field_etale_morphism(V, U, x).target = U ∧ " +
			"field_etale_morphism(V, U, x).map = normalize_on(U, junk, x)",
	}, func(a *Argument, V, U *Expr[Set[A]], x *Arrow[A, A]) {
		a.Show(
			"the field morphism is the triple with a normalized map",
			Simp(Fwd(FieldEtaleMorphismDef)),
			BySets())
	}),
})}

// fieldEtaleCompositeParts — the composite of f and then g runs from the
// source of f to the target of g, and its map applies the map of g first,
// normalized off the target of g.
var fieldEtaleCompositeParts = fieldEtaleCompositePartsThm{family.Add(registry.ProofEntry{
	Name: "fieldEtaleCompositeParts", Key: "prop_3348a0483605f349",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_ops(A). ∀K:set(A). ∀f g:morphism_triple(set(A), A → A).",
		Conclusion: "field_etale_site(M, K).compose(g, f).source = f.source ∧ " +
			"field_etale_site(M, K).compose(g, f).target = g.target ∧ " +
			"field_etale_site(M, K).compose(g, f).map = normalize_on(g.target, junk, f.map ∘ g.map)",
	}, func(a *Argument, M *Expr[FieldOps[A]], K *Expr[Set[A]], f, g *Expr[fieldEtaleArrow]) {
		a.Show(
			"the composite is the frame of the composite datum, the reversed composite of the maps",
			Simp(Fwd(FieldEtaleSiteDef), Fwd(category.CategoryFromHomOperations)),
			BySets())
	}),
})}

// FieldEtaleInclusionArrow — an object U inside an object W gives the arrow
// from W to U whose map is the inclusion.
var FieldEtaleInclusionArrow = fieldEtaleInclusionArrowThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleInclusionArrow", Key: "prop_d600cffc7a380523",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K U W:set(A).",
		Hypotheses: []string{
			"U ∈ field_etale_site(M, K).objects",
			"W ∈ field_etale_site(M, K).objects",
			"U ⊆ W",
		},
		Conclusion: "field_etale_morphism(W, U, λx:A. x) ∈ field_etale_site(M, K).morphisms ∧ " +
			"field_etale_site(M, K).source(field_etale_morphism(W, U, λx:A. x)) = W ∧ " +
			"field_etale_site(M, K).target(field_etale_morphism(W, U, λx:A. x)) = U ∧ " +
			"(∀x:A. x ∈ U ⇒ field_etale_morphism(W, U, λx:A. x).map(x) = x)",
	}, func(a *Argument, ambient field.FieldFact[on.M], K, U, W *Expr[Set[A]], given Fact) {
		M := a.TermAs[FieldOps[A]]("M")
		fn := a.TermAs[Fun[A, A]]("«inclusion of»(U)")
		id := a.TermAs[Fun[A, A]]("λx:A. x")
		arrow := a.TermAs[fieldEtaleArrow]("field_etale_morphism(W, U, λx:A. x)")
		lift := a.Have(
			"the inclusion of U is a lift",
			"«inclusion of»(U) ∈ field_etale_lifts(M, K, U)",
			By(given, FieldEtaleInclusionLift.Read(ambient).At(K, U)))
		image := a.Have(
			"the image of the inclusion is contained in W",
			"image(«inclusion of»(U), U) ⊆ W",
			BySets(given, functions.NormalizeOnIn, set_basic.InImage))
		onU := a.Have(
			"the inclusion map fixes every element of U",
			"∀x:A. x ∈ U ⇒ field_etale_morphism(W, U, λx:A. x).map(x) = x",
			By(At(fieldEtaleMorphismParts, W, U, id), functions.NormalizeOnIn))
		same := a.Have(
			"the inclusion arrow is unchanged by normalizing its input map first",
			"field_etale_morphism(W, U, «inclusion of»(U)) = field_etale_morphism(W, U, λx:A. x)",
			Simp(Fwd(FieldEtaleMorphismDef), Fwd(functions.NormalizeOnIdempotent)),
			BySets())
		member := a.Have(
			"the normalized inclusion defines a morphism",
			"field_etale_morphism(W, U, «inclusion of»(U)) ∈ field_etale_site(M, K).morphisms",
			By(given, lift, image, FieldEtaleLiftArrow.Read(ambient).At(K, U, W, fn)))
		baseArrow := a.Have(
			"the inclusion morphism has the same normalized map",
			"field_etale_morphism(W, U, λx:A. x) ∈ field_etale_site(M, K).morphisms",
			same.RwRev(),
			By(member))
		ends := a.Have(
			"the source is W and the target is U",
			"field_etale_site(M, K).source(field_etale_morphism(W, U, λx:A. x)) = W ∧ "+
				"field_etale_site(M, K).target(field_etale_morphism(W, U, λx:A. x)) = U",
			By(At(FieldEtaleEndpoints, M, K, arrow), At(fieldEtaleMorphismParts, W, U, id)))
		a.Show(
			"the inclusion gives an arrow from W to U",
			By(baseArrow, ends, onU))
	}),
})}
