// Embeddings in the opposite category carry lifts forward by composition.

package field_etale_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/category/category"
	"github.com/euc-ai/xugo/library/proofs/category/site/site_points"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldEtaleObjectIff — an object of the site is a subfield of M containing
// K, finite over K, all of whose elements are separable over K.
var FieldEtaleObjectIff = fieldEtaleObjectIffThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleObjectIff",
	Key:  "prop_62ede0e497ebe6f1",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_ops(A). ∀K E:set(A).",
		Conclusion: "E ∈ field_etale_site(M, K).objects ⇔ " +
			"subfield(M, E) ∧ K ⊆ E ∧ finite_extension(M, K, E) ∧ (∀x:A. x ∈ E ⇒ separable_over(M, K, x))",
	}, func(a *Argument, M *Expr[FieldOps[A]], K, E *Expr[Set[A]]) {
		a.Show(
			"the objects of the category built from embeddings are its set of finite separable extensions",
			Simp(Fwd(FieldEtaleSiteDef), Fwd(category.CategoryFromHomDef)),
			BySets())
	}),
})}

// FieldEtaleArrowIff — the underlying field map of an arrow goes from its
// target field into its source field. It fixes K and is normalized on its domain.
var FieldEtaleArrowIff = fieldEtaleArrowIffThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleArrowIff", Key: "prop_29e4693de2dfb0e",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_ops(A). ∀K:set(A). ∀f:morphism_triple(set(A), A → A).",
		Conclusion: "f ∈ field_etale_site(M, K).morphisms ⇔ " +
			"f.source ∈ field_etale_site(M, K).objects ∧ " +
			"f.target ∈ field_etale_site(M, K).objects ∧ " +
			"ring_homomorphism(«r»(f.target), «r»(f.source), f.map) ∧ " +
			"(∀c:A. c ∈ K ⇒ f.map(c) = c) ∧ " +
			"normalize_on(f.target, junk, f.map) = f.map",
	}, func(
		a *Argument,
		M *Expr[FieldOps[A]],
		K *Expr[Set[A]],
		f *Expr[MorphismTriple[Set[A], Fun[A, A]]],
	) {
		a.Show(
			"unpack the object set and the hom set in the category built from embeddings",
			Simp(Fwd(FieldEtaleSiteDef), Fwd(category.CategoryFromHomDef)),
			Derive(func(b *Argument) {
				b.Iff()
				b.Forward(
					"read the two objects and the conditions on the field map",
					func(c *Argument, arrow Fact) {
						c.Show(
							"membership entails each defining condition",
							BySets(arrow))
					})
				b.Backward(
					"assemble the three components of the morphism",
					func(c *Argument, data Fact) {
						c.Show(
							"the two objects and the field map define an arrow",
							BySets(data))
					})
			}))
	}),
})}

// FieldEtaleCopresheaf — pushing a lift along an arrow composes its field
// embedding with the map of that arrow and normalizes it on the target field.
var FieldEtaleCopresheaf = fieldEtaleCopresheafThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleCopresheaf", Key: "prop_f9c2b3128b7d5c5b",
	Build: family.Theorem(Statement{
		Binders:    "∀M:field_on(A). ∀K:set(A).",
		Conclusion: "site_copresheaf(field_etale_site(M, K), field_etale_lifts(M, K), field_etale_push)",
	}, func(a *Argument, ambient field.FieldFact[on.M], K *Expr[Set[A]]) {
		M := a.TermAs[FieldOps[A]]("M")
		cat := a.Have(
			"the morphisms of the field site satisfy the category laws",
			"category(field_etale_site(M, K))",
			By(FieldEtaleCategory.Read(ambient).At(K)))
		a.Show(
			"composition of embeddings carries lifts forward and respects identities and composition",
			Simp(Fwd(site_points.SiteCopresheafDef)),
			SplitConjAll(
				Case(
					"the arrows form the category of finite separable fields",
					By(cat)),
				Case(
					"the normalized composite is again a lift",
					Derive(func(b *Argument) {
						f := b.FixAs[MorphismTriple[Set[A], Fun[A, A]]]("f")
						x := b.FixAs[Fun[A, A]]("x")
						given := b.Assume()
						rf := b.TermAs[RingOps[A]]("«r»(f.target)")
						rs := b.TermAs[RingOps[A]]("«r»(f.source)")
						ring := b.TermAs[RingOps[A]]("field_ring(M)")
						fmap := b.TermAs[Fun[A, A]]("f.map")
						compose := b.TermAs[Fun[A, A]]("λa:A. x(f.map(a))")
						arrow := b.Have(
							"the arrow fixes K and maps its target field into its source field",
							"ring_homomorphism(«r»(f.target), «r»(f.source), f.map) ∧ "+
								"(∀a:A. a ∈ K ⇒ f.map(a) = a) ∧ "+
								"f.target ∈ field_etale_site(M, K).objects",
							By(given, FieldEtaleArrowIff.At(M, K, f)))
						lift := b.Have(
							"the lift at the source is a ring homomorphism fixing K",
							"ring_homomorphism(«r»(f.source), field_ring(M), x) ∧ (∀a:A. a ∈ K ⇒ x(a) = a)",
							BySets(b.Unfolded(given, FieldEtaleLiftsDef)))
						hom := b.Have(
							"the ordinary composite is a ring homomorphism",
							"ring_homomorphism(«r»(f.target), field_ring(M), λa:A. x(f.map(a)))",
							By(arrow, lift, ring_homomorphism.RingHomCompose.At(rf, rs, ring, fmap, x)))
						normalized := b.Have(
							"normalizing on the target field preserves the homomorphism",
							"ring_homomorphism(«r»(f.target), field_ring(M), normalize_on(f.target, junk, x ∘ f.map))",
							By(
								Normalized,
								hom,
								functions.ComposeApply,
								ring_homomorphism.RingHomNormalize.At(rf, ring, b.TermAs[A]("junk"), compose)))
						inside := b.Have(
							"the target field contains K",
							"K ⊆ f.target",
							By(arrow, FieldEtaleObjectIff.At(M, K, b.TermAs[Set[A]]("f.target"))))
						fixed := b.Have(
							"the normalized composite fixes the elements of K",
							"∀a:A. a ∈ K ⇒ normalize_on(f.target, junk, x ∘ f.map, a) = a",
							Simp(Fwd(functions.NormalizeOnDef), Fwd(functions.ComposeApply)),
							By(arrow, lift, inside, set_basic.SubsetDef))
						b.Show(
							"the pushed embedding is normalized and fixes K",
							Simp(Fwd(FieldEtalePushDef), Fwd(FieldEtaleLiftsDef)),
							BySets(fixed, normalized, functions.NormalizeOnIdempotent))
					})),
				Case(
					"the identity arrow fixes each lift",
					Derive(func(b *Argument) {
						b.FixAs[Set[A]]("U")
						b.FixAs[Fun[A, A]]("x")
						given := b.Assume()
						norm := b.Have(
							"the lift is normalized on U",
							"normalize_on(U, junk, x) = x",
							BySets(b.Unfolded(given, FieldEtaleLiftsDef)))
						agree := b.Have(
							"the normalized identity leaves x unchanged at every element of U",
							"normalize_on(U, junk, λy:A. x(normalize_on(U, junk, λz:A. z, y))) = normalize_on(U, junk, x)",
							Simp(Fwd(functions.NormalizeOnEqIff), Fwd(functions.NormalizeOnIn)),
							By(Normalized, functions.NormalizeOnIn))
						b.Show(
							"the two normalized functions coincide",
							Simp(Fwd(FieldEtalePushDef), Fwd(functions.NormalizeOnComposeInner), Fwd(functions.ComposeApply)),
							By(norm, agree))
					})),
				Case(
					"pushing twice agrees with pushing along the composite",
					Derive(func(b *Argument) {
						b.FixAs[MorphismTriple[Set[A], Fun[A, A]]]("f")
						g := b.FixAs[MorphismTriple[Set[A], Fun[A, A]]]("g")
						b.FixAs[Fun[A, A]]("x")
						given := b.Assume()
						arrow := b.Have(
							"the map of the second arrow lands in the field where the intermediate function is normalized",
							"ring_homomorphism(«r»(g.target), «r»(g.source), g.map) ∧ f.target = g.source",
							By(given, FieldEtaleArrowIff.At(M, K, g)))
						into := b.Have(
							"g sends its target field into the target field of f",
							"∀z:A. z ∈ g.target ⇒ g.map(z) ∈ f.target",
							Derive(func(c *Argument) {
								z := c.FixAs[A]("z")
								inTarget := c.Assume()
								c.Show(
									"use the carrier condition of the ring homomorphism",
									By(
										Normalized,
										arrow,
										inTarget,
										ring_homomorphism.MapIn.At(
											c.TermAs[RingOps[A]]("«r»(g.target)"),
											c.TermAs[RingOps[A]]("«r»(g.source)"),
											c.TermAs[Fun[A, A]]("g.map"),
											z)))
							}))
						b.Show(
							"on the field of g both sides evaluate the same composite",
							Simp(
								Fwd(FieldEtalePushDef),
								Fwd(functions.NormalizeOnEqIff),
								Fwd(functions.ComposeApply),
								Fwd(functions.NormalizeOnDef)),
							By(into))
					})),
			))
	}),
})}
