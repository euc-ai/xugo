// The normalized field embeddings are the arrows of the small étale site.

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

// FieldEtaleCategory — finite separable extensions inside M form a category
// with arrows given by embeddings over K in the opposite direction.
// Normalization makes maps that agree on their domain equal as functions.
// The laws are proved here: an arrow is normalized off its target rather than
// its source, so set_category.NormalizedMapsCategory does not apply, and the
// category chapter has no opposite construction of hom data that this
// category is an instance of.
var FieldEtaleCategory = fieldEtaleCategoryThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleCategory", Key: "prop_4d2330472f9ff9c",
	Build: family.Theorem(Statement{
		Binders:    "∀M:field_on(A). ∀K:set(A).",
		Conclusion: "category(field_etale_site(M, K))",
		Abbrev: Abbrev{
			{Name: "O", Text: "{E:set(A) | " +
				"    subfield(M, E) ∧ " +
				"    K ⊆ E ∧ " +
				"    finite_extension(M, K, E) ∧ " +
				"    (∀x:A. x ∈ E ⇒ separable_over(M, K, x))}"},
			{Name: "H", Text: "λV:set(A). λU:set(A). " +
				"    {ι:A → A | " +
				"        ring_homomorphism(«r»(U), «r»(V), ι) ∧ " +
				"        (∀c:A. c ∈ K ⇒ ι(c) = c) ∧ " +
				"        normalize_on(U, junk, ι) = ι}"},
			{Name: "e", Text: "λU:set(A). normalize_on(U, junk, λx:A. x)"},
			{Name: "c", Text: "λW:set(A). λV:set(A). λU:set(A). λκ:(A → A). λι:(A → A). " +
				"    normalize_on(U, junk, ι ∘ κ)"},
		},
	}, func(a *Argument, ambient field.FieldFact[on.M], K *Expr[Set[A]]) {
		identities := a.Have(
			"the identity of each extension is its identity map normalized on that extension",
			"∀U:set(A). U ∈ «O» ⇒ «e»(U) ∈ «H»(U, U)",
			Derive(func(b *Argument) {
				U := b.FixAs[Set[A]]("U")
				object := b.Assume()
				ring := b.TermAs[RingOps[A]]("«r»(U)")
				ringOn := b.Have(
					"the subfield U is a ring under the restricted operations",
					"comm_ring_on(«r»(U))",
					BySets(object, field.SubfieldCommRing.Read(ambient).At(U)))
				normalized := b.Have(
					"the identity of U, normalized off U, is a ring endomorphism of U",
					"ring_homomorphism(«r»(U), «r»(U), «e»(U))",
					By(
						ringOn,
						ring_homomorphism.RingHomIdentity.At(ring),
						ring_homomorphism.RingHomNormalize.At(
							ring, ring, b.TermAs[A]("junk"), b.TermAs[Fun[A, A]]("λx:A. x"))))
				b.Show(
					"it fixes K since K lies in U, and normalizing it again does nothing",
					BySets(
						object,
						normalized,
						functions.NormalizeOnIn,
						functions.NormalizeOnIdempotent,
						set_basic.SubsetDef))
			}))
		composites := a.Have(
			"the normalized reverse composite is again an embedding over K",
			Statement{
				Binders: "∀W V U:set(A). ∀f g:(A → A).",
				Hypotheses: []string{
					"W ∈ «O»",
					"V ∈ «O»",
					"U ∈ «O»",
					"f ∈ «H»(W, V)",
					"g ∈ «H»(V, U)",
				},
				Conclusion: "«c»(W, V, U, g, f) ∈ «H»(W, U)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("W")
				b.FixAs[Set[A]]("V")
				b.FixAs[Set[A]]("U")
				f := b.FixAs[Fun[A, A]]("f")
				g := b.FixAs[Fun[A, A]]("g")
				arrows := b.Assume()
				uRing := b.TermAs[RingOps[A]]("«r»(U)")
				vRing := b.TermAs[RingOps[A]]("«r»(V)")
				wRing := b.TermAs[RingOps[A]]("«r»(W)")
				hom := b.Have(
					"composing the two ring maps gives a ring map from U into W",
					"ring_homomorphism(«r»(U), «r»(W), λx:A. f(g(x)))",
					BySets(arrows, ring_homomorphism.RingHomCompose.At(uRing, vRing, wRing, g, f)))
				normalized := b.Have(
					"normalized off U, that ring map stays one",
					"ring_homomorphism(«r»(U), «r»(W), «c»(W, V, U, g, f))",
					By(
						Normalized,
						hom,
						functions.ComposeApply,
						ring_homomorphism.RingHomNormalize.At(
							uRing, wRing, b.TermAs[A]("junk"), b.TermAs[Fun[A, A]]("λx:A. f(g(x))"))))
				fixed := b.Have(
					"both maps fix K and the source field U contains K",
					"(∀a:A. a ∈ K ⇒ f(a) = a) ∧ (∀a:A. a ∈ K ⇒ g(a) = a) ∧ K ⊆ U",
					BySets(arrows))
				fixesK := b.Have(
					"the normalized composite consequently fixes every base element",
					"∀a:A. a ∈ K ⇒ «c»(W, V, U, g, f, a) = a",
					Simp(Fwd(functions.NormalizeOnDef), Fwd(functions.ComposeApply)),
					By(fixed, set_basic.SubsetDef))
				b.Show(
					"the composite has all three properties required of an arrow",
					BySets(normalized, fixesK, functions.NormalizeOnIdempotent))
			}))
		leftUnit := a.Have(
			"the identity of the target U is a left unit",
			"∀V U:set(A). ∀f:(A → A). V ∈ «O» ∧ U ∈ «O» ∧ f ∈ «H»(V, U) ⇒ «c»(V, U, U, «e»(U), f) = f",
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("V")
				b.FixAs[Set[A]]("U")
				b.FixAs[Fun[A, A]]("f")
				arrow := b.Assume()
				b.Show(
					"on U the inner identity can be used before normalization, and f is already normalized",
					Simp(Fwd(functions.NormalizeOnComposeInner)),
					Simp(Fwd(functions.ComposeApply)),
					BySets(arrow))
			}))
		rightUnit := a.Have(
			"the identity of the source V is a right unit",
			"∀V U:set(A). ∀f:(A → A). V ∈ «O» ∧ U ∈ «O» ∧ f ∈ «H»(V, U) ⇒ «c»(V, V, U, f, «e»(V)) = f",
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("V")
				b.FixAs[Set[A]]("U")
				f := b.FixAs[Fun[A, A]]("f")
				arrow := b.Assume()
				normalized := b.Have(
					"the embedding f is normalized on its domain",
					"normalize_on(U, junk, f) = f",
					BySets(arrow))
				agree := b.Have(
					"on U the embedding takes values in V, where the normalized identity acts as the identity",
					"«c»(V, V, U, f, «e»(V)) = normalize_on(U, junk, f)",
					Simp(Fwd(functions.NormalizeOnEqIff), Fwd(functions.ComposeApply), Fwd(functions.NormalizeOnDef)),
					Derive(func(c *Argument) {
						x := c.FixAs[A]("x")
						c.Show(
							"the value of f at x belongs to V",
							BySets(
								arrow,
								ring_homomorphism.MapIn.At(c.TermAs[RingOps[A]]("«r»(U)"), c.TermAs[RingOps[A]]("«r»(V)"), f, x)))
					}))
				b.Show(
					"the two normalized arrows coincide",
					By(agree, normalized))
			}))
		associative := a.Have(
			"composing three embeddings in either order gives the same normalized function",
			Statement{
				Binders: "∀X W V U:set(A). ∀f g h:(A → A).",
				Hypotheses: []string{
					"X ∈ «O»",
					"W ∈ «O»",
					"V ∈ «O»",
					"U ∈ «O»",
					"f ∈ «H»(X, W)",
					"g ∈ «H»(W, V)",
					"h ∈ «H»(V, U)",
				},
				Conclusion: "«c»(X, V, U, h, «c»(X, W, V, g, f)) = «c»(X, W, U, «c»(W, V, U, h, g), f)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Set[A]]("X")
				b.FixAs[Set[A]]("W")
				b.FixAs[Set[A]]("V")
				b.FixAs[Set[A]]("U")
				b.FixAs[Fun[A, A]]("f")
				b.FixAs[Fun[A, A]]("g")
				h := b.FixAs[Fun[A, A]]("h")
				arrows := b.Assume()
				imageIn := b.Have(
					"the innermost embedding takes U into V",
					"∀a:A. a ∈ U ⇒ h(a) ∈ V",
					Derive(func(c *Argument) {
						x := c.FixAs[A]("a")
						c.Show(
							"h carries elements of its source ring into its target ring",
							BySets(
								arrows,
								ring_homomorphism.MapIn.At(c.TermAs[RingOps[A]]("«r»(U)"), c.TermAs[RingOps[A]]("«r»(V)"), h, x)))
					}))
				b.Show(
					"on U both composites successively apply h, g and f",
					Simp(Fwd(functions.NormalizeOnEqIff), Fwd(functions.ComposeApply), Fwd(functions.NormalizeOnDef)),
					By(imageIn))
			}))
		a.Show(
			"the identity, composition, unit and associativity laws assemble the category",
			Simp(Fwd(FieldEtaleSiteDef)),
			By(
				identities,
				composites,
				leftUnit,
				rightUnit,
				associative,
				category.CategoryFromHom.At(
					a.TermAs[Set[Set[A]]]("«O»"), a.TermAs[Fun3[Set[A], Set[A], Fun[A, A], Bool]]("«H»"),
					a.TermAs[Fun[Set[A], Fun[A, A]]]("«e»"),
					a.TermAs[Fun[Set[A], Fun[Set[A], Fun3[Set[A], Fun[A, A], Fun[A, A], Fun[A, A]]]]]("«c»"))))
	}),
})}

// FieldEtaleMorphismIdentity — A map that fixes U pointwise names the identity of U: both morphisms are the identity map cut off outside U.
var FieldEtaleMorphismIdentity = fieldEtaleMorphismIdentityThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleMorphismIdentity",
	Key:  "prop_78498aceb6fa5b1f",
	Build: family.Theorem(Statement{
		Binders:    "∀M:field_ops(A). ∀K U:set(A). ∀ι:(A → A).",
		Hypotheses: []string{"∀x:A. x ∈ U ⇒ ι(x) = x"},
		Conclusion: "field_etale_morphism(U, U, ι) = field_etale_site(M, K).identity(U)",
	}, func(a *Argument, M *Expr[FieldOps[A]], K, U *Expr[Set[A]], ι *Arrow[A, A], fixes Fact) {
		a.Show(
			"both are the triple from U to U whose map, cut off outside U, is the identity there",
			Simp(Fwd(FieldEtaleMorphismDef), Fwd(FieldEtaleSiteDef), Fwd(category.CategoryFromHomOperations)),
			By(
				Normalized,
				fixes,
				functions.NormalizeOnEqIff.At(U, a.TermAs[A]("junk"), ι, a.TermAs[Fun[A, A]]("λx:A. x"))))
	}),
})}

// FieldEtaleMorphismComposite — The morphism of a composite map σ ∘ τ is the composite of the morphisms of τ and of σ when τ carries U into W: on U, cutting σ off outside W changes nothing.
var FieldEtaleMorphismComposite = fieldEtaleMorphismCompositeThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleMorphismComposite",
	Key:  "prop_9c3e6f67b9a0d453",
	Build: family.Theorem(Statement{
		Binders:    "∀M:field_ops(A). ∀K V W U:set(A). ∀σ τ:(A → A).",
		Hypotheses: []string{"∀x:A. x ∈ U ⇒ τ(x) ∈ W"},
		Conclusion: "field_etale_morphism(V, U, σ ∘ τ) = " +
			"field_etale_site(M, K).compose(field_etale_morphism(W, U, τ), field_etale_morphism(V, W, σ))",
	}, func(a *Argument, M *Expr[FieldOps[A]], K, V, W, U *Expr[Set[A]], σ, τ *Arrow[A, A], into Fact) {
		junk := a.TermAs[A]("junk")
		a.Show(
			"on U the map τ lands in W, where cutting σ off outside W changes nothing",
			Simp(
				Fwd(FieldEtaleMorphismDef),
				Fwd(FieldEtaleSiteDef),
				Fwd(category.CategoryFromHomOperations),
				Fwd(functions.NormalizeOnComposeInner)),
			By(
				into,
				functions.NormalizeOnEqIff.At(
					U,
					junk,
					a.TermAs[Fun[A, A]]("σ ∘ τ"),
					a.TermAs[Fun[A, A]]("normalize_on(W, junk, σ) ∘ τ")),
				At(functions.NormalizeOnIn.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[A]()), W, junk, σ),
				functions.ComposeApply))
	}),
})}
