// Transport a lift of a field through an embedding into a larger object.

package field_etale_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldEtaleLiftEmbedding — a lift of U into M extends along an embedding
// of U into another object V. Transport the lift across the inverse onto
// the image field, extend to V there, and normalize the extension.
var FieldEtaleLiftEmbedding = fieldEtaleLiftEmbeddingThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleLiftEmbedding", Key: "prop_d7e40bc16777976b",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K U V:set(A). ∀f x:(A → A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"U ∈ field_etale_site(M, K).objects",
			"V ∈ field_etale_site(M, K).objects",
			"ring_homomorphism(«r»(U), «r»(V), f)",
			"∀a:A. a ∈ K ⇒ f(a) = a",
			"x ∈ field_etale_lifts(M, K, U)",
		},
		Conclusion: "∃y:(A → A). y ∈ field_etale_lifts(M, K, V) ∧ (∀a:A. a ∈ U ⇒ y(f(a)) = x(a))",
		Abbrev:     Abbrev{{Name: "transport", Text: "λa:A. x(inverse_on(U, f, a))"}},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, U, V *Expr[Set[A]],
		f, x *Arrow[A, A],
		closed, base, uObject, vObject, arrow, fixesK, lift Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		ring := a.TermAs[RingOps[A]]("field_ring(M)")
		ru := a.TermAs[RingOps[A]]("«r»(U)")
		rv := a.TermAs[RingOps[A]]("«r»(V)")
		image := a.TermAs[Set[A]]("image(f, U)")
		ri := a.TermAs[RingOps[A]]("«r»(image(f, U))")
		inv := a.TermAs[Fun[A, A]]("inverse_on(U, f)")
		sourceTarget := a.Have(
			"the two objects are subfields containing K, and V is finite over K",
			"subfield(M, U) ∧ K ⊆ U ∧ subfield(M, V) ∧ K ⊆ V ∧ finite_extension(M, K, V)",
			By(uObject, vObject, FieldEtaleObjectIff.At(M, K, U), FieldEtaleObjectIff.At(M, K, V)))
		liftData := a.Have(
			"the given lift is a ring homomorphism that fixes K",
			"ring_homomorphism(«r»(U), field_ring(M), x) ∧ (∀a:A. a ∈ K ⇒ x(a) = a)",
			BySets(a.Unfolded(lift, FieldEtaleLiftsDef)))
		ambientMap := a.Have(
			"followed by the inclusion of V into M, f maps U into M",
			"ring_homomorphism(«r»(U), field_ring(M), f)",
			By(
				arrow,
				sourceTarget,
				ring_homomorphism.SubfieldInclusionHom.Read(ambient).At(V),
				ring_homomorphism.RingHomCompose.At(ru, rv, ring, f, a.TermAs[Fun[A, A]]("λa:A. a"))))
		imageField := a.Have(
			"the image of U is a subfield and f is injective on U",
			"subfield(M, image(f, U)) ∧ injective_on(U, f)",
			By(
				ambient,
				sourceTarget,
				ambientMap,
				ring_homomorphism.SubfieldHomomorphismEmbedding.At(M, M, U, f)))
		between := a.Have(
			"the image contains K because f fixes K, and lies inside V",
			"K ⊆ image(f, U) ∧ image(f, U) ⊆ V",
			BySets(sourceTarget, fixesK, arrow, ring_homomorphism.MapIn.Read(arrow)))
		inverseMap := a.Have(
			"the inverse of f maps the image field back onto U",
			"ring_homomorphism(«r»(image(f, U)), «r»(U), inverse_on(U, f))",
			By(ambient, sourceTarget, ambientMap, ring_homomorphism.FieldEmbeddingInverse.At(M, M, U, f)))
		transport := a.Have(
			"the inverse followed by x transports the lift to the image field",
			"ring_homomorphism(«r»(image(f, U)), field_ring(M), «transport»)",
			By(liftData, inverseMap, ring_homomorphism.RingHomCompose.At(ri, ru, ring, inv, x)))
		finiteOverImage := a.Have(
			"V is finite over K, so over the image field between them",
			"finite_extension(M, image(f, U), V)",
			By(
				ambient,
				base,
				sourceTarget,
				imageField,
				between,
				field_extension.TowerFinite.Read(ambient).At(K, image, V)))
		g, extends := a.ObtainAs[Fun[A, A]](
			"extend the transported lift from the image field across V",
			"∃g:(A → A). "+
				"    ring_homomorphism(«r»(V), field_ring(M), g) ∧ "+
				"    (∀a:A. a ∈ image(f, U) ⇒ g(a) = x(inverse_on(U, f, a)))",
			By(
				ambient,
				closed,
				sourceTarget,
				imageField,
				between,
				finiteOverImage,
				transport,
				algebraic_closure.FiniteExtensionEmbedding.At(M, M, image, V, a.TermAs[Fun[A, A]]("«transport»"))))
		agrees := a.Have(
			"the extension recovers x after f",
			"∀a:A. a ∈ U ⇒ g(f(a)) = x(a)",
			BySets(imageField, extends, At(functions.InverseOnLeft, U, f), set_basic.InImage))
		fixed := a.Have(
			"g fixes K since f and x do",
			"∀a:A. a ∈ K ⇒ g(a) = a",
			By(sourceTarget, fixesK, agrees, liftData, set_basic.SubsetDef))
		normalized := a.TermAs[Fun[A, A]]("normalize_on(V, junk, g)")
		hom := a.Have(
			"normalized off V, g is still a ring homomorphism",
			"ring_homomorphism(«r»(V), field_ring(M), normalize_on(V, junk, g))",
			By(extends, ring_homomorphism.RingHomNormalize.At(rv, ring, a.TermAs[A]("junk"), g)))
		a.Take(normalized)
		a.Show(
			"the normalized extension is a lift of V and agrees with x after f",
			SplitConj(Case(
				"normalization fixes K and gives the required lift",
				Simp(Fwd(FieldEtaleLiftsDef)),
				BySets(
					fixed,
					sourceTarget,
					hom,
					functions.NormalizeOnIn,
					functions.NormalizeOnIdempotent,
					set_basic.SubsetDef)),
				Case(
					"values of f lie in V, where normalization preserves the extension",
					BySets(agrees, between, functions.NormalizeOnIn, set_basic.InImage))))
	}),
})}
