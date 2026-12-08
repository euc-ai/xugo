// Finite separable subfields retain their finiteness and separability under
// an embedding and admit common finite separable overfields.

package field_etale_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldEtaleImageObject — the image of a finite separable extension under
// a lift is another finite separable extension of the same base field.
var FieldEtaleImageObject = fieldEtaleImageObjectThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleImageObject", Key: "prop_27bb6f403a226f76",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K U:set(A). ∀x:(A → A).",
		Hypotheses: []string{"subfield(M, K)", "U ∈ field_etale_site(M, K).objects",
			"x ∈ field_etale_lifts(M, K, U)"},
		Conclusion: "image(x, U) ∈ field_etale_site(M, K).objects",
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, U *Expr[Set[A]],
		x *Arrow[A, A],
		base, object, lift Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		F := a.TermAs[FieldOps[A]]("restrict_field(M, U)")
		source := a.Have(
			"U is a finite separable subfield containing K",
			"subfield(M, U) ∧ K ⊆ U ∧ finite_extension(M, K, U) ∧ (∀a:A. a ∈ U ⇒ separable_over(M, K, a))",
			By(object, FieldEtaleObjectIff.At(M, K, U)))
		hom := a.Have(
			"the lift is a ring map fixing K",
			"ring_homomorphism(restrict_ring(field_ring(M), U), field_ring(M), x) ∧ (∀a:A. a ∈ K ⇒ x(a) = a)",
			BySets(a.Unfolded(lift, FieldEtaleLiftsDef)))
		subfields := a.Have(
			"both K and U are subfields of the field restricted to U",
			"field_on(restrict_field(M, U)) ∧ "+
				"subfield(restrict_field(M, U), K) ∧ "+
				"subfield(restrict_field(M, U), U)",
			By(
				ambient,
				base,
				source,
				field.SubfieldFieldOn.Read(ambient).At(U),
				field.SubfieldRestrict.At(M, U, K),
				field.CarrierSubfield.At(F)))
		fixed := a.Have(
			"the image of the base field is itself",
			"image(x, K) = K",
			BySets(hom))
		finite := a.Have(
			"the restricted field has finite degree over K",
			"finite_extension(restrict_field(M, U), K, U)",
			By(source, field_extension.FiniteExtensionDef, field.RestrictFieldRecords))
		embedding := a.Have(
			"x takes the restricted field into M",
			"ring_homomorphism(field_ring(restrict_field(M, U)), field_ring(M), x)",
			By(Normalized, hom, field.RestrictFieldRing.At(M, U)))
		imageFinite := a.Have(
			"transport of finite degree across the embedding gives a finite image",
			"finite_extension(M, K, image(x, U))",
			By(
				Normalized,
				ambient,
				subfields,
				embedding,
				source,
				finite,
				fixed,
				algebraic_element.FieldEmbeddingFiniteDegree.At(F, M, x, K, U)))
		imageField := a.Have(
			"the image is a subfield containing the fixed base",
			"subfield(M, image(x, U)) ∧ K ⊆ image(x, U)",
			BySets(
				ambient,
				source,
				base,
				hom,
				fixed,
				ring_homomorphism.SubfieldHomomorphismEmbedding.At(M, M, U, x)))
		separable := a.Have(
			"each element of the restricted field is separable over K",
			"∀a:A. a ∈ U ⇒ separable_over(restrict_field(M, U), K, a)",
			By(source, galois_correspondence.SeparableOverRestrictField))
		carried := a.Have(
			"field embeddings preserve separability over the image of K",
			"∀a:A. a ∈ U ⇒ separable_over(M, K, x(a))",
			Derive(func(b *Argument) {
				t := b.FixAs[A]("a")
				inside := b.Assume()
				b.Show(
					"apply separability transport to this element",
					By(
						Normalized,
						inside,
						ambient,
						subfields,
						embedding,
						fixed,
						separable,
						galois_correspondence.FieldEmbeddingSeparable.At(F, M, x, K, t)))
			}))
		imageSep := a.Have(
			"each image element has a separable preimage",
			"∀b:A. b ∈ image(x, U) ⇒ separable_over(M, K, b)",
			By(carried, set_basic.InImage))
		a.Show(
			"the image satisfies the defining conditions on an object",
			By(
				imageField,
				imageFinite,
				imageSep,
				FieldEtaleObjectIff.At(M, K, a.TermAs[Set[A]]("image(x, U)"))))
	}),
})}

// FieldEtaleCommonOverfield — two objects lie together in an object Galois
// over K: finitely many generators of the two are separable over K, so they
// lie in a finite Galois extension of K inside M
// (separable_closure.SeparableFiniteGalois), which holds both objects.
var FieldEtaleCommonOverfield = fieldEtaleCommonOverfieldThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleCommonOverfield",
	Key:  "prop_4c5cc95fdab1bb07",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K U V:set(A).",
		Hypotheses: []string{
			"algebraically_closed_field(M)",
			"subfield(M, K)",
			"U ∈ field_etale_site(M, K).objects",
			"V ∈ field_etale_site(M, K).objects",
		},
		Conclusion: "∃W:set(A). W ∈ field_etale_site(M, K).objects ∧ galois_over(M, K, W) ∧ U ⊆ W ∧ V ⊆ W",
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, U, V *Expr[Set[A]],
		closed, base, uObject, vObject Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		objects := a.Have(
			"the two objects are finite separable extensions of K inside M",
			"subfield(M, U) ∧ "+
				"K ⊆ U ∧ "+
				"finite_extension(M, K, U) ∧ "+
				"(∀a:A. a ∈ U ⇒ separable_over(M, K, a)) ∧ "+
				"subfield(M, V) ∧ "+
				"K ⊆ V ∧ "+
				"finite_extension(M, K, V) ∧ "+
				"(∀a:A. a ∈ V ⇒ separable_over(M, K, a))",
			By(uObject, vObject, FieldEtaleObjectIff.At(M, K, U), FieldEtaleObjectIff.At(M, K, V)))
		S, genU := a.ObtainAs[Set[A]](
			"take finitely many generators S of U over K",
			"∃S:set(A). finite(S) ∧ S ⊆ U ∧ field_adjoin(M, K, S) = U",
			By(base, objects, algebraic_element.FiniteExtensionFinitelyGenerated.Read(ambient).At(K, U)))
		T, genV := a.ObtainAs[Set[A]](
			"take finitely many generators T of V over K",
			"∃T:set(A). finite(T) ∧ T ⊆ V ∧ field_adjoin(M, K, T) = V",
			By(base, objects, algebraic_element.FiniteExtensionFinitelyGenerated.Read(ambient).At(K, V)))
		generators := a.TermAs[Set[A]]("S ∪ T")
		separable := a.Have(
			"the generators are finitely many members of M separable over K",
			"finite(S ∪ T) ∧ S ∪ T ⊆ separable_closure(M, K)",
			BySets(
				objects,
				genU,
				genV,
				field.SubfieldSubset.At(M, U),
				field.SubfieldSubset.At(M, V),
				finite_set.FiniteUnion.At(S, T),
				separable_closure.SeparableClosureDef.At(M, K)))
		W, level := a.ObtainAs[Set[A]](
			"so they lie in a finite Galois extension W of K",
			"∃W:set(A). "+
				"    subfield(M, W) ∧ K ⊆ W ∧ S ∪ T ⊆ W ∧ galois_over(M, K, W) ∧ W ⊆ separable_closure(M, K)",
			By(
				closed,
				base,
				separable,
				separable_closure.SeparableFiniteGalois.Read(ambient).At(K, generators)))
		generated := a.Have(
			"W is a subfield of M containing K and the generators",
			"subfield(M, W) ∧ K ⊆ W ∧ S ⊆ W ∧ T ⊆ W",
			BySets(level))
		fields := a.Have(
			"leastness of the fields generated by S and T puts U and V inside W",
			"U ⊆ W ∧ V ⊆ W",
			By(
				Normalized,
				ambient,
				genU,
				genV,
				generated,
				algebraic_element.AdjoinLeast.At(M, K, S, W),
				algebraic_element.AdjoinLeast.At(M, K, T, W)))
		object := a.Have(
			"a field Galois over K is a finite separable object",
			"W ∈ field_etale_site(M, K).objects",
			By(
				generated,
				level,
				galois_correspondence.GaloisOverDef.At(M, K, W),
				FieldEtaleObjectIff.At(M, K, W)))
		a.Take(W)
		a.Show(
			"this object is Galois over K and contains both fields",
			By(object, level, fields))
	}),
})}
