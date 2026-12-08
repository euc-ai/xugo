// A lift whose image lies in a second object gives an arrow from that object.

package field_etale_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldEtaleLiftArrow — if W contains the image of the lift x of U, then x
// defines a morphism from W to U pushing the inclusion of W to x.
var FieldEtaleLiftArrow = fieldEtaleLiftArrowThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleLiftArrow", Key: "prop_fef5808f921e9ffa",
	Build: family.Theorem(Statement{
		Binders: "∀M:field_on(A). ∀K U W:set(A). ∀x:(A → A).",
		Hypotheses: []string{
			"U ∈ field_etale_site(M, K).objects",
			"W ∈ field_etale_site(M, K).objects",
			"x ∈ field_etale_lifts(M, K, U)",
			"image(x, U) ⊆ W",
		},
		Conclusion: "field_etale_morphism(W, U, x) ∈ field_etale_site(M, K).morphisms ∧ " +
			"field_etale_morphism(W, U, x).source = W ∧ " +
			"field_etale_morphism(W, U, x).target = U ∧ " +
			"field_etale_push(field_etale_morphism(W, U, x), «inclusion») = x",
		Abbrev: Abbrev{{Name: "inclusion", Text: "normalize_on(W, junk, λa:A. a)"}},
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, U, W *Expr[Set[A]],
		x *Arrow[A, A],
		uObject, wObject, lift, imageIn Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		arrow := a.TermAs[MorphismTriple[Set[A], Fun[A, A]]]("field_etale_morphism(W, U, x)")
		inclusion := a.TermAs[Fun[A, A]]("«inclusion»")
		wField := a.Have(
			"W is a subfield",
			"subfield(M, W)",
			By(wObject, FieldEtaleObjectIff.At(M, K, W)))
		data := a.Have(
			"the lift is normalized and is a ring homomorphism fixing K",
			"ring_homomorphism(«r»(U), field_ring(M), x) ∧ "+
				"(∀a:A. a ∈ K ⇒ x(a) = a) ∧ "+
				"normalize_on(U, junk, x) = x",
			BySets(a.Unfolded(lift, FieldEtaleLiftsDef)))
		toW := a.Have(
			"corestrict the lift to the subring W that contains its image",
			"ring_homomorphism(«r»(U), «r»(W), x)",
			BySets(
				ambient,
				wField,
				data,
				imageIn,
				field.SubfieldSubring.Read(ambient).At(W),
				ring_homomorphism.RingHomCorestrict.At(
					a.TermAs[RingOps[A]]("«r»(U)"), a.TermAs[RingOps[A]]("field_ring(M)"), x, W),
				set_basic.InImage))
		frame := a.Have(
			"the endpoints are W and U, and the map is x by normalization",
			"field_etale_morphism(W, U, x).source = W ∧ "+
				"field_etale_morphism(W, U, x).target = U ∧ "+
				"field_etale_morphism(W, U, x).map = x",
			Simp(Fwd(FieldEtaleMorphismDef)),
			By(data))
		morphism := a.Have(
			"the corestricted embedding defines a morphism",
			"field_etale_morphism(W, U, x) ∈ field_etale_site(M, K).morphisms",
			By(uObject, wObject, data, toW, frame, FieldEtaleArrowIff.At(M, K, arrow)))
		values := a.Have(
			"x takes U into W",
			"∀a:A. a ∈ U ⇒ x(a) ∈ W",
			BySets(imageIn))
		agree := a.Have(
			"the inclusion of W fixes every value of x on U",
			"∀a:A. a ∈ U ⇒ «inclusion»(x(a)) = x(a)",
			Simp(Fwd(functions.NormalizeOnDef)),
			By(values))
		a.Show(
			"pushing the inclusion of W forward along the arrow gives x",
			By(morphism, frame, data, agree, FieldEtalePushEqIff.At(arrow, x, inclusion)))
	}),
})}
