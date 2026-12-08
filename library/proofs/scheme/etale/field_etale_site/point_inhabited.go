// The base field and its inclusion give an element of the point.

package field_etale_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldEtalePointInhabited — for any subfield K of M, K is itself an object,
// finite over itself and Galois over itself (GaloisIffFixed: the automorphisms
// of K over K fix all of K), and its inclusion into M lifts the point.
var FieldEtalePointInhabited = fieldEtalePointInhabitedThm{family.Add(registry.ProofEntry{
	Name: "FieldEtalePointInhabited", Key: "prop_60fcf50c99e72886",
	Build: family.Theorem(Statement{
		Binders:    "∀M:field_on(A). ∀K:set(A).",
		Hypotheses: []string{"subfield(M, K)"},
		Conclusion: "∃U:set(A). ∃x:(A → A). " +
			"    U ∈ field_etale_site(M, K).objects ∧ x ∈ field_etale_lifts(M, K, U)",
	}, func(a *Argument, ambient field.FieldFact[on.M], K *Expr[Set[A]], base Fact) {
		M := a.TermAs[FieldOps[A]]("M")
		finite := a.Have(
			"K is finite over itself",
			"finite_extension(M, K, K)",
			By(base, field_extension.ExtensionOverItself.Read(ambient).At(K)))
		fixed := a.Have(
			"an automorphism of K over K fixes every element of K",
			"fixed_field(K, field_automorphisms(M, K, K)) = K",
			BySets(
				field_automorphism.FixedFieldDef.At(
					K, a.TermAs[Set[Permutation[A]]]("field_automorphisms(M, K, K)")),
				field_automorphism.FieldAutomorphismsDef.At(M, K, K)))
		galois := a.Have(
			"so K is Galois over itself",
			"galois_over(M, K, K)",
			By(
				base,
				finite,
				fixed,
				set_order.SubsetRefl.At(K),
				galois_correspondence.GaloisIffFixed.Read(ambient).At(K, K)))
		object := a.Have(
			"K is a finite separable extension of itself, an object",
			"K ∈ field_etale_site(M, K).objects",
			By(
				set_order.SubsetRefl.At(K),
				base,
				finite,
				galois,
				galois_correspondence.GaloisOverDef.At(M, K, K),
				FieldEtaleObjectIff.At(M, K, K)))
		a.Take(K)
		a.Take(a.TermAs[Fun[A, A]]("normalize_on(K, junk, λa:A. a)"))
		a.Show(
			"the normalized inclusion of K is a lift over this object",
			By(object, FieldEtaleInclusionLift.Read(ambient).At(K, K)))
	}),
})}
