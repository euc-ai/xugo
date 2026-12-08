// Subfields generated inside a finite separable extension are objects of the site.

package field_etale_site

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_element"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldEtaleAdjoinObject — the field generated over K by a subset of an
// object W is an intermediate field of the same finite separable extension.
var FieldEtaleAdjoinObject = fieldEtaleAdjoinObjectThm{family.Add(registry.ProofEntry{
	Name: "FieldEtaleAdjoinObject", Key: "prop_210afbebd388c5ff",
	Build: family.Theorem(Statement{
		Binders:    "∀M:field_on(A). ∀K W S:set(A).",
		Hypotheses: []string{"subfield(M, K)", "W ∈ field_etale_site(M, K).objects", "S ⊆ W"},
		Conclusion: "field_adjoin(M, K, S) ∈ field_etale_site(M, K).objects ∧ field_adjoin(M, K, S) ⊆ W",
	}, func(
		a *Argument,
		ambient field.FieldFact[on.M],
		K, W, S *Expr[Set[A]],
		base, object, subset Fact,
	) {
		M := a.TermAs[FieldOps[A]]("M")
		D := a.TermAs[Set[A]]("field_adjoin(M, K, S)")
		upper := a.Have(
			"W is a finite separable subfield containing K",
			"subfield(M, W) ∧ K ⊆ W ∧ finite_extension(M, K, W) ∧ (∀a:A. a ∈ W ⇒ separable_over(M, K, a))",
			By(object, FieldEtaleObjectIff.At(M, K, W)))
		inside := a.Have(
			"K and S lie in the ambient field",
			"K ⊆ M.carrier ∧ S ⊆ M.carrier",
			BySets(upper, subset, field.SubfieldSubset.At(M, W)))
		generated := a.Have(
			"the generated field contains K",
			"subfield(M, field_adjoin(M, K, S)) ∧ K ⊆ field_adjoin(M, K, S)",
			By(inside, algebraic_element.AdjoinSubfield.Read(ambient).At(K, S)))
		intermediate := a.Have(
			"the generated field lies in W by leastness",
			"field_adjoin(M, K, S) ⊆ W",
			By(upper, subset, algebraic_element.AdjoinLeast.Read(ambient).At(K, S, W)))
		finite := a.Have(
			"the intermediate extension has finite degree over K",
			"finite_extension(M, K, field_adjoin(M, K, S))",
			By(base, upper, generated, intermediate, field_extension.TowerFinite.Read(ambient).At(K, D, W)))
		separable := a.Have(
			"each element of the generated field belongs to the separable extension W",
			"∀a:A. a ∈ field_adjoin(M, K, S) ⇒ separable_over(M, K, a)",
			BySets(upper, intermediate))
		a.Show(
			"the generated field is a finite separable object, an intermediate field in W",
			By(generated, finite, separable, intermediate, FieldEtaleObjectIff.At(M, K, D)))
	}),
})}
