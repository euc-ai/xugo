// Equality of pushed lifts is tested on the underlying field embeddings.

package field_etale_site

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// FieldEtalePushEqIff — a pushed lift equals a normalized function exactly
// when the two underlying maps agree on the target field.
var FieldEtalePushEqIff = fieldEtalePushEqIffThm{family.Add(registry.ProofEntry{
	Name: "FieldEtalePushEqIff", Key: "prop_c832019e27607470",
	Build: family.Theorem(Statement{
		Binders:    "∀f:morphism_triple(set(A), A → A). ∀x y:(A → A).",
		Hypotheses: []string{"normalize_on(f.target, junk, x) = x"},
		Conclusion: "field_etale_push(f, y) = x ⇔ ∀a:A. a ∈ f.target ⇒ y(f.map(a)) = x(a)",
	}, func(
		a *Argument,
		f *Expr[MorphismTriple[Set[A], Fun[A, A]]],
		x, y *Arrow[A, A],
		normalized Fact,
	) {
		agree := a.Have(
			"the normalized composite agrees with the normalization "+
				"of x exactly when their restrictions coincide",
			"normalize_on(f.target, junk, y ∘ f.map) = normalize_on(f.target, junk, x) ⇔ "+
				"∀a:A. a ∈ f.target ⇒ y(f.map(a)) = x(a)",
			Simp(Fwd(functions.NormalizeOnEqIff), Fwd(functions.ComposeApply)),
			Basic())
		a.Show(
			"the function x is already normalized",
			Simp(Fwd(FieldEtalePushDef)),
			By(agree, normalized))
	}),
})}
