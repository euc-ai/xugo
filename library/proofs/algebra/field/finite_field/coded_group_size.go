// coded_group_size.go — the size of a group of naturals coded by vectors
// over a finite field: a bijection with the vectors supported below N
// gives card(F)^N elements.

package finite_field

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// CodedGroupSize — a group X of naturals that ψ puts in bijection with the
// vectors over a finite field F supported below N has card(F)^N elements:
// the image of ψ is the set of those vectors, which has card(F)^N members,
// and an injection carries the size back to X.
var CodedGroupSize = codedGroupSizeThm{family.Add(registry.ProofEntry{
	Name: "CodedGroupSize",
	Key:  "prop_5b48fd4ba76df956",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_ops(num). ∀N:num. ∀X:group_ops(num). ∀ψ:(num → num → num).",
		Hypotheses: []string{
			"finite(F.carrier)",
			"∀a:num. " +
				"    a ∈ X.carrier ⇒ (∀i:num. i < N ⇒ ψ(a, i) ∈ F.carrier) ∧ (∀i:num. N ≤ i ⇒ ψ(a, i) = F.zero)",
			"∀v:(num → num). " +
				"    (∀i:num. i < N ⇒ v(i) ∈ F.carrier) ∧ (∀i:num. N ≤ i ⇒ v(i) = F.zero) ⇒ " +
				"    ∃a:num. a ∈ X.carrier ∧ ψ(a) = v",
			"∀a c:num. a ∈ X.carrier ∧ c ∈ X.carrier ∧ ψ(a) = ψ(c) ⇒ a = c",
		},
		Conclusion: "finite(X.carrier) ∧ card(X.carrier) = «count»",
		Abbrev: Abbrev{
			{Name: "vectors", Text: "{v:(num → num) | " +
				"    (∀i:num. i ∈ «residues»(N) ⇒ v(i) ∈ F.carrier) ∧ " +
				"    (∀i:num. i ∉ «residues»(N) ⇒ v(i) = F.zero)}"},
			{Name: "count", Text: "card(F.carrier) ^ N"},
		},
	}, func(
		a *Argument,
		F *Expr[FieldOps[Nat]],
		N *Expr[Nat],
		X *Expr[GroupOps[Nat]],
		ψ *Arrow2[Nat, Nat, Nat],
		finiteF, padded, onto, unique Fact,
	) {
		injective := a.Have(
			"distinct letters have distinct vectors",
			"injective_on(X.carrier, ψ)",
			By(unique, functions.InjectiveOnDef))
		vectors := a.Have(
			"the image consists of all choices of coefficients below N, padded with zero from N onwards",
			"image(ψ, X.carrier) = «vectors»",
			BySets(Normalized, padded, onto, nat_order.NotLessThan))
		imageSize := a.Have(
			"the N coordinates each admit every coefficient in F",
			"has_size(image(ψ, X.carrier), «count»)",
			vectors.Rw(),
			By(finiteF, num_segment.HasSizeBelowStrict, cardinality.FiniteHasSize, cardinality.HasSizeFunspace))
		count := a.TermAs[Nat]("«count»")
		a.Show(
			"injectivity transfers the size of the image to the set of letters",
			By(
				imageSize,
				cardinality.HasSizeImageInjEq.Read(injective).At(count),
				cardinality.HasSizeDef.At(a.TermAs[Set[Nat]]("X.carrier"), count)))
	}),
})}
