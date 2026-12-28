// padded_words.go — letters matched with the words over per-place alphabets
// by padding every unused coordinate.

package indexed_functions

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// PaddedWordEncoding — letters matched bijectively with the words over
// per-place alphabets by filling every unused coordinate with z. Agreement on
// the active coordinates gives equality of words, and each word determines
// its letter uniquely.
var PaddedWordEncoding = paddedWordEncodingThm{family.Add(registry.ProofEntry{
	Name: "PaddedWordEncoding",
	Key:  "prop_61690b71437627c0",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(B). " +
			"∀R:(B → set(A)). " +
			"∀L:(B → num). " +
			"∀z:A. " +
			"∀T:set(num). " +
			"∀f:(num → (B → num → A) → bool).",
		Hypotheses: []string{
			"∀D:(B → num → A). «valid»(D) ⇒ ∃!a:num. a ∈ T ∧ f(a, D)",
			"∀a:num. " +
				"    a ∈ T ⇒ " +
				"    ∃D:(B → num → A). " +
				"        «valid»(D) ∧ f(a, D) ∧ (∀F:(B → num → A). «valid»(F) ∧ f(a, F) ⇒ «agree»(F, D))",
			"∀a:num. ∀D F:(B → num → A). «agree»(D, F) ∧ f(a, D) ⇒ f(a, F)",
		},
		Conclusion: "∃g:(num → B → num → A). " +
			"    image(g, T) = «words» ∧ injective_on(T, g) ∧ (∀a:num. a ∈ T ⇒ f(a, g(a)))",
		Abbrev: Abbrev{
			{Name: "valid", Text: "λD:(B → num → A). ∀P:B. P ∈ S ⇒ ∀i:num. i < L(P) ⇒ D(P, i) ∈ R(P)"},
			{Name: "agree", Text: "λD F:(B → num → A). ∀P:B. P ∈ S ⇒ ∀i:num. i < L(P) ⇒ D(P, i) = F(P, i)"},
			{Name: "words", Text: "indexed_functions(S, " +
				"    λP:B. λj:num. z, " +
				"    λP:B. indexed_functions({i:num | i < L(P)}, λi:num. z, λi:num. R(P)))"},
			{Name: "pad", Text: "λD:(B → num → A). λP:B. " +
				"    COND(P ∈ S, λi:num. COND(i < L(P), D(P, i), z), λi:num. z)"},
			{Name: "code", Text: "λa:num. λD:(B → num → A). " +
				"    D ∈ «words» ∧ f(a, D) ∧ (∀F:(B → num → A). F ∈ «words» ∧ f(a, F) ⇒ F = D)"},
		},
	},
		func(
			a *Argument,
			S *Expr[Set[B]],
			R *Arrow[B, Set[A]],
			L *Arrow[B, Nat],
			z *Expr[A],
			T *Expr[Set[Nat]],
			f *Arrow2[Nat, Fun2[B, Nat, A], Bool],
			uniqueLetter, digits, respects Fact,
		) {
			valid := a.Have(
				"Every word has admissible active digits",
				"∀D:(B → num → A). D ∈ «words» ⇒ «valid»(D)",
				Unfold(IndexedFunctionsDef),
				BySets())
			extensional := a.Have(
				"Words agreeing on the active digits coincide everywhere",
				"∀D F:(B → num → A). D ∈ «words» ∧ F ∈ «words» ∧ «agree»(D, F) ⇒ D = F",
				Unfold(IndexedFunctionsDef),
				BySets())
			padding := a.Have(
				"Padding makes a word without changing any active digit",
				"∀D:(B → num → A). «valid»(D) ⇒ «pad»(D) ∈ «words» ∧ «agree»(D, «pad»(D))",
				Unfold(IndexedFunctionsDef),
				BySets())

			each := a.Have(
				"Each letter has a unique word",
				"∀a:num. a ∈ T ⇒ ∃E:(B → num → A). «code»(a, E)",
				Derive(func(b *Argument) {
					letter := b.FixAs[Nat]()
					inT := b.Assume()
					D, expansion := b.UnpackAs[Fun2[B, Nat, A]](GroupPremises(inT, digits.At(letter)))
					parts := b.Conjuncts(
						expansion,
						"The digits are admissible",
						"They represent the letter",
						"All representations agree on the active digits")
					admissible, represents, unique := parts[0], parts[1], parts[2]
					word := b.TermAs[Fun2[B, Nat, A]]("«pad»(D)")
					b.Take(word)
					b.Show(
						"The padded word is the unique representative",
						SplitConj(
							Case(
								"Padding preserves the represented letter",
								By(admissible, padding.At(D), represents, respects.At(letter, D, word))),
							Case(
								"No other word represents this letter",
								Derive(func(c *Argument) {
									F := c.FixAs[Fun2[B, Nat, A]]()
									other := c.Assume()
									same := c.Have(
										"The other word agrees with the original digits",
										"«agree»(F, D)",
										By(other, valid.At(F), unique.At(F)))
									c.Show(
										"Both words extend the same active digits",
										By(same, admissible, padding.At(D), other, extensional.At(F, word)))
								}))))
				}))
			g, codes := a.ObtainAs[Fun[Nat, Fun2[B, Nat, A]]](
				"Choose the unique word for each letter",
				"∃g:(num → B → num → A). ∀a:num. a ∈ T ⇒ «code»(a, g(a))",
				By(each))
			a.Take(g)
			a.Show(
				"The chosen words give the required bijection",
				SplitConjAll(
					Case(
						"Every word is the chosen word of its letter",
						BySets(codes, valid, uniqueLetter)),
					Case(
						"A shared word forces the two letters to agree",
						Unfold(functions.InjectiveOnDef),
						By(codes, valid, uniqueLetter)),
					Case(
						"Each letter is represented by its own word",
						By(codes))))
		}),
})}
