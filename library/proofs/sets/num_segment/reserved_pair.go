package num_segment

import (
	. "github.com/euc-ai/xugo/library/authoring"
	card "github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/registry"
)

// AddressesAfterTwo — every finite index set has distinct addresses in a
// finite initial segment with zero and one reserved for other coordinates.
var AddressesAfterTwo = addressesAfterTwoThm{family.Add(registry.ProofEntry{
	Name: "AddressesAfterTwo",
	Key:  "prop_2430c5b6b3594002",
	Build: family.Theorem(Statement{Abbrev: Abbrev{{Name: "extended", Text: "{j:num|j<2+card(E)}"}},
		Binders: "∀E:set(A).", Hypotheses: []string{"finite(E)"},
		Conclusion: "∃S:set(num). ∃f:(A→num). " +
			"    finite(S) ∧ 0∈S ∧ 1∈S ∧ injective_on(E,f) ∧ (∀e:A. e∈E ⇒ f(e)∈S ∧ f(e)≠0 ∧ f(e)≠1)",
	}, func(a *Argument, E *Expr[Set[A]], finite Fact) {
		end := a.TermAs[Nat]("2+card(E)")
		S := a.TermAs[Set[Nat]]("«extended»")
		f, numbered := a.ObtainAs[Fun[A, Nat]](
			"number E one-to-one from two on",
			"∃f:(A→num). injective_on(E,f) ∧ (∀e:A. e∈E ⇒ 2≤f(e) ∧ f(e)<2+card(E))",
			By(finite, At(FiniteNumberingFrom, E, a.TermAs[Nat]("2"))),
			Named("f"))
		parts := a.Conjuncts(
			numbered,
			"the numbering is one-to-one",
			"its numbers lie from two on, below 2 + card(E)")
		bounds := a.Have(
			"the numbers lie in the larger interval and avoid zero and one",
			"∀e:A. e∈E ⇒ f(e)∈«extended» ∧ f(e)≠0 ∧ f(e)≠1",
			Derive(func(b *Argument) {
				e := b.FixAs[A]("e")
				mem := b.Assume()
				v := b.Have(
					"a number from two on is neither zero nor one",
					"f(e)<2+card(E) ∧ f(e)≠0 ∧ f(e)≠1",
					ByArith(mem, parts[1].At(e)))
				b.Show(
					"read these bounds as segment membership",
					BySets(v))
			}))
		ext := a.Have(
			"the larger address interval is finite",
			"finite(«extended»)",
			By(HasSizeBelowStrict.At(end), card.HasSizeDef.At(S, end)))
		lt := a.Have(
			"the first two slots are present even for an empty index set",
			"0<2+card(E) ∧ 1<2+card(E)",
			ByArith())
		reserved := a.Have(
			"zero and one belong to the segment",
			"0∈«extended» ∧ 1∈«extended»",
			BySets(lt))
		a.Take(S)
		a.Take(f)
		a.Show(
			"use the numbering in the extended segment",
			By(ext, reserved, parts[0], bounds))
	}),
})}
