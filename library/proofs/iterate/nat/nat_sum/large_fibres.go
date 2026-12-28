// large_fibres.go — the values of a map on a part of a finite set counted from the sizes of its
// fibres: fibres of at least m points leave room for at most the m-th part of the set in values.

package nat_sum

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/registry"
)

// LargeFibresCount — on a part T of a finite set s, a map F whose fibre in s through each point of T
// has at least m points takes few values: m times their number is at most the size of s. The fibres
// over the values are disjoint parts of s: by finite induction on a set V of values whose fibres
// have at least m points, the points of s over V number at least m · card(V), a new value adding
// its fibre; and the points over the values F takes on T are points of s.
var LargeFibresCount = largeFibresCountThm{family.Add(registry.ProofEntry{
	Name: "LargeFibresCount",
	Key:  "prop_4e77bd50b54511a8",
	Build: family.Sections(Statement{
		Binders: "∀s T:set(A). ∀F:(A → B). ∀m:num.",
		Hypotheses: []string{
			"finite(s)",
			"T ⊆ s",
			"∀x:A. x ∈ T ⇒ m ≤ card({y:A | y ∈ s ∧ F(y) = F(x)})",
		},
		Conclusion: "m * card(image(F, T)) ≤ card(s)",
		Abbrev: Abbrev{
			// The fibre of F in s over the value c.
			{Name: "fibre", Text: "λc:B. {y:A | y ∈ s ∧ F(y) = c}"},
			// The points of s over a set u of values.
			{Name: "part", Text: "λu:set(B). {y:A | y ∈ s ∧ F(y) ∈ u}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Over a finite set V of values whose fibres have at least m points, s has at least
		// m · card(V) points.
		overValues := ctx.Lemma(Statement{
			Binders: "∀s:set(A). ∀F:(A → B). ∀m:num. ∀V:set(B).",
			Hypotheses: []string{
				"finite(s)",
				"finite(V)",
				"∀c:B. c ∈ V ⇒ m ≤ card(«fibre»(c))",
			},
			Conclusion: "m * card(V) ≤ card(«part»(V))",
		}, func(
			a *Argument,
			s *Expr[Set[A]],
			F *Arrow[A, B],
			m *Expr[Nat],
			V *Expr[Set[B]],
			finiteS, finiteV, large Fact,
		) {
			a.Show(
				"finite induction on the values counts the points over V",
				ByInduction(finite_set.FiniteInductFreshOn, finiteV, large,
					Case(
						"no value, nothing to count",
						Derive(func(b *Argument) {
							noValue := b.Have(
								"the empty set of values has no member",
								"card(∅⟨A:B⟩) = 0",
								By(cardinality.CardClauses))
							b.Show(
								"and m times 0 is 0",
								ByArith(noValue))
						})),
					Case(
						"a new value adds its fibre, of at least m points",
						Derive(func(b *Argument) {
							b.FixAs[B]("c")
							b.FixAs[Set[B]]("u")
							carried := b.Conjuncts(
								b.Assume(),
								"the points over u number at least m · card(u)",
								"c is new to u",
								"u is finite",
								"the fibre over c has at least m points",
								"so has every fibre over u")
							partLarge, fresh, finiteU, fibreLarge := carried[0], carried[1], carried[2], carried[3]
							fibreSet := b.TermAs[Set[A]]("«fibre»(c)")
							partSet := b.TermAs[Set[A]]("«part»(u)")
							grown := b.Have(
								"the points over insert(c, u) are the fibre over c beside the points over u",
								"«part»(insert(c, u)) = «fibre»(c) ∪ «part»(u)",
								BySets())
							apart := b.Have(
								"which share no point, c being new to u",
								"«fibre»(c) ∩ «part»(u) = ∅",
								BySets(fresh))
							finiteParts := b.Have(
								"both are finite, parts of s cut out by a condition",
								"finite(«fibre»(c)) ∧ finite(«part»(u))",
								By(
									finiteS,
									finite_set.FiniteRestrict.At(s, b.TermAs[Set[A]]("λy:A. F(y) = c")),
									finite_set.FiniteRestrict.At(s, b.TermAs[Set[A]]("λy:A. F(y) ∈ u"))))
							added := b.Have(
								"so their sizes add",
								"card(«fibre»(c) ∪ «part»(u)) = card(«fibre»(c)) + card(«part»(u))",
								By(apart, finiteParts, cardinality.CardUnion.At(fibreSet, partSet)))
							larger := b.Have(
								"and the new value counts once more",
								"card(insert(c, u)) = suc(card(u))",
								By(finiteU, fresh, cardinality.CardClauses))
							b.Show(
								"one more value, at least m more points",
								grown.Rw(),
								ByArith(fibreLarge, partLarge, added, larger))
						}))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			s, T *Expr[Set[A]],
			F *Arrow[A, B],
			m *Expr[Nat],
			finiteS, inside, large Fact,
		) {
			values := a.TermAs[Set[B]]("image(F, T)")
			finiteValues := a.Have(
				"F takes finitely many values on T, a part of the finite set s",
				"finite(image(F, T))",
				By(finiteS, inside, finite_set.FiniteSubset.At(T, s), finite_set.FiniteImage.At(F, T)))
			each := a.Have(
				"the fibre over a value on T has at least m points",
				"∀c:B. c ∈ image(F, T) ⇒ m ≤ card(«fibre»(c))",
				Derive(func(b *Argument) {
					b.FixAs[B]("c")
					isValue := b.Assume()
					x, taken := b.ObtainAs[A](
						"a point of T where F takes the value c",
						"∃x:A. x ∈ T ∧ c = F(x)",
						BySets(isValue))
					b.Show(
						"whose fibre is the fibre over c",
						By(large.At(x), taken))
				}))
			counted := a.Have(
				"so the points of s over the values on T number at least m for each value",
				"m * card(image(F, T)) ≤ card(«part»(image(F, T)))",
				By(finiteS, finiteValues, each, At(overValues, s, F, m, values)))
			within := a.Have(
				"and they are points of s",
				"card(«part»(image(F, T))) ≤ card(s)",
				BySets(finiteS, cardinality.CardSubset.At(a.TermAs[Set[A]]("«part»(image(F, T))"), s)))
			a.Show(
				"so s has at least m points for each value",
				ByArith(counted, within))
		})
	}),
})}
