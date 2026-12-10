// A union over a nonempty family of sets that agree recovers their common
// value, and the same pointwise for a family of functions; and two
// families that agree on the indices a union ranges over have one union.

package set_algebra

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// UnionOfConstantFamily — a nonempty family of sets each of which is η has
// union η.
var UnionOfConstantFamily = unionOfConstantFamilyThm{family.Add(registry.ProofEntry{
	Name: "UnionOfConstantFamily",
	Key:  "prop_3a1f92fe2e5833f0",
	Build: family.Theorem(Statement{
		Binders: "∀G:set(set(D)). ∀η:set(D).",
		Hypotheses: []string{
			"∃x:set(D). x ∈ G",
			"∀x:set(D). x ∈ G ⇒ x = η",
		},
		Conclusion: "⋃G = η",
	}, func(
		b *Argument,
		G *Expr[Set[Set[D]]],
		η *Expr[Set[D]],
		nonempty, constant Fact,
	) {
		x, in := b.UnpackAs[Set[D]](nonempty, "x")
		b.Show(
			"every point of the union is a point of η, and η is a member",
			BySets(in, constant, constant.At(x)))
	}),
})}

// UnionsOfAgreeingFamilies — if every member x of a nonempty set G gives a
// family g(x) of sets agreeing with s on Q, then s is the family that takes on
// Q the union of the values of the members and agrees with z off Q, where s
// does: on Q the union is of the one set s(i).
var UnionsOfAgreeingFamilies = unionsOfAgreeingFamiliesThm{family.Add(registry.ProofEntry{
	Name: "UnionsOfAgreeingFamilies",
	Key:  "prop_850b1e6d2f6f53c",
	Build: family.Theorem(Statement{
		Binders: "∀Q:set(I). ∀G:set(E). ∀g:(E → I → set(D)). ∀z s:(I → set(D)).",
		Hypotheses: []string{
			"∃x:E. x ∈ G",
			"∀x:E. x ∈ G ⇒ (∀i:I. i ∈ Q ⇒ g(x, i) = s(i))",
			"∀i:I. i ∉ Q ⇒ s(i) = z(i)",
		},
		Conclusion: "(λi:I. COND(i ∈ Q, ⋃{g(x, i):set(D) | x:E | x ∈ G}, z(i))) = s",
	}, func(
		b *Argument,
		Q *Expr[Set[I]],
		G *Expr[Set[E]],
		g *Arrow2[E, I, Set[D]],
		z, s *Arrow[I, Set[D]],
		nonempty, agree, outside Fact,
	) {
		b.Do(Funext())
		i := b.FixAs[I]("i")
		b.Cases(b.Term("i ∈ Q"))
		b.When(
			"on Q every member contributes the one set s(i)",
			func(c *Argument, inQ Fact) {
				values := c.Have(
					"the values of the members at i are the one set s(i)",
					"{g(x, i):set(D) | x:E | x ∈ G} = {s(i)}",
					Simp(Fwd(set_basic.Extension)),
					Derive(func(d *Argument) {
						d.FixAs[Set[D]]("y")
						d.Iff()
						d.Forward(
							"a value g(x, i) of a member x is s(i)",
							func(e *Argument, in Fact) {
								x, value := e.UnpackAs[E](in, "x")
								parts := e.Conjuncts(
									value,
									"x is a member",
									"y is its value at i")
								e.Show(
									"the member agrees with s on Q",
									BySets(parts[0], parts[1], inQ, agree.At(x)))
							})
						d.Backward(
							"s(i) is the value of any member",
							func(e *Argument, in Fact) {
								x, member := e.UnpackAs[E](nonempty, "x")
								e.Show(
									"the member x has the value s(i) at i",
									BySets(in, member, inQ, agree.At(x)))
							})
					}))
				c.Show(
					"so their union is s(i)",
					By(inQ, values, UnionsSing.At(s.Apply(i))))
			})
		b.Otherwise(
			"off Q both sides are z(i)",
			func(c *Argument, offQ Fact) {
				c.Show(
					"s agrees with z off Q",
					By(offQ, outside.At(i)))
			})
	}),
})}

// IndexedUnionsCongruence — a union over the indices j with P(j) reads its
// family at those indices only: two families that agree there have one
// union.
var IndexedUnionsCongruence = indexedUnionsCongruenceThm{family.Add(registry.ProofEntry{
	Name: "IndexedUnionsCongruence",
	Key:  "prop_d557771769ee9b26",
	Build: family.Theorem(Statement{
		Binders: "∀F G:(I → set(A)). ∀P:(I → bool).",
		Hypotheses: []string{
			"∀j:I. P(j) ⇒ F(j) = G(j)",
		},
		Conclusion: "⋃{F(j):set(A) | j:I | P(j)} = ⋃{G(j):set(A) | j:I | P(j)}",
	}, func(a *Argument, F, G *Arrow[I, Set[A]], P *Arrow[I, Bool], agree Fact) {
		a.Show(
			"a point of a set F(j) with P(j) is a point of G(j), and back",
			BySets(agree))
	}),
})}
