package catalog_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// TagCount — the tags over finitely many descriptors, each with at most n alternatives, are
// finitely many, at most n for each descriptor. Over a descriptor x lie the tags (x, i) with i
// below its number of alternatives, the image of the numbers below m(x), so the tags are counted
// by their descriptor (CardFibresBound).
var TagCount = tagCountThm{family.Add(registry.ProofEntry{
	Name: "TagCount",
	Key:  "prop_2b6cb9bb3b302008",
	Reading: "X₀ is the set of descriptors and m(x) the number of alternatives of x; a tag is " +
		"a pair (x, i) of a descriptor of X₀ and a number i < m(x), as in CatalogConfigurations.",
	Build: family.Theorem(Statement{
		Binders: "∀X₀:set(C). ∀m:(C → num). ∀n:num.",
		Hypotheses: []string{
			"finite(X₀)",
			"∀x:C. x ∈ X₀ ⇒ m(x) ≤ n",
		},
		Conclusion: "finite(«tags») ∧ card(«tags») ≤ card(X₀) * n",
		Abbrev: Abbrev{
			{Name: "tags", Text: "{c:prod(C, num) | fst(c) ∈ X₀ ∧ snd(c) < m(fst(c))}"},
		},
	},
		func(
			a *Argument,
			X0 *Expr[Set[C]],
			m *Arrow[C, Nat],
			n *Expr[Nat],
			finiteX, alternatives Fact,
		) {
			fibres := a.Have(
				"over a descriptor x lie the tags (x, i) with i < m(x), at most n of them",
				Statement{
					Binders: "∀x:C.",
					Hypotheses: []string{
						"x ∈ X₀",
					},
					Conclusion: "finite({c:prod(C, num) | c ∈ «tags» ∧ fst(c) = x}) ∧ " +
						"card({c:prod(C, num) | c ∈ «tags» ∧ fst(c) = x}) ≤ n",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[C]("x")
					inX := b.Assume()
					below := b.TermAs[Set[Nat]]("{i:num | i < m(x)}")
					counted := b.Have(
						"the numbers below m(x) are m(x) ≤ n",
						"finite({i:num | i < m(x)}) ∧ card({i:num | i < m(x)}) ≤ n",
						ByArith(
							alternatives.At(x),
							inX,
							num_segment.FiniteBelowStrict.At(m.Apply(x)),
							num_segment.CardBelowStrict.At(m.Apply(x))))
					b.Show(
						"and a tag over x is the pair of x with its second coordinate",
						BySets(
							counted,
							cardinality.BoundedCountOfImage.At(b.TermAs[Fun[Nat, Prod[C, Nat]]]("λi:num. (x, i)"), below, n),
							cardinality.BoundedCountOfSubset.At(
								b.TermAs[Set[Prod[C, Nat]]]("{c:prod(C, num) | c ∈ «tags» ∧ fst(c) = x}"),
								b.TermAs[Set[Prod[C, Nat]]]("image(λi:num. (x, i), {i:num | i < m(x)})"),
								n),
							pairs.PairEta))
				}))
			a.Show(
				"grouped by their descriptor, the tags are counted by fibres",
				By(
					finiteX,
					fibres,
					nat_sum.CardFibresBound.At(
						a.TermAs[Set[Prod[C, Nat]]]("«tags»"),
						X0,
						a.TermAs[Fun[Prod[C, Nat], C]]("λc:prod(C, num). fst(c)"),
						n)))
		}),
})}

// CatalogKeys — the new windows of a catalog over finitely many descriptors can be keyed dart by
// dart as CatalogConfigurations asks: every stub of a new window keeps the key of the stub of its
// descriptor, the key at the partner of an internal dart is the key at the dart reversed, and no
// other port of any new record carries the key of an internal dart. A descriptor has at most as
// many alternatives as all of them together, so the tags are finitely many (TagCount), and
// SocketTagging keys the windows of the tags with the old keys prescribed at the stubs.
var CatalogKeys = catalogKeysThm{family.Add(registry.ProofEntry{
	Name: "CatalogKeys",
	Key:  "prop_a3a6037dc55e3ca6",
	Reading: "A descriptor x of X₀ has the stubs b(x, i), i < s(x), and its vertex u " +
		"carries the old record ρ(x, u), with socket keys κ. The alternative j < m(x) of x " +
		"has the tag (x, j), the window U₁((x, j)) with port map τ₁ and stubs b₁, and a " +
		"new record is a tag with a vertex of its window; κ₁ keys the four ports of the " +
		"new records. The three conclusions are the key hypotheses of CatalogConfigurations.",
	Build: family.Theorem(Statement{
		Binders: "∀κ:(A → num → prod(num, num)). " +
			"∀X₀:set(C). " +
			"∀s:(C → num). " +
			"∀b:(C → num → prod(num, num)). " +
			"∀ρ:(C → num → A). " +
			"∀m:(C → num). " +
			"∀U₁:(prod(C, num) → set(num)). " +
			"∀τ₁:(prod(C, num) → prod(num, num) → prod(num, num)). " +
			"∀b₁:(prod(C, num) → num → prod(num, num)).",
		Hypotheses: []string{
			"finite(X₀)",
			"∀c:prod(C, num). c ∈ «tags» ⇒ port_window(U₁(c), τ₁(c), s(fst(c)), b₁(c))",
		},
		Conclusion: "∃κ₁:(prod(prod(C, num), num) → num → prod(num, num)). " +
			"    (∀c:prod(C, num). ∀d:prod(num, num). " +
			"        c ∈ «tags» ∧ d ∈ port_darts(U₁(c)) ∧ d ∉ port_boundary(s(fst(c)), b₁(c)) ⇒ " +
			"        κ₁((c, fst(τ₁(c, d))), snd(τ₁(c, d))) = pair_swap(κ₁((c, fst(d)), snd(d)))) ∧ " +
			"    (∀c:prod(C, num). ∀d:prod(num, num). ∀r:prod(prod(C, num), num). ∀p:num. " +
			"        c ∈ «tags» ∧ " +
			"        d ∈ port_darts(U₁(c)) ∧ " +
			"        d ∉ port_boundary(s(fst(c)), b₁(c)) ∧ " +
			"        r ∈ «records» ∧ " +
			"        p < 4 ∧ " +
			"        κ₁(r, p) = κ₁((c, fst(d)), snd(d)) ⇒ " +
			"        r = (c, fst(d)) ∧ p = snd(d)) ∧ " +
			"    (∀c:prod(C, num). ∀i:num. " +
			"        c ∈ «tags» ∧ i < s(fst(c)) ⇒ " +
			"        κ₁((c, fst(b₁(c, i))), snd(b₁(c, i))) = " +
			"        κ(ρ(fst(c), fst(b(fst(c), i))), snd(b(fst(c), i))))",
		Abbrev: Abbrev{
			{Name: "tags", Text: "{c:prod(C, num) | fst(c) ∈ X₀ ∧ snd(c) < m(fst(c))}"},
			{Name: "records", Text: "{r:prod(prod(C, num), num) | fst(r) ∈ «tags» ∧ snd(r) ∈ U₁(fst(r))}"},
		},
	},
		func(
			a *Argument,
			κ *Arrow2[A, Nat, Prod[Nat, Nat]],
			X0 *Expr[Set[C]],
			s *Arrow[C, Nat],
			b *Arrow2[C, Nat, Prod[Nat, Nat]],
			ρ *Arrow2[C, Nat, A],
			m *Arrow[C, Nat],
			U1 *Arrow[Prod[C, Nat], Set[Nat]],
			τ1 *Arrow2[Prod[C, Nat], Prod[Nat, Nat], Prod[Nat, Nat]],
			b1 *Arrow2[Prod[C, Nat], Nat, Prod[Nat, Nat]],
			finiteX, windows Fact,
		) {
			total := a.TermAs[Nat]("Σ_{z∈X₀} m(z)")
			bound := a.Have(
				"a descriptor has at most as many alternatives as all descriptors together",
				"∀x:C. x ∈ X₀ ⇒ m(x) ≤ Σ_{z∈X₀} m(z)",
				Derive(func(c *Argument) {
					x := c.FixAs[C]("x")
					inX := c.Assume()
					c.Show(
						"a term of a finite sum is at most the sum",
						By(finiteX, inX, nat_sum.TermLeSum.At(m, X0, x)))
				}))
			finiteTags := a.Have(
				"so the tags are finitely many",
				"finite(«tags»)",
				By(finiteX, bound, At(TagCount, X0, m, total)))
			a.Show(
				"key the windows of the tags, the old keys prescribed at the stubs",
				By(
					finiteTags,
					windows,
					At(
						SocketTagging,
						a.TermAs[Set[Prod[C, Nat]]]("«tags»"),
						U1,
						τ1,
						a.TermAs[Fun[Prod[C, Nat], Nat]]("λc:prod(C, num). s(fst(c))"),
						b1,
						a.TermAs[Fun2[Prod[C, Nat], Nat, Prod[Nat, Nat]]](
							"λc:prod(C, num). λi:num. κ(ρ(fst(c), fst(b(fst(c), i))), snd(b(fst(c), i)))"))))
		}),
})}
