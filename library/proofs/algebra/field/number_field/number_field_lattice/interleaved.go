// interleaved.go — interleaved lists, the first s entries and then t pairs:
// the list itself, the pair an index past s belongs to, and a sum along a
// listing of a finite set.

package number_field_lattice

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// InterleavedList — a list may be given its first s entries by f and then,
// pair by pair, the entries g(l) and h(l) at s + 2l and s + 2l + 1: past s,
// the quotient of i − s by 2 names the pair and the remainder the entry.
var InterleavedList = interleavedListThm{family.Add(registry.ProofEntry{
	Name: "InterleavedList",
	Key:  "prop_a850a3eee470f17f",
	Build: family.Theorem(
		"∀s:num. ∀f g h:(num → A). ∃F:(num → A). "+
			"    (∀i:num. i < s ⇒ F(i) = f(i)) ∧ (∀l:num. F(s + 2 * l) = g(l) ∧ F(s + 2 * l + 1) = h(l))",
		func(a *Argument, s *Expr[Nat], f, g, h *Arrow[Nat, A]) {
			halves := a.Have(
				"2l and 2l + 1 both have quotient l by 2, with remainders 0 and 1",
				"∀l:num. div(2 * l, 2) = l ∧ rem(2 * l, 2) = 0 ∧ div(2 * l + 1, 2) = l ∧ rem(2 * l + 1, 2) = 1",
				Derive(func(b *Argument) {
					l := b.FixAs[Nat]("l")
					two := b.TermAs[Nat]("2")
					b.Show(
						"division with remainder is unique",
						ByArith(
							nat_div_mod.DivModUniq.At(b.TermAs[Nat]("2 * l"), two, l, b.TermAs[Nat]("0")),
							nat_div_mod.DivModUniq.At(b.TermAs[Nat]("2 * l + 1"), two, l, b.TermAs[Nat]("1"))))
				}))
			a.Take(a.TermAs[Fun[Nat, A]](
				"λi:num. COND(i < s, f(i), COND(rem(i - s, 2) = 0, g(div(i - s, 2)), h(div(i - s, 2))))"))
			a.Show(
				"below s the list reads f; at s + 2l and s + 2l + 1 it reads g(l) and h(l)",
				SplitConjAll(
					Case(
						"below s it reads f",
						ByArith(halves)),
					Case(
						"at the pair l it reads g(l), then h(l)",
						Derive(func(b *Argument) {
							l := b.FixAs[Nat]("l")
							b.Show(
								"(s + 2l) − s = 2l, and 2l and 2l + 1 have quotient l",
								ByArith(halves.At(l)))
						}))))
		}),
})}

// PairIndex — an index from s up to s + 2t is s + 2l or s + 2l + 1 for some
// l < t, the quotient of its distance from s by 2.
var PairIndex = pairIndexThm{family.Add(registry.ProofEntry{
	Name: "PairIndex",
	Key:  "prop_22dcaa5120b995ec",
	Build: family.Theorem(Statement{
		Binders: "∀s t i:num.",
		Hypotheses: []string{
			"s ≤ i",
			"i < s + 2 * t",
		},
		Conclusion: "∃l:num. l < t ∧ (i = s + 2 * l ∨ i = s + 2 * l + 1)",
	}, func(a *Argument, s, t, i *Expr[Nat], h Fact) {
		a.Take(a.TermAs[Nat]("div(i - s, 2)"))
		a.Show(
			"i − s is twice its quotient by 2, plus a remainder below 2",
			ByArith(h, nat_div_mod.Division.At(a.TermAs[Nat]("i - s"), a.TermAs[Nat]("2"))))
	}),
})}

// SumAlongListing — a finite set over which every product is the product along
// a list of s entries followed by t more has its sums along the same list.
// PlacesEnumerated splits the products over the places and nothing else, so the
// sums are carried to products by the exponential: the sum of g exponentiates
// to the product of exp∘g, which splits along the list, and the exponential is
// one-to-one.
var SumAlongListing = sumAlongListingThm{family.Add(registry.ProofEntry{
	Name: "SumAlongListing",
	Key:  "prop_a54011279ef1386f",
	Build: family.Theorem(Statement{
		Binders: "∀S:set(A). ∀s t:num. ∀p:(num → A). ∀g:(A → real).",
		Hypotheses: []string{
			"finite(S)",
			"∀f:(A → real). Π_{u∈S} f(u) = (Π_{i<s} f(p(i))) * Π_{l<t} f(p(s + l))",
		},
		Conclusion: "Σ_{u∈S} g(u) = Σ_{i<s} g(p(i)) + Σ_{l<t} g(p(s + l))",
	}, func(
		a *Argument,
		S *Expr[Set[A]],
		s, t *Expr[Nat],
		p *Arrow[Nat, A],
		g *Arrow[A, Real],
		finite, products Fact,
	) {
		exponentials := a.Have(
			"the exponential of the sum is the product of exp(g) along the list",
			"exp(Σ_{u∈S} g(u)) = exp(Σ_{i<s} g(p(i)) + Σ_{l<t} g(p(s + l)))",
			By(
				finite,
				products.At(a.TermAs[Fun[A, Real]]("λu:A. exp(g(u))")),
				real_exp_log.ProductExp.At(S, g),
				real_exp_log.ProductExp.At(
					a.TermAs[Set[Nat]]("{i:num | i < s}"), a.TermAs[Fun[Nat, Real]]("λi:num. g(p(i))")),
				real_exp_log.ProductExp.At(
					a.TermAs[Set[Nat]]("{l:num | l < t}"), a.TermAs[Fun[Nat, Real]]("λl:num. g(p(s + l))")),
				num_segment.FiniteBelowStrict,
				real_exp_log.ExpAdd))
		a.Show(
			"the exponential is one-to-one",
			By(exponentials, real_exp_log.ExpInjective))
	}),
})}
