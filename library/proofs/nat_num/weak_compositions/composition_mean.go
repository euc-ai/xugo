package weak_compositions

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/binomial"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// WeakCompositionsFinite bounds each part by the total, so the
// compositions lie in a finite space of functions on the first n indices.
var WeakCompositionsFinite = weakCompositionsFiniteThm{family.Add(registry.ProofEntry{
	Name: "WeakCompositionsFinite",
	Key:  "prop_ed2f12aca09ab450",
	Build: family.Theorem(Statement{
		Binders:    "∀n d:num.",
		Conclusion: "finite(weak_compositions(n, d))",
		Abbrev: Abbrev{
			{Name: "positions", Text: "{i:num | i < n}"},
			{Name: "box", Text: "{k:num → num | " +
				"    (∀i:num. i ∈ «positions» ⇒ k(i) ∈ {j:num | j ≤ d}) ∧ (∀i:num. i ∉ «positions» ⇒ k(i) = 0)}"},
		},
	}, func(b *Argument, n, d *Expr[Nat]) {
		zero := b.TermAs[Nat]("0")
		positions := b.TermAs[Set[Nat]]("«positions»")
		bounded := b.Have(
			"each composition takes values in the interval from "+
				"zero to its total and vanishes past the last position",
			"weak_compositions(n, d) ⊆ «box»",
			Simp(Fwd(WeakCompositionsDef), Fwd(set_basic.SubsetDef)),
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Nat]]("x")
				parts := c.Conjuncts(
					c.Assume(),
					"no entries past the last position",
					"the entries sum to d")
				bound := c.Have(
					"each entry is bounded by the sum",
					"∀i:num. i < n ⇒ x(i) ≤ d",
					Derive(func(e *Argument) {
						i := e.FixAs[Nat]()
						inside := e.Assume()
						e.Show(
							"the sum includes position i",
							BySets(
								inside,
								parts[1],
								num_segment.FiniteBelowStrict.At(n),
								nat_sum.TermLeSum.At(x, positions, i)))
					}))
				c.Show(
					"these bounds and the prescribed zeros give the required function",
					BySets(bound, parts[0], nat_order.NotLessThan))
			}))
		box := b.TermAs[Set[Fun[Nat, Nat]]]("«box»")
		b.Show(
			"the containing function space is finite",
			By(
				bounded,
				num_segment.FiniteBelowStrict.At(n),
				num_segment.FiniteBelow.At(d),
				cardinality.FiniteFunspace.At(positions, b.TermAs[Set[Nat]]("{j:num | j ≤ d}"), zero),
				finite_set.FiniteSubset.At(b.TermAs[Set[Fun[Nat, Nat]]]("weak_compositions(n, d)"), box)))
	}),
})}

// CompositionMeanPeel conditions the first part on being positive.
// Subtract g(0) so the zero parts contribute nothing, then remove a
// single star from the first part to sum over compositions of m.
var CompositionMeanPeel = compositionMeanPeelThm{family.Add(registry.ProofEntry{
	Name: "CompositionMeanPeel",
	Key:  "prop_33b6b509a5c6b128",
	Build: family.Theorem(Statement{
		Binders:    "∀n m:num. ∀g:(num → real).",
		Hypotheses: []string{"0 < n"},
		Conclusion: "(&n + &m) * composition_mean(n, m + 1, g) = " +
			"(&n - &1) * g(0) + (&m + &1) * composition_mean(n, m, λj:num. g(j + 1))",
		Abbrev: Abbrev{

			{Name: "next", Text: "weak_compositions(n, m + 1)"},
			{Name: "positive", Text: "{k:num → num | k ∈ «next» ∧ 1 ≤ k(0)}"},
			{Name: "centered", Text: "λk:(num → num). g(k(0)) - g(0)"},
		},
	}, func(a *Argument, n, m *Expr[Nat], g *Arrow[Nat, Real], nonempty Fact) {
		zero, one := a.TermAs[Nat]("0"), a.TermAs[Nat]("1")
		u, raise := a.LetAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]](
			"u", "λk:(num → num). λi:num. k(i) + COND(i = 0, 1, 0)")
		injective := a.Have(
			"adding one to the first part is injective",
			"injective_on(weak_compositions(n, m), u)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				b.FixAs[Fun[Nat, Nat]]("y")
				agree := b.Assume()
				b.Do(Funext())
				b.FixAs[Nat]("i")
				same := b.Have(
					"the raised entries agree at i",
					"u(x, i) = u(y, i)",
					By(Normalized, agree))
				b.Show(
					"cancel the common increment",
					ByArith(raise, same))
			}))
		bars := a.TermAs[Nat]("n - 1")
		into := a.Have(
			"the raised compositions have total m + 1 and a positive first part",
			"image(u, weak_compositions(n, m)) ⊆ «positive»",
			Simp(Fwd(set_image.ImageSubsetIff)),
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				parts := b.Conjuncts(
					b.Unfolded(b.Assume(), WeakCompositionsDef),
					"the tail vanishes",
					"the total is m")
				support := b.Have(
					"the changed position lies within the first n",
					"∀i:num. n ≤ i ⇒ u(x, i) = 0",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]()
						outside := c.Assume()
						c.Show(
							"every index beyond the last position is positive",
							ByArith(parts[0].At(i), nonempty, outside, raise))
					}))
				first := b.Have(
					"the first entry is positive",
					"1 ≤ u(x, 0)",
					ByArith(raise))
				total := b.Have(
					"the total rises by one",
					"sum({i:num | i < n}, u(x)) = m + 1",
					Derive(func(c *Argument) {
						tail := c.Have(
							"the remaining entries are unchanged",
							"(λi:num. u(x, i + 1)) = (λi:num. x(i + 1))",
							Funext(),
							Derive(func(e *Argument) {
								e.FixAs[Nat]()
								e.Show(
									"a successor misses position zero",
									ByArith(raise))
							}))
						c.Show(
							"split off the first entry in both sums",
							ByArith(
								nonempty,
								raise,
								tail,
								parts[1],
								nat_sum.SumBelowPeelFirst.At(bars, x),
								nat_sum.SumBelowPeelFirst.At(bars, c.TermAs[Fun[Nat, Nat]]("u(x)"))))
					}))
				b.Show(
					"the raised composition belongs to the positive part",
					Unfold(WeakCompositionsDef),
					BySets(support, first, total))
			}))
		next := a.TermAs[Nat]("m + 1")
		small := a.TermAs[Set[Fun[Nat, Nat]]]("weak_compositions(n, m)")
		large := a.TermAs[Set[Fun[Nat, Nat]]]("«next»")
		positive := a.TermAs[Set[Fun[Nat, Nat]]]("«positive»")
		count := a.Have(
			"choose the n − 1 bars among m + n − 1 places",
			"card(weak_compositions(n, m)) = binomial(m + n - 1, n - 1)",
			ByArith(nonempty, CompositionFirstPartTail.At(n, m, zero)))
		counts := a.Have(
			"requiring a positive first part at total m + 1 leaves as many choices as at total m",
			"card(«next») = binomial(m + n, n - 1) ∧ card(«positive») = card(weak_compositions(n, m))",
			ByArith(nonempty, count, CompositionFirstPartTail.At(n, next, one)))
		onto := a.Have(
			"the injection exhausts the positive part by equality of finite counts",
			"image(u, weak_compositions(n, m)) = «positive»",
			By(
				WeakCompositionsFinite.At(n, m),
				WeakCompositionsFinite.At(n, next),
				injective,
				into,
				counts,
				finite_set.FiniteRestrict.At(large, a.TermAs[Set[Fun[Nat, Nat]]]("λk:(num → num). 1 ≤ k(0)")),
				cardinality.CardImageInj.At(u, small),
				cardinality.CardSubsetEq.At(
					a.TermAs[Set[Fun[Nat, Nat]]]("image(u, weak_compositions(n, m))"), positive)))
		sums := a.Have(
			"subtracting g(0) reduces the sum to the shifted sum at total m",
			"Σ_{k∈«next»} (g(k(0)) - g(0)) = Σ_{k∈weak_compositions(n, m)} (g(k(0) + 1) - g(0))",
			Derive(func(b *Argument) {
				centered := b.TermAs[Fun[Fun[Nat, Nat], Real]]("«centered»")
				restrict := b.Have(
					"only the positive part contributes",
					"Σ_{k∈«positive»} (g(k(0)) - g(0)) = Σ_{k∈«next»} (g(k(0)) - g(0))",
					Derive(func(c *Argument) {
						vanish := c.Have(
							"the other summands vanish",
							"∀k:(num → num). k ∈ «next» ∧ k ∉ «positive» ⇒ g(k(0)) - g(0) = &0",
							Derive(func(e *Argument) {
								e.FixAs[Fun[Nat, Nat]]("k")
								outside := e.Assume()
								empty := e.Have(
									"the first part must be zero",
									"k(0) = 0",
									BySets(outside, nat_order.OneLessEqIffNonzero.At(e.TermAs[Nat]("k(0)"))))
								e.Show(
									"subtract the value at zero",
									ByArith(empty))
							}))
						c.Show(
							"omit the zero terms",
							BySets(vanish, real_sum.Superset.At(positive, large, centered)))
					}))
				shift := b.Have(
					"pulling the summand back along u shifts the argument of g by one",
					"«centered» ∘ u = λk:(num → num). g(k(0) + 1) - g(0)",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Nat]]()
						c.Show(
							"evaluate the composition at the raised first part",
							Simp(Fwd(functions.ComposeApply)),
							ByArith(raise))
					}))
				b.Show(
					"sum over the unique preimages under u",
					By(onto, shift, restrict, injective, real_sum.Image.At(small, u, centered)))
			}))
		row := a.TermAs[Nat]("m + n - 1")
		rowNext := a.TermAs[Nat]("m + n")
		ratio := a.Have(
			"count arrangements with one distinguished star by "+
				"choosing its position or marking one of the m + 1 stars",
			"(n + m) * card(weak_compositions(n, m)) = (m + 1) * card(«next»)",
			ByArith(
				nonempty,
				count,
				counts,
				binomial.TrinomialRevision.At(row, one, m),
				binomial.Symmetry.At(row, m),
				binomial.Symmetry.At(rowNext, next),
				binomial.ColumnOne.At(rowNext),
				binomial.ColumnOne.At(next)))
		denominators := a.Have(
			"both rows have room for all the bars",
			"&0 < &card(weak_compositions(n, m)) ∧ &0 < &card(«next»)",
			Simp(Fwd(real_order_ring.OfNumLessThan)),
			ByArith(nonempty, count, counts, binomial.EqZero.At(row, bars), binomial.EqZero.At(rowNext, bars)))
		weights := a.Have(
			"the counts give the relative weights in the means",
			"(&n + &m) * &card(weak_compositions(n, m)) = (&m + &1) * &card(«next»)",
			ByArith(ratio))
		center := a.Have(
			"subtracting a constant from the mean subtracts it from each summand",
			Statement{
				Binders:    "∀d:num. ∀h:(num → real).",
				Hypotheses: []string{"&0 < &card(weak_compositions(n, d))"},
				Conclusion: "&card(weak_compositions(n, d)) * (composition_mean(n, d, h) - g(0)) = " +
					"Σ_{k∈weak_compositions(n, d)} (h(k(0)) - g(0))",
			},
			Derive(func(b *Argument) {
				d := b.FixAs[Nat]()
				b.FixAs[Fun[Nat, Real]]()
				pos := b.Assume()
				all := b.TermAs[Set[Fun[Nat, Nat]]]("weak_compositions(n, d)")
				b.Show(
					"clear the positive denominator and sum the constant",
					Unfold(CompositionMeanDef),
					ByArith(
						pos,
						WeakCompositionsFinite.At(n, d),
						real_sum.Sub.At(
							all,
							b.TermAs[Fun[Fun[Nat, Nat], Real]]("λk:(num → num). h(k(0))"),
							b.TermAs[Fun[Fun[Nat, Nat], Real]]("λk:(num → num). g(0)")),
						real_sum.Const.At(all, b.TermAs[Real]("g(0)"))))
			}))
		a.Show(
			"normalize the equal sums and restore the contribution of g(0)",
			ByArith(
				weights,
				sums,
				denominators,
				center.At(next, g),
				center.At(m, a.TermAs[Fun[Nat, Real]]("λj:num. g(j + 1)"))))
	}),
})}
