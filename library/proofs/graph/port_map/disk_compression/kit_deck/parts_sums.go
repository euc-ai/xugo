package kit_deck

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// PartsSums — a sum over a set cut into rows runs over the rows: when the parts P cut T into
// disjoint row sets, each the one-to-one image ρ(x) of a finite window U(x), a sum over T, of reals,
// of integers or of numbers, is the sum over the parts x of the sums over the vertices u of their
// windows of the summand at ρ(x, u). Each point of T is ρ(x, u) for exactly one pair (x, u) of a part
// and a vertex of its window, the rows being disjoint and each listed one-to-one, so a sum over T is
// the sum over these pairs (ReindexGeneral), and a sum over pairs is a double sum (Fubini).
var PartsSums = partsSumsThm{family.Add(registry.ProofEntry{
	Name: "PartsSums",
	Key:  "prop_bf2aa1cccbd18c8c",
	Build: family.Theorem(Statement{
		Binders: "∀U:(C → set(num)). ∀ρ:(C → num → A). ∀T:set(A). ∀P:set(C).",
		Hypotheses: []string{
			"finite(P)",
			"∀x y:C. x ∈ P ∧ y ∈ P ∧ x ≠ y ⇒ disjoint(«rows»(x), «rows»(y))",
			"⋃image(«rows», P) = T",
			"∀x:C. x ∈ P ⇒ finite(U(x)) ∧ injective_on(U(x), ρ(x))",
		},
		Conclusion: "(∀g:(A → real). Σ_{a∈T} g(a) = Σ_{x∈P} Σ_{u∈U(x)} g(ρ(x, u))) ∧ " +
			"(∀g:(A → int). Σ_{a∈T} g(a) = Σ_{x∈P} Σ_{u∈U(x)} g(ρ(x, u))) ∧ " +
			"(∀g:(A → num). Σ_{a∈T} g(a) = Σ_{x∈P} Σ_{u∈U(x)} g(ρ(x, u)))",
		Abbrev: Abbrev{
			{Name: "rows", Text: "λx:C. image(ρ(x), U(x))"},
			// The entry below is read by the proof's claims only.
			{Name: "pairs", Text: "{p:prod(C, num) | fst(p) ∈ P ∧ snd(p) ∈ U(fst(p))}"},
		},
	},
		func(
			a *Argument,
			U *Arrow[C, Set[Nat]],
			ρ *Arrow2[C, Nat, A],
			T *Expr[Set[A]],
			P *Expr[Set[C]],
			finiteP, apart, cover, windows Fact,
		) {
			pairsOf := a.TermAs[Set[Prod[C, Nat]]]("«pairs»")
			point := a.TermAs[Fun[Prod[C, Nat], A]]("λp:prod(C, num). ρ(fst(p), snd(p))")
			listed := a.Have(
				"the pairs of a part and a vertex of its window",
				"«pairs» = {(x, u) | x:C, u:num | x ∈ P ∧ u ∈ U(x)}",
				BySets(pairs.Fst, pairs.Snd, pairs.PairEta))
			unique := a.Have(
				"each point of T is the point of exactly one pair of a part and a vertex of its window",
				"∀a:A. a ∈ T ⇒ ∃!p:prod(C, num). p ∈ «pairs» ∧ ρ(fst(p), snd(p)) = a",
				Derive(func(b *Argument) {
					b.FixAs[A]("a")
					inT := b.Assume()
					x, u, found := b.Obtain2As[C, Nat](
						"the parts cover T, so a is the point of a vertex u of a part x",
						"∃x:C. ∃u:num. x ∈ P ∧ u ∈ U(x) ∧ ρ(x, u) = a",
						BySets(cover, inT))
					b.Take(b.TermAs[Prod[C, Nat]]("(x, u)"))
					b.Show(
						"(x, u) is such a pair, and the only one",
						SplitConj(
							Case(
								"(x, u) pairs a part with a vertex of its window, whose point is a",
								BySets(found, pairs.Fst.At(x, u), pairs.Snd.At(x, u))),
							Case(
								"a pair whose point is a has the part x and the vertex u",
								Derive(func(c *Argument) {
									q := c.FixAs[Prod[C, Nat]]("q")
									hit := c.Assume()
									samePart := c.Have(
										"its part is x, the rows of distinct parts being disjoint",
										"fst(q) = x",
										BySets(apart.At(c.TermAs[C]("fst(q)"), x), hit, found))
									c.Show(
										"and its vertex is u, ρ(x) being one-to-one on U(x)",
										BySets(windows.At(x), samePart, hit, found, functions.InjectiveOnDef, pairs.PairEta.At(q)))
								}))))
				}))
			into := a.Have(
				"the point of each such pair lies in T",
				"∀p:prod(C, num). p ∈ «pairs» ⇒ ρ(fst(p), snd(p)) ∈ T",
				Derive(func(b *Argument) {
					b.FixAs[Prod[C, Nat]]("p")
					inPairs := b.Assume()
					b.Show(
						"its point lies in the rows of its part",
						BySets(cover, inPairs))
				}))
			a.Show(
				"a sum over T runs over the pairs, and a sum over the pairs is a double sum",
				SplitConjAll(
					Case(
						"a real sum over T runs over the parts and their windows",
						Derive(func(b *Argument) {
							g := b.FixAs[Fun[A, Real]]("g")
							reindexed := b.Have(
								"it runs over the pairs, each giving its point",
								"Σ_{p∈«pairs»} g(ρ(fst(p), snd(p))) = Σ_{a∈T} g(a)",
								Unfold(real_sum.RealSumDef),
								By(
									unique,
									into,
									monoidal.ReindexGeneral.Read(real_ring.MonoidalAdd).At(
										pairsOf,
										T,
										b.TermAs[Fun[Prod[C, Nat], Real]]("λp:prod(C, num). g(ρ(fst(p), snd(p)))"),
										g,
										point)))
							b.Show(
								"and a sum over the pairs is a double sum",
								By(
									finiteP,
									windows,
									listed,
									reindexed,
									real_sum.Fubini.At(P, U, b.TermAs[Fun2[C, Nat, Real]]("λx:C. λu:num. g(ρ(x, u))"))))
						})),
					Case(
						"an integer sum over T runs over the parts and their windows",
						Derive(func(b *Argument) {
							g := b.FixAs[Fun[A, Int]]("g")
							summand := b.TermAs[Fun2[C, Nat, Int]]("λx:C. λu:num. g(ρ(x, u))")
							reindexed := b.Have(
								"it runs over the pairs, each giving its point",
								"Σ_{p∈«pairs»} g(ρ(fst(p), snd(p))) = Σ_{a∈T} g(a)",
								Unfold(int_sum.IntSumDef),
								By(
									unique,
									into,
									monoidal.ReindexGeneral.Read(int_ring.MonoidalAdd).At(
										pairsOf,
										T,
										b.TermAs[Fun[Prod[C, Nat], Int]]("λp:prod(C, num). g(ρ(fst(p), snd(p)))"),
										g,
										point)))
							double := b.Have(
								"a sum over the pairs is a double sum",
								"Σ_{p∈«pairs»} g(ρ(fst(p), snd(p))) = Σ_{x∈P} Σ_{u∈U(x)} g(ρ(x, u))",
								Unfold(int_sum.IntSumDef),
								By(
									finiteP,
									windows,
									listed,
									monoidal.Fubini.Read(int_ring.MonoidalAdd).At(P, U, summand),
									pairs.PairedLambda.At(summand)))
							b.Show(
								"so the two sums agree",
								By(reindexed, double))
						})),
					Case(
						"a natural sum over T runs over the parts and their windows",
						Derive(func(b *Argument) {
							g := b.FixAs[Fun[A, Nat]]("g")
							summand := b.TermAs[Fun2[C, Nat, Nat]]("λx:C. λu:num. g(ρ(x, u))")
							reindexed := b.Have(
								"it runs over the pairs, each giving its point",
								"Σ_{p∈«pairs»} g(ρ(fst(p), snd(p))) = Σ_{a∈T} g(a)",
								Unfold(nat_sum.NatSumDef),
								By(
									unique,
									into,
									monoidal.ReindexGeneral.Read(nat_sum.MonoidalNatAdd).At(
										pairsOf,
										T,
										b.TermAs[Fun[Prod[C, Nat], Nat]]("λp:prod(C, num). g(ρ(fst(p), snd(p)))"),
										g,
										point)))
							double := b.Have(
								"a sum over the pairs is a double sum",
								"Σ_{p∈«pairs»} g(ρ(fst(p), snd(p))) = Σ_{x∈P} Σ_{u∈U(x)} g(ρ(x, u))",
								Unfold(nat_sum.NatSumDef),
								By(
									finiteP,
									windows,
									listed,
									monoidal.Fubini.Read(nat_sum.MonoidalNatAdd).At(P, U, summand),
									pairs.PairedLambda.At(summand)))
							b.Show(
								"so the two sums agree",
								By(reindexed, double))
						}))))
		}),
})}
