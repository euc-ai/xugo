package real_dyadic

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_zpow"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// IndexedProductsTail — a product over a finite set I of finite sums is the sum, over the choices
// of one term from each factor, of the products of the chosen terms; a sum that keeps only some of
// the choices omits the others, and this bounds what it omits. Each factor is split by P into a low
// part at most 2^l in size and a rest at most 2^h; the low set of a choice is the set S of factors
// where it takes a low term, and Ω marks the low sets whose choices are omitted. The omitted
// choices sum to at most 2^b in size, once card(I)·(h + 1) − card(S)·(h − l) ≤ b for every S ⊆ I
// that Ω marks: group them by their low set, each group is a product with card(S) factors at most
// 2^l and the others at most 2^h, and there are at most 2^card(I) groups.
var IndexedProductsTail = indexedProductsTailThm{family.Add(registry.ProofEntry{
	Name: "IndexedProductsTail",
	Key:  "prop_823d762655da3f5d",
	Build: family.Theorem(Statement{
		Binders: "∀I:set(A). " +
			"∀X:(A → set(B)). " +
			"∀z:(A → B). " +
			"∀f:(A → B → real). " +
			"∀P:(A → B → bool). " +
			"∀Ω:(set(A) → bool). " +
			"∀h l b:int.",
		Hypotheses: []string{
			"finite(I)",
			"∀i:A. i ∈ I ⇒ finite(X(i))",
			"∀i:A. i ∈ I ⇒ |Σ_{j∈{j:B | j ∈ X(i) ∧ P(i, j)}} f(i, j)| ≤ real_zpow(&2, l)",
			"∀i:A. i ∈ I ⇒ |Σ_{j∈{j:B | j ∈ X(i) ∧ ¬P(i, j)}} f(i, j)| ≤ real_zpow(&2, h)",
			"∀S:set(A). S ⊆ I ∧ Ω(S) ⇒ card(I) * (h + 1) - card(S) * (h - l) ≤ b",
		},
		Conclusion: "|Σ_{y∈«omitted»} Π_{i∈I} f(i, y(i))| ≤ real_zpow(&2, b)",
		Abbrev: Abbrev{
			{Name: "low", Text: "λy:A → B. {i:A | i ∈ I ∧ P(i, y(i))}"},
			{Name: "omitted", Text: "{y:A → B | y ∈ indexed_functions(I, z, X) ∧ Ω(«low»(y))}"},
			// Read by the proof alone.
			{Name: "subsets", Text: "{S:set(A) | S ⊆ I ∧ Ω(S)}"},
			{Name: "group", Text: "λS:set(A). {y:A → B | y ∈ «omitted» ∧ «low»(y) = S}"},
			{Name: "factor", Text: "λS:set(A). λi:A. Σ_{j∈{j:B | j ∈ X(i) ∧ (P(i, j) ⇔ i ∈ S)}} f(i, j)"},
		},
	},
		func(
			a *Argument,
			I *Expr[Set[A]],
			X *Arrow[A, Set[B]],
			z *Arrow[A, B],
			f *Arrow2[A, B, Real],
			P *Arrow2[A, B, Bool],
			Ω *Arrow[Set[A], Bool],
			h, l, b *Expr[Int],
			finite, finiteFactors, lowParts, restParts, cost Fact,
		) {
			two := a.TermAs[Real]("&2")
			subsets := a.TermAs[Set[Set[A]]]("«subsets»")
			powerset := a.TermAs[Set[Set[A]]]("{t:set(A) | t ⊆ I}")
			groupBound := a.TermAs[Real]("real_zpow(&2, b - card(I))")

			finiteOmitted := a.Have(
				"there are finitely many omitted choices",
				"finite(«omitted»)",
				By(
					finite,
					finiteFactors,
					indexed_functions.IndexedFunctionsFinite.At(I, z, X),
					finite_set.FiniteRestrict))
			lowSets := a.Have(
				"the low set of an omitted choice is an omitted subset of I",
				"image(«low», «omitted») ⊆ «subsets»",
				Simp(Fwd(set_image.ImageSubsetIff)),
				BySets())
			grouped := a.Have(
				"so the omitted choices group by their low sets",
				"Σ_{y∈«omitted»} Π_{i∈I} f(i, y(i)) = Σ_{S∈«subsets»} Σ_{y∈«group»(S)} Π_{i∈I} f(i, y(i))",
				By(
					finiteOmitted,
					lowSets,
					real_sum.Regroup.At(
						a.TermAs[Set[Fun[A, B]]]("«omitted»"),
						a.TermAs[Fun[Fun[A, B], Set[A]]]("«low»"),
						a.TermAs[Fun[Fun[A, B], Real]]("λy:A → B. Π_{i∈I} f(i, y(i))"),
						subsets)))

			groups := a.Have(
				"each group is at most 2^(b − card(I)) in size",
				"∀S:set(A). S ∈ «subsets» ⇒ |Σ_{y∈«group»(S)} Π_{i∈I} f(i, y(i))| ≤ real_zpow(&2, b - card(I))",
				Derive(func(sub *Argument) {
					S := sub.FixAs[Set[A]]("S")
					member := sub.Assume()
					omittedS := sub.Have(
						"S is an omitted subset of I",
						"S ⊆ I ∧ Ω(S)",
						By(member))
					parts := sub.Conjuncts(
						omittedS,
						"S is a subset of I",
						"S is omitted")
					factor := sub.TermAs[Fun[A, Real]]("«factor»(S)")
					sameChoices := sub.Have(
						"since S is omitted, a choice with low set S is omitted",
						"∀y:A → B. y ∈ «omitted» ∧ «low»(y) = S ⇔ y ∈ indexed_functions(I, z, X) ∧ «low»(y) = S",
						By(omittedS))
					sameGroup := sub.Have(
						"so the group of S holds every choice with low set S",
						"«group»(S) = {y:A → B | y ∈ indexed_functions(I, z, X) ∧ «low»(y) = S}",
						By(sameChoices))
					product := sub.Have(
						"and sums to the product over I of the factor sums split at S",
						"Σ_{y∈{y:A → B | y ∈ indexed_functions(I, z, X) ∧ «low»(y) = S}} Π_{i∈I} f(i, y(i)) = "+
							"Π_{i∈I} «factor»(S, i)",
						By(finite, finiteFactors, parts[0], At(real_product.IndexedProductsFibre, I, X, z, f, P, S)))

					lowFactors := sub.Have(
						"at an index of S the split factor is the low part, at most 2^l",
						"∀i:A. i ∈ S ⇒ |«factor»(S, i)| ≤ real_zpow(&2, l)",
						Derive(func(inner *Argument) {
							i := inner.FixAs[A]("i")
							inS := inner.Assume()
							kept := inner.Have(
								"at i ∈ S the split keeps the low terms",
								"{j:B | j ∈ X(i) ∧ (P(i, j) ⇔ i ∈ S)} = {j:B | j ∈ X(i) ∧ P(i, j)}",
								BySets(inS))
							inI := inner.Have(
								"i is an index of I",
								"i ∈ I",
								BySets(inS, parts[0]))
							inner.Show(
								"the low part is bounded",
								By(lowParts.At(i), kept, inI))
						}))
					restFactors := sub.Have(
						"at an index of I off S the split factor is the rest, at most 2^h",
						"∀i:A. i ∈ I ∖ S ⇒ |«factor»(S, i)| ≤ real_zpow(&2, h)",
						Derive(func(inner *Argument) {
							i := inner.FixAs[A]("i")
							offS := inner.Assume()
							kept := inner.Have(
								"at i ∉ S the split keeps the other terms",
								"{j:B | j ∈ X(i) ∧ (P(i, j) ⇔ i ∈ S)} = {j:B | j ∈ X(i) ∧ ¬P(i, j)}",
								BySets(offS))
							inI := inner.Have(
								"i is an index of I",
								"i ∈ I",
								BySets(offS))
							inner.Show(
								"the rest is bounded",
								By(restParts.At(i), kept, inI))
						}))
					onS := sub.Have(
						"the factors at S multiply to at most 2^(card(S)·l)",
						"|Π_{i∈S} «factor»(S, i)| ≤ real_zpow(&2, card(S) * l)",
						By(
							finite,
							lowFactors,
							parts[0],
							finite_set.FiniteSubset.At(S, I),
							At(real_zpow.DyadicProductBound, S, factor, l)))
					offS := sub.Have(
						"the factors off S multiply to at most 2^(card(I ∖ S)·h)",
						"|Π_{i∈I ∖ S} «factor»(S, i)| ≤ real_zpow(&2, card(I ∖ S) * h)",
						By(
							finite,
							restFactors,
							finite_set.FiniteDiff.At(I, S),
							At(real_zpow.DyadicProductBound, sub.TermAs[Set[A]]("I ∖ S"), factor, h)))
					sizes := sub.Have(
						"S and its complement in I share out card(I)",
						"card(I ∖ S) + card(S) = card(I)",
						ByArith(finite, parts[0], cardinality.CardDiff.At(I, S), cardinality.CardSubset.At(S, I)))
					productOnS := sub.TermAs[Real]("Π_{i∈S} «factor»(S, i)")
					productOffS := sub.TermAs[Real]("Π_{i∈I ∖ S} «factor»(S, i)")
					whole := sub.Have(
						"so the product over I is at most 2^(card(I)·h − card(S)·(h − l))",
						"|Π_{i∈I} «factor»(S, i)| ≤ real_zpow(&2, card(I) * h - card(S) * (h - l))",
						ByArith(
							finite,
							parts[0],
							onS,
							offS,
							sizes,
							real_product.Diff.At(I, S, factor),
							real_sgn_abs.AbsMul.At(productOffS, productOnS),
							real_sgn_abs.AbsNonneg.At(productOffS),
							real_sgn_abs.AbsNonneg.At(productOnS),
							real_order_ring.LessEqMul2.At(
								sub.TermAs[Real]("|Π_{i∈I ∖ S} «factor»(S, i)|"),
								sub.TermAs[Real]("real_zpow(&2, card(I ∖ S) * h)"),
								sub.TermAs[Real]("|Π_{i∈S} «factor»(S, i)|"),
								sub.TermAs[Real]("real_zpow(&2, card(S) * l)")),
							real_zpow.ZpowAdd.At(two, sub.TermAs[Int]("card(I ∖ S) * h"), sub.TermAs[Int]("card(S) * l"))))
					sub.Show(
						"which the cost of the omitted S bounds by 2^(b − card(I))",
						ByArith(
							sameGroup,
							product,
							whole,
							cost.At(S),
							omittedS,
							real_zpow.ZpowMonoExp.At(
								two,
								sub.TermAs[Int]("card(I) * h - card(S) * (h - l)"),
								sub.TermAs[Int]("b - card(I)"))))
				}))

			inPowerset := a.Have(
				"the omitted subsets are subsets of I",
				"«subsets» ⊆ {t:set(A) | t ⊆ I}",
				BySets())
			counted := a.Have(
				"so there are at most 2^card(I) of them",
				"finite(«subsets») ∧ card(«subsets») ≤ 2 ^ card(I)",
				ByArith(
					finite,
					inPowerset,
					finite_set.FinitePowerset.At(I),
					cardinality.CardPowerset.At(I),
					finite_set.FiniteSubset.At(subsets, powerset),
					cardinality.CardSubset.At(subsets, powerset)))
			total := a.Have(
				"summing over the groups",
				"|Σ_{S∈«subsets»} Σ_{y∈«group»(S)} Π_{i∈I} f(i, y(i))| ≤ "+
					"&card(«subsets») * real_zpow(&2, b - card(I))",
				By(
					groups,
					counted,
					real_sum.TriangleBound.At(
						subsets,
						a.TermAs[Fun[Set[A], Real]]("λS:set(A). Σ_{y∈«group»(S)} Π_{i∈I} f(i, y(i))"),
						groupBound)))
			cardI := a.TermAs[Nat]("card(I)")
			a.Show(
				"and 2^card(I)·2^(b − card(I)) = 2^b",
				ByArith(
					grouped,
					total,
					counted,
					real_pow.OfNumPow.At(a.TermAs[Nat]("2"), cardI),
					real_zpow.ZpowOfNum.At(two, cardI),
					real_zpow.ZpowAdd.At(two, a.TermAs[Int]("card(I)"), a.TermAs[Int]("b - card(I)")),
					real_zpow.ZpowPos.At(two, a.TermAs[Int]("b - card(I)")),
					real_order_ring.LessEqMulRight.At(
						a.TermAs[Real]("&card(«subsets»)"),
						a.TermAs[Real]("&2 ^ card(I)"),
						groupBound)))
		}),
})}
