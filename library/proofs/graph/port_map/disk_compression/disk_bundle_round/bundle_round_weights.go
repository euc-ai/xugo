package disk_bundle_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_bounds"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
)

// bundleWeights is the part of BundleRound on the weight of a tuple, under the round's hypotheses
// on the weights: for a tuple Y of old configurations the tuples choosing a labelling of every
// occurrence are finitely many, at most 2 to H times the stubs of the pairs, and the product over
// the occurrences of the weights, each a sum over labellings of the product of the part values,
// is the sum over the tuples of labellings of the product over the pairs; so is the product of
// the weights of the expansions of a joint choice, with the values of the chosen alternatives.
// The product of the sums is one sum by JointLabels, read at the part values and, the rows of a
// joint choice being choices (JointChoiceRow), at the values of the chosen alternatives. The
// abbreviations «old tuples», «choices», «pairs», «joint», «tuple» and «labellings» are those of
// BundleRound's statement; off the occurrences a tuple of labellings takes an arbitrary label, E
// having no named element and JointLabels holding at every default.
func bundleWeights(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀J:set(num). " +
			"∀O:(num → set(set(A))). " +
			"∀P:(num → set(A) → set(C)). " +
			"∀ξ:(num → set(A) → (C → num) → set(B)). " +
			"∀Λ:(num → set(A) → set(E)). " +
			"∀ω:(num → set(A) → int). " +
			"∀ω':(num → set(B) → int). " +
			"∀φ:(num → set(A) → E → C → int). " +
			"∀ψ:(num → set(A) → E → C → num → int). " +
			"∀r s:(num → C → num). " +
			"∀H:num. " +
			"∀Y:(num → set(A)).",
		Hypotheses: []string{
			"finite(J)",
			"∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ finite(P(i, T))",
			"∀i:num. ∀T:set(A). " +
				"    i ∈ J ∧ T ∈ O(i) ⇒ finite(Λ(i, T)) ∧ card(Λ(i, T)) ≤ 2 ^ (H * Σ_{x∈P(i, T)} s(i, x))",
			"∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ ω(i, T) = Σ_{ζ∈Λ(i, T)} Π_{x∈P(i, T)} φ(i, T, ζ, x)",
			"∀i:num. ∀T:set(A). ∀z:(C → num). " +
				"    i ∈ J ∧ T ∈ O(i) ∧ z ∈ «choices»(i, T) ⇒ " +
				"    ω'(i, ξ(i, T, z)) = Σ_{ζ∈Λ(i, T)} Π_{x∈P(i, T)} ψ(i, T, ζ, x, z(x))",
			"Y ∈ «old tuples»",
		},
		Conclusion: "finite(«labellings»(Y)) ∧ " +
			"card(«labellings»(Y)) ≤ 2 ^ (H * Σ_{x∈«pairs»(Y)} s(fst(x), snd(x))) ∧ " +
			"(∀y:(num → E). ∀x:prod(num, C). " +
			"    y ∈ «labellings»(Y) ∧ x ∈ «pairs»(Y) ⇒ y(fst(x)) ∈ Λ(fst(x), Y(fst(x)))) ∧ " +
			"Π_{i∈J} ω(i, Y(i)) = " +
			"Σ_{y∈«labellings»(Y)} Π_{x∈«pairs»(Y)} φ(fst(x), Y(fst(x)), y(fst(x)), snd(x)) ∧ " +
			"(∀Z:(prod(num, C) → num). " +
			"    Z ∈ «joint»(Y) ⇒ " +
			"    Π_{i∈J} ω'(i, «tuple»(Y, Z, i)) = " +
			"    Σ_{y∈«labellings»(Y)} Π_{x∈«pairs»(Y)} ψ(fst(x), Y(fst(x)), y(fst(x)), snd(x), Z(x)))",
	},
		func(
			arg *Argument,
			J *Expr[Set[Nat]],
			O *Arrow[Nat, Set[Set[A]]],
			P *Arrow2[Nat, Set[A], Set[C]],
			ξ *Expr[Fun3[Nat, Set[A], Fun[C, Nat], Set[B]]],
			Λ *Arrow2[Nat, Set[A], Set[E]],
			ω *Arrow2[Nat, Set[A], Int],
			ωPrime *Arrow2[Nat, Set[B], Int],
			φ *Expr[Fun[Nat, Fun3[Set[A], E, C, Int]]],
			ψ *Expr[Fun2[Nat, Set[A], Fun3[E, C, Nat, Int]]],
			r, s *Arrow2[Nat, C, Nat],
			H *Expr[Nat],
			Y *Arrow[Nat, Set[A]],
			finiteJ, finiteCut, labels, weights, newWeights, tuple Fact,
		) {
			member := arg.Have(
				"the tuple picks an old configuration at every occurrence",
				"∀i:num. i ∈ J ⇒ Y(i) ∈ O(i)",
				ByIndex(tuple))
			finiteParts := arg.Have(
				"which is cut into finitely many parts",
				"∀i:num. i ∈ J ⇒ finite(P(i, Y(i)))",
				By(member, finiteCut))
			labelsAt := arg.Have(
				"and has finitely many labellings, at most 2 to H times the stubs of its parts",
				"∀i:num. i ∈ J ⇒ finite(Λ(i, Y(i))) ∧ card(Λ(i, Y(i))) ≤ 2 ^ (H * Σ_{x∈P(i, Y(i))} s(i, x))",
				By(member, labels))
			parts := arg.TermAs[Fun[Nat, Set[C]]]("λi:num. P(i, Y(i))")
			labelSets := arg.TermAs[Fun[Nat, Set[E]]]("λi:num. Λ(i, Y(i))")
			anyLabel := arg.TermAs[Fun[Nat, E]]("λi:num. εy:E. ⊤")
			joined := arg.Have(
				"the tuples of labellings are few, at most 2 to the sum of those "+
					"exponents, and a product of sums over labellings is one sum over the tuples",
				"finite(«labellings»(Y)) ∧ "+
					"card(«labellings»(Y)) ≤ 2 ^ (Σ_{i∈J} H * Σ_{x∈P(i, Y(i))} s(i, x)) ∧ "+
					"(∀f:(num → E → C → int). "+
					"    Π_{i∈J} Σ_{y∈Λ(i, Y(i))} Π_{x∈P(i, Y(i))} f(i, y, x) = "+
					"    Σ_{y∈«labellings»(Y)} Π_{p∈«pairs»(Y)} f(fst(p), y(fst(p)), snd(p)))",
				By(
					finiteJ,
					finiteParts,
					labelsAt,
					At(
						int_bounds.JointLabels,
						J,
						parts,
						labelSets,
						anyLabel,
						arg.TermAs[Fun[Nat, Nat]]("λi:num. H * Σ_{x∈P(i, Y(i))} s(i, x)"))))
			tuples := arg.Conjuncts(
				joined,
				"the tuples of labellings are finitely many",
				"they are at most 2 to the sum over the occurrences of H times the stubs of the parts",
				"a product over the occurrences of sums over the labellings is one sum over the tuples")
			finiteTuples, countBySum, oneSum := tuples[0], tuples[1], tuples[2]
			stubsOverPairs := arg.Have(
				"the stubs of the parts, over all occurrences, are the stubs of the pairs",
				"Σ_{i∈J} Σ_{x∈P(i, Y(i))} s(i, x) = Σ_{p∈«pairs»(Y)} s(fst(p), snd(p))",
				By(finiteJ, finiteParts, At(int_bounds.PairSums, J, parts)))
			count := arg.Have(
				"so the tuples of labellings are at most 2 to H times the stubs of the pairs",
				"card(«labellings»(Y)) ≤ 2 ^ (H * Σ_{x∈«pairs»(Y)} s(fst(x), snd(x)))",
				By(
					finiteJ,
					countBySum,
					stubsOverPairs,
					nat_sum.ScalarLeft.At(
						H,
						arg.TermAs[Fun[Nat, Nat]]("λi:num. Σ_{x∈P(i, Y(i))} s(i, x)"),
						J)))
			labelIn := arg.Have(
				"a tuple of labellings labels the configuration at the occurrence of every pair",
				Statement{
					Binders: "∀y:(num → E). ∀x:prod(num, C).",
					Hypotheses: []string{
						"y ∈ «labellings»(Y)",
						"x ∈ «pairs»(Y)",
					},
					Conclusion: "y(fst(x)) ∈ Λ(fst(x), Y(fst(x)))",
				},
				Derive(func(sub *Argument) {
					y := sub.FixAs[Fun[Nat, E]]()
					sub.FixAs[Prod[Nat, C]]()
					labelsPair := sub.Assume()
					sub.Show(
						"the coordinate of the tuple at the pair's occurrence, which lies in J",
						BySets(
							labelsPair,
							indexed_functions.IndexedFunctionsCoordinate.At(
								J,
								anyLabel,
								labelSets,
								sub.TermAs[Nat]("fst(x)"),
								y)))
				}))
			weightAt := arg.Have(
				"at every occurrence the weight is the sum over the labellings of the products of the part values",
				"∀i:num. i ∈ J ⇒ ω(i, Y(i)) = Σ_{y∈Λ(i, Y(i))} Π_{x∈P(i, Y(i))} φ(i, Y(i), y, x)",
				By(member, weights))
			productOfSums := arg.Have(
				"so the product of the weights is the product over the occurrences of those sums",
				"Π_{i∈J} ω(i, Y(i)) = Π_{i∈J} Σ_{y∈Λ(i, Y(i))} Π_{x∈P(i, Y(i))} φ(i, Y(i), y, x)",
				Unfold(int_product.IntProductDef),
				By(weightAt, monoidal.Congruence.Read(int_ring.MonoidalMul)))
			weight := arg.Have(
				"which is the sum over the tuples of labellings of the products over the pairs",
				"Π_{i∈J} ω(i, Y(i)) = "+
					"Σ_{y∈«labellings»(Y)} Π_{x∈«pairs»(Y)} φ(fst(x), Y(fst(x)), y(fst(x)), snd(x))",
				By(
					productOfSums,
					oneSum.At(arg.TermAs[Fun3[Nat, E, C, Int]]("λi:num. λy:E. λx:C. φ(i, Y(i), y, x)"))))
			newWeight := arg.Have(
				"for a joint choice the product of the weights of the expansions is the "+
					"sum over the tuples of labellings at the chosen alternatives' values",
				Statement{
					Binders: "∀Z:(prod(num, C) → num).",
					Hypotheses: []string{
						"Z ∈ «joint»(Y)",
					},
					Conclusion: "Π_{i∈J} ω'(i, «tuple»(Y, Z, i)) = " +
						"Σ_{y∈«labellings»(Y)} Π_{x∈«pairs»(Y)} ψ(fst(x), Y(fst(x)), y(fst(x)), snd(x), Z(x))",
				},
				Derive(func(sub *Argument) {
					Z := sub.FixAs[Fun[Prod[Nat, C], Nat]]()
					joint := sub.Assume()
					rows := sub.Have(
						"the row of the joint choice at an occurrence chooses "+
							"an alternative for each part of its configuration",
						"∀i:num. i ∈ J ⇒ (λx:C. Z((i, x))) ∈ «choices»(i, Y(i))",
						By(joint, At(indexed_functions.JointChoiceRow, J, parts, r, Z)))
					newWeightAt := sub.Have(
						"so at every occurrence the weight of the expansion is the sum over "+
							"the labellings of the products of the chosen alternatives' values",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i ∈ J",
							},
							Conclusion: "ω'(i, «tuple»(Y, Z, i)) = " +
								"Σ_{y∈Λ(i, Y(i))} Π_{x∈P(i, Y(i))} ψ(i, Y(i), y, x, Z((i, x)))",
						},
						By(member, rows, newWeights))
					newProductOfSums := sub.Have(
						"the product of the weights is the product over the occurrences of those sums",
						"Π_{i∈J} ω'(i, «tuple»(Y, Z, i)) = "+
							"Π_{i∈J} Σ_{y∈Λ(i, Y(i))} Π_{x∈P(i, Y(i))} ψ(i, Y(i), y, x, Z((i, x)))",
						Unfold(int_product.IntProductDef),
						By(newWeightAt, monoidal.Congruence.Read(int_ring.MonoidalMul)))
					sub.Show(
						"which is one sum over the tuples of labellings, of products over the pairs",
						By(
							newProductOfSums,
							oneSum.At(
								sub.TermAs[Fun3[Nat, E, C, Int]]("λi:num. λy:E. λx:C. ψ(i, Y(i), y, x, Z((i, x)))")),
							pairs.PairEta))
				}))
			arg.Show(
				"the count of the tuples of labellings and the two products of weights as sums over them",
				By(finiteTuples, count, labelIn, weight, newWeight))
		})
}
