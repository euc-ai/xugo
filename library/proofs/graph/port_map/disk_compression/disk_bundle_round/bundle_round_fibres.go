package disk_bundle_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
)

// bundleFibres is the part of BundleRound on the tuples themselves, under the round's hypotheses
// on the configurations of one occurrence: the old and the new tuples are finitely many, the old
// tuples of volume at most N number at most 2^(2uN), the old configurations under a new tuple
// form an old tuple, and the new tuples over an old tuple Y are the one-to-one image of the joint
// choices of an alternative for each pair of an occurrence and a part of Y. A tuple lies over Y
// exactly when it picks at every occurrence a new configuration over Y(i) (CoordinatewiseFibre),
// and those tuples are the expansions of the joint choices by CurriedChoices; an old tuple of
// volume at most N is a tuple of sets of records with at most N records in all, which
// SubsetTupleCountPowerOfTwo counts. The abbreviations «old tuples», «new tuples», «small tuples»,
// «choices», «pairs», «joint», «tuple» and «under» are those of BundleRound's statement.
func bundleFibres(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀J:set(num). " +
			"∀O:(num → set(set(A))). " +
			"∀Q:(num → set(set(B))). " +
			"∀R:(num → set(A)). " +
			"∀π:(num → set(B) → set(A)). " +
			"∀X₀:(num → set(C)). " +
			"∀P:(num → set(A) → set(C)). " +
			"∀ξ:(num → set(A) → (C → num) → set(B)). " +
			"∀μ:(num → A → num). " +
			"∀r:(num → C → num). " +
			"∀u N:num.",
		Hypotheses: []string{
			"finite(J)",
			"card(J) ≤ N",
			"0 < u",
			"∀i:num. i ∈ J ⇒ finite(R(i)) ∧ card(R(i)) < 2 ^ u",
			"∀i:num. ∀q:A. i ∈ J ∧ q ∈ R(i) ⇒ 0 < μ(i, q)",
			"∀i:num. i ∈ J ⇒ finite(Q(i))",
			"∀i:num. ∀S:set(B). i ∈ J ∧ S ∈ Q(i) ⇒ π(i, S) ∈ O(i)",
			"∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ T ⊆ R(i) ∧ finite(P(i, T)) ∧ P(i, T) ⊆ X₀(i)",
			"∀i:num. ∀T:set(A). " +
				"    i ∈ J ∧ T ∈ O(i) ⇒ " +
				"    {S:set(B) | S ∈ Q(i) ∧ π(i, S) = T} = image(ξ(i, T), «choices»(i, T)) ∧ " +
				"    injective_on(«choices»(i, T), ξ(i, T))",
		},
		Conclusion: "finite(«old tuples») ∧ " +
			"finite(«new tuples») ∧ " +
			"card(«small tuples») ≤ 2 ^ (2 * u * N) ∧ " +
			"(∀S:(num → set(B)). S ∈ «new tuples» ⇒ «under»(S) ∈ «old tuples») ∧ " +
			"(∀Y:(num → set(A)). " +
			"    Y ∈ «old tuples» ⇒ " +
			"    {S:num → set(B) | S ∈ «new tuples» ∧ «under»(S) = Y} = image(«tuple»(Y), «joint»(Y)) ∧ " +
			"    injective_on(«joint»(Y), «tuple»(Y)))",
		Abbrev: Abbrev{
			{Name: "sparse tuples", Text: "{Y:num → set(A) | " +
				"    Y ∈ indexed_functions(J, λi:num. ∅, λi:num. {S:set(A) | S ⊆ R(i)}) ∧ Σ_{i∈J} card(Y(i)) ≤ N}"},
			{Name: "fibres", Text: "λY:(num → set(A)). λi:num. {S:set(B) | S ∈ Q(i) ∧ π(i, S) = Y(i)}"},
		},
	},
		func(
			arg *Argument,
			J *Expr[Set[Nat]],
			O *Arrow[Nat, Set[Set[A]]],
			Q *Arrow[Nat, Set[Set[B]]],
			R *Arrow[Nat, Set[A]],
			π *Arrow2[Nat, Set[B], Set[A]],
			X0 *Arrow[Nat, Set[C]],
			P *Arrow2[Nat, Set[A], Set[C]],
			ξ *Expr[Fun3[Nat, Set[A], Fun[C, Nat], Set[B]]],
			μ *Arrow2[Nat, A, Nat],
			r *Arrow2[Nat, C, Nat],
			u, N *Expr[Nat],
			finiteJ, fewOccurrences, wide, records, positive, finiteNew, under, cut, fibres Fact,
		) {
			noneA := arg.TermAs[Fun[Nat, Set[A]]]("λi:num. ∅")
			noneB := arg.TermAs[Fun[Nat, Set[B]]]("λi:num. ∅")
			finiteNewTuples := arg.Have(
				"the new tuples are finitely many",
				"finite(«new tuples»)",
				ByIndex(finiteJ, finiteNew))
			finiteOld := arg.Have(
				"an occurrence has finitely many old configurations, sets of its finitely many records",
				"∀i:num. i ∈ J ⇒ finite(O(i))",
				Derive(func(sub *Argument) {
					i := sub.FixAs[Nat]()
					in := sub.Assume()
					inside := sub.Have(
						"every old configuration of the occurrence is a set of its records",
						"O(i) ⊆ {T:set(A) | T ⊆ R(i)}",
						BySets(in, cut.At(i)))
					powerset := sub.Have(
						"the sets of its records are finitely many",
						"finite({T:set(A) | T ⊆ R(i)})",
						By(in, records.At(i), finite_set.FinitePowerset.At(R.Apply(i))))
					sub.Show(
						"so its old configurations are finitely many",
						By(
							inside,
							powerset,
							finite_set.FiniteSubset.At(
								O.Apply(i),
								sub.TermAs[Set[Set[A]]]("{T:set(A) | T ⊆ R(i)}"))))
				}))
			finiteOldTuples := arg.Have(
				"the old tuples are finitely many",
				"finite(«old tuples»)",
				ByIndex(finiteJ, finiteOld))
			underOld := arg.Have(
				"the old configurations under a new tuple form an old tuple",
				"∀S:(num → set(B)). S ∈ «new tuples» ⇒ «under»(S) ∈ «old tuples»",
				Derive(func(sub *Argument) {
					sub.FixAs[Fun[Nat, Set[B]]]()
					isNew := sub.Assume()
					coordinate := sub.Have(
						"the tuple picks a new configuration at every occurrence",
						"∀i:num. i ∈ J ⇒ S(i) ∈ Q(i)",
						ByIndex(isNew))
					onJ := sub.Have(
						"under which lies an old configuration of the occurrence",
						"∀i:num. i ∈ J ⇒ «under»(S, i) ∈ O(i)",
						By(coordinate, under))
					offJ := sub.Have(
						"off the occurrences nothing lies under the tuple",
						"∀i:num. i ∉ J ⇒ «under»(S, i) = ∅",
						Derive(func(inner *Argument) {
							inner.FixAs[Nat]()
							out := inner.Assume()
							inner.Show(
								"the index is no occurrence",
								By(out))
						}))
					sub.Show(
						"the two are the membership among the old tuples",
						BySets(onJ, offJ, indexed_functions.IndexedFunctionsDef.At(J, noneA, O)))
				}))
			fibresOver := arg.Have(
				"the new tuples over an old tuple are the expansions of its joint choices, one for each",
				Statement{
					Binders: "∀Y:(num → set(A)).",
					Hypotheses: []string{
						"Y ∈ «old tuples»",
					},
					Conclusion: "{S:num → set(B) | S ∈ «new tuples» ∧ «under»(S) = Y} = " +
						"image(«tuple»(Y), «joint»(Y)) ∧ " +
						"injective_on(«joint»(Y), «tuple»(Y))",
				},
				Derive(func(sub *Argument) {
					Y := sub.FixAs[Fun[Nat, Set[A]]]()
					isOld := sub.Assume()
					member := sub.Have(
						"the tuple picks an old configuration at every occurrence",
						"∀i:num. i ∈ J ⇒ Y(i) ∈ O(i)",
						ByIndex(isOld))
					emptyOff := sub.Have(
						"and the empty set off the occurrences",
						"∀i:num. i ∉ J ⇒ Y(i) = ∅",
						BySets(isOld, indexed_functions.IndexedFunctionsInactive))
					fibreAt := sub.Have(
						"at an occurrence the new configurations over that of Y are "+
							"the expansions of the choices for its parts, one for each",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i ∈ J",
							},
							Conclusion: "«fibres»(Y, i) = image(ξ(i, Y(i)), «choices»(i, Y(i))) ∧ " +
								"injective_on(«choices»(i, Y(i)), ξ(i, Y(i)))",
						},
						By(member, fibres))
					fibreSets := sub.TermAs[Fun[Nat, Set[Set[B]]]]("«fibres»(Y)")
					curried := sub.Have(
						"so the tuples picking at every occurrence a new configuration over "+
							"that of Y are the expansions of the joint choices, one for each",
						"indexed_functions(J, λi:num. ∅, «fibres»(Y)) = image(«tuple»(Y), «joint»(Y)) ∧ "+
							"injective_on(«joint»(Y), «tuple»(Y))",
						By(
							fibreAt,
							At(
								indexed_functions.CurriedChoices,
								J,
								sub.TermAs[Fun[Nat, Set[C]]]("λi:num. P(i, Y(i))"),
								r,
								fibreSets,
								sub.TermAs[Fun2[Nat, Fun[C, Nat], Set[B]]]("λi:num. ξ(i, Y(i))"),
								noneB)))
					sameSet := sub.Have(
						"the new tuples over Y are the tuples picking at every occurrence a "+
							"new configuration over that of Y, both being empty off the occurrences",
						"{S:num → set(B) | S ∈ «new tuples» ∧ «under»(S) = Y} = "+
							"indexed_functions(J, λi:num. ∅, «fibres»(Y))",
						By(emptyOff, At(indexed_functions.CoordinatewiseFibre, J, noneB, Q, noneA, π, Y)))
					sub.Show(
						"which are the expansions of the joint choices, one for each",
						By(sameSet, curried))
				}))
			counted := arg.Have(
				"the tuples of sets of records with at most N records in all are finitely many, at most 2^(2uN)",
				"finite(«sparse tuples») ∧ card(«sparse tuples») ≤ 2 ^ (2 * u * N)",
				By(finiteJ, fewOccurrences, wide, records, At(nat_sum.SubsetTupleCountPowerOfTwo, J, R, u, N)))
			smallIsSparse := arg.Have(
				"an old tuple of volume at most N is one of them, every record having positive mass",
				Statement{
					Binders: "∀Y:(num → set(A)).",
					Hypotheses: []string{
						"Y ∈ «old tuples»",
						"Σ_{i∈J} Σ_{q∈Y(i)} μ(i, q) ≤ N",
					},
					Conclusion: "Y ∈ indexed_functions(J, λi:num. ∅, λi:num. {S:set(A) | S ⊆ R(i)}) ∧ " +
						"Σ_{i∈J} card(Y(i)) ≤ N",
				},
				Derive(func(sub *Argument) {
					sub.FixAs[Fun[Nat, Set[A]]]()
					small := sub.Assume()
					parts := sub.Conjuncts(
						small,
						"the tuple is an old tuple",
						"its volume is at most N")
					isOld, volume := parts[0], parts[1]
					member := sub.Have(
						"the tuple picks an old configuration at every occurrence",
						"∀i:num. i ∈ J ⇒ Y(i) ∈ O(i)",
						ByIndex(isOld))
					emptyOff := sub.Have(
						"and the empty set off the occurrences",
						"∀i:num. i ∉ J ⇒ Y(i) = ∅",
						BySets(isOld, indexed_functions.IndexedFunctionsInactive))
					inRecords := sub.Have(
						"every configuration it picks is a set of records of its occurrence",
						"∀i:num. i ∈ J ⇒ Y(i) ⊆ R(i)",
						By(member, cut))
					subsets := sub.Have(
						"so it is a tuple of sets of records",
						"Y ∈ indexed_functions(J, λi:num. ∅, λi:num. {S:set(A) | S ⊆ R(i)})",
						BySets(
							inRecords,
							emptyOff,
							indexed_functions.IndexedFunctionsDef.At(
								J,
								noneA,
								sub.TermAs[Fun[Nat, Set[Set[A]]]]("λi:num. {S:set(A) | S ⊆ R(i)}"))))
					cardAt := sub.Have(
						"at an occurrence the configuration has at most as many records as its volume",
						"∀i:num. i ∈ J ⇒ card(Y(i)) ≤ Σ_{q∈Y(i)} μ(i, q)",
						Derive(func(inner *Argument) {
							i := inner.FixAs[Nat]()
							in := inner.Assume()
							here := inner.TermAs[Set[A]]("Y(i)")
							finiteHere := inner.Have(
								"the configuration is finite, a set of the finitely many records",
								"finite(Y(i))",
								By(in, inRecords.At(i), records.At(i), finite_set.FiniteSubset.At(here, R.Apply(i))))
							positiveHere := inner.Have(
								"each of its records has positive mass",
								"∀q:A. q ∈ Y(i) ⇒ 0 < μ(i, q)",
								Derive(func(deep *Argument) {
									q := deep.FixAs[A]()
									picked := deep.Assume()
									isRecord := deep.Have(
										"it is a record of the occurrence",
										"q ∈ R(i)",
										BySets(picked, inRecords.At(i), in))
									deep.Show(
										"whose mass is positive",
										By(in, isRecord, positive.At(i, q)))
								}))
							inner.Show(
								"so its records, counted once each, number at most its volume",
								By(
									finiteHere,
									positiveHere,
									nat_sum.CardLeSumOfPositive.At(here, inner.TermAs[Fun[A, Nat]]("λq:A. μ(i, q)"))))
						}))
					cardSum := sub.Have(
						"so the tuple has at most as many records as its volume",
						"Σ_{i∈J} card(Y(i)) ≤ Σ_{i∈J} Σ_{q∈Y(i)} μ(i, q)",
						By(
							finiteJ,
							cardAt,
							nat_sum.Monotone.At(
								J,
								sub.TermAs[Fun[Nat, Nat]]("λi:num. card(Y(i))"),
								sub.TermAs[Fun[Nat, Nat]]("λi:num. Σ_{q∈Y(i)} μ(i, q)"))))
					sub.Show(
						"a tuple of sets of records with at most N records in all",
						ByArith(volume, subsets, cardSum))
				}))
			included := arg.Have(
				"so the old tuples of volume at most N are among those tuples",
				"«small tuples» ⊆ «sparse tuples»",
				BySets(smallIsSparse))
			count := arg.Have(
				"and number at most 2^(2uN)",
				"card(«small tuples») ≤ 2 ^ (2 * u * N)",
				ByArith(
					counted,
					included,
					cardinality.CardSubset.At(
						arg.TermAs[Set[Fun[Nat, Set[A]]]]("«small tuples»"),
						arg.TermAs[Set[Fun[Nat, Set[A]]]]("«sparse tuples»"))))
			arg.Show(
				"the tuples are finitely many, few have small volume, and the new "+
					"tuples lie over the old ones as the expansions of their joint choices",
				By(finiteOldTuples, finiteNewTuples, count, underOld, fibresOver))
		})
}
