package disk_bundle_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_bounds"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
)

// bundleOldSums is the part of BundleRound on the sums of a tuple of old configurations, under
// the round's hypotheses on the cut: when every old configuration T of an occurrence i is cut
// into the parts P(i, T) and its volume, exponent and charges are the sums of its parts', a tuple
// Y of old configurations, one for each occurrence of J, has finitely many pairs of an occurrence
// and a part, each part a descriptor of its occurrence; its volume, exponent and charges are the
// sums over the pairs, 4aK times the terminals of the pairs is at most N, and 36a times their
// stubs is at most the volume. Each double sum over the occurrences and the parts is first the
// sum of the per-occurrence identities and then, by PairSums, a sum over the pairs. The
// abbreviations «old tuples» and «pairs» are those of BundleRound's statement.
func bundleOldSums(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀J:set(num). " +
			"∀O:(num → set(set(A))). " +
			"∀R:(num → set(A)). " +
			"∀X₀:(num → set(C)). " +
			"∀P:(num → set(A) → set(C)). " +
			"∀μ:(num → A → num). " +
			"∀e:(num → A → int). " +
			"∀c:(num → A → num → int). " +
			"∀m t s:(num → C → num). " +
			"∀η:(num → C → int). " +
			"∀γ:(num → C → num → int). " +
			"∀n:(num → num). " +
			"∀a K d N:num. " +
			"∀Y:(num → set(A)).",
		Hypotheses: []string{
			"finite(J)",
			"4 * a * K * Σ_{i∈J} n(i) ≤ N",
			"∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ T ⊆ R(i) ∧ finite(P(i, T)) ∧ P(i, T) ⊆ X₀(i)",
			"∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ Σ_{q∈T} μ(i, q) = Σ_{x∈P(i, T)} m(i, x)",
			"∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ Σ_{q∈T} e(i, q) = Σ_{x∈P(i, T)} η(i, x)",
			"∀i k:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ∧ k < d ⇒ Σ_{q∈T} c(i, q, k) = Σ_{x∈P(i, T)} γ(i, x, k)",
			"∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ Σ_{x∈P(i, T)} t(i, x) ≤ n(i)",
			"∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ 36 * a * Σ_{x∈P(i, T)} s(i, x) ≤ Σ_{q∈T} μ(i, q)",
			"Y ∈ «old tuples»",
		},
		Conclusion: "finite(«pairs»(Y)) ∧ " +
			"(∀x:prod(num, C). " +
			"    x ∈ «pairs»(Y) ⇒ " +
			"    fst(x) ∈ J ∧ Y(fst(x)) ∈ O(fst(x)) ∧ snd(x) ∈ P(fst(x), Y(fst(x))) ∧ snd(x) ∈ X₀(fst(x))) ∧ " +
			"Σ_{i∈J} Σ_{q∈Y(i)} μ(i, q) = Σ_{x∈«pairs»(Y)} m(fst(x), snd(x)) ∧ " +
			"Σ_{i∈J} Σ_{q∈Y(i)} e(i, q) = Σ_{x∈«pairs»(Y)} η(fst(x), snd(x)) ∧ " +
			"(∀k:num. k < d ⇒ Σ_{i∈J} Σ_{q∈Y(i)} c(i, q, k) = Σ_{x∈«pairs»(Y)} γ(fst(x), snd(x), k)) ∧ " +
			"4 * a * K * Σ_{x∈«pairs»(Y)} t(fst(x), snd(x)) ≤ N ∧ " +
			"36 * a * Σ_{x∈«pairs»(Y)} s(fst(x), snd(x)) ≤ Σ_{i∈J} Σ_{q∈Y(i)} μ(i, q)",
	},
		func(
			arg *Argument,
			J *Expr[Set[Nat]],
			O *Arrow[Nat, Set[Set[A]]],
			R *Arrow[Nat, Set[A]],
			X0 *Arrow[Nat, Set[C]],
			P *Arrow2[Nat, Set[A], Set[C]],
			μ *Arrow2[Nat, A, Nat],
			e *Arrow2[Nat, A, Int],
			c *Expr[Fun3[Nat, A, Nat, Int]],
			m, t, s *Arrow2[Nat, C, Nat],
			η *Arrow2[Nat, C, Int],
			γ *Expr[Fun3[Nat, C, Nat, Int]],
			n *Arrow[Nat, Nat],
			a, K, d, N *Expr[Nat],
			Y *Arrow[Nat, Set[A]],
			finiteJ, budget, cut, masses, exponents, charges, terminals, stubs, tuple Fact,
		) {
			member := arg.Have(
				"the tuple picks an old configuration at every occurrence",
				"∀i:num. i ∈ J ⇒ Y(i) ∈ O(i)",
				ByIndex(tuple))
			finiteParts := arg.Have(
				"which is cut into finitely many parts",
				"∀i:num. i ∈ J ⇒ finite(P(i, Y(i)))",
				By(member, cut))
			fubini := arg.Have(
				"so the pairs are finitely many, and a double sum over the occurrences "+
					"and the parts, of naturals or of integers, is the sum over the pairs",
				"finite(«pairs»(Y)) ∧ "+
					"(∀f:(num → C → num). Σ_{i∈J} Σ_{x∈P(i, Y(i))} f(i, x) = Σ_{p∈«pairs»(Y)} f(fst(p), snd(p))) ∧ "+
					"(∀f:(num → C → int). Σ_{i∈J} Σ_{x∈P(i, Y(i))} f(i, x) = Σ_{p∈«pairs»(Y)} f(fst(p), snd(p)))",
				By(
					finiteJ,
					finiteParts,
					At(int_bounds.PairSums, J, arg.TermAs[Fun[Nat, Set[C]]]("λi:num. P(i, Y(i))"))))
			overPairs := arg.Conjuncts(
				fubini,
				"the pairs of an occurrence and a part of its configuration are finitely many",
				"a double sum of naturals is the sum over the pairs",
				"a double sum of integers is the sum over the pairs")
			finitePairs, natOverPairs, intOverPairs := overPairs[0], overPairs[1], overPairs[2]
			pairIn := arg.Have(
				"a pair is an occurrence with a part of its configuration, and the part is a descriptor",
				Statement{
					Binders: "∀x:prod(num, C).",
					Hypotheses: []string{
						"x ∈ «pairs»(Y)",
					},
					Conclusion: "fst(x) ∈ J ∧ " +
						"Y(fst(x)) ∈ O(fst(x)) ∧ " +
						"snd(x) ∈ P(fst(x), Y(fst(x))) ∧ " +
						"snd(x) ∈ X₀(fst(x))",
				},
				Derive(func(sub *Argument) {
					sub.FixAs[Prod[Nat, C]]()
					isPair := sub.Assume()
					occurrence := sub.TermAs[Nat]("fst(x)")
					sub.Show(
						"the configuration at the pair's occurrence is cut into descriptors",
						BySets(isPair, member.At(occurrence), cut.At(occurrence, sub.TermAs[Set[A]]("Y(fst(x))"))))
				}))
			volumeAt := arg.Have(
				"at every occurrence the volume of the configuration is the mass of its parts",
				"∀i:num. i ∈ J ⇒ Σ_{q∈Y(i)} μ(i, q) = Σ_{x∈P(i, Y(i))} m(i, x)",
				By(member, masses))
			exponentAt := arg.Have(
				"its exponent is the exponent of its parts",
				"∀i:num. i ∈ J ⇒ Σ_{q∈Y(i)} e(i, q) = Σ_{x∈P(i, Y(i))} η(i, x)",
				By(member, exponents))
			terminalsAt := arg.Have(
				"its parts have at most n(i) terminals",
				"∀i:num. i ∈ J ⇒ Σ_{x∈P(i, Y(i))} t(i, x) ≤ n(i)",
				By(member, terminals))
			stubsAt := arg.Have(
				"and 36a times their stubs is at most its volume",
				"∀i:num. i ∈ J ⇒ 36 * a * Σ_{x∈P(i, Y(i))} s(i, x) ≤ Σ_{q∈Y(i)} μ(i, q)",
				By(member, stubs))
			volumes := arg.TermAs[Fun[Nat, Nat]]("λi:num. Σ_{q∈Y(i)} μ(i, q)")
			volume := arg.Have(
				"the volume of the tuple is the mass of the pairs",
				"Σ_{i∈J} Σ_{q∈Y(i)} μ(i, q) = Σ_{x∈«pairs»(Y)} m(fst(x), snd(x))",
				By(
					volumeAt,
					natOverPairs.At(m),
					nat_sum.Congruence.At(
						J,
						volumes,
						arg.TermAs[Fun[Nat, Nat]]("λi:num. Σ_{x∈P(i, Y(i))} m(i, x)"))))
			exponent := arg.Have(
				"the exponent of the tuple is the exponent of the pairs",
				"Σ_{i∈J} Σ_{q∈Y(i)} e(i, q) = Σ_{x∈«pairs»(Y)} η(fst(x), snd(x))",
				By(
					exponentAt,
					intOverPairs.At(η),
					int_sum.Congruence.At(
						J,
						arg.TermAs[Fun[Nat, Int]]("λi:num. Σ_{q∈Y(i)} e(i, q)"),
						arg.TermAs[Fun[Nat, Int]]("λi:num. Σ_{x∈P(i, Y(i))} η(i, x)"))))
			chargeSums := arg.Have(
				"each charge of the tuple below d is the charge of the pairs",
				"∀k:num. k < d ⇒ Σ_{i∈J} Σ_{q∈Y(i)} c(i, q, k) = Σ_{x∈«pairs»(Y)} γ(fst(x), snd(x), k)",
				Derive(func(sub *Argument) {
					sub.FixAs[Nat]()
					below := sub.Assume()
					chargeAt := sub.Have(
						"at every occurrence the charge of the configuration is the charge of its parts",
						"∀i:num. i ∈ J ⇒ Σ_{q∈Y(i)} c(i, q, k) = Σ_{x∈P(i, Y(i))} γ(i, x, k)",
						By(below, member, charges))
					sub.Show(
						"summed over the occurrences, it is the sum over the pairs",
						By(
							chargeAt,
							intOverPairs.At(sub.TermAs[Fun2[Nat, C, Int]]("λi:num. λx:C. γ(i, x, k)")),
							int_sum.Congruence.At(
								J,
								sub.TermAs[Fun[Nat, Int]]("λi:num. Σ_{q∈Y(i)} c(i, q, k)"),
								sub.TermAs[Fun[Nat, Int]]("λi:num. Σ_{x∈P(i, Y(i))} γ(i, x, k)"))))
				}))
			terminalSum := arg.Have(
				"the terminals of the parts, over all occurrences, are at most the sum of the n(i)",
				"Σ_{i∈J} Σ_{x∈P(i, Y(i))} t(i, x) ≤ Σ_{i∈J} n(i)",
				By(
					finiteJ,
					terminalsAt,
					nat_sum.Monotone.At(
						J,
						arg.TermAs[Fun[Nat, Nat]]("λi:num. Σ_{x∈P(i, Y(i))} t(i, x)"),
						n)))
			terminalBudget := arg.Have(
				"so 4aK times the terminals of the pairs is within the quota",
				"4 * a * K * Σ_{x∈«pairs»(Y)} t(fst(x), snd(x)) ≤ N",
				ByArith(terminalSum, natOverPairs.At(t), budget))
			stubSum := arg.Have(
				"summed over the occurrences, 36a times the stubs of the parts is at most the volume",
				"Σ_{i∈J} 36 * a * Σ_{x∈P(i, Y(i))} s(i, x) ≤ Σ_{i∈J} Σ_{q∈Y(i)} μ(i, q)",
				By(
					finiteJ,
					stubsAt,
					nat_sum.Monotone.At(
						J,
						arg.TermAs[Fun[Nat, Nat]]("λi:num. 36 * a * Σ_{x∈P(i, Y(i))} s(i, x)"),
						volumes)))
			stubBudget := arg.Have(
				"so 36a times the stubs of the pairs is at most the volume of the tuple",
				"36 * a * Σ_{x∈«pairs»(Y)} s(fst(x), snd(x)) ≤ Σ_{i∈J} Σ_{q∈Y(i)} μ(i, q)",
				ByArith(
					finiteJ,
					stubSum,
					natOverPairs.At(s),
					nat_sum.ScalarLeft.At(
						arg.TermAs[Nat]("36 * a"),
						arg.TermAs[Fun[Nat, Nat]]("λi:num. Σ_{x∈P(i, Y(i))} s(i, x)"),
						J)))
			arg.Show(
				"the pairs are finitely many and carry the sums and the two budgets of the tuple",
				By(finitePairs, pairIn, volume, exponent, chargeSums, terminalBudget, stubBudget))
		})
}
