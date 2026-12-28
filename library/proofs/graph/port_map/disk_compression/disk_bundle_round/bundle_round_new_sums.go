package disk_bundle_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_bounds"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
)

// bundleNewSums is the part of BundleRound on the sums of a tuple of expansions, under the
// round's hypotheses on the sums of an expansion: for a tuple Y of old configurations and a
// joint choice Z of an alternative for each pair of an occurrence and a part, the tuple of the
// expansions of the rows of Z has volume, exponent and charges the sums over the pairs of those
// of the chosen alternatives. At an occurrence i the row x ↦ Z((i, x)) is a choice for the parts
// of Y(i) (JointChoiceRow), so the hypotheses give the sums of its expansion over those parts;
// summed over the occurrences they are sums over the pairs by PairSums. The abbreviations «old
// tuples», «choices», «pairs», «joint» and «tuple» are those of BundleRound's statement.
func bundleNewSums(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀J:set(num). " +
			"∀O:(num → set(set(A))). " +
			"∀P:(num → set(A) → set(C)). " +
			"∀ξ:(num → set(A) → (C → num) → set(B)). " +
			"∀μ':(num → B → num). " +
			"∀e':(num → B → int). " +
			"∀c':(num → B → num → int). " +
			"∀r:(num → C → num). " +
			"∀m':(num → C → num → num). " +
			"∀η:(num → C → int). " +
			"∀ε:(num → C → num → int). " +
			"∀γ':(num → C → num → num → int). " +
			"∀d:num. " +
			"∀Y:(num → set(A)). " +
			"∀Z:(prod(num, C) → num).",
		Hypotheses: []string{
			"finite(J)",
			"∀i:num. ∀T:set(A). i ∈ J ∧ T ∈ O(i) ⇒ finite(P(i, T))",
			"∀i:num. ∀T:set(A). ∀z:(C → num). " +
				"    i ∈ J ∧ T ∈ O(i) ∧ z ∈ «choices»(i, T) ⇒ " +
				"    Σ_{q∈ξ(i, T, z)} μ'(i, q) = Σ_{x∈P(i, T)} m'(i, x, z(x))",
			"∀i:num. ∀T:set(A). ∀z:(C → num). " +
				"    i ∈ J ∧ T ∈ O(i) ∧ z ∈ «choices»(i, T) ⇒ " +
				"    Σ_{q∈ξ(i, T, z)} e'(i, q) = Σ_{x∈P(i, T)} (η(i, x) + ε(i, x, z(x)))",
			"∀i k:num. ∀T:set(A). ∀z:(C → num). " +
				"    i ∈ J ∧ T ∈ O(i) ∧ z ∈ «choices»(i, T) ∧ k < d + 4 ⇒ " +
				"    Σ_{q∈ξ(i, T, z)} c'(i, q, k) = Σ_{x∈P(i, T)} γ'(i, x, z(x), k)",
			"Y ∈ «old tuples»",
			"Z ∈ «joint»(Y)",
		},
		Conclusion: "Σ_{i∈J} Σ_{q∈«tuple»(Y, Z, i)} μ'(i, q) = " +
			"Σ_{x∈«pairs»(Y)} m'(fst(x), snd(x), Z(x)) ∧ " +
			"Σ_{i∈J} Σ_{q∈«tuple»(Y, Z, i)} e'(i, q) = " +
			"Σ_{x∈«pairs»(Y)} (η(fst(x), snd(x)) + ε(fst(x), snd(x), Z(x))) ∧ " +
			"(∀k:num. " +
			"    k < d + 4 ⇒ " +
			"    Σ_{i∈J} Σ_{q∈«tuple»(Y, Z, i)} c'(i, q, k) = Σ_{x∈«pairs»(Y)} γ'(fst(x), snd(x), Z(x), k))",
	},
		func(
			arg *Argument,
			J *Expr[Set[Nat]],
			O *Arrow[Nat, Set[Set[A]]],
			P *Arrow2[Nat, Set[A], Set[C]],
			ξ *Expr[Fun3[Nat, Set[A], Fun[C, Nat], Set[B]]],
			μPrime *Arrow2[Nat, B, Nat],
			ePrime *Arrow2[Nat, B, Int],
			cPrime *Expr[Fun3[Nat, B, Nat, Int]],
			r *Arrow2[Nat, C, Nat],
			mPrime *Expr[Fun3[Nat, C, Nat, Nat]],
			η *Arrow2[Nat, C, Int],
			ε *Expr[Fun3[Nat, C, Nat, Int]],
			γPrime *Expr[Fun[Nat, Fun3[C, Nat, Nat, Int]]],
			d *Expr[Nat],
			Y *Arrow[Nat, Set[A]],
			Z *Arrow[Prod[Nat, C], Nat],
			finiteJ, finiteCut, masses, exponents, charges, tuple, joint Fact,
		) {
			member := arg.Have(
				"the tuple picks an old configuration at every occurrence",
				"∀i:num. i ∈ J ⇒ Y(i) ∈ O(i)",
				ByIndex(tuple))
			finiteParts := arg.Have(
				"which is cut into finitely many parts",
				"∀i:num. i ∈ J ⇒ finite(P(i, Y(i)))",
				By(member, finiteCut))
			parts := arg.TermAs[Fun[Nat, Set[C]]]("λi:num. P(i, Y(i))")
			fubini := arg.Have(
				"so a double sum over the occurrences and the parts, "+
					"of naturals or of integers, is the sum over the pairs",
				"finite(«pairs»(Y)) ∧ "+
					"(∀f:(num → C → num). Σ_{i∈J} Σ_{x∈P(i, Y(i))} f(i, x) = Σ_{p∈«pairs»(Y)} f(fst(p), snd(p))) ∧ "+
					"(∀f:(num → C → int). Σ_{i∈J} Σ_{x∈P(i, Y(i))} f(i, x) = Σ_{p∈«pairs»(Y)} f(fst(p), snd(p)))",
				By(finiteJ, finiteParts, At(int_bounds.PairSums, J, parts)))
			overPairs := arg.Conjuncts(
				fubini,
				"the pairs of an occurrence and a part of its configuration are finitely many",
				"a double sum of naturals is the sum over the pairs",
				"a double sum of integers is the sum over the pairs")
			natOverPairs, intOverPairs := overPairs[1], overPairs[2]
			rows := arg.Have(
				"the row of the joint choice at an occurrence chooses "+
					"an alternative for each part of its configuration",
				"∀i:num. i ∈ J ⇒ (λx:C. Z((i, x))) ∈ «choices»(i, Y(i))",
				By(joint, At(indexed_functions.JointChoiceRow, J, parts, r, Z)))
			massAt := arg.Have(
				"so at every occurrence the volume of the expansion is the mass of the chosen alternatives",
				"∀i:num. i ∈ J ⇒ Σ_{q∈«tuple»(Y, Z, i)} μ'(i, q) = Σ_{x∈P(i, Y(i))} m'(i, x, Z((i, x)))",
				By(member, rows, masses))
			mass := arg.Have(
				"the volume of the tuple of expansions is the mass of the chosen alternatives of the pairs",
				"Σ_{i∈J} Σ_{q∈«tuple»(Y, Z, i)} μ'(i, q) = Σ_{x∈«pairs»(Y)} m'(fst(x), snd(x), Z(x))",
				By(
					massAt,
					natOverPairs.At(arg.TermAs[Fun2[Nat, C, Nat]]("λi:num. λx:C. m'(i, x, Z((i, x)))")),
					nat_sum.Congruence.At(
						J,
						arg.TermAs[Fun[Nat, Nat]]("λi:num. Σ_{q∈«tuple»(Y, Z, i)} μ'(i, q)"),
						arg.TermAs[Fun[Nat, Nat]]("λi:num. Σ_{x∈P(i, Y(i))} m'(i, x, Z((i, x)))")),
					pairs.PairEta))
			exponentAt := arg.Have(
				"at every occurrence the exponent of the expansion is that "+
					"of the parts with the shifts of the chosen alternatives",
				"∀i:num. i ∈ J ⇒ Σ_{q∈«tuple»(Y, Z, i)} e'(i, q) = Σ_{x∈P(i, Y(i))} (η(i, x) + ε(i, x, Z((i, x))))",
				By(member, rows, exponents))
			exponent := arg.Have(
				"the exponent of the tuple of expansions is the sum over the pairs",
				"Σ_{i∈J} Σ_{q∈«tuple»(Y, Z, i)} e'(i, q) = "+
					"Σ_{x∈«pairs»(Y)} (η(fst(x), snd(x)) + ε(fst(x), snd(x), Z(x)))",
				By(
					exponentAt,
					intOverPairs.At(
						arg.TermAs[Fun2[Nat, C, Int]]("λi:num. λx:C. η(i, x) + ε(i, x, Z((i, x)))")),
					int_sum.Congruence.At(
						J,
						arg.TermAs[Fun[Nat, Int]]("λi:num. Σ_{q∈«tuple»(Y, Z, i)} e'(i, q)"),
						arg.TermAs[Fun[Nat, Int]]("λi:num. Σ_{x∈P(i, Y(i))} (η(i, x) + ε(i, x, Z((i, x))))")),
					pairs.PairEta))
			chargeSums := arg.Have(
				"each charge of the tuple of expansions below d + 4 is the sum over the pairs",
				Statement{
					Binders: "∀k:num.",
					Hypotheses: []string{
						"k < d + 4",
					},
					Conclusion: "Σ_{i∈J} Σ_{q∈«tuple»(Y, Z, i)} c'(i, q, k) = " +
						"Σ_{x∈«pairs»(Y)} γ'(fst(x), snd(x), Z(x), k)",
				},
				Derive(func(sub *Argument) {
					sub.FixAs[Nat]()
					below := sub.Assume()
					chargeAt := sub.Have(
						"at every occurrence the charge of the expansion is that of the chosen alternatives",
						"∀i:num. i ∈ J ⇒ Σ_{q∈«tuple»(Y, Z, i)} c'(i, q, k) = Σ_{x∈P(i, Y(i))} γ'(i, x, Z((i, x)), k)",
						By(below, member, rows, charges))
					sub.Show(
						"summed over the occurrences, it is the sum over the pairs",
						By(
							chargeAt,
							intOverPairs.At(
								sub.TermAs[Fun2[Nat, C, Int]]("λi:num. λx:C. γ'(i, x, Z((i, x)), k)")),
							int_sum.Congruence.At(
								J,
								sub.TermAs[Fun[Nat, Int]]("λi:num. Σ_{q∈«tuple»(Y, Z, i)} c'(i, q, k)"),
								sub.TermAs[Fun[Nat, Int]]("λi:num. Σ_{x∈P(i, Y(i))} γ'(i, x, Z((i, x)), k)")),
							pairs.PairEta))
				}))
			arg.Show(
				"the volume, the exponent and the charges of the tuple of expansions",
				By(mass, exponent, chargeSums))
		})
}
