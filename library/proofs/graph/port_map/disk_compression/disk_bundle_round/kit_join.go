package disk_bundle_round

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// KitBundleRound — a round on structural configurations is read on kits lying over them: let the
// structural configurations O and Q of the occurrences satisfy the round — once every tuple of
// old ones that the gate G accepts with a nonzero weight has volume at most N, the two bundle
// sums, at G and at the new gate G', agree within 2^(-2N) modulo 2 and every accepted new tuple
// has a times its volume at most N and its exponent at least −D. If the configurations of an old
// and of a new kit lie over O and Q, the old map not raising the volume and the new one not
// lowering it, and every tuple of old kit configurations that G accepts has volume at most N,
// then the same holds of the two bundle sums of the kits. Each kit sum regroups along its map
// into the structural sum (BundleRegrouping), and the round's budget holds: an accepted
// structural tuple of nonzero weight lies under an accepted tuple of old kit configurations
// (BundleTupleAbove), whose volume, at most N, is at least its own. An accepted tuple of new kit
// configurations lies over an accepted structural tuple with its exponent and at least its
// volume (BundleTupleImage), which the round bounds.
var KitBundleRound = kitBundleRoundThm{family.Add(registry.ProofEntry{
	Name: "KitBundleRound",
	Key:  "prop_945ecf5fcb2f475e",
	Reading: "J is the set of occurrences of a bundle and b its exterior exponent. At occurrence " +
		"i, O(i) and Q(i) are the old and the new structural configurations, sets of records with " +
		"volumes μ and μ', exponents e and e', gate charges c and c' and weights ω and ω'; Z(i) and " +
		"Z'(i) are the configurations of the old and of the new kit, sets of records with exponents f " +
		"and f', weights g and g', gate charges χ and χ' and volumes v and v', which Φ(i) and Φ'(i) " +
		"send to the structural ones. N is the round's quota, a the shrink factor and D the depth.",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(num). " +
			"∀O:(num → set(set(A))). " +
			"∀Q:(num → set(set(B))). " +
			"∀μ:(num → A → num). " +
			"∀μ':(num → B → num). " +
			"∀e:(num → A → int). " +
			"∀e':(num → B → int). " +
			"∀c:(num → A → num → int). " +
			"∀c':(num → B → num → int). " +
			"∀ω:(num → set(A) → int). " +
			"∀ω':(num → set(B) → int). " +
			"∀G G':disk_gate. " +
			"∀a N D:num. " +
			"∀b:int. " +
			"∀Z:(num → set(set(U))). " +
			"∀Z':(num → set(set(V))). " +
			"∀Φ:(num → set(U) → set(A)). " +
			"∀Φ':(num → set(V) → set(B)). " +
			"∀f g:(num → U → int). " +
			"∀χ:(num → U → num → int). " +
			"∀v:(num → U → num). " +
			"∀f' g':(num → V → int). " +
			"∀χ':(num → V → num → int). " +
			"∀v':(num → V → num).",
		Hypotheses: []string{
			"finite(J)",
			"(∀Y:(num → set(A)). " +
				"    Y ∈ disk_accepted_tuples(J, O, e, c, G, b) ∧ Π_{i∈J} ω(i, Y(i)) ≠ &0 ⇒ " +
				"    Σ_{i∈J} Σ_{q∈Y(i)} μ(i, q) ≤ N) ⇒ " +
				"real_near(1, " +
				"    &1 / &2 ^ (2 * N), " +
				"    disk_bundle_sum(J, O, e, ω, c, G, b), " +
				"    disk_bundle_sum(J, Q, e', ω', c', G', b)) ∧ " +
				"(∀Y:(num → set(B)). " +
				"    Y ∈ disk_accepted_tuples(J, Q, e', c', G', b) ⇒ " +
				"    a * Σ_{i∈J} Σ_{q∈Y(i)} μ'(i, q) ≤ N ∧ -&D ≤ b + Σ_{i∈J} Σ_{q∈Y(i)} e'(i, q))",
			"∀i:num. i ∈ J ⇒ disk_lies_over(G.size, O(i), e(i), c(i), ω(i), Φ(i), Z(i), f(i), χ(i), g(i))",
			"∀i:num. ∀S:set(U). i ∈ J ∧ S ∈ Z(i) ⇒ Σ_{q∈Φ(i, S)} μ(i, q) ≤ Σ_{j∈S} v(i, j)",
			"∀i:num. " +
				"    i ∈ J ⇒ disk_lies_over(G'.size, Q(i), e'(i), c'(i), ω'(i), Φ'(i), Z'(i), f'(i), χ'(i), g'(i))",
			"∀i:num. ∀S:set(V). i ∈ J ∧ S ∈ Z'(i) ⇒ Σ_{j∈S} v'(i, j) ≤ Σ_{q∈Φ'(i, S)} μ'(i, q)",
			"∀C:(num → set(U)). C ∈ disk_accepted_tuples(J, Z, f, χ, G, b) ⇒ Σ_{i∈J} Σ_{j∈C(i)} v(i, j) ≤ N",
		},
		Conclusion: "real_near(1, " +
			"    &1 / &2 ^ (2 * N), " +
			"    disk_bundle_sum(J, Z, f, λi:num. λS:set(U). Π_{j∈S} g(i, j), χ, G, b), " +
			"    disk_bundle_sum(J, Z', f', λi:num. λS:set(V). Π_{j∈S} g'(i, j), χ', G', b)) ∧ " +
			"(∀C:(num → set(V)). " +
			"    C ∈ disk_accepted_tuples(J, Z', f', χ', G', b) ⇒ " +
			"    a * Σ_{i∈J} Σ_{j∈C(i)} v'(i, j) ≤ N ∧ -&D ≤ b + Σ_{i∈J} Σ_{j∈C(i)} f'(i, j))",
	},
		func(
			arg *Argument,
			J *Expr[Set[Nat]],
			finite Fact,
			O *Arrow[Nat, Set[Set[A]]],
			Q *Arrow[Nat, Set[Set[B]]],
			μ *Arrow2[Nat, A, Nat],
			μʹ *Arrow2[Nat, B, Nat],
			e *Arrow2[Nat, A, Int],
			eʹ *Arrow2[Nat, B, Int],
			c *Expr[Fun3[Nat, A, Nat, Int]],
			cʹ *Expr[Fun3[Nat, B, Nat, Int]],
			ω *Arrow2[Nat, Set[A], Int],
			ωʹ *Arrow2[Nat, Set[B], Int],
			G, Gʹ *Expr[disk_knit.DiskGate],
			a, N, D *Expr[Nat],
			b *Expr[Int],
			round Fact,
			Z, Zʹ, Φ, Φʹ, f, g, χ, v, fʹ, gʹ, χʹ, vʹ Term,
			liesOld, massOld, liesNew, massNew, kitBudget Fact,
		) {
			oldClauses := arg.Conjuncts(
				arg.Have(
					"the old kit lies over the old structural configurations: "+
						"its map keeps exponents and charges, weights sum over fibres",
					"(∀i:num. ∀S:set(U). "+
						"    i ∈ J ∧ S ∈ Z(i) ⇒ "+
						"    Φ(i, S) ∈ O(i) ∧ "+
						"    Σ_{q∈Φ(i, S)} e(i, q) = Σ_{j∈S} f(i, j) ∧ "+
						"    (∀k:num. k < G.size ⇒ Σ_{q∈Φ(i, S)} c(i, q, k) = Σ_{j∈S} χ(i, j, k))) ∧ "+
						"(∀i:num. ∀T:set(A). "+
						"    i ∈ J ∧ T ∈ O(i) ⇒ ω(i, T) = Σ_{S∈{S:set(U) | S ∈ Z(i) ∧ Φ(i, S) = T}} Π_{j∈S} g(i, j))",
					Unfold(disk_knit.DiskLiesOverDef),
					By(liesOld)),
				"Φ keeps the exponent and the gate charges",
				"and the structural weights sum over its fibres")
			keptOld, weightsOld := oldClauses[0], oldClauses[1]
			keptNew := arg.Have(
				"the new kit's configurations are sent into the new "+
					"structural ones, keeping the exponent and the gate charges",
				Statement{
					Binders: "∀i:num. ∀S:set(V).",
					Hypotheses: []string{
						"i ∈ J",
						"S ∈ Z'(i)",
					},
					Conclusion: "Φ'(i, S) ∈ Q(i) ∧ " +
						"Σ_{q∈Φ'(i, S)} e'(i, q) = Σ_{j∈S} f'(i, j) ∧ " +
						"(∀k:num. k < G'.size ⇒ Σ_{q∈Φ'(i, S)} c'(i, q, k) = Σ_{j∈S} χ'(i, j, k))",
				},
				Unfold(disk_knit.DiskLiesOverDef),
				By(liesNew))
			budget := arg.Have(
				"an accepted tuple of old structural configurations of nonzero weight has volume at most N",
				Statement{
					Binders: "∀Y:(num → set(A)).",
					Hypotheses: []string{
						"Y ∈ disk_accepted_tuples(J, O, e, c, G, b)",
						"Π_{i∈J} ω(i, Y(i)) ≠ &0",
					},
					Conclusion: "Σ_{i∈J} Σ_{q∈Y(i)} μ(i, q) ≤ N",
				},
				Derive(func(p *Argument) {
					Y := p.FixAs[Fun[Nat, Set[A]]]("Y")
					weighty := p.Assume()
					C, above := p.Unpack(
						GroupPremises(
							finite,
							keptOld,
							weightsOld,
							weighty,
							At(BundleTupleAbove, J, Z, O, Φ, f, g, χ, e, c, ω, G, b, Y)),
						"C")
					over := p.Conjuncts(
						above,
						"Y lies under an accepted tuple C of old kit configurations",
						"at an occurrence Φ sends the configuration of C to that of Y")
					acceptedAbove, sentToY := over[0], over[1]
					each := p.Have(
						"Φ does not raise the volume: at an occurrence that of Y is at most that of C",
						"∀i:num. i ∈ J ⇒ Σ_{q∈Y(i)} μ(i, q) ≤ Σ_{j∈C(i)} v(i, j)",
						By(Normalized, sentToY, massOld))
					total := p.Have(
						"so the volume of Y is at most that of C",
						"Σ_{i∈J} Σ_{q∈Y(i)} μ(i, q) ≤ Σ_{i∈J} Σ_{j∈C(i)} v(i, j)",
						By(
							finite,
							each,
							nat_sum.Monotone.At(
								J,
								p.TermAs[Fun[Nat, Nat]]("λi:num. Σ_{q∈Y(i)} μ(i, q)"),
								p.TermAs[Fun[Nat, Nat]]("λi:num. Σ_{j∈C(i)} v(i, j)"))))
					p.Show(
						"which is at most N, the budget of the accepted kit tuples",
						By(total, acceptedAbove, kitBudget.At(C), nat_order.LessEqTrans))
				}))
			oldSum := arg.Have(
				"the old kit sum regroups along Φ into the bundle sum of the old structural configurations",
				"disk_bundle_sum(J, Z, f, λi:num. λS:set(U). Π_{j∈S} g(i, j), χ, G, b) = "+
					"disk_bundle_sum(J, O, e, ω, c, G, b)",
				By(finite, liesOld, At(BundleRegrouping, J, Z, O, Φ, f, g, χ, e, c, ω, G, b)))
			newSum := arg.Have(
				"and the new kit sum along Φ' into the bundle sum of the new structural configurations",
				"disk_bundle_sum(J, Z', f', λi:num. λS:set(V). Π_{j∈S} g'(i, j), χ', G', b) = "+
					"disk_bundle_sum(J, Q, e', ω', c', G', b)",
				By(finite, liesNew, At(BundleRegrouping, J, Zʹ, Q, Φʹ, fʹ, gʹ, χʹ, eʹ, cʹ, ωʹ, Gʹ, b)))
			arg.Show(
				"the round on the structural configurations, read on the kits",
				SplitConj(
					Case(
						"the round compares the two structural sums, which are the two kit sums",
						By(round, budget, oldSum, newSum)),
					Case(
						"an accepted tuple of new kit configurations keeps the budget of the structural tuple under it",
						Derive(func(p *Argument) {
							C := p.Fix("C")
							accepted := p.Assume()
							_, under := p.UnpackAs[Fun[Nat, Set[B]]](
								GroupPremises(
									keptNew,
									accepted,
									At(BundleTupleImage, J, Zʹ, Q, Φʹ, fʹ, χʹ, eʹ, cʹ, Gʹ, b, C)),
								"Y")
							below := p.Conjuncts(
								under,
								"C lies over an accepted tuple Y of new structural configurations",
								"at an occurrence Φ' sends the configuration of C to that of Y",
								"and Y has the exponent of C")
							acceptedBelow, sentToY, sameExponent := below[0], below[1], below[2]
							bounds := p.Have(
								"the round bounds the volume and the exponent of Y",
								"a * Σ_{i∈J} Σ_{q∈Y(i)} μ'(i, q) ≤ N ∧ -&D ≤ b + Σ_{i∈J} Σ_{q∈Y(i)} e'(i, q)",
								By(round, budget, acceptedBelow))
							each := p.Have(
								"Φ' does not lower the volume: at an occurrence that of C is at most that of Y",
								"∀i:num. i ∈ J ⇒ Σ_{j∈C(i)} v'(i, j) ≤ Σ_{q∈Y(i)} μ'(i, q)",
								By(Normalized, sentToY, massNew))
							total := p.Have(
								"so the volume of C is at most that of Y",
								"Σ_{i∈J} Σ_{j∈C(i)} v'(i, j) ≤ Σ_{i∈J} Σ_{q∈Y(i)} μ'(i, q)",
								By(
									finite,
									each,
									nat_sum.Monotone.At(
										J,
										p.TermAs[Fun[Nat, Nat]]("λi:num. Σ_{j∈C(i)} v'(i, j)"),
										p.TermAs[Fun[Nat, Nat]]("λi:num. Σ_{q∈Y(i)} μ'(i, q)"))))
							p.Show(
								"and the round bounds Y",
								SplitConj(
									Case(
										"a times the volume of C is at most a times that of Y, at most N",
										ByArith(total, bounds)),
									Case(
										"the exponent of C is that of Y, at least −D",
										By(bounds, sameExponent))))
						}))))
		}),
})}
