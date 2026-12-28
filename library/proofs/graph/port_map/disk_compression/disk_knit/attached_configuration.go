package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/words/machine_word"
	"github.com/euc-ai/xugo/library/registry"
)

// AttachedConfiguration — the row below r that is the indicator of a set S of records below r
// satisfies the socket and terminal letters of a knit exactly when S is a configuration: its
// sockets balance, it has exactly one root, and every record of S at a terminal i < n shows the
// input bit y(i). AttachedRow reads the letters as a balanced row with one root reading the input,
// and the row weighs and counts as S does (IndicatorRow).
var AttachedConfiguration = attachedConfigurationThm{family.Add(registry.ProofEntry{
	Name: "AttachedConfiguration",
	Key:  "prop_3a4a24914ddb2541",
	Build: family.Theorem(Statement{
		Binders: "∀r n W:num. " +
			"∀t β y m:(num → num). " +
			"∀κ:(num → num → prod(B, B)). " +
			"∀c:(prod(B, B) → num). " +
			"∀S:set(num).",
		Hypotheses: []string{
			"disk_knit({j:num | j < r}, n, t, κ)",
			"0 < n",
			"∀j:num. j < r ⇒ β(j) < 2",
			"∀i:num. i < n ⇒ y(i) < 2",
			"injective_on(«sockets», c)",
			"∀k:prod(B, B). k ∈ «sockets» ⇒ c(k) < 2 ^ W",
			"S ⊆ {j:num | j < r}",
			"∀j:num. j < r ⇒ m(j) = bit_value(j ∈ S)",
		},
		Conclusion: "(∀ℓ:num. " +
			"    ℓ < 2 ^ W ⇒ Σ_{j<r} int_of_num(m(j)) * socket_letter(κ, c, j, ℓ) = int_of_num(0)) ∧ " +
			"(∀k:num. " +
			"    k < 2 * n ⇒ " +
			"    Σ_{j<r} int_of_num(m(j)) * terminal_letter(t, β, j, k) = " +
			"    int_of_num(bit_value(rem(k, 2) = y(div(k, 2))))) ⇔ " +
			"S ∈ disk_configurations({j:num | j < r}, n, t, β, κ, y)",
		Abbrev: Abbrev{
			{Name: "sockets", Text: "{κ(j, p) | j:num, p:num | j < r ∧ p < 4} ∪ " +
				"{pair_swap(κ(j, p)) | j:num, p:num | j < r ∧ p < 4}"},
			// Read by the proof alone: what the letters say of the row m.
			{Name: "row", Text: "(∀j:num. j < r ⇒ m(j) ≤ 1) ∧ " +
				"disk_balanced({j:num | j < r}, κ, m) ∧ " +
				"Σ_{j∈{j:num | j < r ∧ t(j) = 1}} m(j) = 1 ∧ " +
				"(∀j i:num. j < r ∧ 0 < m(j) ∧ i < n ∧ t(j) = i + 1 ⇒ β(j) = y(i))"},
		},
	},
		func(
			a *Argument,
			r, n, W *Expr[Nat],
			t, β, y, m *Arrow[Nat, Nat],
			κ *Arrow2[Nat, Nat, Prod[B, B]],
			c *Arrow[Prod[B, B], Nat],
			S *Expr[Set[Nat]],
			knit, positive, bits, inputs, oneToOne, coded, inside, indicator Fact,
		) {
			letters := a.Have(
				"the letters hold exactly when the row is balanced with one root, reading the input",
				"(∀ℓ:num. ℓ < 2 ^ W ⇒ Σ_{j<r} int_of_num(m(j)) * socket_letter(κ, c, j, ℓ) = int_of_num(0)) ∧ "+
					"(∀k:num. "+
					"    k < 2 * n ⇒ "+
					"    Σ_{j<r} int_of_num(m(j)) * terminal_letter(t, β, j, k) = "+
					"    int_of_num(bit_value(rem(k, 2) = y(div(k, 2))))) ⇔ "+
					"«row»",
				By(knit, positive, bits, inputs, oneToOne, coded, At(AttachedRow, r, n, W, t, β, y, m, κ, c)))
			weighs := a.Conjuncts(
				GroupPremises(inside, indicator, At(IndicatorRow, r, S, m)),
				"the row weighs as S does",
				"in ℤ too",
				"its powers multiply as S does",
				"and summed over the records with a property it counts the members of S with it")
			taken := a.Have(
				"the row takes exactly the members of S, once each",
				"∀j:num. j < r ⇒ (j ∈ S ∧ m(j) = 1) ∨ (¬(j ∈ S) ∧ m(j) = 0)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					record := b.Assume()
					b.Cases(b.TermAs[Bool]("j ∈ S"))
					b.When(
						"a member of S is taken once",
						func(d *Argument, member Fact) {
							d.Show(
								"its indicator is 1",
								ByArith(member, GroupPremises(record, indicator.At(j)), machine_word.BitValueDef))
						})
					b.Otherwise(
						"a record off S is not taken",
						func(d *Argument, outside Fact) {
							d.Show(
								"its indicator is 0",
								ByArith(outside, GroupPremises(record, indicator.At(j)), machine_word.BitValueDef))
						})
				}))
			members := a.Have(
				"the records the row takes are the members of S",
				"∀j:num. j ∈ S ⇔ j < r ∧ 0 < m(j)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Iff()
					b.Forward(
						"a member of S is a record, taken once",
						func(d *Argument, member Fact) {
							record := d.Have(
								"it is a record",
								"j < r",
								BySets(inside, member))
							d.Show(
								"and the row takes it",
								ByArith(record, member, taken.At(j)))
						})
					b.Backward(
						"a record the row takes is a member",
						func(d *Argument, kept Fact) {
							d.Show(
								"it is in S",
								ByArith(kept, taken.At(j)))
						})
				}))
			balance := a.Have(
				"the row's sockets balance exactly when those of S do",
				"disk_balanced({j:num | j < r}, κ, m) ⇔ disk_balanced(S, κ, λj:num. 1)",
				Derive(func(b *Argument) {
					b.Do(Unfold(DiskBalancedDef))
					weighed := func(d *Argument, k *Expr[Prod[B, B]]) (Fact, Fact) {
						return weighs[0].At(
								d.TermAs[Fun[Nat, Nat]]("λj:num. card({p:num | p < 4 ∧ κ(j, p) = pair_swap(k)})")),
							weighs[0].At(d.TermAs[Fun[Nat, Nat]]("λj:num. card({p:num | p < 4 ∧ κ(j, p) = k})"))
					}
					b.Iff()
					b.Forward(
						"a balanced row balances S",
						func(d *Argument, rowBalanced Fact) {
							k := d.FixAs[Prod[B, B]]("k")
							reverse, same := weighed(d, k)
							d.Show(
								"weigh both sides by the row",
								By(rowBalanced.At(k), reverse, same, nat_arith.OneMul))
						})
					b.Backward(
						"balanced S balances the row",
						func(d *Argument, setBalanced Fact) {
							k := d.FixAs[Prod[B, B]]("k")
							reverse, same := weighed(d, k)
							d.Show(
								"weigh both sides by the row",
								By(setBalanced.At(k), reverse, same, nat_arith.OneMul))
						})
				}))
			roots := weighs[3].At(a.TermAs[Fun[Nat, Bool]]("λj:num. t(j) = 1"))
			a.Do(letters.Rw())
			a.Iff()
			a.Forward(
				"a balanced row with one root reading the input makes S a configuration",
				func(b *Argument, row Fact) {
					parts := b.Conjuncts(
						row,
						"the row takes each record at most once",
						"its sockets balance",
						"it has one root",
						"and it reads the input")
					balancedS := b.Have(
						"the sockets of S balance",
						"disk_balanced(S, κ, λj:num. 1)",
						balance.RwRev(),
						By(parts[1]))
					rootS := b.Have(
						"S has one root",
						"card({j:num | j ∈ S ∧ t(j) = 1}) = 1",
						By(roots, parts[2]))
					inputS := b.Have(
						"every member of S at a terminal shows the input bit",
						"∀j i:num. j ∈ S ∧ i < n ∧ t(j) = i + 1 ⇒ β(j) = y(i)",
						By(members, parts[3]))
					b.Show(
						"so S, a set of records below r, is a configuration",
						By(inside, balancedS, rootS, inputS))
				})
			a.Backward(
				"a configuration S makes its row balanced with one root, reading the input",
				func(b *Argument, configuration Fact) {
					parts := b.Conjuncts(
						b.Unfolded(configuration, DiskConfigurationsDef),
						"S takes records below r",
						"the sockets of S balance",
						"S has one root",
						"and every member of S at a terminal shows the input bit")
					b.Show(
						"the row inherits each property",
						SplitConjAll(
							Case(
								"the row takes each record at most once",
								Derive(func(d *Argument) {
									j := d.FixAs[Nat]("j")
									record := d.Assume()
									d.Show(
										"it takes it once or not at all",
										ByArith(GroupPremises(record, taken.At(j))))
								})),
							Case(
								"its sockets balance",
								balance.Rw(),
								By(parts[1])),
							Case(
								"it has one root",
								By(roots, parts[2])),
							Case(
								"it reads the input",
								By(members, parts[3]))))
				})
		}),
})}
