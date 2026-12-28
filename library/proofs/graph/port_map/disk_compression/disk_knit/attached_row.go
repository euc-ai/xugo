package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// AttachedRow — one occurrence of a slab in an attached row: for a knit on records below r
// with bits and input bits below 2, the sockets and their reverses coded one-to-one by letters below
// 2^W, the socket letters and the terminal letters of a row m of multiplicities hold exactly when m
// takes each record at most once, its sockets balance, it has one root and every record it takes at
// a terminal shows the input bit there. The socket letters are the balance (SocketLetters) and the
// terminal letters are each terminal carried once with the input bit (TerminalLetters); terminal 0
// is the root, and a balanced row with one root takes no record twice (KnitNodup) and carries every
// terminal once (KnitTerminals).
var AttachedRow = attachedRowThm{family.Add(registry.ProofEntry{
	Name: "AttachedRow",
	Key:  "prop_41fdef2aa5c409fa",
	Build: family.Theorem(Statement{
		Binders: "∀r n W:num. ∀t β y m:(num → num). ∀κ:(num → num → prod(B, B)). ∀c:(prod(B, B) → num).",
		Hypotheses: []string{
			"disk_knit({j:num | j < r}, n, t, κ)",
			"0 < n",
			"∀j:num. j < r ⇒ β(j) < 2",
			"∀i:num. i < n ⇒ y(i) < 2",
			"injective_on(«sockets», c)",
			"∀k:prod(B, B). k ∈ «sockets» ⇒ c(k) < 2 ^ W",
		},
		Conclusion: "(∀ℓ:num. " +
			"    ℓ < 2 ^ W ⇒ Σ_{j<r} int_of_num(m(j)) * socket_letter(κ, c, j, ℓ) = int_of_num(0)) ∧ " +
			"(∀k:num. " +
			"    k < 2 * n ⇒ " +
			"    Σ_{j<r} int_of_num(m(j)) * terminal_letter(t, β, j, k) = " +
			"    int_of_num(bit_value(rem(k, 2) = y(div(k, 2))))) ⇔ " +
			"(∀j:num. j < r ⇒ m(j) ≤ 1) ∧ " +
			"disk_balanced({j:num | j < r}, κ, m) ∧ " +
			"Σ_{j∈{j:num | j < r ∧ t(j) = 1}} m(j) = 1 ∧ " +
			"(∀j i:num. j < r ∧ 0 < m(j) ∧ i < n ∧ t(j) = i + 1 ⇒ β(j) = y(i))",
		Abbrev: Abbrev{
			{Name: "sockets", Text: "{κ(j, p) | j:num, p:num | j < r ∧ p < 4} ∪ " +
				"{pair_swap(κ(j, p)) | j:num, p:num | j < r ∧ p < 4}"},
		},
	},
		func(
			a *Argument,
			r, n, W *Expr[Nat],
			t, β, y, m *Arrow[Nat, Nat],
			κ *Arrow2[Nat, Nat, Prod[B, B]],
			c *Arrow[Prod[B, B], Nat],
			knit, positive, bits, inputs, oneToOne, coded Fact,
		) {
			records := a.TermAs[Set[Nat]]("{j:num | j < r}")
			finite := num_segment.FiniteBelowStrict.At(r)
			sockets := a.Have(
				"the socket letters balance exactly when the sockets do",
				"(∀ℓ:num. ℓ < 2 ^ W ⇒ Σ_{j<r} int_of_num(m(j)) * socket_letter(κ, c, j, ℓ) = int_of_num(0)) ⇔ "+
					"disk_balanced({j:num | j < r}, κ, m)",
				By(oneToOne, coded, At(SocketLetters, r, W, κ, c, m)))
			terminals := a.Have(
				"the terminal letters read the input exactly when each terminal is carried once with the input bit",
				"(∀k:num. "+
					"    k < 2 * n ⇒ "+
					"    Σ_{j<r} int_of_num(m(j)) * terminal_letter(t, β, j, k) = "+
					"    int_of_num(bit_value(rem(k, 2) = y(div(k, 2))))) ⇔ "+
					"(∀i:num. "+
					"    i < n ⇒ "+
					"    Σ_{j∈{j:num | j < r ∧ t(j) = i + 1}} m(j) = 1 ∧ "+
					"    (∀j:num. j < r ∧ 0 < m(j) ∧ t(j) = i + 1 ⇒ β(j) = y(i)))",
				By(bits, inputs, At(TerminalLetters, r, n, t, β, y, m)))
			a.Iff()
			a.Forward(
				"the letters make the row a balanced row with one root reading the input",
				func(b *Argument, read Fact) {
					letters := b.Conjuncts(
						read,
						"the socket letters balance",
						"the terminal letters read the input")
					balanced := b.Have(
						"so the sockets balance",
						"disk_balanced({j:num | j < r}, κ, m)",
						sockets.Rw(),
						By(letters[0]))
					carried := b.Have(
						"and every terminal is carried once with the input bit",
						Statement{
							Binders: "∀i:num.",
							Hypotheses: []string{
								"i < n",
							},
							Conclusion: "Σ_{j∈{j:num | j < r ∧ t(j) = i + 1}} m(j) = 1 ∧ " +
								"(∀j:num. j < r ∧ 0 < m(j) ∧ t(j) = i + 1 ⇒ β(j) = y(i))",
						},
						terminals.RwRev(),
						By(letters[1]))
					root := b.Have(
						"terminal 0 is the root, carried once",
						"Σ_{j∈{j:num | j < r ∧ t(j) = 1}} m(j) = 1",
						By(GroupPremises(positive, carried.At(b.TermAs[Nat]("0")))))
					nodup := b.Have(
						"a balanced row with one root takes no record twice",
						"∀j:num. j < r ⇒ m(j) ≤ 1",
						Derive(func(d *Argument) {
							j := d.FixAs[Nat]("j")
							record := d.Assume()
							d.Show(
								"the knit tells the copies apart",
								By(knit, finite, balanced, root, record, At(KnitNodup, records, n, t, κ, m, j)))
						}))
					b.Show(
						"so the row is balanced with one root, reading the input at every terminal",
						By(nodup, balanced, root, carried))
				})
			a.Backward(
				"a balanced row with one root reading the input satisfies the letters",
				func(b *Argument, configured Fact) {
					row := b.Conjuncts(
						configured,
						"each record is taken at most once",
						"the sockets balance",
						"there is one root",
						"every record taken at a terminal shows the input bit")
					once := b.Have(
						"the knit carries every terminal once",
						"∀i:num. i < n ⇒ Σ_{j∈{j:num | j < r ∧ t(j) = i + 1}} m(j) = 1",
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							below := d.Assume()
							d.Show(
								"a balanced row with one root carries terminal i on exactly one copy",
								By(knit, finite, row[1], row[2], below, At(KnitTerminals, records, n, t, κ, m, i)))
						}))
					b.Show(
						"both kinds of letters hold",
						SplitConj(
							Case(
								"the socket letters balance",
								sockets.RwRev(),
								By(row[1])),
							Case(
								"the terminal letters read the input",
								terminals.Rw(),
								Derive(func(d *Argument) {
									i := d.FixAs[Nat]("i")
									below := d.Assume()
									d.Show(
										"terminal i is carried once, every copy showing the input bit",
										SplitConj(
											Case(
												"the knit carries it once",
												By(GroupPremises(below, once.At(i)))),
											Case(
												"each copy shows the input bit",
												By(below, row[3]))))
								}))))
				})
		}),
})}
