package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/words/machine_word"
	"github.com/euc-ai/xugo/library/registry"
)

// TerminalLetters — with bits below 2 on the records and on the input, a row m of multiplicities
// reads the input bits on the terminal letters exactly when each terminal i is carried by one copy
// in all and every record carrying it with a copy shows the input bit y(i). Letter 2i + b counts
// the copies of the records at terminal i with bit b; at a terminal the letters 2i + y(i) and
// 2i + 1 − y(i) say that the copies showing the input bit number one and the others none.
var TerminalLetters = terminalLettersThm{family.Add(registry.ProofEntry{
	Name: "TerminalLetters",
	Key:  "prop_6bdf013f0934a028",
	Build: family.Sections(Statement{
		Binders: "∀r n:num. ∀t β y m:(num → num).",
		Hypotheses: []string{
			"∀j:num. j < r ⇒ β(j) < 2",
			"∀i:num. i < n ⇒ y(i) < 2",
		},
		Conclusion: "(∀k:num. " +
			"    k < 2 * n ⇒ " +
			"    Σ_{j<r} int_of_num(m(j)) * terminal_letter(t, β, j, k) = " +
			"    int_of_num(bit_value(rem(k, 2) = y(div(k, 2))))) ⇔ " +
			"(∀i:num. " +
			"    i < n ⇒ " +
			"    Σ_{j∈{j:num | j < r ∧ t(j) = i + 1}} m(j) = 1 ∧ " +
			"    (∀j:num. j < r ∧ 0 < m(j) ∧ t(j) = i + 1 ⇒ β(j) = y(i)))",
	}, terminalLettersSections),
})}

func terminalLettersSections(ctx *Script, headline string) *GoalStackNode {
	// A sum of multiplicities weighted by the indicator of P is the sum of the multiplicities where
	// P holds.
	indicator := ctx.Lemma(Statement{
		Binders: "∀s:set(A). ∀m:(A → num). ∀P:(A → bool).",
		Hypotheses: []string{
			"finite(s)",
		},
		Conclusion: "Σ_{j∈s} int_of_num(m(j)) * int_of_num(bit_value(P(j))) = " +
			"int_of_num(Σ_{j∈{j:A | j ∈ s ∧ P(j)}} m(j))",
	},
		func(a *Argument, s *Expr[Set[A]], m *Arrow[A, Nat], P *Arrow[A, Bool], finite Fact) {
			pointwise := a.Have(
				"weighted by the indicator, a multiplicity stays where P holds and vanishes elsewhere",
				"∀j:A. int_of_num(m(j)) * int_of_num(bit_value(P(j))) = int_of_num(COND(P(j), m(j), 0))",
				Derive(func(b *Argument) {
					b.FixAs[A]("j")
					b.Cases(b.TermAs[Bool]("P(j)"))
					b.When(
						"where P holds the indicator is one",
						func(c *Argument, holds Fact) {
							c.Show(
								"so the multiplicity stays",
								ByArith(holds, machine_word.BitValueDef))
						})
					b.Otherwise(
						"elsewhere it is zero",
						func(c *Argument, fails Fact) {
							c.Show(
								"so the term vanishes",
								ByArith(fails, machine_word.BitValueDef))
						})
				}))
			a.Show(
				"sum the multiplicities kept, read in ℕ",
				By(
					finite,
					pointwise,
					int_sum.IntOfNatSum.At(s, a.TermAs[Fun[A, Nat]]("λj:A. COND(P(j), m(j), 0)")),
					nat_sum.Restrict.At(s, P, m),
					int_sum.Congruence.At(
						s,
						a.TermAs[Fun[A, Int]]("λj:A. int_of_num(m(j)) * int_of_num(bit_value(P(j)))"),
						a.TermAs[Fun[A, Int]]("λj:A. int_of_num(COND(P(j), m(j), 0))"))))
		})

	return ctx.Theorem(headline, func(
		a *Argument,
		r, n *Expr[Nat],
		t, β, y, m *Arrow[Nat, Nat],
		bits, inputs Fact,
	) {
		records := a.TermAs[Set[Nat]]("{j:num | j < r}")
		counted := a.Have(
			"letter 2i + b counts the copies of the records at terminal i with bit b",
			Statement{
				Binders: "∀i b:num.",
				Hypotheses: []string{
					"b < 2",
				},
				Conclusion: "Σ_{j<r} int_of_num(m(j)) * terminal_letter(t, β, j, 2 * i + b) = " +
					"int_of_num(Σ_{j∈{j:num | j < r ∧ t(j) = i + 1 ∧ β(j) = b}} m(j))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.FixAs[Nat]("b")
				small := b.Assume()
				digits := b.Have(
					"2i + b has quotient i and remainder b",
					"div(2 * i + b, 2) = i ∧ rem(2 * i + b, 2) = b",
					ByArith(small))
				letter := b.TermAs[Nat]("2 * i + b")
				pointwise := b.Have(
					"so the letter of record j is the indicator of terminal i with bit b",
					"∀j:num. "+
						"    int_of_num(m(j)) * terminal_letter(t, β, j, 2 * i + b) = "+
						"    int_of_num(m(j)) * int_of_num(bit_value(t(j) = i + 1 ∧ β(j) = b))",
					b.ForEach(func(j *Expr[Nat]) Action {
						return By(Normalized, TerminalLetterDef.At(t, β, j, letter), digits)
					}))
				b.Show(
					"sum the indicators",
					CalcEq(
						Leg(
							b.TermAs[Int]("Σ_{j<r} int_of_num(m(j)) * int_of_num(bit_value(t(j) = i + 1 ∧ β(j) = b))"),
							"read each letter as its indicator",
							By(pointwise, int_sum.Congruence)),
						FinalLeg(
							"and count the copies the indicator keeps",
							BySets(
								num_segment.FiniteBelowStrict.At(r),
								At(indicator, records, m, b.TermAs[Fun[Nat, Bool]]("λj:num. t(j) = i + 1 ∧ β(j) = b"))))))
			}))
		a.Iff()
		a.Forward(
			"the letters of a terminal make its copies one, all showing the input bit",
			func(b *Argument, read Fact) {
				i := b.FixAs[Nat]("i")
				below := b.Assume()
				input := b.Have(
					"the input bit is 0 or 1",
					"y(i) < 2",
					By(below, inputs.At(i)))
				perBit := b.Have(
					"the copies of terminal i with bit b number one where b is y(i) and none otherwise",
					"∀b:num. b < 2 ⇒ Σ_{j∈{j:num | j < r ∧ t(j) = i + 1 ∧ β(j) = b}} m(j) = bit_value(b = y(i))",
					Derive(func(c *Argument) {
						bit := c.FixAs[Nat]("b")
						small := c.Assume()
						letter := c.Have(
							"2i + b is a terminal letter, with quotient i and remainder b",
							"2 * i + b < 2 * n ∧ div(2 * i + b, 2) = i ∧ rem(2 * i + b, 2) = b",
							ByArith(small, below))
						c.Show(
							"read the letter 2i + b",
							ByArith(letter, read.At(c.TermAs[Nat]("2 * i + b")), counted.At(i, bit), small))
					}))
				dichotomy := b.Have(
					"every record's bit is 0 or 1",
					"∀j:num. j < r ⇒ β(j) = 0 ∨ β(j) = 1",
					b.ForEach(func(j *Expr[Nat]) Action { return ByArith(bits.At(j)) }))
				split := b.Have(
					"the copies of terminal i split by their bit",
					"{j:num | j < r ∧ t(j) = i + 1 ∧ β(j) = 0} ∩ {j:num | j < r ∧ t(j) = i + 1 ∧ β(j) = 1} = ∅ ∧ "+
						"{j:num | j < r ∧ t(j) = i + 1 ∧ β(j) = 0} ∪ {j:num | j < r ∧ t(j) = i + 1 ∧ β(j) = 1} = "+
						"{j:num | j < r ∧ t(j) = i + 1}",
					SplitConj(
						Case(
							"no record shows both bits",
							BySets(nat_arith.OneNotZero)),
						Case(
							"every record shows one of them",
							BySets(dichotomy))))
				finite := b.Have(
					"finitely many records carry terminal i",
					"finite({j:num | j < r ∧ t(j) = i + 1})",
					BySets(
						num_segment.FiniteBelowStrict.At(r),
						finite_set.FiniteRestrict.At(records, b.TermAs[Fun[Nat, Bool]]("λj:num. t(j) = i + 1"))))
				b.Show(
					"so terminal i has one copy, and every copy shows the input bit",
					SplitConj(
						Case(
							"the copies with the input bit and those without add up to one",
							ByArith(
								perBit.At(b.TermAs[Nat]("0")),
								perBit.At(b.TermAs[Nat]("1")),
								input,
								split,
								finite,
								nat_sum.UnionEq.At(
									b.TermAs[Set[Nat]]("{j:num | j < r ∧ t(j) = i + 1 ∧ β(j) = 0}"),
									b.TermAs[Set[Nat]]("{j:num | j < r ∧ t(j) = i + 1 ∧ β(j) = 1}"),
									b.TermAs[Set[Nat]]("{j:num | j < r ∧ t(j) = i + 1}"),
									m),
								machine_word.BitValueDef)),
						Case(
							"a copy showing the other bit would make its count positive",
							Derive(func(c *Argument) {
								j := c.FixAs[Nat]("j")
								copied := c.Assume()
								class := c.TermAs[Set[Nat]]("{x:num | x < r ∧ t(x) = i + 1 ∧ β(x) = β(j)}")
								bound := c.Have(
									"the copies of j count among those of its terminal and bit",
									"m(j) ≤ Σ_{x∈{x:num | x < r ∧ t(x) = i + 1 ∧ β(x) = β(j)}} m(x)",
									BySets(
										copied,
										num_segment.FiniteBelowStrict.At(r),
										finite_set.FiniteRestrict.At(
											records, c.TermAs[Fun[Nat, Bool]]("λx:num. t(x) = i + 1 ∧ β(x) = β(j)")),
										nat_sum.TermLeSum.At(m, class, j)))
								c.Show(
									"so its bit is the input bit",
									ByArith(bound, copied, bits.At(j), perBit.At(c.TermAs[Nat]("β(j)")), machine_word.BitValueDef))
							}))))
			})
		a.Backward(
			"a terminal carried once with the input bit reads its two letters",
			func(b *Argument, carried Fact) {
				b.FixAs[Nat]("k")
				below := b.Assume()
				digits := b.Have(
					"k is the letter of terminal div(k, 2) with bit rem(k, 2)",
					"div(k, 2) < n ∧ rem(k, 2) < 2 ∧ 2 * div(k, 2) + rem(k, 2) = k",
					ByArith(below))
				terminal := b.TermAs[Nat]("div(k, 2)")
				count := b.Have(
					"letter k counts the copies of that terminal with that bit",
					"Σ_{j<r} int_of_num(m(j)) * terminal_letter(t, β, j, k) = "+
						"int_of_num(Σ_{j∈{j:num | j < r ∧ t(j) = div(k, 2) + 1 ∧ β(j) = rem(k, 2)}} m(j))",
					By(digits, counted.At(terminal, b.TermAs[Nat]("rem(k, 2)"))))
				once := b.Conjuncts(
					GroupPremises(digits, carried.At(terminal)),
					"the terminal has one copy",
					"and every copy shows the input bit")
				class := b.TermAs[Set[Nat]]("{j:num | j < r ∧ t(j) = div(k, 2) + 1 ∧ β(j) = rem(k, 2)}")
				b.Cases(b.TermAs[Bool]("rem(k, 2) = y(div(k, 2))"))
				b.When(
					"the letter shows the input bit: its copies are all those of the terminal",
					func(c *Argument, matches Fact) {
						others := c.Have(
							"no copy of the terminal shows the other bit",
							"∀x:num. x < r ∧ t(x) = div(k, 2) + 1 ∧ ¬(β(x) = rem(k, 2)) ⇒ m(x) = 0",
							c.ForEach(func(x *Expr[Nat]) Action { return ByArith(matches, once[1].At(x)) }))
						all := c.Have(
							"so the letter counts all the copies of the terminal",
							"Σ_{j∈{j:num | j < r ∧ t(j) = div(k, 2) + 1 ∧ β(j) = rem(k, 2)}} m(j) = "+
								"Σ_{j∈{j:num | j < r ∧ t(j) = div(k, 2) + 1}} m(j)",
							BySets(
								others,
								nat_sum.Superset.At(class, c.TermAs[Set[Nat]]("{j:num | j < r ∧ t(j) = div(k, 2) + 1}"), m)))
						c.Show(
							"one copy, read as the bit 1",
							By(count, matches, all, once[0], machine_word.BitValueDef))
					})
				b.Otherwise(
					"the letter shows the other bit: it has no copies",
					func(c *Argument, differs Fact) {
						none := c.Have(
							"no copy of the terminal shows that bit",
							"∀x:num. x < r ∧ t(x) = div(k, 2) + 1 ∧ β(x) = rem(k, 2) ⇒ m(x) = 0",
							c.ForEach(func(x *Expr[Nat]) Action { return ByArith(differs, once[1].At(x)) }))
						finite := c.Have(
							"finitely many records carry the letter",
							"finite({j:num | j < r ∧ t(j) = div(k, 2) + 1 ∧ β(j) = rem(k, 2)})",
							BySets(
								num_segment.FiniteBelowStrict.At(r),
								finite_set.FiniteRestrict.At(
									records,
									c.TermAs[Fun[Nat, Bool]]("λj:num. t(j) = div(k, 2) + 1 ∧ β(j) = rem(k, 2)"))))
						zero := c.Have(
							"so the letter counts nothing",
							"Σ_{j∈{j:num | j < r ∧ t(j) = div(k, 2) + 1 ∧ β(j) = rem(k, 2)}} m(j) = 0",
							By(finite, none, nat_sum.EqZero.At(class, m)))
						c.Show(
							"no copy, read as the bit 0",
							By(differs, count, zero, machine_word.BitValueDef))
					})
			})
	})
}
