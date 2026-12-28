package gate_program

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/words/machine_word"
	"github.com/euc-ai/xugo/library/proofs/words/word_bits"
	"github.com/euc-ai/xugo/library/registry"
)

// BitOfBitValue — the word of a truth value has bit k exactly when k is 0 and the value is
// true: it is the word 1 or the word 0.
var BitOfBitValue = bitOfBitValueThm{family.Add(registry.ProofEntry{
	Name: "BitOfBitValue",
	Key:  "prop_74a81786be795617",
	Build: family.Theorem(
		"∀b:bool. ∀k:num. word_bit(k, bit_value(b)) ⇔ k = 0 ∧ b",
		func(a *Argument, b *Expr[Bool], k *Expr[Nat]) {
			a.Cases(b)
			a.When(
				"a true value is the word 1, whose only bit is bit 0",
				func(c *Argument, set Fact) {
					c.Show(
						"bit k of 1",
						By(Normalized, set, word_bits.BitValueClauses, word_bits.BitWordOne.At(k)))
				})
			a.Otherwise(
				"a false value is the word 0, which has no bits",
				func(c *Argument, clear Fact) {
					c.Show(
						"bit k of 0",
						By(clear, word_bits.BitValueClauses, word_bits.BitWordZero.At(k)))
				})
		}),
})}

// BitValueAnd — the conjunction of the words of two truth values is the word of their
// conjunction: both have bit k exactly when k is 0 and both values are true.
var BitValueAnd = bitValueAndThm{family.Add(registry.ProofEntry{
	Name: "BitValueAnd",
	Key:  "prop_ff73e67fbd5d9c54",
	Build: family.Theorem(
		"∀b c:bool. word_and(bit_value(b), bit_value(c)) = bit_value(b ∧ c)",
		func(a *Argument, b, c *Expr[Bool]) {
			bits := a.Have(
				"both words have bit k exactly when k is 0 and b and c hold",
				"∀k:num. word_bit(k, word_and(bit_value(b), bit_value(c))) ⇔ word_bit(k, bit_value(b ∧ c))",
				Derive(func(d *Argument) {
					k := d.FixAs[Nat]("k")
					d.Show(
						"bit k of each side",
						By(
							Normalized,
							word_bits.BitOfAnd.At(d.TermAs[Nat]("bit_value(b)"), d.TermAs[Nat]("bit_value(c)"), k),
							At(BitOfBitValue, b, k),
							At(BitOfBitValue, c, k),
							At(BitOfBitValue, d.TermAs[Bool]("b ∧ c"), k)))
				}))
			a.Show(
				"words with the same bits are equal",
				By(bits, word_bits.BitsEqAll))
		}),
})}

// WordTestNarrow — a program whose value is the word of a truth value on D bits gives a test
// of that truth value at one gate more: the field of its lowest bit.
var WordTestNarrow = wordTestNarrowThm{family.Add(registry.ProofEntry{
	Name: "WordTestNarrow",
	Key:  "prop_3c1fd8d45d8bba4b",
	Build: family.Theorem(Statement{
		Binders: "∀m D n:num. ∀P:(num → bool).",
		Hypotheses: []string{
			"0 < D",
			"diag_program(m, D, n, λx:num. bit_value(P(x)))",
		},
		Conclusion: "diag_program(m, 1, n + 1, λx:num. bit_value(P(x)))",
	}, func(a *Argument, m, D, n *Expr[Nat], P *Arrow[Nat, Bool], wide, program Fact) {
		zero := a.TermAs[Nat]("0")
		one := a.TermAs[Nat]("1")
		truth := a.TermAs[Fun[Nat, Nat]]("λx:num. bit_value(P(x))")
		low, lowDef := a.LetAs[Fun[Nat, Nat]]("low", "λy:num. rem(div(y, 2 ^ 0), 2 ^ 1)")
		lowest := a.Have(
			"the lowest bit of a word of D bits",
			"diag_program(D, 1, 1, low)",
			ByArith(wide, lowDef, At(FieldProgram, D, one, one, zero, one)))
		read := a.Have(
			"the lowest bit read after the program",
			"diag_program(m, 1, n + 1, λx:num. low(bit_value(P(x))))",
			By(program, lowest, At(SequentialProgram, m, D, n, one, one, truth, low)))
		agree := a.Have(
			"the lowest bit of the word of a truth value is the word",
			"∀x:num. x < 2 ^ m ⇒ low(bit_value(P(x))) = bit_value(P(x))",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				b.Assume()
				bit := b.TermAs[Nat]("bit_value(P(x))")
				b.Show(
					"the word is 0 or 1",
					ByArith(
						lowDef,
						word_bits.BitValueBound.At(P.Apply(x)),
						nat_div_mod.DivOne.At(bit),
						nat_div_mod.ModLessThan.At(bit, b.TermAs[Nat]("2 ^ 1"))))
			}))
		a.Show(
			"the test of P",
			By(
				agree,
				read,
				DiagProgramAgrees.At(
					m, one, a.TermAs[Nat]("n + 1"), a.TermAs[Fun[Nat, Nat]]("λx:num. low(bit_value(P(x)))"), truth)))
	}),
})}

// FalseTest — falsity has a test of any positive number of gates: its word is the word 0.
var FalseTest = falseTestThm{family.Add(registry.ProofEntry{
	Name: "FalseTest",
	Key:  "prop_a63b31fda9f01932",
	Build: family.Theorem(Statement{
		Binders: "∀m n:num.",
		Hypotheses: []string{
			"0 < m",
			"0 < n",
		},
		Conclusion: "diag_program(m, 1, n, λx:num. bit_value(⊥))",
	}, func(a *Argument, m, n *Expr[Nat], sizes Fact) {
		one := a.TermAs[Nat]("1")
		a.Show(
			"the word 0 of one bit",
			By(sizes, At(ZeroProgram, m, one, n), word_bits.BitValueClauses))
	}),
})}

// AndTest — two tests on the same input, programs whose one-bit value is the truth of a
// condition, give a test of both conditions at the 512 gates of a conjunction of one-bit
// words more: WordPairProgram with AndProgram at width 1, whose two input bits are the two
// test bits.
var AndTest = andTestThm{family.Add(registry.ProofEntry{
	Name: "AndTest",
	Key:  "prop_cf0113220442509c",
	Build: family.Theorem(Statement{
		Binders: "∀m n₁ n₂:num. ∀P R:(num → bool).",
		Hypotheses: []string{
			"diag_program(m, 1, n₁, λx:num. bit_value(P(x)))",
			"diag_program(m, 1, n₂, λx:num. bit_value(R(x)))",
		},
		Conclusion: "diag_program(m, 1, n₁ + n₂ + 512, λx:num. bit_value(P(x) ∧ R(x)))",
	}, func(a *Argument, m, n1, n2 *Expr[Nat], P, R *Arrow[Nat, Bool], left, right Fact) {
		one := a.TermAs[Nat]("1")
		both := a.Have(
			"the conjunction of the two test bits",
			"diag_program(m, 1, n₁ + n₂ + 512, λx:num. word_and(bit_value(P(x)), bit_value(R(x))))",
			ByArith(
				left,
				right,
				AndProgram.At(one),
				At(
					WordPairProgram,
					m,
					one,
					n1,
					n2,
					one,
					a.TermAs[Nat]("512"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. bit_value(P(x))"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. bit_value(R(x))"),
					a.TermAs[Fun2[Nat, Nat, Nat]]("λu v:num. word_and(u, v)"))))
		values := a.Have(
			"the conjunction of the two words is the word of the conjunction",
			"∀x:num. x < 2 ^ m ⇒ word_and(bit_value(P(x)), bit_value(R(x))) = bit_value(P(x) ∧ R(x))",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				b.Assume()
				b.Show(
					"the words of P(x) and R(x)",
					By(At(BitValueAnd, P.Apply(x), R.Apply(x))))
			}))
		a.Show(
			"the gate tests both conditions",
			By(
				values,
				both,
				DiagProgramAgrees.At(
					m,
					one,
					a.TermAs[Nat]("n₁ + n₂ + 512"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. word_and(bit_value(P(x)), bit_value(R(x)))"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. bit_value(P(x) ∧ R(x))"))))
	}),
})}

// NotTest — a test gives a test of the opposite condition at one gate and the 512 gates of an
// equality of one-bit words more: the equality of the test bit with the word 0, which takes
// the one gate.
var NotTest = notTestThm{family.Add(registry.ProofEntry{
	Name: "NotTest",
	Key:  "prop_fd36c10c0cfe7ea0",
	Build: family.Theorem(Statement{
		Binders: "∀m n:num. ∀P:(num → bool).",
		Hypotheses: []string{
			"0 < m",
			"diag_program(m, 1, n, λx:num. bit_value(P(x)))",
		},
		Conclusion: "diag_program(m, 1, n + 1 + 512, λx:num. bit_value(¬P(x)))",
	}, func(a *Argument, m, n *Expr[Nat], P *Arrow[Nat, Bool], wide, test Fact) {
		one := a.TermAs[Nat]("1")
		zeroWord := a.Have(
			"the word 0 of one bit, in one gate",
			"diag_program(m, 1, 1, λx:num. 0)",
			By(wide, At(ZeroProgram, m, one, one)))
		both := a.Have(
			"the equality of the test bit with 0",
			"diag_program(m, 1, n + 1 + 512, λx:num. bit_value(bit_value(P(x)) = 0))",
			ByArith(
				test,
				zeroWord,
				EqualityProgram.At(one),
				At(
					WordPairProgram,
					m,
					one,
					n,
					one,
					one,
					a.TermAs[Nat]("512"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. bit_value(P(x))"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. 0"),
					a.TermAs[Fun2[Nat, Nat, Nat]]("λu v:num. bit_value(u = v)"))))
		values := a.Have(
			"the test bit is 0 exactly when the condition fails",
			"∀x:num. x < 2 ^ m ⇒ bit_value(bit_value(P(x)) = 0) = bit_value(¬P(x))",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				b.Assume()
				b.Show(
					"the word of P(x) is 0 exactly when P(x) fails",
					By(Normalized, word_bits.BitValueEqZero.At(P.Apply(x))))
			}))
		a.Show(
			"the gate tests the opposite condition",
			By(
				values,
				both,
				DiagProgramAgrees.At(
					m,
					one,
					a.TermAs[Nat]("n + 1 + 512"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. bit_value(bit_value(P(x)) = 0)"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. bit_value(¬P(x))"))))
	}),
})}

// ForallTest — K tests of c gates each, one for every s below K, give a test of all K
// conditions in K·(c + 512) + 514 gates: by induction on K, a test of truth (the negation of
// the test of falsity) for no conditions, and a conjunction more for each condition added.
var ForallTest = forallTestThm{family.Add(registry.ProofEntry{
	Name: "ForallTest",
	Key:  "prop_9db3f470e205bec8",
	Build: family.Theorem(Statement{
		Binders: "∀m c:num. ∀P:(num → num → bool). ∀K:num.",
		Hypotheses: []string{
			"0 < m",
			"∀s:num. s < K ⇒ diag_program(m, 1, c, λx:num. bit_value(P(s, x)))",
		},
		Conclusion: "diag_program(m, 1, K * (c + 512) + 514, λx:num. bit_value(∀s:num. s < K ⇒ P(s, x)))",
	}, func(a *Argument, m, c *Expr[Nat], P *Arrow2[Nat, Nat, Bool]) {
		one := a.TermAs[Nat]("1")
		a.Induct("K")
		a.Base(
			"no conditions: the test of truth",
			func(b *Argument) {
				given := b.Assume()
				falsity := b.Have(
					"the test of falsity, in one gate",
					"diag_program(m, 1, 1, λx:num. bit_value(⊥))",
					By(given, At(FalseTest, m, one)))
				truth := b.Have(
					"its negation is the test of truth",
					"diag_program(m, 1, 514, λx:num. bit_value(⊤))",
					ByArith(given, falsity, At(NotTest, m, one, b.TermAs[Fun[Nat, Bool]]("λx:num. ⊥"))))
				b.Show(
					"every condition below 0 holds",
					ByArith(
						truth,
						DiagProgramAgrees.At(
							m,
							one,
							b.TermAs[Nat]("514"),
							b.TermAs[Fun[Nat, Nat]]("λx:num. bit_value(⊤)"),
							b.TermAs[Fun[Nat, Nat]]("λx:num. bit_value(∀s:num. s < 0 ⇒ P(s, x))"))))
			})
		a.Step(
			"one condition more: the conjunction of the test of the first K with the test of the last",
			func(b *Argument, ih Fact) {
				given := b.Assume()
				parts := b.Conjuncts(
					given,
					"m is positive",
					"every condition below K + 1 has a test")
				K := b.TermAs[Nat]("K")
				split := b.Have(
					"the conditions below K + 1 are those below K and the condition K",
					"∀x:num. (∀s:num. s < suc(K) ⇒ P(s, x)) ⇔ (∀s:num. s < K ⇒ P(s, x)) ∧ P(K, x)",
					By(nat_order.LessThanSucClause))
				earlier := b.Have(
					"the conditions below K have tests",
					"∀s:num. s < K ⇒ diag_program(m, 1, c, λx:num. bit_value(P(s, x)))",
					Derive(func(d *Argument) {
						s := d.FixAs[Nat]("s")
						below := d.Assume()
						d.Show(
							"s is below K + 1 too",
							By(below, parts[1], nat_order.LessThanSucClause.At(s, K)))
					}))
				first := b.Have(
					"the test of the first K conditions",
					"diag_program(m, 1, K * (c + 512) + 514, λx:num. bit_value(∀s:num. s < K ⇒ P(s, x)))",
					By(ih, parts[0], earlier))
				last := b.Have(
					"the test of condition K",
					"diag_program(m, 1, c, λx:num. bit_value(P(K, x)))",
					By(parts[1], nat_order.LessThanSucClause.At(K, K)))
				both := b.Have(
					"their conjunction",
					"diag_program(m, "+
						"    1, "+
						"    suc(K) * (c + 512) + 514, "+
						"    λx:num. bit_value((∀s:num. s < K ⇒ P(s, x)) ∧ P(K, x)))",
					ByArith(
						first,
						last,
						At(
							AndTest,
							m,
							b.TermAs[Nat]("K * (c + 512) + 514"),
							c,
							b.TermAs[Fun[Nat, Bool]]("λx:num. ∀s:num. s < K ⇒ P(s, x)"),
							b.TermAs[Fun[Nat, Bool]]("λx:num. P(K, x)"))))
				agree := b.Have(
					"it tests the conditions below K + 1",
					Statement{
						Binders:    "∀x:num.",
						Hypotheses: []string{"x < 2 ^ m"},
						Conclusion: "bit_value((∀s:num. s < K ⇒ P(s, x)) ∧ P(K, x)) = " +
							"bit_value(∀s:num. s < suc(K) ⇒ P(s, x))",
					},
					Derive(func(d *Argument) {
						x := d.FixAs[Nat]("x")
						d.Assume()
						d.Show(
							"the two conditions are one",
							By(split.At(x)))
					}))
				b.Show(
					"the conjunction is the test of the conditions below K + 1",
					By(
						agree,
						both,
						DiagProgramAgrees.At(
							m,
							one,
							b.TermAs[Nat]("suc(K) * (c + 512) + 514"),
							b.TermAs[Fun[Nat, Nat]]("λx:num. bit_value((∀s:num. s < K ⇒ P(s, x)) ∧ P(K, x))"),
							b.TermAs[Fun[Nat, Nat]]("λx:num. bit_value(∀s:num. s < suc(K) ⇒ P(s, x))"))))
			})
	}),
})}

// LessTest — two words of D bits computed by programs on the same input give a test of their
// order at one comparison and one gate more: WordPairProgram with ComparisonProgram, then the
// lowest bit of its value (WordTestNarrow).
var LessTest = lessTestThm{family.Add(registry.ProofEntry{
	Name: "LessTest",
	Key:  "prop_6305572413aa0c94",
	Build: family.Theorem(Statement{
		Binders: "∀m D n₁ n₂:num. ∀U V:(num → num).",
		Hypotheses: []string{
			"0 < D",
			"diag_program(m, D, n₁, U)",
			"diag_program(m, D, n₂, V)",
		},
		Conclusion: "diag_program(m, 1, n₁ + n₂ + 256 * (D + 1) + 1, λx:num. bit_value(U(x) < V(x)))",
	}, func(a *Argument, m, D, n1, n2 *Expr[Nat], U, V *Arrow[Nat, Nat], wide, left, right Fact) {
		gates := a.TermAs[Nat]("n₁ + n₂ + 256 * (D + 1)")
		order := a.Have(
			"the comparison of U(x) and V(x), as a word of D bits",
			"diag_program(m, D, n₁ + n₂ + 256 * (D + 1), λx:num. bit_value(U(x) < V(x)))",
			By(
				wide,
				left,
				right,
				ComparisonProgram.At(D),
				At(WordPairProgram, m, D, n1, n2, D, a.TermAs[Nat]("256 * (D + 1)"), U, V,
					a.TermAs[Fun2[Nat, Nat, Nat]]("λu v:num. bit_value(u < v)"))))
		a.Show(
			"its lowest bit",
			By(wide, order, At(WordTestNarrow, m, D, gates, a.TermAs[Fun[Nat, Bool]]("λx:num. U(x) < V(x)"))))
	}),
})}

// EqualTest — two words of D bits computed by programs on the same input give a test of
// their equality at one equality and one gate more: WordPairProgram with EqualityProgram, then
// the lowest bit of its value (WordTestNarrow).
var EqualTest = equalTestThm{family.Add(registry.ProofEntry{
	Name: "EqualTest",
	Key:  "prop_3b9b05b34e818cb",
	Build: family.Theorem(Statement{
		Binders: "∀m D n₁ n₂:num. ∀U V:(num → num).",
		Hypotheses: []string{
			"0 < D",
			"diag_program(m, D, n₁, U)",
			"diag_program(m, D, n₂, V)",
		},
		Conclusion: "diag_program(m, 1, n₁ + n₂ + 256 * (D + 1) + 1, λx:num. bit_value(U(x) = V(x)))",
	}, func(a *Argument, m, D, n1, n2 *Expr[Nat], U, V *Arrow[Nat, Nat], wide, left, right Fact) {
		gates := a.TermAs[Nat]("n₁ + n₂ + 256 * (D + 1)")
		equality := a.Have(
			"the equality of U(x) and V(x), as a word of D bits",
			"diag_program(m, D, n₁ + n₂ + 256 * (D + 1), λx:num. bit_value(U(x) = V(x)))",
			By(
				wide,
				left,
				right,
				EqualityProgram.At(D),
				At(WordPairProgram, m, D, n1, n2, D, a.TermAs[Nat]("256 * (D + 1)"), U, V,
					a.TermAs[Fun2[Nat, Nat, Nat]]("λu v:num. bit_value(u = v)"))))
		a.Show(
			"its lowest bit",
			By(
				wide,
				equality,
				At(WordTestNarrow, m, D, gates, a.TermAs[Fun[Nat, Bool]]("λx:num. U(x) = V(x)"))))
	}),
})}

// SumProgram — two words of D bits computed by programs on the same input, whose sum stays
// below 2^D, give a program of their sum at one addition more: WordPairProgram with
// AdditionProgram, whose sum modulo 2^D is the sum itself.
var SumProgram = sumProgramThm{family.Add(registry.ProofEntry{
	Name: "SumProgram",
	Key:  "prop_be665529a3d3cf8d",
	Build: family.Theorem(Statement{
		Binders: "∀m D n₁ n₂:num. ∀U V:(num → num).",
		Hypotheses: []string{
			"0 < D",
			"diag_program(m, D, n₁, U)",
			"diag_program(m, D, n₂, V)",
			"∀x:num. x < 2 ^ m ⇒ U(x) + V(x) < 2 ^ D",
		},
		Conclusion: "diag_program(m, D, n₁ + n₂ + 256 * (D + 1), λx:num. U(x) + V(x))",
	}, func(
		a *Argument,
		m, D, n1, n2 *Expr[Nat],
		U, V *Arrow[Nat, Nat],
		wide, left, right, bounded Fact,
	) {
		added := a.Have(
			"the addition of U(x) and V(x) modulo 2^D",
			"diag_program(m, D, n₁ + n₂ + 256 * (D + 1), λx:num. word_add(D, U(x), V(x)))",
			By(
				wide,
				left,
				right,
				AdditionProgram.At(D),
				At(WordPairProgram, m, D, n1, n2, D, a.TermAs[Nat]("256 * (D + 1)"), U, V,
					a.TermAs[Fun2[Nat, Nat, Nat]]("λu v:num. word_add(D, u, v)"))))
		agree := a.Have(
			"the sum does not wrap",
			"∀x:num. x < 2 ^ m ⇒ word_add(D, U(x), V(x)) = U(x) + V(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				small := b.Assume()
				sum := b.TermAs[Nat]("U(x) + V(x)")
				b.Show(
					"U(x) + V(x) modulo 2^D is itself",
					By(
						small,
						bounded.At(x),
						machine_word.WordAddDef.At(D, U.Apply(x), V.Apply(x)),
						nat_div_mod.ModLessThan.At(sum, b.TermAs[Nat]("2 ^ D"))))
			}))
		a.Show(
			"the program computes the sum",
			By(
				agree,
				added,
				DiagProgramAgrees.At(
					m,
					D,
					a.TermAs[Nat]("n₁ + n₂ + 256 * (D + 1)"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. word_add(D, U(x), V(x))"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. U(x) + V(x)"))))
	}),
})}

// ShiftProgram — a word of D bits computed by a program, scaled by 2^j without leaving D
// bits, has a program of two gates more: U(x) stacked above the word 0 of j bits, cut to its
// lowest D bits.
var ShiftProgram = shiftProgramThm{family.Add(registry.ProofEntry{
	Name: "ShiftProgram",
	Key:  "prop_1acee75e28d96490",
	Build: family.Theorem(Statement{
		Binders: "∀m D j n:num. ∀U:(num → num).",
		Hypotheses: []string{
			"0 < m",
			"0 < D",
			"diag_program(m, D, n, U)",
			"∀x:num. x < 2 ^ m ⇒ 2 ^ j * U(x) < 2 ^ D",
		},
		Conclusion: "diag_program(m, D, n + 2, λx:num. 2 ^ j * U(x))",
	}, func(
		a *Argument,
		m, D, j, n *Expr[Nat],
		U *Arrow[Nat, Nat],
		inputs, wide, program, bounded Fact,
	) {
		zero := a.TermAs[Nat]("0")
		one := a.TermAs[Nat]("1")
		low, lowDef := a.LetAs[Fun[Nat, Nat]]("low", "λy:num. rem(div(y, 2 ^ 0), 2 ^ D)")
		empty := a.Have(
			"the word 0 of j bits, in one gate",
			"diag_program(m, j, 1, λx:num. 0)",
			By(inputs, At(ZeroProgram, m, j, one)))
		lowest := a.Have(
			"the lowest D bits of a word of j + D bits",
			"diag_program(j + D, D, 1, low)",
			ByArith(wide, lowDef, At(FieldProgram, a.TermAs[Nat]("j + D"), D, D, zero, one)))
		stacked := a.Have(
			"U(x) stacked above j zero bits, cut to D bits",
			"diag_program(m, D, n + 2, λx:num. low(0 + 2 ^ j * U(x)))",
			ByArith(
				empty,
				program,
				lowest,
				At(BinaryProgram, m, j, one, D, n, D, one, a.TermAs[Fun[Nat, Nat]]("λx:num. 0"), U, low)))
		agree := a.Have(
			"the cut word is 2^j·U(x)",
			"∀x:num. x < 2 ^ m ⇒ low(0 + 2 ^ j * U(x)) = 2 ^ j * U(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				small := b.Assume()
				shifted := b.TermAs[Nat]("2 ^ j * U(x)")
				b.Show(
					"2^j·U(x) is below 2^D",
					ByArith(
						lowDef,
						bounded.At(x),
						small,
						nat_div_mod.DivOne.At(shifted),
						nat_div_mod.ModLessThan.At(shifted, b.TermAs[Nat]("2 ^ D"))))
			}))
		a.Show(
			"the program computes 2^j·U(x)",
			By(
				agree,
				stacked,
				DiagProgramAgrees.At(
					m,
					D,
					a.TermAs[Nat]("n + 2"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. low(0 + 2 ^ j * U(x))"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. 2 ^ j * U(x)"))))
	}),
})}

// SelectProgram — a test and two words of D bits computed by programs on the same input give
// a program choosing the first word where the condition holds and the second elsewhere, at
// one gate and one selection more: the two words stacked (the field of their D + D bits) with
// the test bit above them, read by SelectionProgram.
var SelectProgram = selectProgramThm{family.Add(registry.ProofEntry{
	Name: "SelectProgram",
	Key:  "prop_e9fc6cf7f955411c",
	Build: family.Theorem(Statement{
		Binders: "∀m D n₁ n₂ n₃:num. ∀P:(num → bool). ∀U V:(num → num).",
		Hypotheses: []string{
			"0 < D",
			"diag_program(m, 1, n₁, λx:num. bit_value(P(x)))",
			"diag_program(m, D, n₂, U)",
			"diag_program(m, D, n₃, V)",
		},
		Conclusion: "diag_program(m, D, n₂ + n₃ + 1 + n₁ + 256 * (D + 1), λx:num. COND(P(x), U(x), V(x)))",
	}, func(
		a *Argument,
		m, D, n1, n2, n3 *Expr[Nat],
		P *Arrow[Nat, Bool],
		U, V *Arrow[Nat, Nat],
		wide, test, first, second Fact,
	) {
		zero := a.TermAs[Nat]("0")
		one := a.TermAs[Nat]("1")
		twice := a.TermAs[Nat]("D + D")
		low, lowDef := a.LetAs[Fun[Nat, Nat]]("low", "λy:num. rem(div(y, 2 ^ 0), 2 ^ (D + D))")
		pick, pickDef := a.LetAs[Fun[Nat, Nat]](
			"pick", "λy:num. COND(word_bit(D + D, y), rem(y, 2 ^ D), rem(div(y, 2 ^ D), 2 ^ D))")
		copied := a.Have(
			"the field of all D + D bits",
			"diag_program(D + D, D + D, 1, low)",
			ByArith(wide, lowDef, At(FieldProgram, twice, twice, twice, zero, one)))
		paired := a.Have(
			"U(x) and V(x) stacked",
			"diag_program(m, D + D, n₂ + n₃ + 1, λx:num. low(U(x) + 2 ^ D * V(x)))",
			By(first, second, copied, At(BinaryProgram, m, D, n2, D, n3, twice, one, U, V, low)))
		pairs := a.Have(
			"the stack of two words of D bits is a word of D + D bits",
			"∀x:num. x < 2 ^ m ⇒ low(U(x) + 2 ^ D * V(x)) = U(x) + 2 ^ D * V(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				small := b.Assume()
				pair := b.TermAs[Nat]("U(x) + 2 ^ D * V(x)")
				b.Show(
					"U(x) + 2^D·V(x) is below 2^(D + D)",
					ByArith(
						lowDef,
						small,
						first,
						second,
						DiagProgramBound.At(m, D, n2, U, x),
						DiagProgramBound.At(m, D, n3, V, x),
						At(StackedWordBound, D, D, U.Apply(x), V.Apply(x)),
						nat_div_mod.DivOne.At(pair),
						nat_div_mod.ModLessThan.At(pair, b.TermAs[Nat]("2 ^ (D + D)"))))
			}))
		pair := a.Have(
			"a program of the stack",
			"diag_program(m, D + D, n₂ + n₃ + 1, λx:num. U(x) + 2 ^ D * V(x))",
			By(
				pairs,
				paired,
				DiagProgramAgrees.At(
					m,
					twice,
					a.TermAs[Nat]("n₂ + n₃ + 1"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. low(U(x) + 2 ^ D * V(x))"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. U(x) + 2 ^ D * V(x)"))))
		choice := a.Have(
			"a selection between two words of D bits by one more bit",
			"diag_program(D + D + 1, D, 256 * (D + 1), pick)",
			ByArith(wide, pickDef, SelectionProgram.At(D)))
		chosen := a.Have(
			"the selection run on the stack and the test bit",
			"diag_program(m, "+
				"    D, "+
				"    n₂ + n₃ + 1 + n₁ + 256 * (D + 1), "+
				"    λx:num. pick(U(x) + 2 ^ D * V(x) + 2 ^ (D + D) * bit_value(P(x))))",
			By(
				pair,
				test,
				choice,
				At(
					BinaryProgram,
					m,
					twice,
					a.TermAs[Nat]("n₂ + n₃ + 1"),
					one,
					n1,
					D,
					a.TermAs[Nat]("256 * (D + 1)"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. U(x) + 2 ^ D * V(x)"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. bit_value(P(x))"),
					pick)))
		agree := a.Have(
			"the selection reads the test bit, U(x) and V(x) back",
			Statement{
				Binders:    "∀x:num.",
				Hypotheses: []string{"x < 2 ^ m"},
				Conclusion: "pick(U(x) + 2 ^ D * V(x) + 2 ^ (D + D) * bit_value(P(x))) = COND(P(x), U(x), V(x))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				small := b.Assume()
				b.Do(pickDef.Rw())
				bit := b.TermAs[Nat]("bit_value(P(x))")
				words := b.Have(
					"U(x) and V(x) are words of D bits",
					"U(x) < 2 ^ D ∧ V(x) < 2 ^ D",
					By(small, first, second, DiagProgramBound.At(m, D, n2, U, x), DiagProgramBound.At(m, D, n3, V, x)))
				top := b.Have(
					"bit D + D of the stack is the test bit",
					"word_bit(D + D, U(x) + 2 ^ D * V(x) + 2 ^ (D + D) * bit_value(P(x))) ⇔ P(x)",
					ByArith(
						words,
						At(StackedWordBound, D, D, U.Apply(x), V.Apply(x)),
						At(word_bits.ConcatenationBit, twice, b.TermAs[Nat]("U(x) + 2 ^ D * V(x)"), bit, twice),
						At(BitOfBitValue, P.Apply(x), zero)))
				regrouped := b.Have(
					"V(x) and the test bit above U(x)",
					"U(x) + 2 ^ D * V(x) + 2 ^ (D + D) * bit_value(P(x)) = "+
						"U(x) + 2 ^ D * (V(x) + 2 ^ D * bit_value(P(x)))",
					Simp(Fwd(nat_arith.PowAdd)),
					ByArith())
				b.Show(
					"the low word is U(x) and the next V(x)",
					By(
						top,
						regrouped,
						words,
						At(StackedWordParts, D, U.Apply(x), b.TermAs[Nat]("V(x) + 2 ^ D * bit_value(P(x))")),
						At(StackedWordParts, D, V.Apply(x), bit)))
			}))
		a.Show(
			"the selection chooses U(x) where P holds and V(x) elsewhere",
			By(
				agree,
				chosen,
				DiagProgramAgrees.At(
					m,
					D,
					a.TermAs[Nat]("n₂ + n₃ + 1 + n₁ + 256 * (D + 1)"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. pick(U(x) + 2 ^ D * V(x) + 2 ^ (D + D) * bit_value(P(x)))"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. COND(P(x), U(x), V(x))"))))
	}),
})}

// ConstantMultipleProgram — a constant multiple of a program's value, by a
// constant of t bits, costs t shifts and t additions on top of t copies of the
// program: the doubling expansion of the constant. By induction on the number
// of bits, for every constant below 2^k at once: a constant is twice its half,
// of one bit fewer, plus its low bit, so its multiple is the half's multiple
// doubled by a shift and, for an odd constant, added to U; at k = 0 the
// constant is 0, whose multiple is the word 0.
var ConstantMultipleProgram = constantMultipleProgramThm{family.Add(registry.ProofEntry{
	Name: "ConstantMultipleProgram",
	Key:  "prop_ae710eaf43265058",
	Reading: "Multiplying a D-bit program's value by a constant below 2^t costs at most t times " +
		"the program, two gates and one addition, plus one gate, while the product stays below 2^D.",
	Build: family.Theorem(Statement{
		Binders: "∀m D t n c:num. ∀U:(num → num).",
		Hypotheses: []string{
			"0 < m",
			"0 < D",
			"c < 2 ^ t",
			"diag_program(m, D, n, U)",
			"∀x:num. x < 2 ^ m ⇒ c * U(x) < 2 ^ D",
		},
		Conclusion: "diag_program(m, D, t * (n + 256 * (D + 1) + 2) + 1, λx:num. c * U(x))",
	}, func(
		a *Argument,
		m, D, t, n, c *Expr[Nat],
		U *Arrow[Nat, Nat],
		inputs, wide, below, program, bounded Fact,
	) {
		one, two := a.TermAs[Nat]("1"), a.TermAs[Nat]("2")
		every := a.Have(
			"every constant e of k bits whose multiple stays below 2^D has a program of the budget",
			Statement{
				Binders: "∀k e:num.",
				Hypotheses: []string{
					"e < 2 ^ k",
					"∀x:num. x < 2 ^ m ⇒ e * U(x) < 2 ^ D",
				},
				Conclusion: "diag_program(m, D, k * (n + 256 * (D + 1) + 2) + 1, λx:num. e * U(x))",
			},
			Derive(func(b *Argument) {
				b.Induct("k")
				b.Base(
					"a constant of no bits is 0, whose multiple is the word 0",
					func(z *Argument) {
						z.FixAs[Nat]("e")
						zeroBits := z.Assume()
						empty := z.Have(
							"the word 0 of D bits, in one gate",
							"diag_program(m, D, 1, λx:num. 0)",
							By(inputs, At(ZeroProgram, m, D, one)))
						z.Show(
							"0·U(x) is 0",
							ByArith(
								zeroBits,
								empty,
								DiagProgramAgrees.At(
									m,
									D,
									one,
									z.TermAs[Fun[Nat, Nat]]("λx:num. 0"),
									z.TermAs[Fun[Nat, Nat]]("λx:num. e * U(x)"))))
					})
				b.Step(
					"a constant of k + 1 bits is twice its half, of k bits, plus its low bit",
					func(s *Argument, ih Fact) {
						k := s.TermAs[Nat]("k")
						e := s.FixAs[Nat]("e")
						parts := s.Conjuncts(
							s.Assume(),
							"e has k + 1 bits",
							"its multiple stays below 2^D")
						fits, bound := parts[0], parts[1]
						half := s.TermAs[Nat]("div(e, 2)")
						halfCount := s.TermAs[Nat]("k * (n + 256 * (D + 1) + 2) + 1")
						digits := s.Have(
							"e is twice its half plus its low bit",
							"e = 2 * div(e, 2) + rem(e, 2) ∧ rem(e, 2) < 2",
							ByArith(nat_div_mod.Division.At(e, two)))
						fewer := s.Have(
							"the half has k bits",
							"div(e, 2) < 2 ^ k",
							ByArith(digits, fits, nat_arith.PowTwoSuc.At(k)))
						smaller := s.Have(
							"the multiples of the half and of its double are at most e·U(x)",
							"∀x:num. x < 2 ^ m ⇒ div(e, 2) * U(x) < 2 ^ D ∧ 2 ^ 1 * (div(e, 2) * U(x)) < 2 ^ D",
							Derive(func(d *Argument) {
								x := d.FixAs[Nat]("x")
								small := d.Assume()
								d.Show(
									"div(e, 2) ≤ 2·div(e, 2) ≤ e",
									ByArith(small, digits, bound.At(x)))
							}))
						halved := s.Have(
							"the multiple by the half, by the induction hypothesis",
							"diag_program(m, D, k * (n + 256 * (D + 1) + 2) + 1, λx:num. div(e, 2) * U(x))",
							By(ih.At(half), fewer, smaller))
						doubled := s.Have(
							"doubled by a shift, two gates more",
							"diag_program(m, D, k * (n + 256 * (D + 1) + 2) + 1 + 2, λx:num. 2 ^ 1 * (div(e, 2) * U(x)))",
							By(
								inputs,
								wide,
								halved,
								smaller,
								At(ShiftProgram, m, D, one, halfCount, s.TermAs[Fun[Nat, Nat]]("λx:num. div(e, 2) * U(x)"))))
						s.Cases(s.TermAs[Bool]("rem(e, 2) = 0"))
						s.When(
							"an even constant is the doubled half, padded to the budget",
							func(v *Argument, even Fact) {
								agree := v.Have(
									"2·div(e, 2)·U(x) is e·U(x)",
									"∀x:num. x < 2 ^ m ⇒ 2 ^ 1 * (div(e, 2) * U(x)) = e * U(x)",
									ByArith(even, digits))
								multiple := v.Have(
									"the doubled half computes e·U(x)",
									"diag_program(m, D, k * (n + 256 * (D + 1) + 2) + 1 + 2, λx:num. e * U(x))",
									By(agree, doubled, DiagProgramAgrees))
								v.Show(
									"padded with the gates of an addition and a copy of U",
									ByArith(
										wide,
										multiple,
										At(
											GatePadding,
											m,
											D,
											v.TermAs[Nat]("k * (n + 256 * (D + 1) + 2) + 1 + 2"),
											v.TermAs[Nat]("suc(k) * (n + 256 * (D + 1) + 2) + 1"),
											v.TermAs[Fun[Nat, Nat]]("λx:num. e * U(x)"))))
							})
						s.Otherwise(
							"an odd constant is the doubled half plus U",
							func(o *Argument, odd Fact) {
								oddDigits := o.Have(
									"e is twice its half plus one",
									"e = 2 * div(e, 2) + 1",
									ByArith(odd, digits))
								agree := o.Have(
									"2·div(e, 2)·U(x) + U(x) is e·U(x)",
									"∀x:num. x < 2 ^ m ⇒ 2 ^ 1 * (div(e, 2) * U(x)) + U(x) = e * U(x)",
									Derive(func(d *Argument) {
										x := d.FixAs[Nat]("x")
										d.Assume()
										d.Show(
											"(2·div(e, 2) + 1)·U(x)",
											ByArith(Scaled(U.Apply(x), oddDigits)))
									}))
								sumBound := o.Have(
									"so the sum stays below 2^D",
									"∀x:num. x < 2 ^ m ⇒ 2 ^ 1 * (div(e, 2) * U(x)) + U(x) < 2 ^ D",
									Derive(func(d *Argument) {
										x := d.FixAs[Nat]("x")
										small := d.Assume()
										d.Show(
											"it is e·U(x)",
											ByArith(small, agree.At(x), bound.At(x)))
									}))
								summed := o.Have(
									"the doubled half and U, added",
									"diag_program(m, "+
										"    D, "+
										"    k * (n + 256 * (D + 1) + 2) + 1 + 2 + n + 256 * (D + 1), "+
										"    λx:num. 2 ^ 1 * (div(e, 2) * U(x)) + U(x))",
									By(
										wide,
										doubled,
										program,
										sumBound,
										At(
											SumProgram,
											m,
											D,
											o.TermAs[Nat]("k * (n + 256 * (D + 1) + 2) + 1 + 2"),
											n,
											o.TermAs[Fun[Nat, Nat]]("λx:num. 2 ^ 1 * (div(e, 2) * U(x))"),
											U)))
								o.Show(
									"the sum computes e·U(x), in exactly the budget",
									ByArith(agree, summed, DiagProgramAgrees))
							})
					})
			}))
		a.Show(
			"c is a constant of t bits",
			By(every.At(t, c), below, bounded))
	}),
})}
