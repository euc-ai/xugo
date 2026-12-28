package gate_program

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/words/bit_arith"
	"github.com/euc-ai/xugo/library/proofs/words/bit_set"
	"github.com/euc-ai/xugo/library/proofs/words/machine_word"
	"github.com/euc-ai/xugo/library/proofs/words/word_bits"
	"github.com/euc-ai/xugo/library/registry"
)

// DiagProgramOfValues — a gate table computes f as soon as one assignment of values satisfies
// every gate equation on each input and reads f off the outputs: the trace of a table is
// unique (DiagGatesUniqueTrace), so every trace is that assignment.
var DiagProgramOfValues = diagProgramOfValuesThm{family.Add(registry.ProofEntry{
	Name: "DiagProgramOfValues",
	Key:  "prop_6d076a3d6aee107a",
	Build: family.Theorem(Statement{
		Binders: "∀m w n:num. " +
			"∀l r o:(num → num). " +
			"∀g:(num → bool → bool → bool). " +
			"∀y:(num → num → bool). " +
			"∀f:(num → num).",
		Hypotheses: []string{
			"∀i:num. m ≤ i ∧ i < m + n ⇒ l(i) < i ∧ r(i) < i",
			"∀i:num. i < w ⇒ o(i) < m + n",
			"∀x:num. " +
				"    x < 2 ^ m ⇒ " +
				"    diag_gates(m, n, l, r, g, λi:num. word_bit(i, x), y(x)) ∧ " +
				"    word_of_bits(w, λi:num. y(x, o(i))) = f(x)",
		},
		Conclusion: "diag_program(m, w, n, f)",
	}, func(a *Argument, m, w, n *Expr[Nat], l, r, o *Arrow[Nat, Nat],
		g *Expr[Fun3[Nat, Bool, Bool, Bool]], y *Arrow2[Nat, Nat, Bool], f *Arrow[Nat, Nat],
		wired, outputs, values Fact) {
		a.Do(Unfold(DiagProgramDef))
		a.Take(l)
		a.Take(r)
		a.Take(o)
		a.Take(g)
		everyTrace := a.Have(
			"every trace on an input is the given assignment, so its outputs read f",
			"∀x:num. "+
				"    x < 2 ^ m ⇒ "+
				"    ∀z:(num → bool). "+
				"        diag_gates(m, n, l, r, g, λi:num. word_bit(i, x), z) ⇒ "+
				"        word_of_bits(w, λi:num. z(o(i))) = f(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				small := b.Assume()
				b.FixAs[Fun[Nat, Bool]]("z")
				trace := b.Assume()
				unique := b.Have(
					"the table has exactly one trace on x",
					"∃!z:(num → bool). diag_gates(m, n, l, r, g, λi:num. word_bit(i, x), z)",
					By(wired, DiagGatesUniqueTrace.At(m, n, l, r, g, b.TermAs[Set[Nat]]("λi:num. word_bit(i, x)"))))
				same := b.Have(
					"the trace is the given assignment",
					"z = y(x)",
					By(unique, values.At(x), small, trace))
				b.Show(
					"the given assignment reads f off the outputs",
					By(Normalized, same, values.At(x), small))
			}))
		a.Show(
			"the table, its outputs and its traces witness the program",
			By(wired, outputs, everyTrace))
	}),
})}

// DiagProgramAgrees — a program for f is a program for every g that agrees with f on the
// inputs below 2^m: the definition reads the computed function only there.
var DiagProgramAgrees = diagProgramAgreesThm{family.Add(registry.ProofEntry{
	Name: "DiagProgramAgrees",
	Key:  "prop_e67e2431c6cd7676",
	Build: family.Theorem(Statement{
		Binders: "∀m w n:num. ∀f g:(num → num).",
		Hypotheses: []string{
			"diag_program(m, w, n, f)",
			"∀x:num. x < 2 ^ m ⇒ f(x) = g(x)",
		},
		Conclusion: "diag_program(m, w, n, g)",
	}, func(a *Argument, m, w, n *Expr[Nat], f, g *Arrow[Nat, Nat], program, agree Fact) {
		l, r, o, gates, table := a.Unpack4As[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat], Fun3[Nat, Bool, Bool, Bool]](
			a.Unfolded(program, DiagProgramDef))
		parts := a.Conjuncts(
			table,
			"the table reads earlier gates",
			"the outputs are gates",
			"every trace reads f off the outputs")
		a.Do(Unfold(DiagProgramDef))
		a.Take(l)
		a.Take(r)
		a.Take(o)
		a.Take(gates)
		a.Show(
			"the same table reads g off its outputs",
			By(parts[0], parts[1], parts[2], agree))
	}),
})}

// RippleProgram — a one-bit state machine run along two w-bit words has a diagonal program
// of 256(w + 1) gates: the state c(x, j) enters column j, which reads bit j of the low word
// rem(x, 2^w) and of the high word div(x, 2^w), and the table outputs either the column
// values O or the final state. Gate 0 of column j copies the incoming state (the start state
// read off input e at column 0), gates 1–5 compute the next state S and gates 6–10 the
// output O, each a three-input function evaluated as a multiplexer on the state. Only those
// eleven gates do work: the column is padded with false gates to 256, so that the w + 1
// columns fill the budget of 256(w + 1) gates that BitwiseArithmeticGates states and that
// RecordArithmetic and fast_separator.FastSeparator read. The
// values of every gate are written down in closed form and checked gate by gate, which
// DiagProgramOfValues turns into the two programs.
var RippleProgram = rippleProgramThm{family.Add(registry.ProofEntry{
	Name: "RippleProgram",
	Key:  "prop_2352496d554601e4",
	Build: family.Theorem(Statement{
		Binders: "∀m w e:num. " +
			"∀h:(bool → bool). " +
			"∀S O:(bool → bool → bool → bool). " +
			"∀c:(num → num → bool).",
		Hypotheses: []string{
			"0 < w",
			"2 * w ≤ m",
			"e < m",
			"∀x:num. c(x, 0) ⇔ h(word_bit(e, x))",
			"∀x j:num. " +
				"    j < w ⇒ (c(x, j + 1) ⇔ S(word_bit(j, rem(x, 2 ^ w)), word_bit(j, div(x, 2 ^ w)), c(x, j)))",
		},
		Conclusion: "diag_program(m, " +
			"    w, " +
			"    256 * (w + 1), " +
			"    λx:num. " +
			"        word_of_bits(w, " +
			"            {k:num | O(word_bit(k, rem(x, 2 ^ w)), word_bit(k, div(x, 2 ^ w)), c(x, k))})) ∧ " +
			"diag_program(m, w, 256 * (w + 1), λx:num. bit_value(c(x, w)))",
		Abbrev: Abbrev{
			{Name: "left", Text: "λj:num. λt:num. " +
				"    COND(t = 0, " +
				"        COND(j = 0, e, m + 256 * (j - 1) + 5), " +
				"        COND(t = 1 ∨ t = 2 ∨ t = 6 ∨ t = 7, " +
				"            j, " +
				"            COND(t = 5, m + 256 * j + 3, COND(t = 10, m + 256 * j + 8, m + 256 * j))))"},
			{Name: "right", Text: "λj:num. λt:num. " +
				"    COND(t = 0, " +
				"        COND(j = 0, e, m + 256 * (j - 1) + 5), " +
				"        COND(t = 1 ∨ t = 2 ∨ t = 6 ∨ t = 7, " +
				"            w + j, " +
				"            COND(t = 3, " +
				"                m + 256 * j + 1, " +
				"                COND(t = 4, " +
				"                    m + 256 * j + 2, " +
				"                    COND(t = 5, " +
				"                        m + 256 * j + 4, " +
				"                        COND(t = 8, " +
				"                            m + 256 * j + 6, " +
				"                            COND(t = 9, " +
				"                                m + 256 * j + 7, " +
				"                                COND(t = 10, m + 256 * j + 9, m + 256 * j))))))))"},
			{Name: "gate", Text: "λj:num. λt:num. λp:bool. λq:bool. " +
				"    COND(t = 0, " +
				"        COND(j = 0, h(p), p), " +
				"        j < w ∧ " +
				"        COND(t = 1, " +
				"            S(p, q, ⊤), " +
				"            COND(t = 2, " +
				"                S(p, q, ⊥), " +
				"                COND(t = 3 ∨ t = 8, " +
				"                    p ∧ q, " +
				"                    COND(t = 4 ∨ t = 9, " +
				"                        ¬p ∧ q, " +
				"                        COND(t = 5 ∨ t = 10, " +
				"                            p ∨ q, " +
				"                            COND(t = 6, O(p, q, ⊤), t = 7 ∧ O(p, q, ⊥))))))))"},
			{Name: "cell", Text: "λx:num. λj:num. λt:num. " +
				"    COND(t = 0, " +
				"        c(x, j), " +
				"        j < w ∧ " +
				"        COND(t = 1, " +
				"            S(word_bit(j, x), word_bit(w + j, x), ⊤), " +
				"            COND(t = 2, " +
				"                S(word_bit(j, x), word_bit(w + j, x), ⊥), " +
				"                COND(t = 3, " +
				"                    c(x, j) ∧ S(word_bit(j, x), word_bit(w + j, x), ⊤), " +
				"                    COND(t = 4, " +
				"                        ¬c(x, j) ∧ S(word_bit(j, x), word_bit(w + j, x), ⊥), " +
				"                        COND(t = 5, " +
				"                            c(x, j + 1), " +
				"                            COND(t = 6, " +
				"                                O(word_bit(j, x), word_bit(w + j, x), ⊤), " +
				"                                COND(t = 7, " +
				"                                    O(word_bit(j, x), word_bit(w + j, x), ⊥), " +
				"                                    COND(t = 8, " +
				"                                        c(x, j) ∧ O(word_bit(j, x), word_bit(w + j, x), ⊤), " +
				"                                        COND(t = 9, " +
				"                                            ¬c(x, j) ∧ " +
				"                                            O(word_bit(j, x), word_bit(w + j, x), ⊥), " +
				"                                            t = 10 ∧ " +
				"                                            O(word_bit(j, x), " +
				"                                                word_bit(w + j, x), " +
				"                                                c(x, j))))))))))))"},
			{Name: "trace", Text: "λx:num. λi:num. " +
				"    COND(i < m, " +
				"        word_bit(i, x), " +
				"        i < m + 256 * (w + 1) ∧ «cell»(x, div(i - m, 256), rem(i - m, 256)))"},
		},
	}, func(
		a *Argument,
		m, w, e *Expr[Nat],
		h *Arrow[Bool, Bool],
		S, O *Expr[Fun3[Bool, Bool, Bool, Bool]],
		c *Arrow2[Nat, Nat, Bool],
		wide, fits, startIn, start, step Fact,
	) {
		y, yDef := a.LetAs[Fun2[Nat, Nat, Bool]]("y", "«trace»")
		inputs := a.Have(
			"below m the trace is the input",
			"∀x i:num. i < m ⇒ (y(x, i) ⇔ word_bit(i, x))",
			ByArith(yDef))
		beyond := a.Have(
			"past the last gate the trace is false",
			"∀x i:num. m + 256 * (w + 1) ≤ i ⇒ ¬y(x, i)",
			ByArith(yDef))
		cells := a.Have(
			"gate t of column j carries the cell value",
			"∀x j t:num. j ≤ w ∧ t < 256 ⇒ (y(x, m + 256 * j + t) ⇔ «cell»(x, j, t))",
			ByArith(yDef))
		gates := a.Have(
			"every cell value satisfies its gate equation",
			Statement{
				Binders: "∀x j t:num.",
				Hypotheses: []string{
					"j ≤ w",
					"t < 256",
				},
				Conclusion: "«cell»(x, j, t) ⇔ «gate»(j, t, y(x, «left»(j, t)), y(x, «right»(j, t)))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				j := b.FixAs[Nat]("j")
				b.FixAs[Nat]("t")
				bounds := b.Assume()
				notCopy := b.Unless(
					b.TermAs[Bool]("t = 0"),
					"gate 0 of a column copies the incoming state",
					Given(func(d *Argument, isCopy Fact) {
						d.Cases(d.TermAs[Bool]("j = 0"))
						d.When(
							"the first column reads the start state off input e",
							func(k *Argument, first Fact) {
								k.Show(
									"the start state is h of input e",
									By(first, isCopy, startIn, inputs.At(x, e), start.At(x)))
							})
						d.Otherwise(
							"a later column copies the state the previous column computed",
							func(k *Argument, later Fact) {
								carried := k.Have(
									"gate 5 of the previous column holds the state",
									"y(x, m + 256 * (j - 1) + 5) ⇔ c(x, j)",
									ByArith(later, bounds, yDef))
								k.Show(
									"the copy gate repeats it",
									By(isCopy, later, carried))
							})
					}))
				notIdle := b.Unless(
					b.TermAs[Bool]("10 < t"),
					"gates past 10 are false",
					Given(func(d *Argument, idle Fact) {
						d.Show(
							"both sides are false",
							ByArith(notCopy, idle))
					}))
				notLast := b.Unless(
					b.TermAs[Bool]("w ≤ j"),
					"the last column holds only the final state",
					Given(func(d *Argument, last Fact) {
						d.Show(
							"both sides are false",
							ByArith(notCopy, last))
					}))
				inColumn := b.Have(
					"column j reads two input bits",
					"j < w",
					ByArith(notLast))
				operands := b.Have(
					"column j reads bit j of x and bit w + j of x",
					"(y(x, j) ⇔ word_bit(j, x)) ∧ (y(x, w + j) ⇔ word_bit(w + j, x))",
					ByArith(inColumn, fits, yDef))
				state := b.Have(
					"gate 0 of column j holds the state",
					"y(x, m + 256 * j) ⇔ c(x, j)",
					ByArith(inColumn, yDef))
				stepArms := b.Have(
					"gates 1 and 2 hold S at a set and at a clear state",
					"(y(x, m + 256 * j + 1) ⇔ S(word_bit(j, x), word_bit(w + j, x), ⊤)) ∧ "+
						"(y(x, m + 256 * j + 2) ⇔ S(word_bit(j, x), word_bit(w + j, x), ⊥))",
					ByArith(inColumn, yDef))
				stepHalves := b.Have(
					"gates 3 and 4 keep the arm the state selects",
					"(y(x, m + 256 * j + 3) ⇔ c(x, j) ∧ S(word_bit(j, x), word_bit(w + j, x), ⊤)) ∧ "+
						"(y(x, m + 256 * j + 4) ⇔ ¬c(x, j) ∧ S(word_bit(j, x), word_bit(w + j, x), ⊥))",
					ByArith(inColumn, yDef))
				outputArms := b.Have(
					"gates 6 and 7 hold O at a set and at a clear state",
					"(y(x, m + 256 * j + 6) ⇔ O(word_bit(j, x), word_bit(w + j, x), ⊤)) ∧ "+
						"(y(x, m + 256 * j + 7) ⇔ O(word_bit(j, x), word_bit(w + j, x), ⊥))",
					ByArith(inColumn, yDef))
				outputHalves := b.Have(
					"gates 8 and 9 keep the arm the state selects",
					"(y(x, m + 256 * j + 8) ⇔ c(x, j) ∧ O(word_bit(j, x), word_bit(w + j, x), ⊤)) ∧ "+
						"(y(x, m + 256 * j + 9) ⇔ ¬c(x, j) ∧ O(word_bit(j, x), word_bit(w + j, x), ⊥))",
					ByArith(inColumn, yDef))
				notInputs := b.Unless(
					b.TermAs[Bool]("t = 1 ∨ t = 2 ∨ t = 6 ∨ t = 7"),
					"gates 1, 2, 6 and 7 are S and O at a set and at a clear state",
					Given(func(d *Argument, arms Fact) {
						reads := d.Have(
							"they read inputs j and w + j",
							"«left»(j, t) = j ∧ «right»(j, t) = w + j",
							ByArith(arms))
						d.Do(Simp(Fwd(reads), Fwd(operands)))
						d.Show(
							"both sides are S or O at those bits, as t selects",
							ByArith(Normalized, arms, inColumn))
					}))
				notThree := b.Unless(
					b.TermAs[Bool]("t = 3"),
					"gate 3 keeps gate 1 when the state is set",
					Given(func(d *Argument, is Fact) {
						d.Do(is.Rw(), Simp(Fwd(nat_arith.NumeralEq)))
						d.Show(
							"it reads gates 0 and 1",
							By(state, stepArms, inColumn))
					}))
				notFour := b.Unless(
					b.TermAs[Bool]("t = 4"),
					"gate 4 keeps gate 2 when the state is clear",
					Given(func(d *Argument, is Fact) {
						d.Do(is.Rw(), Simp(Fwd(nat_arith.NumeralEq)))
						d.Show(
							"it reads gates 0 and 2",
							By(state, stepArms, inColumn))
					}))
				notFive := b.Unless(
					b.TermAs[Bool]("t = 5"),
					"gate 5 joins gates 3 and 4 into the next state",
					Given(func(d *Argument, is Fact) {
						d.Do(is.Rw(), Simp(Fwd(nat_arith.NumeralEq)))
						d.Show(
							"S at the state is S at a set or a clear state, as the state is",
							By(
								stepHalves,
								inColumn,
								step.At(x, j),
								At(word_bits.LowWordBit, w, x, j),
								At(word_bits.HighWordBit, w, x, j)))
					}))
				notEight := b.Unless(
					b.TermAs[Bool]("t = 8"),
					"gate 8 keeps gate 6 when the state is set",
					Given(func(d *Argument, is Fact) {
						d.Do(is.Rw(), Simp(Fwd(nat_arith.NumeralEq)))
						d.Show(
							"it reads gates 0 and 6",
							By(state, outputArms, inColumn))
					}))
				notNine := b.Unless(
					b.TermAs[Bool]("t = 9"),
					"gate 9 keeps gate 7 when the state is clear",
					Given(func(d *Argument, is Fact) {
						d.Do(is.Rw(), Simp(Fwd(nat_arith.NumeralEq)))
						d.Show(
							"it reads gates 0 and 7",
							By(state, outputArms, inColumn))
					}))
				ten := b.Have(
					"the gate left is gate 10",
					"t = 10",
					ByArith(notCopy, notIdle, notInputs, notThree, notFour, notFive, notEight, notNine))
				b.Do(ten.Rw(), Simp(Fwd(nat_arith.NumeralEq)))
				b.Show(
					"gate 10 joins gates 8 and 9 into O at the state",
					By(outputHalves, inColumn))
			}))
		gateEquations := a.Have(
			"the trace satisfies the equation of every gate",
			Statement{
				Binders: "∀x i:num.",
				Hypotheses: []string{
					"m ≤ i",
					"i < m + 256 * (w + 1)",
				},
				Conclusion: "y(x, i) ⇔ " +
					"«gate»(div(i - m, 256), " +
					"    rem(i - m, 256), " +
					"    y(x, «left»(div(i - m, 256), rem(i - m, 256))), " +
					"    y(x, «right»(div(i - m, 256), rem(i - m, 256))))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				b.FixAs[Nat]("i")
				inRange := b.Assume()
				split := b.Have(
					"gate i is gate rem(i − m, 256) of column div(i − m, 256)",
					"div(i - m, 256) ≤ w ∧ rem(i - m, 256) < 256 ∧ i = m + 256 * div(i - m, 256) + rem(i - m, 256)",
					ByArith(inRange))
				col := b.TermAs[Nat]("div(i - m, 256)")
				slot := b.TermAs[Nat]("rem(i - m, 256)")
				b.Show(
					"the gate's value is its cell value",
					By(split, cells.At(x, col, slot), gates.At(x, col, slot)))
			}))
		wiring := a.Have(
			"every gate reads two earlier indices",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"m ≤ i",
					"i < m + 256 * (w + 1)",
				},
				Conclusion: "«left»(div(i - m, 256), rem(i - m, 256)) < i ∧ " +
					"«right»(div(i - m, 256), rem(i - m, 256)) < i",
			},
			ByArith(wide, fits, startIn))
		traces := a.Have(
			"on every input the closed-form values are a trace of the table",
			"∀x:num. "+
				"    diag_gates(m, "+
				"        256 * (w + 1), "+
				"        λi:num. «left»(div(i - m, 256), rem(i - m, 256)), "+
				"        λi:num. «right»(div(i - m, 256), rem(i - m, 256)), "+
				"        λi:num. «gate»(div(i - m, 256), rem(i - m, 256)), "+
				"        λi:num. word_bit(i, x), "+
				"        y(x))",
			By(inputs, beyond, gateEquations, DiagGatesDef))
		outputs := a.Have(
			"gate 10 of column k is O at the k-th bits of the two words",
			Statement{
				Binders: "∀x k:num.",
				Hypotheses: []string{
					"k < w",
				},
				Conclusion: "y(x, m + 256 * k + 10) ⇔ " +
					"O(word_bit(k, rem(x, 2 ^ w)), word_bit(k, div(x, 2 ^ w)), c(x, k))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				k := b.FixAs[Nat]("k")
				below := b.Assume()
				raw := b.Have(
					"gate 10 of column k is O at bits k and w + k of x",
					"y(x, m + 256 * k + 10) ⇔ O(word_bit(k, x), word_bit(w + k, x), c(x, k))",
					ByArith(below, yDef))
				b.Show(
					"those are the k-th bits of the low and the high word",
					By(below, raw, At(word_bits.LowWordBit, w, x, k), At(word_bits.HighWordBit, w, x, k)))
			}))
		outputWord := a.Have(
			"the outputs spell the word of the column values",
			"∀x:num. "+
				"    word_of_bits(w, λk:num. y(x, m + 256 * k + 10)) = "+
				"    word_of_bits(w, {k:num | O(word_bit(k, rem(x, 2 ^ w)), word_bit(k, div(x, 2 ^ w)), c(x, k))})",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				agree := b.Have(
					"the two sets agree below w",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < w",
						},
						Conclusion: "i ∈ (λk:num. y(x, m + 256 * k + 10)) ⇔ " +
							"i ∈ {k:num | O(word_bit(k, rem(x, 2 ^ w)), word_bit(k, div(x, 2 ^ w)), c(x, k))}",
					},
					BySets(outputs.At(x)))
				b.Show(
					"words agree when their bits below w do",
					By(agree, bit_set.EqByBitSetBelow))
			}))
		finalGate := a.Have(
			"column w starts with the final state and continues with false gates",
			"∀x:num. (y(x, m + 256 * w) ⇔ c(x, w)) ∧ ¬y(x, m + 256 * w + 1)",
			ByArith(yDef))
		finalWord := a.Have(
			"reading the final state and then false gates spells the bit of the final state",
			"∀x:num. "+
				"    word_of_bits(w, λk:num. y(x, COND(k = 0, m + 256 * w, m + 256 * w + 1))) = bit_value(c(x, w))",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				agree := b.Have(
					"only bit 0 is read, and it is the final state",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < w",
						},
						Conclusion: "i ∈ (λk:num. y(x, COND(k = 0, m + 256 * w, m + 256 * w + 1))) ⇔ " +
							"i ∈ {k:num | k = 0 ∧ c(x, w)}",
					},
					BySets(finalGate.At(x)))
				b.Show(
					"a word whose only bit is bit 0 is that bit",
					By(wide, agree, bit_set.EqByBitSetBelow, At(bit_set.WordOfLowBit, w, b.TermAs[Bool]("c(x, w)"))))
			}))
		n := a.TermAs[Nat]("256 * (w + 1)")
		l := a.TermAs[Fun[Nat, Nat]]("λi:num. «left»(div(i - m, 256), rem(i - m, 256))")
		r := a.TermAs[Fun[Nat, Nat]]("λi:num. «right»(div(i - m, 256), rem(i - m, 256))")
		g := a.TermAs[Fun3[Nat, Bool, Bool, Bool]]("λi:num. «gate»(div(i - m, 256), rem(i - m, 256))")
		columnOutputs := a.Have(
			"gate 10 of each column is a gate",
			"∀k:num. k < w ⇒ m + 256 * k + 10 < m + 256 * (w + 1)",
			ByArith())
		finalOutputs := a.Have(
			"the first two gates of column w are gates",
			"∀k:num. k < w ⇒ COND(k = 0, m + 256 * w, m + 256 * w + 1) < m + 256 * (w + 1)",
			ByArith())
		columnValues := a.Have(
			"the program whose outputs are gate 10 of each column",
			"diag_program(m, "+
				"    w, "+
				"    256 * (w + 1), "+
				"    λx:num. "+
				"        word_of_bits(w, "+
				"            {k:num | O(word_bit(k, rem(x, 2 ^ w)), word_bit(k, div(x, 2 ^ w)), c(x, k))}))",
			By(
				wiring,
				columnOutputs,
				traces,
				outputWord,
				At(DiagProgramOfValues, m, w, n, l, r, a.TermAs[Fun[Nat, Nat]]("λk:num. m + 256 * k + 10"), g, y,
					a.TermAs[Fun[Nat, Nat]](
						"λx:num. "+
							"    word_of_bits(w, "+
							"        {k:num | O(word_bit(k, rem(x, 2 ^ w)), word_bit(k, div(x, 2 ^ w)), c(x, k))})"))))
		finalState := a.Have(
			"the program whose outputs are the final state and false gates",
			"diag_program(m, w, 256 * (w + 1), λx:num. bit_value(c(x, w)))",
			By(
				wiring,
				finalOutputs,
				traces,
				finalWord,
				At(DiagProgramOfValues, m, w, n, l, r,
					a.TermAs[Fun[Nat, Nat]]("λk:num. COND(k = 0, m + 256 * w, m + 256 * w + 1)"), g, y,
					a.TermAs[Fun[Nat, Nat]]("λx:num. bit_value(c(x, w))"))))
		a.Show(
			"both programs",
			By(columnValues, finalState))
	}),
})}

// BorrowProgram — the ripple program whose state is the borrow of the low bits seen so far,
// rem(rem(x, 2^w), 2^k) < rem(div(x, 2^w), 2^k): bit j borrows when it is set only in the
// high word and passes the borrow on when the two bits agree (bit_arith.BitComparator). Its columns,
// which output the parity of the two bits and the borrow, give the difference of the two
// words, and its final state gives their comparison.
var BorrowProgram = borrowProgramThm{family.Add(registry.ProofEntry{
	Name: "BorrowProgram",
	Key:  "prop_7f27ee271e105be6",
	Build: family.Theorem(Statement{
		Binders:    "∀w:num.",
		Hypotheses: []string{"0 < w"},
		Conclusion: "diag_program(2 * w, " +
			"    w, " +
			"    256 * (w + 1), " +
			"    λx:num. " +
			"        word_of_bits(w, " +
			"            {k:num | " +
			"                (word_bit(k, rem(x, 2 ^ w)) ⇔ word_bit(k, div(x, 2 ^ w))) ⇔ «borrow»(x, k)})) ∧ " +
			"diag_program(2 * w, w, 256 * (w + 1), λx:num. bit_value(«borrow»(x, w)))",
		Abbrev: Abbrev{
			{Name: "borrow", Text: "λx:num. λk:num. rem(rem(x, 2 ^ w), 2 ^ k) < rem(div(x, 2 ^ w), 2 ^ k)"},
		},
	}, func(a *Argument, w *Expr[Nat], wide Fact) {
		start := a.Have(
			"nothing is borrowed before column 0",
			"∀x:num. ¬«borrow»(x, 0)",
			a.ForEach(func(x *Expr[Nat]) Action { return ByArith() }))
		step := a.Have(
			"bit j borrows when it is set only in the high word, and passes the borrow on when the bits agree",
			Statement{
				Binders: "∀x j:num.",
				Hypotheses: []string{
					"j < w",
				},
				Conclusion: "«borrow»(x, j + 1) ⇔ " +
					"¬word_bit(j, rem(x, 2 ^ w)) ∧ word_bit(j, div(x, 2 ^ w)) ∨ " +
					"(word_bit(j, rem(x, 2 ^ w)) ⇔ word_bit(j, div(x, 2 ^ w))) ∧ «borrow»(x, j)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("x")
				j := b.FixAs[Nat]("j")
				b.Assume()
				b.Show(
					"the comparator of bit j",
					By(At(bit_arith.BitComparator, b.TermAs[Nat]("rem(x, 2 ^ w)"), b.TermAs[Nat]("div(x, 2 ^ w)"), j)))
			}))
		a.Show(
			"the ripple program that propagates the borrow",
			ByArith(
				wide,
				start,
				step,
				At(RippleProgram,
					a.TermAs[Nat]("2 * w"),
					w,
					a.TermAs[Nat]("0"),
					a.TermAs[Fun[Bool, Bool]]("λp:bool. ⊥"),
					a.TermAs[Fun3[Bool, Bool, Bool, Bool]]("λp:bool. λq:bool. λs:bool. ¬p ∧ q ∨ (p ⇔ q) ∧ s"),
					a.TermAs[Fun3[Bool, Bool, Bool, Bool]]("λp:bool. λq:bool. λs:bool. (p ⇔ q) ⇔ s"),
					a.TermAs[Fun2[Nat, Nat, Bool]]("«borrow»"))))
	}),
})}

// AdditionProgram — the sum of the two w-bit words modulo 2^w has a diagonal program of
// 256(w + 1) gates: the ripple program whose state is the carry and whose column outputs the
// parity of the two bits and the carry.
var AdditionProgram = additionProgramThm{family.Add(registry.ProofEntry{
	Name: "AdditionProgram",
	Key:  "prop_9e0b5e493fd03cfa",
	Build: family.Theorem(Statement{
		Binders:    "∀w:num.",
		Hypotheses: []string{"0 < w"},
		Conclusion: "diag_program(2 * w, " +
			"    w, " +
			"    256 * (w + 1), " +
			"    λx:num. word_add(w, rem(x, 2 ^ w), div(x, 2 ^ w)))",
	}, func(a *Argument, w *Expr[Nat], wide Fact) {
		start := a.Have(
			"nothing is carried into column 0",
			"∀x:num. ¬(2 ^ 0 ≤ rem(rem(x, 2 ^ w), 2 ^ 0) + rem(div(x, 2 ^ w), 2 ^ 0))",
			a.ForEach(func(x *Expr[Nat]) Action { return ByArith() }))
		step := a.Have(
			"the carry out of bit j is the majority of the two bits and the carry in",
			Statement{
				Binders: "∀x j:num.",
				Hypotheses: []string{
					"j < w",
				},
				Conclusion: "2 ^ (j + 1) ≤ rem(rem(x, 2 ^ w), 2 ^ (j + 1)) + rem(div(x, 2 ^ w), 2 ^ (j + 1)) ⇔ " +
					"word_bit(j, rem(x, 2 ^ w)) ∧ word_bit(j, div(x, 2 ^ w)) ∨ " +
					"((word_bit(j, rem(x, 2 ^ w)) ∨ word_bit(j, div(x, 2 ^ w))) ∧ " +
					"    2 ^ j ≤ rem(rem(x, 2 ^ w), 2 ^ j) + rem(div(x, 2 ^ w), 2 ^ j))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("x")
				j := b.FixAs[Nat]("j")
				b.Assume()
				b.Show(
					"the full adder of bit j",
					By(At(bit_arith.FullAdder, b.TermAs[Nat]("rem(x, 2 ^ w)"), b.TermAs[Nat]("div(x, 2 ^ w)"), j)))
			}))
		ripple := a.Have(
			"the ripple program that propagates the carry",
			"diag_program(2 * w, "+
				"    w, "+
				"    256 * (w + 1), "+
				"    λx:num. "+
				"        word_of_bits(w, "+
				"            {k:num | "+
				"                (word_bit(k, rem(x, 2 ^ w)) ⇔ word_bit(k, div(x, 2 ^ w))) ⇔ "+
				"                2 ^ k ≤ rem(rem(x, 2 ^ w), 2 ^ k) + rem(div(x, 2 ^ w), 2 ^ k)}))",
			ByArith(
				wide,
				start,
				step,
				At(RippleProgram,
					a.TermAs[Nat]("2 * w"),
					w,
					a.TermAs[Nat]("0"),
					a.TermAs[Fun[Bool, Bool]]("λp:bool. ⊥"),
					a.TermAs[Fun3[Bool, Bool, Bool, Bool]]("λp:bool. λq:bool. λs:bool. p ∧ q ∨ (p ∨ q) ∧ s"),
					a.TermAs[Fun3[Bool, Bool, Bool, Bool]]("λp:bool. λq:bool. λs:bool. (p ⇔ q) ⇔ s"),
					a.TermAs[Fun2[Nat, Nat, Bool]](
						"λx:num. λj:num. 2 ^ j ≤ rem(rem(x, 2 ^ w), 2 ^ j) + rem(div(x, 2 ^ w), 2 ^ j)"))))
		values := a.Have(
			"the word of the sum bits is the sum",
			"∀x:num. "+
				"    word_of_bits(w, "+
				"        {k:num | "+
				"            (word_bit(k, rem(x, 2 ^ w)) ⇔ word_bit(k, div(x, 2 ^ w))) ⇔ "+
				"            2 ^ k ≤ rem(rem(x, 2 ^ w), 2 ^ k) + rem(div(x, 2 ^ w), 2 ^ k)}) = "+
				"    word_add(w, rem(x, 2 ^ w), div(x, 2 ^ w))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("x")
				weight := b.TermAs[Nat]("2 ^ w")
				low := b.TermAs[Nat]("rem(x, 2 ^ w)")
				high := b.TermAs[Nat]("div(x, 2 ^ w)")
				total := b.TermAs[Nat]("rem(x, 2 ^ w) + div(x, 2 ^ w)")
				sumSmall := b.Have(
					"the sum is reduced modulo 2^w",
					"word_add(w, rem(x, 2 ^ w), div(x, 2 ^ w)) < 2 ^ w",
					ByArith(
						machine_word.WordAddDef.At(w, low, high),
						nat_div_mod.Division.At(total, weight),
						nat_arith.PowTwoNonzero.At(w)))
				bits := b.Have(
					"its bits below w are the sum bits",
					Statement{
						Binders: "∀k:num.",
						Hypotheses: []string{
							"k < w",
						},
						Conclusion: "word_bit(k, word_add(w, rem(x, 2 ^ w), div(x, 2 ^ w))) ⇔ " +
							"((word_bit(k, rem(x, 2 ^ w)) ⇔ word_bit(k, div(x, 2 ^ w))) ⇔ " +
							"    2 ^ k ≤ rem(rem(x, 2 ^ w), 2 ^ k) + rem(div(x, 2 ^ w), 2 ^ k))",
					},
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						below := c.Assume()
						c.Show(
							"below the width the reduced sum keeps the bits of the sum",
							By(
								below,
								machine_word.WordAddDef.At(w, low, high),
								At(word_bits.LowWordBit, w, total, k),
								At(bit_arith.FullAdder, low, high, k)))
					}))
				b.Show(
					"a reduced word is the word of its bits",
					By(sumSmall, bits, bit_set.WordByBits))
			}))
		a.Show(
			"the sum is what the ripple program computes",
			By(ripple, values, DiagProgramAgrees))
	}),
})}

// SubtractionProgram — the difference of the two w-bit words modulo 2^w has a diagonal
// program of 256(w + 1) gates: the columns of BorrowProgram, the parity of the two bits and
// the borrow, are the bits of the difference (bit_arith.DifferenceBit).
var SubtractionProgram = subtractionProgramThm{family.Add(registry.ProofEntry{
	Name: "SubtractionProgram",
	Key:  "prop_32f1bf4f94278bef",
	Build: family.Theorem(Statement{
		Binders:    "∀w:num.",
		Hypotheses: []string{"0 < w"},
		Conclusion: "diag_program(2 * w, " +
			"    w, " +
			"    256 * (w + 1), " +
			"    λx:num. word_sub(w, rem(x, 2 ^ w), div(x, 2 ^ w)))",
	}, func(a *Argument, w *Expr[Nat], wide Fact) {
		values := a.Have(
			"the word of the difference bits is the difference",
			"∀x:num. "+
				"    word_of_bits(w, "+
				"        {k:num | "+
				"            (word_bit(k, rem(x, 2 ^ w)) ⇔ word_bit(k, div(x, 2 ^ w))) ⇔ "+
				"            rem(rem(x, 2 ^ w), 2 ^ k) < rem(div(x, 2 ^ w), 2 ^ k)}) = "+
				"    word_sub(w, rem(x, 2 ^ w), div(x, 2 ^ w))",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				weight := b.TermAs[Nat]("2 ^ w")
				low := b.TermAs[Nat]("rem(x, 2 ^ w)")
				high := b.TermAs[Nat]("div(x, 2 ^ w)")
				negated := b.TermAs[Nat]("word_neg(w, div(x, 2 ^ w))")
				lowSmall := b.Have(
					"the low word fits in w bits",
					"rem(x, 2 ^ w) < 2 ^ w",
					By(nat_div_mod.Division.At(x, weight), nat_arith.PowTwoNonzero.At(w)))
				differenceSmall := b.Have(
					"the difference is reduced modulo 2^w",
					"word_sub(w, rem(x, 2 ^ w), div(x, 2 ^ w)) < 2 ^ w",
					ByArith(
						machine_word.WordSubDef.At(w, low, high),
						machine_word.WordAddDef.At(w, low, negated),
						nat_div_mod.Division.At(b.TermAs[Nat]("rem(x, 2 ^ w) + word_neg(w, div(x, 2 ^ w))"), weight),
						nat_arith.PowTwoNonzero.At(w)))
				bits := b.Have(
					"its bits below w are the difference bits",
					Statement{
						Binders: "∀k:num.",
						Hypotheses: []string{
							"k < w",
						},
						Conclusion: "word_bit(k, word_sub(w, rem(x, 2 ^ w), div(x, 2 ^ w))) ⇔ " +
							"((word_bit(k, rem(x, 2 ^ w)) ⇔ word_bit(k, div(x, 2 ^ w))) ⇔ " +
							"    rem(rem(x, 2 ^ w), 2 ^ k) < rem(div(x, 2 ^ w), 2 ^ k))",
					},
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						below := c.Assume()
						c.Show(
							"the bit of a difference",
							By(lowSmall, below, At(bit_arith.DifferenceBit, w, low, high, k)))
					}))
				b.Show(
					"a reduced word is the word of its bits",
					By(differenceSmall, bits, bit_set.WordByBits))
			}))
		a.Show(
			"the difference is what the columns of the borrow program compute",
			By(wide, values, DiagProgramAgrees, At(BorrowProgram, w)))
	}),
})}

// ComparisonProgram — whether the low word is below the high word has a diagonal program of
// 256(w + 1) gates: the final state of BorrowProgram, the borrow of all w bits.
var ComparisonProgram = comparisonProgramThm{family.Add(registry.ProofEntry{
	Name: "ComparisonProgram",
	Key:  "prop_e45bc72497515cf9",
	Build: family.Theorem(Statement{
		Binders:    "∀w:num.",
		Hypotheses: []string{"0 < w"},
		Conclusion: "diag_program(2 * w, " +
			"    w, " +
			"    256 * (w + 1), " +
			"    λx:num. bit_value(rem(x, 2 ^ w) < div(x, 2 ^ w)))",
	}, func(a *Argument, w *Expr[Nat], wide Fact) {
		values := a.Have(
			"on a 2w-bit input the borrow of all w bits compares the two words",
			Statement{
				Binders: "∀x:num.",
				Hypotheses: []string{
					"x < 2 ^ (2 * w)",
				},
				Conclusion: "bit_value(rem(rem(x, 2 ^ w), 2 ^ w) < rem(div(x, 2 ^ w), 2 ^ w)) = " +
					"bit_value(rem(x, 2 ^ w) < div(x, 2 ^ w))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				small := b.Assume()
				b.Show(
					"both words are their own residues",
					By(small, At(machine_word.TwoWordsReduced, w, x)))
			}))
		a.Show(
			"the comparison is what the final state of the borrow program computes",
			By(wide, values, DiagProgramAgrees, At(BorrowProgram, w)))
	}),
})}

// EqualityProgram — whether the two w-bit words are equal has a diagonal program of
// 256(w + 1) gates: the ripple program whose state records that the low bits seen so far
// agree, read off the final state.
var EqualityProgram = equalityProgramThm{family.Add(registry.ProofEntry{
	Name: "EqualityProgram",
	Key:  "prop_a71d63cd068a5c0d",
	Build: family.Theorem(Statement{
		Binders:    "∀w:num.",
		Hypotheses: []string{"0 < w"},
		Conclusion: "diag_program(2 * w, " +
			"    w, " +
			"    256 * (w + 1), " +
			"    λx:num. bit_value(rem(x, 2 ^ w) = div(x, 2 ^ w)))",
	}, func(a *Argument, w *Expr[Nat], wide Fact) {
		start := a.Have(
			"no bits are seen before column 0, so they agree",
			"∀x:num. rem(rem(x, 2 ^ w), 2 ^ 0) = rem(div(x, 2 ^ w), 2 ^ 0)",
			a.ForEach(func(x *Expr[Nat]) Action { return ByArith() }))
		step := a.Have(
			"one more bit agrees exactly when bit j agrees as well",
			Statement{
				Binders: "∀x j:num.",
				Hypotheses: []string{
					"j < w",
				},
				Conclusion: "rem(rem(x, 2 ^ w), 2 ^ (j + 1)) = rem(div(x, 2 ^ w), 2 ^ (j + 1)) ⇔ " +
					"(word_bit(j, rem(x, 2 ^ w)) ⇔ word_bit(j, div(x, 2 ^ w))) ∧ " +
					"rem(rem(x, 2 ^ w), 2 ^ j) = rem(div(x, 2 ^ w), 2 ^ j)",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("x")
				j := b.FixAs[Nat]("j")
				b.Assume()
				b.Show(
					"the comparator of bit j",
					By(At(bit_arith.BitComparator, b.TermAs[Nat]("rem(x, 2 ^ w)"), b.TermAs[Nat]("div(x, 2 ^ w)"), j)))
			}))
		ripple := a.Have(
			"the ripple program that tracks agreement",
			"diag_program(2 * w, "+
				"    w, "+
				"    256 * (w + 1), "+
				"    λx:num. bit_value(rem(rem(x, 2 ^ w), 2 ^ w) = rem(div(x, 2 ^ w), 2 ^ w)))",
			ByArith(
				wide,
				start,
				step,
				At(RippleProgram,
					a.TermAs[Nat]("2 * w"),
					w,
					a.TermAs[Nat]("0"),
					a.TermAs[Fun[Bool, Bool]]("λp:bool. ⊤"),
					a.TermAs[Fun3[Bool, Bool, Bool, Bool]]("λp:bool. λq:bool. λs:bool. (p ⇔ q) ∧ s"),
					a.TermAs[Fun3[Bool, Bool, Bool, Bool]]("λp:bool. λq:bool. λs:bool. s"),
					a.TermAs[Fun2[Nat, Nat, Bool]](
						"λx:num. λj:num. rem(rem(x, 2 ^ w), 2 ^ j) = rem(div(x, 2 ^ w), 2 ^ j)"))))
		values := a.Have(
			"on a 2w-bit input agreement of all w bits is equality of the two words",
			Statement{
				Binders: "∀x:num.",
				Hypotheses: []string{
					"x < 2 ^ (2 * w)",
				},
				Conclusion: "bit_value(rem(rem(x, 2 ^ w), 2 ^ w) = rem(div(x, 2 ^ w), 2 ^ w)) = " +
					"bit_value(rem(x, 2 ^ w) = div(x, 2 ^ w))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				small := b.Assume()
				b.Show(
					"both words are their own residues",
					By(small, At(machine_word.TwoWordsReduced, w, x)))
			}))
		a.Show(
			"equality is what the ripple program computes",
			By(ripple, values, DiagProgramAgrees))
	}),
})}

// AndProgram — the conjunction of the two w-bit words of a 2w-bit input has a diagonal
// program of 256(w + 1) gates: the ripple program with no state whose column outputs p ∧ q.
var AndProgram = andProgramThm{family.Add(registry.ProofEntry{
	Name: "AndProgram",
	Key:  "prop_47b03bffa45591ee",
	Build: family.Theorem(Statement{
		Binders:    "∀w:num.",
		Hypotheses: []string{"0 < w"},
		Conclusion: "diag_program(2 * w, w, 256 * (w + 1), λx:num. word_and(rem(x, 2 ^ w), div(x, 2 ^ w)))",
	}, func(a *Argument, w *Expr[Nat], wide Fact) {
		ripple := a.Have(
			"the stateless ripple program whose columns output p ∧ q",
			"diag_program(2 * w, "+
				"    w, "+
				"    256 * (w + 1), "+
				"    λx:num. word_of_bits(w, {k:num | word_bit(k, rem(x, 2 ^ w)) ∧ word_bit(k, div(x, 2 ^ w))}))",
			ByArith(
				wide,
				At(RippleProgram,
					a.TermAs[Nat]("2 * w"),
					w,
					a.TermAs[Nat]("0"),
					a.TermAs[Fun[Bool, Bool]]("λp:bool. ⊥"),
					a.TermAs[Fun3[Bool, Bool, Bool, Bool]]("λp:bool. λq:bool. λs:bool. ⊥"),
					a.TermAs[Fun3[Bool, Bool, Bool, Bool]]("λp:bool. λq:bool. λs:bool. p ∧ q"),
					a.TermAs[Fun2[Nat, Nat, Bool]]("λx:num. λj:num. ⊥"))))
		values := a.Have(
			"the word of the conjoined bits is the conjunction of the words",
			"∀x:num. "+
				"    word_of_bits(w, {k:num | word_bit(k, rem(x, 2 ^ w)) ∧ word_bit(k, div(x, 2 ^ w))}) = "+
				"    word_and(rem(x, 2 ^ w), div(x, 2 ^ w))",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				conjunction := b.TermAs[Nat]("word_and(rem(x, 2 ^ w), div(x, 2 ^ w))")
				small := b.Have(
					"the conjunction fits in w bits",
					"word_and(rem(x, 2 ^ w), div(x, 2 ^ w)) < 2 ^ w",
					ByArith(
						bit_arith.AndLessEq.At(b.TermAs[Nat]("rem(x, 2 ^ w)"), b.TermAs[Nat]("div(x, 2 ^ w)")),
						nat_div_mod.Division.At(x, b.TermAs[Nat]("2 ^ w")),
						nat_arith.PowTwoNonzero.At(w)))
				b.Show(
					"a bit of the conjunction is set exactly when it is set in both words",
					By(
						small,
						word_bits.BitOfAnd,
						At(bit_set.WordByBits,
							w,
							conjunction,
							b.TermAs[Set[Nat]]("{k:num | word_bit(k, rem(x, 2 ^ w)) ∧ word_bit(k, div(x, 2 ^ w))}"))))
			}))
		a.Show(
			"the conjunction is what the ripple program computes",
			By(ripple, values, DiagProgramAgrees))
	}),
})}

// SelectionProgram — choosing between the two w-bit words by input bit 2w has a diagonal
// program of 256(w + 1) gates: the ripple program whose state is the selector bit, read once
// and carried along, and whose column outputs the bit it selects.
var SelectionProgram = selectionProgramThm{family.Add(registry.ProofEntry{
	Name: "SelectionProgram",
	Key:  "prop_54d467cb582fa049",
	Build: family.Theorem(Statement{
		Binders:    "∀w:num.",
		Hypotheses: []string{"0 < w"},
		Conclusion: "diag_program(2 * w + 1, " +
			"    w, " +
			"    256 * (w + 1), " +
			"    λx:num. COND(word_bit(2 * w, x), rem(x, 2 ^ w), rem(div(x, 2 ^ w), 2 ^ w)))",
	}, func(a *Argument, w *Expr[Nat], wide Fact) {
		ripple := a.Have(
			"the ripple program that carries the selector and outputs the bit it selects",
			"diag_program(2 * w + 1, "+
				"    w, "+
				"    256 * (w + 1), "+
				"    λx:num. "+
				"        word_of_bits(w, "+
				"            {k:num | "+
				"                COND(word_bit(2 * w, x), "+
				"                    word_bit(k, rem(x, 2 ^ w)), "+
				"                    word_bit(k, div(x, 2 ^ w)))}))",
			ByArith(
				wide,
				At(RippleProgram,
					a.TermAs[Nat]("2 * w + 1"),
					w,
					a.TermAs[Nat]("2 * w"),
					a.TermAs[Fun[Bool, Bool]]("λp:bool. p"),
					a.TermAs[Fun3[Bool, Bool, Bool, Bool]]("λp:bool. λq:bool. λs:bool. s"),
					a.TermAs[Fun3[Bool, Bool, Bool, Bool]]("λp:bool. λq:bool. λs:bool. COND(s, p, q)"),
					a.TermAs[Fun2[Nat, Nat, Bool]]("λx:num. λj:num. word_bit(2 * w, x)"))))
		values := a.Have(
			"the word of the selected bits is the selected word",
			"∀x:num. "+
				"    word_of_bits(w, "+
				"        {k:num | "+
				"            COND(word_bit(2 * w, x), "+
				"                word_bit(k, rem(x, 2 ^ w)), "+
				"                word_bit(k, div(x, 2 ^ w)))}) = "+
				"    COND(word_bit(2 * w, x), rem(x, 2 ^ w), rem(div(x, 2 ^ w), 2 ^ w))",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				weight := b.TermAs[Nat]("2 ^ w")
				high := b.TermAs[Nat]("div(x, 2 ^ w)")
				small := b.Have(
					"both words fit in w bits",
					"rem(x, 2 ^ w) < 2 ^ w ∧ rem(div(x, 2 ^ w), 2 ^ w) < 2 ^ w",
					By(
						nat_div_mod.Division.At(x, weight),
						nat_div_mod.Division.At(high, weight),
						nat_arith.PowTwoNonzero.At(w)))
				lowWord := b.TermAs[Nat]("rem(x, 2 ^ w)")
				highWord := b.TermAs[Nat]("rem(div(x, 2 ^ w), 2 ^ w)")
				b.Cases(b.TermAs[Bool]("word_bit(2 * w, x)"))
				b.When(
					"a set selector selects the low word",
					func(c *Argument, set Fact) {
						c.Show(
							"the low word is the word of its bits",
							By(set, small, bit_set.WordOfBitSet.At(w, lowWord)))
					})
				b.Otherwise(
					"a clear selector selects the high word",
					func(c *Argument, clear Fact) {
						kept := c.Have(
							"below w the high word keeps the bits of div(x, 2^w)",
							"∀k:num. k < w ⇒ (word_bit(k, rem(div(x, 2 ^ w), 2 ^ w)) ⇔ word_bit(k, div(x, 2 ^ w)))",
							By(word_bits.LowWordBit))
						c.Show(
							"so it is the word of those bits",
							By(
								clear,
								small,
								kept,
								At(bit_set.WordByBits, w, highWord, c.TermAs[Set[Nat]]("{k:num | word_bit(k, div(x, 2 ^ w))}"))))
					})
			}))
		a.Show(
			"the selection is what the ripple program computes",
			By(ripple, values, DiagProgramAgrees))
	}),
})}

// BitwiseArithmeticGates — addition, subtraction, comparison, equality and conjunction of the
// two w-bit words of an input, and selection between them by one more input bit, each have a
// diagonal program of 256(w + 1) gates: every one is a ripple program, one state bit carried
// from the low bits up.
var BitwiseArithmeticGates = bitwiseArithmeticGatesThm{family.Add(registry.ProofEntry{
	Name: "BitwiseArithmeticGates",
	Key:  "prop_b701f987dd496efa",
	Reading: "Fixed-width addition, subtraction, comparison, equality, selection " +
		"and conjunction each fit within 256(w+1) binary Boolean gates at width w.",
	Build: family.Theorem(Statement{
		Binders: "∀w:num.",
		Hypotheses: []string{
			"0 < w",
		},
		Conclusion: "diag_program(2 * w, " +
			"    w, " +
			"    256 * (w + 1), " +
			"    λx:num. word_add(w, rem(x, 2 ^ w), div(x, 2 ^ w))) ∧ " +
			"diag_program(2 * w, w, 256 * (w + 1), λx:num. word_sub(w, rem(x, 2 ^ w), div(x, 2 ^ w))) ∧ " +
			"diag_program(2 * w, w, 256 * (w + 1), λx:num. bit_value(rem(x, 2 ^ w) < div(x, 2 ^ w))) ∧ " +
			"diag_program(2 * w, w, 256 * (w + 1), λx:num. bit_value(rem(x, 2 ^ w) = div(x, 2 ^ w))) ∧ " +
			"diag_program(2 * w, w, 256 * (w + 1), λx:num. word_and(rem(x, 2 ^ w), div(x, 2 ^ w))) ∧ " +
			"diag_program(2 * w + 1, " +
			"    w, " +
			"    256 * (w + 1), " +
			"    λx:num. COND(word_bit(2 * w, x), rem(x, 2 ^ w), rem(div(x, 2 ^ w), 2 ^ w)))",
	},
		func(a *Argument, w *Expr[Nat], wide Fact) {
			a.Show(
				"the six ripple programs",
				By(
					wide,
					At(AdditionProgram, w),
					At(SubtractionProgram, w),
					At(ComparisonProgram, w),
					At(EqualityProgram, w),
					At(AndProgram, w),
					At(SelectionProgram, w)))
		}),
})}

// IncrementProgram — adding input bit 2w to the low w-bit word of an input has a diagonal
// program of 256(w + 1) gates: the ripple program whose state is the carry, entering as bit
// 2w and passed on by each set bit of the word, and whose column outputs the parity of the
// bit and the carry, the bits of the sum (bit_arith.FullAdder).
var IncrementProgram = incrementProgramThm{family.Add(registry.ProofEntry{
	Name: "IncrementProgram",
	Key:  "prop_976598aaeb26931c",
	Build: family.Theorem(Statement{
		Binders:    "∀w:num.",
		Hypotheses: []string{"0 < w"},
		Conclusion: "diag_program(2 * w + 1, " +
			"    w, " +
			"    256 * (w + 1), " +
			"    λx:num. word_add(w, rem(x, 2 ^ w), bit_value(word_bit(2 * w, x))))",
		Abbrev: Abbrev{
			{Name: "carry", Text: "λx:num. λj:num. " +
				"    2 ^ j ≤ rem(rem(x, 2 ^ w), 2 ^ j) + bit_value(word_bit(2 * w, x))"},
		},
	}, func(a *Argument, w *Expr[Nat], wide Fact) {
		start := a.Have(
			"the carry into column 0 is bit 2w",
			"∀x:num. «carry»(x, 0) ⇔ word_bit(2 * w, x)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("x")
				bit := b.TermAs[Bool]("word_bit(2 * w, x)")
				value := machine_word.BitValueDef.At(bit)
				b.Cases(bit)
				b.When(
					"a set bit carries one",
					func(c *Argument, set Fact) {
						c.Show(
							"one reaches 2^0",
							ByArith(set, value))
					})
				b.Otherwise(
					"a clear bit carries nothing",
					func(c *Argument, clear Fact) {
						c.Show(
							"zero stays below 2^0",
							ByArith(clear, value))
					})
			}))
		step := a.Have(
			"a column passes the carry on exactly when its bit of the low word is set",
			"∀x j:num. j < w ⇒ («carry»(x, j + 1) ⇔ word_bit(j, rem(x, 2 ^ w)) ∧ «carry»(x, j))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("x")
				j := b.FixAs[Nat]("j")
				b.Assume()
				low := b.TermAs[Nat]("rem(x, 2 ^ w)")
				bit := b.TermAs[Bool]("word_bit(j, rem(x, 2 ^ w))")
				carried := b.TermAs[Bool]("word_bit(2 * w, x)")
				two := b.TermAs[Nat]("2")
				one := b.TermAs[Nat]("1")
				b.Cases(bit)
				b.When(
					"a set bit adds 2^j, which a carry tops up to 2^(j + 1)",
					func(c *Argument, set Fact) {
						c.Show(
							"the low j + 1 bits reach 2^(j + 1) with the carry in exactly when the low j bits reach 2^j",
							ByArith(
								set,
								word_bits.LowBitsSplit.At(low, j),
								nat_arith.PowAdd.At(two, j, one),
								nat_arith.PowTwoNonzero.At(j),
								nat_div_mod.Division.At(low, b.TermAs[Nat]("2 ^ j")),
								word_bits.BitValueBound.At(carried),
								machine_word.BitValueDef.At(bit)))
					})
				b.Otherwise(
					"a clear bit leaves the low j + 1 bits below 2^j, too few for any carry",
					func(c *Argument, clear Fact) {
						c.Show(
							"the low j + 1 bits stay below 2^(j + 1)",
							ByArith(
								clear,
								word_bits.LowBitsSplit.At(low, j),
								nat_arith.PowAdd.At(two, j, one),
								nat_arith.PowTwoNonzero.At(j),
								nat_div_mod.Division.At(low, b.TermAs[Nat]("2 ^ j")),
								word_bits.BitValueBound.At(carried),
								machine_word.BitValueDef.At(bit)))
					})
			}))
		ripple := a.Have(
			"the ripple program that carries bit 2w along the low word",
			"diag_program(2 * w + 1, "+
				"    w, "+
				"    256 * (w + 1), "+
				"    λx:num. word_of_bits(w, {k:num | ¬(word_bit(k, rem(x, 2 ^ w)) ⇔ «carry»(x, k))}))",
			ByArith(
				wide,
				start,
				step,
				RippleProgram.At(
					a.TermAs[Nat]("2 * w + 1"),
					w,
					a.TermAs[Nat]("2 * w"),
					a.TermAs[Fun[Bool, Bool]]("λp:bool. p"),
					a.TermAs[Fun3[Bool, Bool, Bool, Bool]]("λp:bool. λq:bool. λs:bool. p ∧ s"),
					a.TermAs[Fun3[Bool, Bool, Bool, Bool]]("λp:bool. λq:bool. λs:bool. ¬(p ⇔ s)"),
					a.TermAs[Fun2[Nat, Nat, Bool]]("«carry»"))))
		sumBits := a.Have(
			"bit k of the low word plus bit 2w is the parity of bit k and the carry into column k",
			Statement{
				Binders:    "∀x k:num.",
				Hypotheses: []string{"k < w"},
				Conclusion: "word_bit(k, rem(x, 2 ^ w) + bit_value(word_bit(2 * w, x))) ⇔ " +
					"¬(word_bit(k, rem(x, 2 ^ w)) ⇔ «carry»(x, k))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				k := b.FixAs[Nat]("k")
				b.Assume()
				low := b.TermAs[Nat]("rem(x, 2 ^ w)")
				carried := b.TermAs[Bool]("word_bit(2 * w, x)")
				added := b.TermAs[Nat]("bit_value(word_bit(2 * w, x))")
				adder := bit_arith.FullAdder.At(low, added, k)
				b.Cases(b.TermAs[Bool]("k = 0"))
				b.When(
					"bit 0 of the sum is bit 0 of the word against bit 2w itself",
					func(c *Argument, first Fact) {
						c.Show(
							"the full adder at bit 0, with nothing carried in",
							ByArith(first, start.At(x), adder, word_bits.BitLsb.At(added), word_bits.OddBitValue.At(carried)))
					})
				b.Otherwise(
					"above bit 0 the added bit contributes only its carry",
					func(c *Argument, later Fact) {
						c.Show(
							"the full adder at bit k, the added word having no bit k",
							ByArith(
								later,
								adder,
								word_bits.BitValueBound.At(carried),
								nat_order.LessThanPowTwoSelf.At(k),
								word_bits.BitTrivial.At(c.TermAs[Nat]("1"), added, k),
								nat_div_mod.ModLessThan.At(added, c.TermAs[Nat]("2 ^ k"))))
					})
			}))
		values := a.Have(
			"the word of the sum bits is the low word plus bit 2w, reduced modulo 2^w",
			"∀x:num. "+
				"    word_of_bits(w, {k:num | ¬(word_bit(k, rem(x, 2 ^ w)) ⇔ «carry»(x, k))}) = "+
				"    word_add(w, rem(x, 2 ^ w), bit_value(word_bit(2 * w, x)))",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				low := b.TermAs[Nat]("rem(x, 2 ^ w)")
				added := b.TermAs[Nat]("bit_value(word_bit(2 * w, x))")
				reduced := machine_word.WordAddDef.At(w, low, added)
				small := b.Have(
					"the sum is reduced modulo 2^w",
					"word_add(w, rem(x, 2 ^ w), bit_value(word_bit(2 * w, x))) < 2 ^ w",
					ByArith(
						reduced,
						nat_arith.PowTwoNonzero.At(w),
						nat_div_mod.Division.At(
							b.TermAs[Nat]("rem(x, 2 ^ w) + bit_value(word_bit(2 * w, x))"), b.TermAs[Nat]("2 ^ w"))))
				bits := b.Have(
					"its bits below w are the sum bits",
					Statement{
						Binders:    "∀k:num.",
						Hypotheses: []string{"k < w"},
						Conclusion: "word_bit(k, word_add(w, rem(x, 2 ^ w), bit_value(word_bit(2 * w, x)))) ⇔ " +
							"¬(word_bit(k, rem(x, 2 ^ w)) ⇔ «carry»(x, k))",
					},
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						below := c.Assume()
						c.Show(
							"below w the reduced sum keeps the bits of the sum",
							By(
								below,
								reduced,
								word_bits.LowWordBit.At(w, c.TermAs[Nat]("rem(x, 2 ^ w) + bit_value(word_bit(2 * w, x))"), k),
								sumBits.At(x, k)))
					}))
				b.Show(
					"a reduced word is the word of its bits",
					By(small, bits, bit_set.WordByBits))
			}))
		a.Show(
			"the increment is what the ripple program computes",
			By(ripple, values, DiagProgramAgrees))
	}),
})}
