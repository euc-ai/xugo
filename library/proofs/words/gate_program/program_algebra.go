package gate_program

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/words/bit_set"
	"github.com/euc-ai/xugo/library/proofs/words/machine_word"
	"github.com/euc-ai/xugo/library/proofs/words/word_bits"
	"github.com/euc-ai/xugo/library/registry"
)

// WiredWordBit — bit j of the n-bit word read off x through a wiring ψ is bit ψ(j) of x, below
// n: the bits of a word of bits are the members of its set below its width.
var WiredWordBit = wiredWordBitThm{family.Add(registry.ProofEntry{
	Name: "WiredWordBit",
	Key:  "prop_3ff50b77b3d59ca5",
	Build: family.Theorem(
		"∀n:num. ∀ψ:(num → num). ∀x j:num. "+
			"    word_bit(j, word_of_bits(n, λi:num. word_bit(ψ(i), x))) ⇔ j < n ∧ word_bit(ψ(j), x)",
		func(a *Argument, n *Expr[Nat], ψ *Arrow[Nat, Nat], x, j *Expr[Nat]) {
			a.Show(
				"bit j of a word read through ψ is bit ψ(j) of x, below n",
				By(word_bits.BitOfBitSet, set_basic.SetMemberDef))
		}),
})}

// WiringProgram — a table of no gates computes every function that reads its w output bits
// off input wires: its outputs are the wires π(i), and every trace holds the input bits
// there.
var WiringProgram = wiringProgramThm{family.Add(registry.ProofEntry{
	Name: "WiringProgram",
	Key:  "prop_617be0df52a71f74",
	Build: family.Theorem(Statement{
		Binders:    "∀m w:num. ∀π:(num → num).",
		Hypotheses: []string{"∀i:num. i < w ⇒ π(i) < m"},
		Conclusion: "diag_program(m, w, 0, λx:num. word_of_bits(w, λi:num. word_bit(π(i), x)))",
	}, func(a *Argument, m, w *Expr[Nat], π *Arrow[Nat, Nat], routed Fact) {
		a.Do(Unfold(DiagProgramDef))
		none := a.TermAs[Fun[Nat, Nat]]("λi:num. 0")
		a.Take(none)
		a.Take(none)
		a.Take(π)
		a.Take(a.TermAs[Fun3[Nat, Bool, Bool, Bool]]("λi:num. λu:bool. λv:bool. ⊥"))
		reads := a.Have(
			"every trace holds the input bits, so its outputs read the input bits at π",
			Statement{
				Binders: "∀x:num. ∀y:(num → bool).",
				Hypotheses: []string{
					"x < 2 ^ m",
					"diag_gates(m, 0, λi:num. 0, λi:num. 0, λi:num. λu:bool. λv:bool. ⊥, λi:num. word_bit(i, x), y)",
				},
				Conclusion: "word_of_bits(w, λi:num. y(π(i))) = word_of_bits(w, λi:num. word_bit(π(i), x))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("x")
				b.FixAs[Fun[Nat, Bool]]("y")
				assumed := b.Conjuncts(
					b.Assume(),
					"x has m bits",
					"y is a trace of the table")
				conditions := b.Conjuncts(
					b.Unfolded(assumed[1], DiagGatesDef),
					"below m the trace holds the input bits",
					"the table has no gate",
					"past the inputs the trace is false")
				agree := b.Have(
					"the two sets of output bits agree below w",
					"∀i:num. i < w ⇒ (y(π(i)) ⇔ word_bit(π(i), x))",
					BySets(conditions[0], routed))
				b.Show(
					"words agree when their bits below w do",
					By(agree, bit_set.EqByBitSetBelow, set_basic.SetMemberDef))
			}))
		a.Show(
			"the table of no gates, its outputs at π and its traces witness the program",
			ByArith(routed, reads))
	}),
})}

// MaskedWiringProgram — a table of n false gates, n > 0, computes every function whose w
// output bits read input wires π(i) at the positions of S and are 0 elsewhere: output i is
// the input wire π(i) for i in S and the first false gate otherwise.
var MaskedWiringProgram = maskedWiringProgramThm{family.Add(registry.ProofEntry{
	Name: "MaskedWiringProgram",
	Key:  "prop_a9fcbf37715ad539",
	Build: family.Theorem(Statement{
		Binders: "∀m w n:num. ∀S:set(num). ∀π:(num → num).",
		Hypotheses: []string{
			"0 < m",
			"0 < n",
			"∀i:num. i < w ∧ i ∈ S ⇒ π(i) < m",
		},
		Conclusion: "diag_program(m, w, n, λx:num. word_of_bits(w, λi:num. i ∈ S ∧ word_bit(π(i), x)))",
	}, func(a *Argument, m, w, n *Expr[Nat], S *Expr[Set[Nat]], π *Arrow[Nat, Nat], bounds Fact) {
		none, noneDef := a.LetAs[Fun[Nat, Nat]]("none", "λi:num. 0")
		off, offDef := a.LetAs[Fun3[Nat, Bool, Bool, Bool]]("off", "λi:num. λu:bool. λv:bool. ⊥")
		trace, traceDef := a.LetAs[Fun2[Nat, Nat, Bool]]("trace", "λx:num. λi:num. i < m ∧ word_bit(i, x)")
		output := a.TermAs[Fun[Nat, Nat]]("λi:num. COND(i ∈ S, π(i), m)")
		traces := a.Have(
			"the input bits followed by false gates are a trace of the table",
			"∀x:num. diag_gates(m, n, none, none, off, λi:num. word_bit(i, x), trace(x))",
			ByArith(DiagGatesDef, noneDef, offDef, traceDef))
		agree := a.Have(
			"an output in S holds input bit π(i), any other output a false gate",
			"∀x i:num. i < w ⇒ (trace(x, COND(i ∈ S, π(i), m)) ⇔ i ∈ S ∧ word_bit(π(i), x))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("x")
				b.FixAs[Nat]("i")
				below := b.Assume()
				b.Cases(b.TermAs[Bool]("i ∈ S"))
				b.When(
					"an output in S reads the input wire π(i)",
					func(c *Argument, in Fact) {
						c.Show(
							"bit π(i) of x",
							ByArith(in, below, bounds, traceDef))
					})
				b.Otherwise(
					"an output outside S reads gate m, which is false",
					func(c *Argument, out Fact) {
						c.Show(
							"false on both sides",
							ByArith(out, traceDef))
					})
			}))
		wires := a.Have(
			"every output is a wire of the table",
			"∀i:num. i < w ⇒ COND(i ∈ S, π(i), m) < m + n",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				below := b.Assume()
				b.Cases(b.TermAs[Bool]("i ∈ S"))
				b.When(
					"an input wire",
					func(c *Argument, in Fact) {
						c.Show(
							"π(i) is below m",
							ByArith(in, below, bounds))
					})
				b.Otherwise(
					"the first gate",
					func(c *Argument, out Fact) {
						c.Show(
							"m is below m + n",
							ByArith(out, bounds))
					})
			}))
		outputs := a.Have(
			"the outputs spell the masked word",
			"∀x:num. "+
				"    word_of_bits(w, λi:num. trace(x, COND(i ∈ S, π(i), m))) = "+
				"    word_of_bits(w, λi:num. i ∈ S ∧ word_bit(π(i), x))",
			By(agree, bit_set.EqByBitSetBelow, set_basic.SetMemberDef))
		wired := a.Have(
			"every gate reads wire 0, an earlier wire",
			"∀i:num. m ≤ i ∧ i < m + n ⇒ none(i) < i ∧ none(i) < i",
			ByArith(bounds, noneDef))
		a.Show(
			"the false table, its outputs and its trace give the program",
			ByArith(
				outputs,
				wires,
				traces,
				wired,
				DiagProgramOfValues.At(m, w, n, none, none, output, off, trace,
					a.TermAs[Fun[Nat, Nat]]("λx:num. word_of_bits(w, λi:num. i ∈ S ∧ word_bit(π(i), x))"))))
	}),
})}

// FieldProgram — a field of k bits at offset o of an m-bit input, read as a word of w ≥ k
// bits, has a program of any positive number of gates: the masked wiring of its bits, which
// agrees with the field bit by bit.
var FieldProgram = fieldProgramThm{family.Add(registry.ProofEntry{
	Name: "FieldProgram",
	Key:  "prop_a9ff282c7ce371bb",
	Build: family.Theorem(Statement{
		Binders: "∀m w k o n:num.",
		Hypotheses: []string{
			"0 < m",
			"0 < n",
			"k ≤ w",
			"o + k ≤ m",
		},
		Conclusion: "diag_program(m, w, n, λx:num. rem(div(x, 2 ^ o), 2 ^ k))",
	}, func(a *Argument, m, w, k, o, n *Expr[Nat], sizes Fact) {
		bits := a.Have(
			"the masked word and the field have the same bits",
			"∀x t:num. "+
				"    word_bit(t, word_of_bits(w, λi:num. i ∈ {i:num | i < k} ∧ word_bit(o + i, x))) ⇔ "+
				"    word_bit(t, rem(div(x, 2 ^ o), 2 ^ k))",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				t := b.FixAs[Nat]("t")
				masked := b.Have(
					"bit t of the masked word is bit o + t of x, below k",
					"word_bit(t, word_of_bits(w, λi:num. i ∈ {i:num | i < k} ∧ word_bit(o + i, x))) ⇔ "+
						"t < w ∧ t < k ∧ word_bit(o + t, x)",
					By(
						word_bits.BitOfBitSet.At(
							w, t, b.TermAs[Set[Nat]]("λi:num. i ∈ {i:num | i < k} ∧ word_bit(o + i, x)")),
						set_basic.SetMemberDef))
				field := b.Have(
					"bit t of the field is bit o + t of x, below k",
					"word_bit(t, rem(div(x, 2 ^ o), 2 ^ k)) ⇔ t < k ∧ word_bit(o + t, x)",
					By(
						word_bits.BitOfBitSet.At(k, t, b.TermAs[Set[Nat]]("λj:num. word_bit(o + j, x)")),
						At(WordOfBitsField, o, k, x),
						set_basic.SetMemberDef))
				inside := b.Have(
					"a bit below k is below w",
					"t < k ⇒ t < w",
					ByArith(sizes))
				b.Show(
					"both read bit o + t of x below k",
					By(masked, field, inside))
			}))
		values := a.Have(
			"the masked word is the field",
			"∀x:num. "+
				"    word_of_bits(w, λi:num. i ∈ {i:num | i < k} ∧ word_bit(o + i, x)) = rem(div(x, 2 ^ o), 2 ^ k)",
			By(bits, word_bits.BitsEqAll))
		routed := a.Have(
			"the field lies inside the input",
			"∀i:num. i < w ∧ i ∈ {i:num | i < k} ⇒ o + i < m",
			ByArith(sizes))
		a.Show(
			"the masked wiring of the field's bits",
			By(
				values,
				sizes,
				routed,
				At(
					MaskedWiringProgram,
					m,
					w,
					n,
					a.TermAs[Set[Nat]]("{i:num | i < k}"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. o + i")),
				DiagProgramAgrees))
	}),
})}

// ZeroProgram — the word 0, at any width, has a program of any positive number of gates: the
// field of no bits.
var ZeroProgram = zeroProgramThm{family.Add(registry.ProofEntry{
	Name: "ZeroProgram",
	Key:  "prop_18ed18d9cebe4598",
	Build: family.Theorem(Statement{
		Binders: "∀m w n:num.",
		Hypotheses: []string{
			"0 < m",
			"0 < n",
		},
		Conclusion: "diag_program(m, w, n, λx:num. 0)",
	}, func(a *Argument, m, w, n *Expr[Nat], sizes Fact) {
		zero := a.TermAs[Nat]("0")
		field := a.Have(
			"the field of no bits, as a word of w bits",
			"diag_program(m, w, n, λx:num. rem(div(x, 2 ^ 0), 2 ^ 0))",
			ByArith(sizes, At(FieldProgram, m, w, zero, zero, n)))
		nothing := a.Have(
			"the field of no bits is 0",
			"∀x:num. x < 2 ^ m ⇒ rem(div(x, 2 ^ 0), 2 ^ 0) = 0",
			ByArith())
		a.Show(
			"so the program computes 0",
			By(
				field,
				nothing,
				DiagProgramAgrees.At(m, w, n,
					a.TermAs[Fun[Nat, Nat]]("λx:num. rem(div(x, 2 ^ 0), 2 ^ 0)"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. 0"))))
	}),
})}

// ProgramComposition — two programs run one after the other are one program of the two gate
// counts together: the second reads, through φ, the bits of the input followed by the
// outputs of the first. The tables are laid end to end. The first keeps its numbering and
// the gates of the second follow it; wire j of the second becomes the wire ρ(j), which for
// an input j is the wire σ(φ(j)) carrying bit φ(j) of the input followed by the outputs —
// an input wire, or an output gate of the first — and for a gate j is j moved past the
// first table. A trace of the combined table, cut off after the first table, is a trace of
// the first, whose outputs spell F(x); read through ρ it is a trace of the second on the
// word it reads, and its outputs spell G of that word.
var ProgramComposition = programCompositionThm{family.Add(registry.ProofEntry{
	Name: "ProgramComposition",
	Key:  "prop_9acbf381177cca6",
	Build: family.Theorem(Statement{
		Binders: "∀m k n₁ p w n₂:num. ∀F G φ:(num → num).",
		Hypotheses: []string{
			"diag_program(m, k, n₁, F)",
			"diag_program(p, w, n₂, G)",
			"∀j:num. j < p ⇒ φ(j) < m + k",
		},
		Conclusion: "diag_program(m, " +
			"    w, " +
			"    n₁ + n₂, " +
			"    λx:num. G(word_of_bits(p, λj:num. word_bit(φ(j), x + 2 ^ m * F(x)))))",
	}, func(
		a *Argument,
		m, k, n1, p, w, n2 *Expr[Nat],
		F, G, φ *Arrow[Nat, Nat],
		first, second, routed Fact,
	) {
		_, _, _, _, firstTable := a.Unpack4As[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat], Fun3[Nat, Bool, Bool, Bool]](
			a.Unfolded(first, DiagProgramDef), "l₁", "r₁", "o₁", "g₁")
		firstParts := a.Conjuncts(
			firstTable,
			"the first table reads earlier wires",
			"the outputs of the first table are wires",
			"every trace of the first table reads F off its outputs")
		_, _, _, _, secondTable := a.Unpack4As[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat], Fun3[Nat, Bool, Bool, Bool]](
			a.Unfolded(second, DiagProgramDef), "l₂", "r₂", "o₂", "g₂")
		secondParts := a.Conjuncts(
			secondTable,
			"the second table reads earlier wires",
			"the outputs of the second table are wires",
			"every trace of the second table reads G off its outputs")
		_, σDef := a.LetAs[Fun[Nat, Nat]]("σ", "λt:num. COND(t < m, t, o₁(t - m))")
		_, ρDef := a.LetAs[Fun[Nat, Nat]]("ρ", "λj:num. COND(j < p, σ(φ(j)), m + n₁ + (j - p))")
		wireBound := a.Have(
			"bit t of the input followed by the outputs of the "+
				"first table is carried by a wire before the second table",
			"∀t:num. t < m + k ⇒ σ(t) < m + n₁",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("t")
				inRange := b.Assume()
				b.Show(
					"an input bit is its own wire, an output bit a gate of the first table",
					ByArith(inRange, σDef, firstParts[1].At(b.TermAs[Nat]("t - m"))))
			}))
		inputsBefore := a.Have(
			"the inputs of the second table are read from wires before its gates",
			"∀j:num. j < p ⇒ ρ(j) < m + n₁",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				input := b.Assume()
				b.Show(
					"input j of the second table is the wire carrying bit φ(j)",
					ByArith(input, ρDef, routed.At(j), wireBound.At(φ.Apply(j))))
			}))
		l, lDef := a.LetAs[Fun[Nat, Nat]]("l", "λi:num. COND(i < m + n₁, l₁(i), ρ(l₂(i - (m + n₁) + p)))")
		r, rDef := a.LetAs[Fun[Nat, Nat]]("r", "λi:num. COND(i < m + n₁, r₁(i), ρ(r₂(i - (m + n₁) + p)))")
		g, gDef := a.LetAs[Fun3[Nat, Bool, Bool, Bool]](
			"g", "λi:num. COND(i < m + n₁, g₁(i), g₂(i - (m + n₁) + p))")
		a.Do(Simp(Fwd(DiagProgramDef)))
		a.Take(l)
		a.Take(r)
		a.Take(a.TermAs[Fun[Nat, Nat]]("λi:num. ρ(o₂(i))"))
		a.Take(g)
		wired := a.Have(
			"every gate of the combined table reads earlier wires",
			"∀i:num. m ≤ i ∧ i < m + (n₁ + n₂) ⇒ l(i) < i ∧ r(i) < i",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				inRange := b.Assume()
				b.Show(
					"a gate of the first table reads as before, a gate of the second its own wires through ρ",
					ByArith(
						inRange,
						lDef,
						rDef,
						ρDef,
						firstParts[0].At(i),
						secondParts[0].At(b.TermAs[Nat]("i - (m + n₁) + p")),
						inputsBefore.At(b.TermAs[Nat]("l₂(i - (m + n₁) + p)")),
						inputsBefore.At(b.TermAs[Nat]("r₂(i - (m + n₁) + p)"))))
			}))
		outputs := a.Have(
			"every output of the combined table is a wire",
			"∀i:num. i < w ⇒ ρ(o₂(i)) < m + (n₁ + n₂)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				below := b.Assume()
				b.Show(
					"output i is the wire of output i of the second table",
					ByArith(below, ρDef, secondParts[1].At(i), inputsBefore.At(b.TermAs[Nat]("o₂(i)"))))
			}))
		everyTrace := a.Have(
			"every trace of the combined table reads the composite off its outputs",
			Statement{
				Binders: "∀x:num. ∀y:(num → bool).",
				Hypotheses: []string{
					"x < 2 ^ m",
					"diag_gates(m, n₁ + n₂, l, r, g, λi:num. word_bit(i, x), y)",
				},
				Conclusion: "word_of_bits(w, λi:num. y(ρ(o₂(i)))) = " +
					"G(word_of_bits(p, λj:num. word_bit(φ(j), x + 2 ^ m * F(x))))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				b.FixAs[Fun[Nat, Bool]]("y")
				assumed := b.Conjuncts(
					b.Assume(),
					"x has m bits",
					"y is a trace of the combined table")
				small := assumed[0]
				conditions := b.Conjuncts(
					b.Unfolded(assumed[1], DiagGatesDef),
					"below m the trace holds the input bits",
					"every gate holds its value on the wires it reads",
					"past the last gate the trace is false")
				inputs, gates := conditions[0], conditions[1]
				firstTrace := b.Have(
					"cut off after the first table, y is a trace of the first table",
					"diag_gates(m, n₁, l₁, r₁, g₁, λi:num. word_bit(i, x), λi:num. i < m + n₁ ∧ y(i))",
					Derive(func(c *Argument) {
						c.Do(Unfold(DiagGatesDef))
						inputBits := c.Have(
							"below m it holds the input bits",
							"∀i:num. i < m ⇒ (i < m + n₁ ∧ y(i) ⇔ word_bit(i, x))",
							c.ForEach(func(i *Expr[Nat]) Action { return ByArith(inputs.At(i)) }))
						gateValues := c.Have(
							"each gate of the first table holds its value on the wires it reads",
							Statement{
								Binders: "∀i:num.",
								Hypotheses: []string{
									"m ≤ i",
									"i < m + n₁",
								},
								Conclusion: "i < m + n₁ ∧ y(i) ⇔ g₁(i, l₁(i) < m + n₁ ∧ y(l₁(i)), r₁(i) < m + n₁ ∧ y(r₁(i)))",
							},
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								inRange := d.Assume()
								d.Show(
									"a gate of the first table is a gate of the combined one, reading the same wires",
									ByArith(inRange, lDef, rDef, gDef, gates.At(i), firstParts[0].At(i)))
							}))
						beyond := c.Have(
							"past the first table the cut trace is false",
							"∀i:num. m + n₁ ≤ i ⇒ ¬(i < m + n₁ ∧ y(i))",
							ByArith())
						c.Show(
							"the cut trace satisfies the three conditions",
							By(Normalized, inputBits, gateValues, beyond))
					}))
				outputBits := b.Have(
					"bit t of F(x) is held by output wire t of the first table",
					"∀t:num. t < k ⇒ (word_bit(t, F(x)) ⇔ y(o₁(t)))",
					Derive(func(c *Argument) {
						t := c.FixAs[Nat]("t")
						below := c.Assume()
						computed := c.Have(
							"the first table computes F(x) on the cut trace",
							"word_of_bits(k, λi:num. o₁(i) < m + n₁ ∧ y(o₁(i))) = F(x)",
							By(small, firstTrace, firstParts[2].At(x, c.TermAs[Fun[Nat, Bool]]("λi:num. i < m + n₁ ∧ y(i)"))))
						c.Do(computed.RwRev(), Simp(Fwd(word_bits.BitOfBitSet)))
						c.Show(
							"output wire t is a gate of the first table",
							BySets(below, firstParts[1].At(t)))
					}))
				wireValues := b.Have(
					"wire σ(t) holds bit t of the input followed by F(x)",
					"∀t:num. t < m + k ⇒ (y(σ(t)) ⇔ word_bit(t, x + 2 ^ m * F(x)))",
					Derive(func(c *Argument) {
						t := c.FixAs[Nat]("t")
						inRange := c.Assume()
						joined := word_bits.ConcatenationBit.At(m, x, F.Apply(x), t)
						c.Cases(c.TermAs[Bool]("t < m"))
						c.When(
							"an input bit is held by its own wire",
							func(d *Argument, low Fact) {
								d.Show(
									"bit t of x",
									ByArith(low, small, σDef, inputs.At(t), joined))
							})
						c.Otherwise(
							"an output bit is held by the output wire of the first table",
							func(d *Argument, high Fact) {
								d.Show(
									"bit t − m of F(x)",
									ByArith(high, inRange, small, σDef, outputBits.At(d.TermAs[Nat]("t - m")), joined))
							})
					}))
				word := b.TermAs[Nat]("word_of_bits(p, λj:num. word_bit(φ(j), x + 2 ^ m * F(x)))")
				read := b.TermAs[Fun[Nat, Bool]]("λj:num. j < p + n₂ ∧ y(ρ(j))")
				secondTrace := b.Have(
					"read through ρ, y is a trace of the second table on the word it reads",
					"diag_gates(p, "+
						"    n₂, "+
						"    l₂, "+
						"    r₂, "+
						"    g₂, "+
						"    λi:num. word_bit(i, word_of_bits(p, λj:num. word_bit(φ(j), x + 2 ^ m * F(x)))), "+
						"    λj:num. j < p + n₂ ∧ y(ρ(j)))",
					Derive(func(c *Argument) {
						c.Do(Unfold(DiagGatesDef))
						inputBits := c.Have(
							"its inputs hold the bits of the word the second table reads",
							Statement{
								Binders:    "∀j:num.",
								Hypotheses: []string{"j < p"},
								Conclusion: "j < p + n₂ ∧ y(ρ(j)) ⇔ " +
									"word_bit(j, word_of_bits(p, λq:num. word_bit(φ(q), x + 2 ^ m * F(x))))",
							},
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								input := d.Assume()
								d.Do(Simp(Fwd(word_bits.BitOfBitSet), Fwd(set_basic.SetMemberDef)))
								d.Show(
									"input j is wire σ(φ(j))",
									ByArith(input, ρDef, routed.At(j), wireValues.At(φ.Apply(j))))
							}))
						gateValues := c.Have(
							"each gate of the second table holds its value on the wires it reads through ρ",
							Statement{
								Binders: "∀j:num.",
								Hypotheses: []string{
									"p ≤ j",
									"j < p + n₂",
								},
								Conclusion: "j < p + n₂ ∧ y(ρ(j)) ⇔ " +
									"g₂(j, l₂(j) < p + n₂ ∧ y(ρ(l₂(j))), r₂(j) < p + n₂ ∧ y(ρ(r₂(j))))",
							},
							Derive(func(d *Argument) {
								j := d.FixAs[Nat]("j")
								inRange := d.Assume()
								d.Show(
									"gate j of the second table is gate m + n₁ + (j − p) of the combined one",
									ByArith(
										inRange,
										ρDef,
										lDef,
										rDef,
										gDef,
										gates.At(d.TermAs[Nat]("m + n₁ + (j - p)")),
										secondParts[0].At(j),
										inputsBefore.At(d.TermAs[Nat]("l₂(j)")),
										inputsBefore.At(d.TermAs[Nat]("r₂(j)"))))
							}))
						beyond := c.Have(
							"past the second table the read trace is false",
							"∀j:num. p + n₂ ≤ j ⇒ ¬(j < p + n₂ ∧ y(ρ(j)))",
							ByArith())
						c.Show(
							"the read trace satisfies the three conditions",
							By(Normalized, inputBits, gateValues, beyond))
					}))
				computed := b.Have(
					"the second table computes G of the word it reads on the read trace",
					"word_of_bits(w, λi:num. o₂(i) < p + n₂ ∧ y(ρ(o₂(i)))) = "+
						"G(word_of_bits(p, λj:num. word_bit(φ(j), x + 2 ^ m * F(x))))",
					By(
						secondTrace,
						secondParts[2].At(word, read),
						word_bits.WordOfBitsBound.At(p, b.TermAs[Set[Nat]]("λj:num. word_bit(φ(j), x + 2 ^ m * F(x))"))))
				agree := b.Have(
					"the outputs of the second table are the outputs of the combined one",
					"∀i:num. i < w ⇒ (y(ρ(o₂(i))) ⇔ o₂(i) < p + n₂ ∧ y(ρ(o₂(i))))",
					BySets(secondParts[1]))
				b.Show(
					"so the combined outputs read G of that word",
					By(agree, computed, bit_set.EqByBitSetBelow, set_basic.SetMemberDef))
			}))
		a.Show(
			"the combined table, its outputs and its traces witness the program",
			By(wired, outputs, everyTrace))
	}),
})}

// RewiredProgram — a program reads its inputs through any wiring φ into m input bits at no
// cost: it is the composite of the table with no gates and no outputs and the program,
// reading through φ.
var RewiredProgram = rewiredProgramThm{family.Add(registry.ProofEntry{
	Name: "RewiredProgram",
	Key:  "prop_107279a1ae0512a",
	Build: family.Theorem(Statement{
		Binders: "∀p w n m:num. ∀G φ:(num → num).",
		Hypotheses: []string{
			"diag_program(p, w, n, G)",
			"∀j:num. j < p ⇒ φ(j) < m",
		},
		Conclusion: "diag_program(m, w, n, λx:num. G(word_of_bits(p, λj:num. word_bit(φ(j), x))))",
	}, func(a *Argument, p, w, n, m *Expr[Nat], G, φ *Arrow[Nat, Nat], program, routed Fact) {
		zero := a.TermAs[Nat]("0")
		empty := a.Have(
			"the wiring of no outputs computes 0",
			"diag_program(m, 0, 0, λx:num. 0)",
			ByArith(a.Simplified(
				WiringProgram.At(m, zero, a.TermAs[Fun[Nat, Nat]]("λi:num. 0")),
				Fwd(machine_word.WordOfBitsDef))))
		routedPast := a.Have(
			"φ reads the input followed by no outputs",
			"∀j:num. j < p ⇒ φ(j) < m + 0",
			ByArith(routed))
		composed := a.Simplified(
			GroupPremises(
				empty,
				program,
				routedPast,
				ProgramComposition.At(m, zero, zero, p, w, n, a.TermAs[Fun[Nat, Nat]]("λx:num. 0"), G, φ)),
			Fwd(nat_arith.MulZero),
			Fwd(nat_arith.AddZero),
			Fwd(nat_arith.AddLeftZeroClause))
		a.Show(
			"the composite reads the input itself through φ",
			By(composed))
	}),
})}

// SequentialProgram — a program of k outputs followed by a program on k inputs is a program
// of the two gate counts together for the composite function: ProgramComposition with the
// second program reading the outputs of the first, which spell F(x) past the input.
var SequentialProgram = sequentialProgramThm{family.Add(registry.ProofEntry{
	Name: "SequentialProgram",
	Key:  "prop_f06fb1b4a470a2af",
	Build: family.Theorem(Statement{
		Binders: "∀m k n₁ w n₂:num. ∀F G:(num → num).",
		Hypotheses: []string{
			"diag_program(m, k, n₁, F)",
			"diag_program(k, w, n₂, G)",
		},
		Conclusion: "diag_program(m, w, n₁ + n₂, λx:num. G(F(x)))",
	}, func(a *Argument, m, k, n1, w, n2 *Expr[Nat], F, G *Arrow[Nat, Nat], first, second Fact) {
		routed := a.Have(
			"the second program reads the outputs of the first",
			"∀j:num. j < k ⇒ m + j < m + k",
			ByArith())
		composite := a.Have(
			"G run after F, reading its outputs",
			"diag_program(m, "+
				"    w, "+
				"    n₁ + n₂, "+
				"    λx:num. G(word_of_bits(k, λj:num. word_bit(m + j, x + 2 ^ m * F(x)))))",
			By(
				first,
				second,
				routed,
				ProgramComposition.At(m, k, n1, k, w, n2, F, G, a.TermAs[Fun[Nat, Nat]]("λj:num. m + j"))))
		reads := a.Have(
			"the outputs of F, read past an m-bit input, are F(x)",
			"∀x:num. x < 2 ^ m ⇒ word_of_bits(k, λj:num. word_bit(m + j, x + 2 ^ m * F(x))) = F(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				small := b.Assume()
				joined := b.TermAs[Nat]("x + 2 ^ m * F(x)")
				b.Show(
					"the field of x + 2^m·F(x) at m is F(x), a word of k bits",
					By(
						small,
						first,
						At(StackedWordParts, m, x, F.Apply(x)),
						At(WordOfBitsField, m, k, joined),
						DiagProgramBound.At(m, k, n1, F, x),
						machine_word.ValModRefl.At(k, F.Apply(x))))
			}))
		agree := a.Have(
			"so the composite is G after F",
			"∀x:num. x < 2 ^ m ⇒ G(word_of_bits(k, λj:num. word_bit(m + j, x + 2 ^ m * F(x)))) = G(F(x))",
			By(reads))
		a.Show(
			"the composite program computes G after F",
			By(
				agree,
				composite,
				DiagProgramAgrees.At(
					m,
					w,
					a.TermAs[Nat]("n₁ + n₂"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. G(word_of_bits(k, λj:num. word_bit(m + j, x + 2 ^ m * F(x))))"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. G(F(x))"))))
	}),
})}

// DiagProgramBound — the value of a program on an input of its width is a word of its output
// width: the table has a trace on the input (DiagGatesUniqueTrace), and the outputs of that
// trace spell the value.
var DiagProgramBound = diagProgramBoundThm{family.Add(registry.ProofEntry{
	Name: "DiagProgramBound",
	Key:  "prop_3a5260913791a544",
	Build: family.Theorem(Statement{
		Binders: "∀m w n:num. ∀f:(num → num). ∀x:num.",
		Hypotheses: []string{
			"diag_program(m, w, n, f)",
			"x < 2 ^ m",
		},
		Conclusion: "f(x) < 2 ^ w",
	}, func(
		a *Argument,
		m, w, n *Expr[Nat],
		f *Arrow[Nat, Nat],
		program Fact,
		x *Expr[Nat],
		small Fact,
	) {
		l, r, _, g, table := a.Unpack4As[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat], Fun3[Nat, Bool, Bool, Bool]](
			a.Unfolded(program, DiagProgramDef))
		parts := a.Conjuncts(
			table,
			"the table reads earlier wires",
			"the outputs are wires",
			"every trace reads f off the outputs")
		y, trace := a.ObtainAs[Fun[Nat, Bool]](
			"the table has a trace on x",
			"∃y:(num → bool). diag_gates(m, n, l, r, g, λi:num. word_bit(i, x), y)",
			By(parts[0], DiagGatesUniqueTrace.At(m, n, l, r, g, a.TermAs[Set[Nat]]("λi:num. word_bit(i, x)"))))
		a.Show(
			"its outputs spell f(x), a word of w bits",
			By(
				small,
				trace,
				parts[2].At(x, y),
				word_bits.WordOfBitsBound.At(w, a.TermAs[Set[Nat]]("λi:num. y(o(i))"))))
	}),
})}

// BinaryProgram — a program H on the w₁ + w₂ bits of two values F(x) and G(x), each
// computed by a program on the same input, gives a program of the three gate counts
// together for H(F(x) + 2^w₁·G(x)). F runs first; G runs after it, reading the input alone
// (hi); and H runs last, reading the w₁ + w₂ wires past the input that hold F(x) and G(x).
var BinaryProgram = binaryProgramThm{family.Add(registry.ProofEntry{
	Name: "BinaryProgram",
	Key:  "prop_5331b3a58e0a16bb",
	Build: family.Theorem(Statement{
		Binders: "∀m w₁ n₁ w₂ n₂ w n₃:num. ∀F G H:(num → num).",
		Hypotheses: []string{
			"diag_program(m, w₁, n₁, F)",
			"diag_program(m, w₂, n₂, G)",
			"diag_program(w₁ + w₂, w, n₃, H)",
		},
		Conclusion: "diag_program(m, w, n₁ + n₂ + n₃, λx:num. H(F(x) + 2 ^ w₁ * G(x)))",
	}, func(
		a *Argument,
		m, w1, n1, w2, n2, w, n3 *Expr[Nat],
		F, G, H *Arrow[Nat, Nat],
		first, second, third Fact,
	) {
		widened := a.TermAs[Nat]("m + w₁")
		identity := a.TermAs[Fun[Nat, Nat]]("λj:num. j")
		hi, hiDef := a.LetAs[Fun[Nat, Nat]]("hi", "λy:num. G(word_of_bits(m, λj:num. word_bit(j, y)))")
		upper := a.Have(
			"G run on the first m bits of an input followed by w₁ more",
			"diag_program(m + w₁, w₂, n₂, hi)",
			ByArith(second, hiDef, RewiredProgram.At(m, w2, n2, widened, G, identity)))
		inner, innerDef := a.LetAs[Fun[Nat, Nat]](
			"inner", "λz:num. H(word_of_bits(w₁ + w₂, λj:num. word_bit(m + j, z + 2 ^ (m + w₁) * hi(z))))")
		routed := a.Have(
			"H reads the w₁ + w₂ wires past the input",
			"∀j:num. j < w₁ + w₂ ⇒ m + j < m + w₁ + w₂",
			ByArith())
		after := a.Have(
			"H run after G",
			"diag_program(m + w₁, w, n₂ + n₃, inner)",
			By(
				routed,
				hiDef,
				innerDef,
				third,
				upper,
				ProgramComposition.At(widened, w2, n2, a.TermAs[Nat]("w₁ + w₂"), w, n3, hi, H,
					a.TermAs[Fun[Nat, Nat]]("λj:num. m + j"))))
		outer := a.Have(
			"G and H run after F",
			"diag_program(m, "+
				"    w, "+
				"    n₁ + n₂ + n₃, "+
				"    λx:num. inner(word_of_bits(m + w₁, λj:num. word_bit(j, x + 2 ^ m * F(x)))))",
			ByArith(
				first,
				after,
				ProgramComposition.At(m, w1, n1, widened, w, a.TermAs[Nat]("n₂ + n₃"), F, inner, identity)))
		values := a.Have(
			"on an m-bit input the composite is H of F(x) with G(x) stacked above it",
			Statement{
				Binders:    "∀x:num.",
				Hypotheses: []string{"x < 2 ^ m"},
				Conclusion: "inner(word_of_bits(m + w₁, λj:num. word_bit(j, x + 2 ^ m * F(x)))) = " +
					"H(F(x) + 2 ^ w₁ * G(x))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				small := b.Assume()
				joined := b.TermAs[Nat]("x + 2 ^ m * F(x)")
				stacked := b.TermAs[Nat]("F(x) + 2 ^ w₁ * G(x)")
				words := b.Have(
					"F(x) and G(x) are words of w₁ and w₂ bits",
					"F(x) < 2 ^ w₁ ∧ G(x) < 2 ^ w₂",
					By(
						small,
						first,
						second,
						DiagProgramBound.At(m, w1, n1, F, x),
						DiagProgramBound.At(m, w2, n2, G, x)))
				z := b.Have(
					"the m + w₁ bits read by the composite are x with F(x) above it",
					"word_of_bits(m + w₁, λj:num. word_bit(j, x + 2 ^ m * F(x))) = x + 2 ^ m * F(x)",
					By(
						small,
						words,
						At(WordOfLowBits, widened, joined),
						At(StackedWordBound, m, w1, x, F.Apply(x)),
						nat_div_mod.ModLessThan.At(joined, b.TermAs[Nat]("2 ^ (m + w₁)"))))
				reads := b.Have(
					"hi reads x off the first m bits and computes G(x)",
					"hi(x + 2 ^ m * F(x)) = G(x)",
					By(small, hiDef, At(WordOfLowBits, m, joined), At(StackedWordParts, m, x, F.Apply(x))))
				regrouped := b.Have(
					"G(x) above x and F(x) is F(x) and G(x) above x",
					"x + 2 ^ m * F(x) + 2 ^ (m + w₁) * G(x) = x + 2 ^ m * (F(x) + 2 ^ w₁ * G(x))",
					Simp(Fwd(nat_arith.PowAdd)),
					ByArith())
				fields := b.Have(
					"the w₁ + w₂ bits past x are F(x) with G(x) above it",
					"word_of_bits(w₁ + w₂, λj:num. word_bit(m + j, x + 2 ^ m * F(x) + 2 ^ (m + w₁) * G(x))) = "+
						"F(x) + 2 ^ w₁ * G(x)",
					ByArith(
						small,
						regrouped,
						words,
						At(
							WordOfBitsField,
							m,
							b.TermAs[Nat]("w₁ + w₂"),
							b.TermAs[Nat]("x + 2 ^ m * F(x) + 2 ^ (m + w₁) * G(x)")),
						At(StackedWordParts, m, x, stacked),
						At(StackedWordBound, w1, w2, F.Apply(x), G.Apply(x)),
						nat_div_mod.ModLessThan.At(stacked, b.TermAs[Nat]("2 ^ (w₁ + w₂)"))))
				b.Show(
					"H reads F(x) and G(x)",
					By(innerDef, z, reads, fields))
			}))
		a.Show(
			"the composite computes H(F(x) + 2^w₁·G(x))",
			By(
				values,
				outer,
				DiagProgramAgrees.At(
					m,
					w,
					a.TermAs[Nat]("n₁ + n₂ + n₃"),
					a.TermAs[Fun[Nat, Nat]](
						"λx:num. inner(word_of_bits(m + w₁, λj:num. word_bit(j, x + 2 ^ m * F(x))))"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. H(F(x) + 2 ^ w₁ * G(x))"))))
	}),
})}

// WordPairProgram — a program h of two stacked words of D bits, run on the words U(x) and
// V(x) that two programs compute on the same input, computes h(U(x), V(x)) at the three gate
// counts together: BinaryProgram stacks V(x) above U(x), and h reads the two back, U(x) being
// a word of D bits.
var WordPairProgram = wordPairProgramThm{family.Add(registry.ProofEntry{
	Name: "WordPairProgram",
	Key:  "prop_b02a4da8cc04a0f3",
	Build: family.Theorem(Statement{
		Binders: "∀m D n₁ n₂ w n₃:num. ∀U V:(num → num). ∀h:(num → num → num).",
		Hypotheses: []string{
			"diag_program(m, D, n₁, U)",
			"diag_program(m, D, n₂, V)",
			"diag_program(2 * D, w, n₃, λy:num. h(rem(y, 2 ^ D), div(y, 2 ^ D)))",
		},
		Conclusion: "diag_program(m, w, n₁ + n₂ + n₃, λx:num. h(U(x), V(x)))",
	}, func(
		a *Argument,
		m, D, n1, n2, w, n3 *Expr[Nat],
		U, V *Arrow[Nat, Nat],
		h *Arrow2[Nat, Nat, Nat],
		left, right, gate Fact,
	) {
		stacked := a.Have(
			"h run on V(x) stacked above U(x)",
			"diag_program(m, "+
				"    w, "+
				"    n₁ + n₂ + n₃, "+
				"    λx:num. h(rem(U(x) + 2 ^ D * V(x), 2 ^ D), div(U(x) + 2 ^ D * V(x), 2 ^ D)))",
			ByArith(
				left,
				right,
				gate,
				At(BinaryProgram, m, D, n1, D, n2, w, n3, U, V,
					a.TermAs[Fun[Nat, Nat]]("λy:num. h(rem(y, 2 ^ D), div(y, 2 ^ D))"))))
		readBack := a.Have(
			"h reads U(x) and V(x) back",
			Statement{
				Binders:    "∀x:num.",
				Hypotheses: []string{"x < 2 ^ m"},
				Conclusion: "h(rem(U(x) + 2 ^ D * V(x), 2 ^ D), div(U(x) + 2 ^ D * V(x), 2 ^ D)) = h(U(x), V(x))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				small := b.Assume()
				b.Show(
					"U(x) is a word of D bits below V(x)",
					By(
						small,
						left,
						DiagProgramBound.At(m, D, n1, U, x),
						At(StackedWordParts, D, U.Apply(x), V.Apply(x))))
			}))
		a.Show(
			"so the program computes h(U(x), V(x))",
			By(
				readBack,
				stacked,
				DiagProgramAgrees.At(
					m,
					w,
					a.TermAs[Nat]("n₁ + n₂ + n₃"),
					a.TermAs[Fun[Nat, Nat]](
						"λx:num. h(rem(U(x) + 2 ^ D * V(x), 2 ^ D), div(U(x) + 2 ^ D * V(x), 2 ^ D))"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. h(U(x), V(x))"))))
	}),
})}

// ConditionalProgram — choosing by input bit e between the values of two programs on the same
// input has a program of their gate counts and one selection: G runs after F, reading the
// input alone, and a SelectionProgram reads G(x), F(x) and bit e off the wires, taking G(x)
// when the bit is set. Both values are words of w bits (DiagProgramBound), so the selection
// returns them whole.
var ConditionalProgram = conditionalProgramThm{family.Add(registry.ProofEntry{
	Name: "ConditionalProgram",
	Key:  "prop_6e4433a8ad3f7eb9",
	Build: family.Theorem(Statement{
		Binders: "∀m w n₁ n₂ e:num. ∀F G:(num → num).",
		Hypotheses: []string{
			"0 < w",
			"e < m",
			"diag_program(m, w, n₁, F)",
			"diag_program(m, w, n₂, G)",
		},
		Conclusion: "diag_program(m, w, n₁ + n₂ + 256 * (w + 1), λx:num. COND(word_bit(e, x), G(x), F(x)))",
	}, func(
		a *Argument,
		m, w, n1, n2, e *Expr[Nat],
		F, G *Arrow[Nat, Nat],
		wide, inside, first, second Fact,
	) {
		n := a.TermAs[Nat]("256 * (w + 1)")
		widened := a.TermAs[Nat]("m + w")
		identity := a.TermAs[Fun[Nat, Nat]]("λj:num. j")
		hi, hiDef := a.LetAs[Fun[Nat, Nat]]("hi", "λy:num. G(word_of_bits(m, λj:num. word_bit(j, y)))")
		upper := a.Have(
			"G run on the first m bits of an input followed by w more",
			"diag_program(m + w, w, n₂, hi)",
			ByArith(second, hiDef, RewiredProgram.At(m, w, n2, widened, G, identity)))
		pick, pickDef := a.LetAs[Fun[Nat, Nat]](
			"pick", "λu:num. COND(word_bit(2 * w, u), rem(u, 2 ^ w), rem(div(u, 2 ^ w), 2 ^ w))")
		choice := a.Have(
			"a choice between two w-bit words by one more bit",
			"diag_program(2 * w + 1, w, 256 * (w + 1), pick)",
			By(wide, pickDef, SelectionProgram.At(w)))
		route, routeDef := a.LetAs[Fun[Nat, Nat]](
			"route", "λj:num. COND(j < w, m + w + j, COND(j < 2 * w, m + (j - w), e))")
		routed := a.Have(
			"the choice reads G(x), F(x) and input bit e",
			"∀j:num. j < 2 * w + 1 ⇒ route(j) < m + w + w",
			ByArith(inside, routeDef))
		inner := a.Have(
			"the choice run after G",
			"diag_program(m + w, "+
				"    w, "+
				"    n₂ + 256 * (w + 1), "+
				"    λz:num. pick(word_of_bits(2 * w + 1, λj:num. word_bit(route(j), z + 2 ^ (m + w) * hi(z)))))",
			By(
				upper,
				choice,
				routed,
				ProgramComposition.At(widened, w, n2, a.TermAs[Nat]("2 * w + 1"), w, n, hi, pick, route)))
		chosen, chosenDef := a.LetAs[Fun[Nat, Nat]](
			"chosen",
			"λz:num. pick(word_of_bits(2 * w + 1, λj:num. word_bit(route(j), z + 2 ^ (m + w) * hi(z))))")
		outer := a.Have(
			"G and the choice run after F",
			"diag_program(m, "+
				"    w, "+
				"    n₁ + (n₂ + 256 * (w + 1)), "+
				"    λx:num. chosen(word_of_bits(m + w, λj:num. word_bit(j, x + 2 ^ m * F(x)))))",
			By(
				first,
				inner,
				ProgramComposition.At(
					m,
					w,
					n1,
					widened,
					w,
					a.TermAs[Nat]("n₂ + 256 * (w + 1)"),
					F,
					chosen,
					identity)))
		values := a.Have(
			"on an m-bit input the composite takes G(x) when bit e is set and F(x) otherwise",
			Statement{
				Binders:    "∀x:num.",
				Hypotheses: []string{"x < 2 ^ m"},
				Conclusion: "chosen(word_of_bits(m + w, λj:num. word_bit(j, x + 2 ^ m * F(x)))) = " +
					"COND(word_bit(e, x), G(x), F(x))",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				small := b.Assume()
				joined := b.TermAs[Nat]("x + 2 ^ m * F(x)")
				z, zDef := b.LetAs[Nat]("z", "word_of_bits(m + w, λj:num. word_bit(j, x + 2 ^ m * F(x)))")
				zLow := b.Have(
					"below m, z holds the bits of x",
					"∀j:num. j < m ⇒ (word_bit(j, z) ⇔ word_bit(j, x))",
					Derive(func(c *Argument) {
						j := c.FixAs[Nat]("j")
						below := c.Assume()
						c.Show(
							"bit j of x followed by F(x)",
							ByArith(
								below,
								small,
								zDef,
								WiredWordBit.At(widened, identity, joined, j),
								word_bits.ConcatenationBit.At(m, x, F.Apply(x), j)))
					}))
				zHigh := b.Have(
					"past m, z holds the bits of F(x)",
					"∀t:num. t < w ⇒ (word_bit(m + t, z) ⇔ word_bit(t, F(x)))",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("t")
						below := c.Assume()
						position := c.TermAs[Nat]("m + t")
						c.Show(
							"bit t of F(x)",
							ByArith(
								below,
								small,
								zDef,
								WiredWordBit.At(widened, identity, joined, position),
								word_bits.ConcatenationBit.At(m, x, F.Apply(x), position)))
					}))
				zSmall := b.Have(
					"z has m + w bits",
					"z < 2 ^ (m + w)",
					By(
						Normalized,
						zDef,
						word_bits.WordOfBitsBound.At(widened, b.TermAs[Set[Nat]]("λj:num. word_bit(j, x + 2 ^ m * F(x))"))))
				reads := b.Have(
					"G reads x off the first m bits of z: x is the word of those bits",
					"hi(z) = G(x)",
					By(
						hiDef,
						small,
						zLow,
						bit_set.WordByBits.At(m, x, b.TermAs[Set[Nat]]("λj:num. word_bit(j, z)")),
						set_basic.SetMemberDef))
				u, uDef := b.LetAs[Nat](
					"u", "word_of_bits(2 * w + 1, λj:num. word_bit(route(j), z + 2 ^ (m + w) * hi(z)))")
				stacked := b.TermAs[Nat]("z + 2 ^ (m + w) * hi(z)")
				hiValue := b.TermAs[Nat]("hi(z)")
				readWidth := b.TermAs[Nat]("2 * w + 1")
				top := b.Have(
					"bit 2w of u is bit e of x",
					"word_bit(2 * w, u) ⇔ word_bit(e, x)",
					ByArith(
						inside,
						zSmall,
						uDef,
						routeDef,
						zLow.At(e),
						WiredWordBit.At(readWidth, route, stacked, b.TermAs[Nat]("2 * w")),
						word_bits.ConcatenationBit.At(widened, z, hiValue, e)))
				picked := b.Have(
					"the choice takes the low word of u when bit e is set, its high word otherwise",
					"chosen(z) = COND(word_bit(e, x), rem(u, 2 ^ w), rem(div(u, 2 ^ w), 2 ^ w))",
					By(chosenDef, uDef, pickDef, top))
				b.Cases(b.TermAs[Bool]("word_bit(e, x)"))
				b.When(
					"a set bit e takes the low word of u, which is G(x)",
					func(c *Argument, set Fact) {
						agree := c.Have(
							"the low word of u and G(x) agree below w",
							"∀t:num. t < w ⇒ (word_bit(t, rem(u, 2 ^ w)) ⇔ word_bit(t, G(x)))",
							Derive(func(d *Argument) {
								t := d.FixAs[Nat]("t")
								below := d.Assume()
								d.Show(
									"route(t) reads bit t of G(x), past z",
									ByArith(
										below,
										zSmall,
										uDef,
										routeDef,
										reads,
										word_bits.LowWordBit.At(w, u, t),
										WiredWordBit.At(readWidth, route, stacked, t),
										word_bits.ConcatenationBit.At(widened, z, hiValue, d.TermAs[Nat]("route(t)"))))
							}))
						c.Show(
							"both are w-bit words",
							By(
								set,
								picked,
								agree,
								nat_div_mod.ModPowTwoLess.At(w, u),
								DiagProgramBound.At(m, w, n2, G, x),
								second,
								small,
								word_bits.BitsEqBounded.At(w, c.TermAs[Nat]("rem(u, 2 ^ w)"), G.Apply(x))))
					})
				b.Otherwise(
					"a clear bit e takes the high word of u, which is F(x)",
					func(c *Argument, clear Fact) {
						agree := c.Have(
							"the high word of u and F(x) agree below w",
							"∀t:num. t < w ⇒ (word_bit(t, rem(div(u, 2 ^ w), 2 ^ w)) ⇔ word_bit(t, F(x)))",
							Derive(func(d *Argument) {
								t := d.FixAs[Nat]("t")
								below := d.Assume()
								d.Show(
									"route(w + t) reads bit m + t of z, bit t of F(x)",
									ByArith(
										below,
										zSmall,
										uDef,
										routeDef,
										zHigh.At(t),
										word_bits.LowWordBit.At(w, d.TermAs[Nat]("div(u, 2 ^ w)"), t),
										word_bits.HighWordBit.At(w, u, t),
										WiredWordBit.At(readWidth, route, stacked, d.TermAs[Nat]("w + t")),
										word_bits.ConcatenationBit.At(widened, z, hiValue, d.TermAs[Nat]("route(w + t)"))))
							}))
						c.Show(
							"both are w-bit words",
							By(
								clear,
								picked,
								agree,
								nat_div_mod.ModPowTwoLess.At(w, c.TermAs[Nat]("div(u, 2 ^ w)")),
								DiagProgramBound.At(m, w, n1, F, x),
								first,
								small,
								word_bits.BitsEqBounded.At(w, c.TermAs[Nat]("rem(div(u, 2 ^ w), 2 ^ w)"), F.Apply(x))))
					})
			}))
		a.Show(
			"the composite is the choice between G(x) and F(x) by bit e",
			ByArith(
				outer,
				values,
				DiagProgramAgrees.At(
					m,
					w,
					a.TermAs[Nat]("n₁ + (n₂ + 256 * (w + 1))"),
					a.TermAs[Fun[Nat, Nat]](
						"λx:num. chosen(word_of_bits(m + w, λj:num. word_bit(j, x + 2 ^ m * F(x))))"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. COND(word_bit(e, x), G(x), F(x))"))))
	}),
})}

// InputBitProgram — a single input bit, as a w-bit word, has a diagonal program of any
// positive number of gates: the masked wiring of input e onto output 0 alone.
var InputBitProgram = inputBitProgramThm{family.Add(registry.ProofEntry{
	Name: "InputBitProgram",
	Key:  "prop_76c7b17a36a98c46",
	Build: family.Theorem(Statement{
		Binders: "∀m w n e:num.",
		Hypotheses: []string{
			"e < m",
			"0 < w",
			"0 < n",
		},
		Conclusion: "diag_program(m, w, n, λx:num. bit_value(word_bit(e, x)))",
	}, func(a *Argument, m, w, n, e *Expr[Nat], bounds Fact) {
		wired := a.Have(
			"input e wired onto output 0, the other outputs false",
			"diag_program(m, w, n, λx:num. word_of_bits(w, λi:num. i ∈ {k:num | k = 0} ∧ word_bit(e, x)))",
			ByArith(
				bounds,
				At(
					MaskedWiringProgram,
					m,
					w,
					n,
					a.TermAs[Set[Nat]]("{k:num | k = 0}"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. e"))))
		value := a.Have(
			"a word whose only bit is bit 0 is that bit",
			Statement{
				Binders:    "∀x:num.",
				Hypotheses: []string{"x < 2 ^ m"},
				Conclusion: "word_of_bits(w, λi:num. i ∈ {k:num | k = 0} ∧ word_bit(e, x)) = " +
					"bit_value(word_bit(e, x))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("x")
				b.Assume()
				b.Show(
					"the word of {k | k = 0 ∧ bit e of x}",
					By(
						bounds,
						bit_set.EqByBitSetBelow.At(
							w,
							b.TermAs[Set[Nat]]("λi:num. i ∈ {k:num | k = 0} ∧ word_bit(e, x)"),
							b.TermAs[Set[Nat]]("{k:num | k = 0 ∧ word_bit(e, x)}")),
						bit_set.WordOfLowBit.At(w, b.TermAs[Bool]("word_bit(e, x)")),
						set_basic.SetMemberDef))
			}))
		a.Show(
			"so the wiring computes the bit",
			By(
				wired,
				value,
				DiagProgramAgrees.At(
					m,
					w,
					n,
					a.TermAs[Fun[Nat, Nat]]("λx:num. word_of_bits(w, λi:num. i ∈ {k:num | k = 0} ∧ word_bit(e, x))"),
					a.TermAs[Fun[Nat, Nat]]("λx:num. bit_value(word_bit(e, x))"))))
	}),
})}

// GatePadding — a program of n gates is a program of any larger number of gates: it is
// followed by the field of all its outputs, read by p − n gates.
var GatePadding = gatePaddingThm{family.Add(registry.ProofEntry{
	Name: "GatePadding",
	Key:  "prop_44128557d7ab740f",
	Build: family.Theorem(Statement{
		Binders: "∀m w n p:num. ∀f:(num → num).",
		Hypotheses: []string{
			"0 < w",
			"diag_program(m, w, n, f)",
			"n ≤ p",
		},
		Conclusion: "diag_program(m, w, p, f)",
	}, func(a *Argument, m, w, n, p *Expr[Nat], f *Arrow[Nat, Nat], wide, program, fewer Fact) {
		zero := a.TermAs[Nat]("0")
		a.Cases(a.TermAs[Bool]("n = p"))
		a.When(
			"no gates to add",
			func(b *Argument, same Fact) {
				b.Show(
					"the program itself",
					By(Normalized, same, program))
			})
		a.Otherwise(
			"p − n gates more",
			func(b *Argument, more Fact) {
				extra := b.TermAs[Nat]("p - n")
				low, lowDef := b.LetAs[Fun[Nat, Nat]]("low", "λy:num. rem(div(y, 2 ^ 0), 2 ^ w)")
				copied := b.Have(
					"the field of all w outputs, read by p − n gates",
					"diag_program(w, w, p - n, low)",
					ByArith(wide, more, fewer, lowDef, At(FieldProgram, w, w, w, zero, extra)))
				padded := b.Have(
					"the program followed by its low w bits",
					"diag_program(m, w, p, λx:num. low(f(x)))",
					ByArith(program, copied, fewer, At(SequentialProgram, m, w, n, w, extra, f, low)))
				agree := b.Have(
					"the low w bits of a word of w bits are the word",
					"∀x:num. x < 2 ^ m ⇒ low(f(x)) = f(x)",
					Derive(func(c *Argument) {
						x := c.FixAs[Nat]("x")
						small := c.Assume()
						c.Show(
							"f(x) is below 2^w",
							ByArith(
								small,
								program,
								lowDef,
								DiagProgramBound.At(m, w, n, f, x),
								nat_div_mod.DivOne.At(f.Apply(x)),
								nat_div_mod.ModLessThan.At(f.Apply(x), c.TermAs[Nat]("2 ^ w"))))
					}))
				b.Show(
					"the padded program computes f",
					By(agree, padded, DiagProgramAgrees.At(m, w, p, b.TermAs[Fun[Nat, Nat]]("λx:num. low(f(x))"), f)))
			})
	}),
})}
