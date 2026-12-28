package fast_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/quantile_separator"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/words/gate_program"
	"github.com/euc-ai/xugo/library/registry"
)

// PortTestInputFields — the test input of a vertex is its fields stacked: the
// name in the lowest d bits, then the label, then for each port i, from bit
// 2d + (2d + 2)i, the reverse port in 2 bits, the name and the label behind it
// in d bits each; the whole fits in 10d + 8 bits. The four port blocks B(i),
// each below 2^(2d + 2), pack into one word S (PackedFields), the input is
// a + 2^d·(x + 2^d·S), and each field is read off that stack by StackedWordParts,
// a field inside a block by NestedField.
var PortTestInputFields = portTestInputFieldsThm{family.Add(registry.ProofEntry{
	Name: "PortTestInputFields",
	Key:  "prop_f5cb1551e024ade1",
	Reading: "A test input below 2^(10d + 8) reads back the vertex's name and label and, at each " +
		"of the four ports, the reverse port, the name and the label behind it, each at its offset.",
	Build: family.Theorem(Statement{
		Binders: "∀d a x:num. ∀P N Z:(num → num).",
		Hypotheses: []string{
			"a < 2 ^ d",
			"x < 2 ^ d",
			"∀i:num. i < 4 ⇒ P(i) < 4 ∧ N(i) < 2 ^ d ∧ Z(i) < 2 ^ d",
		},
		Conclusion: "«X» < 2 ^ (10 * d + 8) ∧ " +
			"rem(«X», 2 ^ d) = a ∧ " +
			"rem(div(«X», 2 ^ d), 2 ^ d) = x ∧ " +
			"(∀i:num. " +
			"    i < 4 ⇒ " +
			"    rem(div(«X», 2 ^ (2 * d + (2 * d + 2) * i)), 4) = P(i) ∧ " +
			"    rem(div(«X», 2 ^ (2 * d + (2 * d + 2) * i + 2)), 2 ^ d) = N(i) ∧ " +
			"    rem(div(«X», 2 ^ (2 * d + (2 * d + 2) * i + 2 + d)), 2 ^ d) = Z(i))",
		Abbrev: Abbrev{
			{Name: "X", Text: "port_test_input(d, a, x, P, N, Z)"},
		},
	}, func(arg *Argument, d, a, x *Expr[Nat], P, N, Z *Arrow[Nat, Nat], name, label, ports Fact) {
		two := arg.TermAs[Nat]("2")
		four := arg.TermAs[Nat]("4")
		input := arg.TermAs[Nat]("«X»")
		B, block := arg.LetAs[Fun[Nat, Nat]]("B", "λi:num. P(i) + 4 * (N(i) + 2 ^ d * Z(i))")
		blocks := arg.Have(
			"each port block fits in 2d + 2 bits: the reverse port in 2, the name and the label above it",
			"∀i:num. i < 4 ⇒ B(i) < 2 ^ (2 * d + 2)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				port := b.Assume()
				exponent := b.Have(
					"2 + 2d is 2d + 2",
					"2 + (d + d) = 2 * d + 2",
					ByArith())
				b.Show(
					"the label above the name below 2^(2d), the reverse port below them",
					ByArith(
						ports.At(i),
						port,
						exponent,
						block,
						gate_program.StackedWordBound.At(d, d, N.Apply(i), Z.Apply(i)),
						gate_program.StackedWordBound.At(two, b.TermAs[Nat]("d + d"), P.Apply(i),
							b.TermAs[Nat]("N(i) + 2 ^ d * Z(i)"))))
			}))
		packed := arg.Conjuncts(
			GroupPremises(blocks, quantile_separator.PackedFields.At(arg.TermAs[Nat]("2 * d + 2"), B, four)),
			"the four blocks packed at width 2d + 2 fit in 4(2d + 2) bits",
			"and read back each block")
		S, word := arg.LetAs[Nat]("S", "sum({j:num | j < 4}, λj:num. 2 ^ ((2 * d + 2) * j) * B(j))")
		double := arg.Have(
			"2d is d + d",
			"2 * d = d + d",
			ByArith())
		square := arg.Have(
			"so 2^(2d) is 2^d·2^d",
			"2 ^ (2 * d) = 2 ^ d * 2 ^ d",
			By(double, nat_arith.PowAdd.At(two, d, d)))
		terms := arg.Have(
			"each term of the input's sum is 2^(2d) times the term of S",
			"∀i:num. 2 ^ (2 * d + (2 * d + 2) * i) * B(i) = 2 ^ (2 * d) * (2 ^ ((2 * d + 2) * i) * B(i))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				b.Show(
					"2^(2d + (2d + 2)i) is 2^(2d)·2^((2d + 2)i)",
					Simp(Fwd(nat_arith.PowAdd)),
					ByArith())
			}))
		portSum := arg.Have(
			"so the input's sum over the ports is 2^(2d)·S",
			"sum({i:num | i < 4}, λi:num. 2 ^ (2 * d + (2 * d + 2) * i) * B(i)) = 2 ^ (2 * d) * S",
			By(
				terms,
				word,
				nat_sum.ScalarLeft.At(
					arg.TermAs[Nat]("2 ^ (2 * d)"),
					arg.TermAs[Fun[Nat, Nat]]("λj:num. 2 ^ ((2 * d + 2) * j) * B(j)"),
					arg.TermAs[Set[Nat]]("{j:num | j < 4}")),
				num_segment.FiniteBelowStrict.At(four)))
		stacked := arg.Have(
			"the input stacks the name, the label and S",
			"«X» = a + 2 ^ d * (x + 2 ^ d * S)",
			ByArith(
				block,
				square,
				portSum,
				PortTestInputDef.At(d, a, x, P, N, Z),
				nat_arith.MulAssoc.At(arg.TermAs[Nat]("2 ^ d"), arg.TermAs[Nat]("2 ^ d"), S)))
		total := arg.Have(
			"d + d + 4(2d + 2) is 10d + 8",
			"d + (d + (2 * d + 2) * 4) = 10 * d + 8",
			ByArith())
		bound := arg.Have(
			"the stack fits in 10d + 8 bits",
			"«X» < 2 ^ (10 * d + 8)",
			By(
				name,
				label,
				total,
				stacked,
				packed[0],
				gate_program.StackedWordBound.At(d, arg.TermAs[Nat]("(2 * d + 2) * 4"), x, S),
				gate_program.StackedWordBound.At(d, arg.TermAs[Nat]("d + (2 * d + 2) * 4"), a,
					arg.TermAs[Nat]("x + 2 ^ d * S"))))
		nameField := arg.Have(
			"the name is the lowest d bits, the label and S above it",
			"div(«X», 2 ^ d) = x + 2 ^ d * S ∧ rem(«X», 2 ^ d) = a",
			By(name, stacked, gate_program.StackedWordParts.At(d, a, arg.TermAs[Nat]("x + 2 ^ d * S"))))
		labelField := arg.Have(
			"the label is the next d bits, S above it",
			"div(div(«X», 2 ^ d), 2 ^ d) = S ∧ rem(div(«X», 2 ^ d), 2 ^ d) = x",
			By(label, nameField, gate_program.StackedWordParts.At(d, x, S)))
		above := arg.Have(
			"so S is the input above its lowest 2d bits",
			"div(«X», 2 ^ (2 * d)) = S",
			By(
				square,
				labelField,
				nat_div_mod.DivDiv.At(input, arg.TermAs[Nat]("2 ^ d"), arg.TermAs[Nat]("2 ^ d"))))
		blockAt := arg.Have(
			"port block i is the field of 2d + 2 bits at offset 2d + (2d + 2)i",
			"∀i:num. i < 4 ⇒ rem(div(«X», 2 ^ (2 * d + (2 * d + 2) * i)), 2 ^ (2 * d + 2)) = B(i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				port := b.Assume()
				offset := b.TermAs[Nat]("(2 * d + 2) * i")
				b.Show(
					"the offset 2d + (2d + 2)i divides first by 2^(2d), leaving S, then by 2^((2d + 2)i)",
					By(
						port,
						above,
						packed[1].At(i),
						nat_div_mod.DigitPowBase.At(two, b.TermAs[Nat]("2 * d + 2"), b.TermAs[Nat]("S"), i),
						nat_div_mod.DivDiv.At(input, b.TermAs[Nat]("2 ^ (2 * d)"), b.TermAs[Nat]("2 ^ ((2 * d + 2) * i)")),
						nat_arith.PowAdd.At(two, b.TermAs[Nat]("2 * d"), offset)))
			}))
		blockWidth := arg.Have(
			"2^(2d + 2) is 4·2^(2d)",
			"2 ^ (2 * d + 2) = 4 * 2 ^ (2 * d)",
			ByArith(nat_arith.PowAdd.At(two, arg.TermAs[Nat]("2 * d"), two)))
		labelOffset := arg.Have(
			"2^(2 + d) is 4·2^d",
			"2 ^ (2 + d) = 4 * 2 ^ d",
			ByArith(nat_arith.PowAdd.At(two, two, d)))
		labelInside := arg.Have(
			"the label lies inside its block",
			"2 + d + d ≤ 2 * d + 2",
			ByArith())
		reads := arg.Have(
			"each port's reverse port, name and label at their offsets",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < 4"},
				Conclusion: "rem(div(«X», 2 ^ (2 * d + (2 * d + 2) * i)), 4) = P(i) ∧ " +
					"rem(div(«X», 2 ^ (2 * d + (2 * d + 2) * i + 2)), 2 ^ d) = N(i) ∧ " +
					"rem(div(«X», 2 ^ (2 * d + (2 * d + 2) * i + 2 + d)), 2 ^ d) = Z(i)",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				port := b.Assume()
				offset := b.TermAs[Nat]("2 * d + (2 * d + 2) * i")
				upper := b.TermAs[Nat]("N(i) + 2 ^ d * Z(i)")
				low := b.Have(
					"the reverse port is the lowest 2 bits of the block, the name and label above them",
					"div(B(i), 4) = N(i) + 2 ^ d * Z(i) ∧ rem(B(i), 4) = P(i)",
					ByArith(ports.At(i), port, block, gate_program.StackedWordParts.At(two, P.Apply(i), upper)))
				high := b.Have(
					"the name is the lowest d bits of what lies above, the label above it",
					"div(N(i) + 2 ^ d * Z(i), 2 ^ d) = Z(i) ∧ rem(N(i) + 2 ^ d * Z(i), 2 ^ d) = N(i)",
					By(ports.At(i), port, gate_program.StackedWordParts.At(d, N.Apply(i), Z.Apply(i))))
				top := b.Have(
					"so the label is the block above its lowest 2 + d bits",
					"div(B(i), 2 ^ (2 + d)) = Z(i)",
					By(
						labelOffset,
						low,
						high,
						nat_div_mod.DivDiv.At(b.TermAs[Nat]("B(i)"), four, b.TermAs[Nat]("2 ^ d"))))
				b.Show(
					"each field of the input is the field of its block",
					SplitConj(
						Case(
							"the reverse port and the name behind it",
							SplitConj(
								Case(
									"the reverse port: the lowest 2 bits of the block",
									By(
										port,
										blockWidth,
										blockAt.At(i),
										low,
										nat_div_mod.ModMod.At(b.TermAs[Nat]("div(«X», 2 ^ (2 * d + (2 * d + 2) * i))"), four,
											b.TermAs[Nat]("2 ^ (2 * d)")))),
								Case(
									"the name: d bits from offset 2 of the block",
									ByArith(
										port,
										blockAt.At(i),
										low,
										high,
										gate_program.NestedField.At(input, offset, b.TermAs[Nat]("2 * d + 2"), two, d))))),
						Case(
							"the label: d bits from offset 2 + d of the block",
							By(
								port,
								labelInside,
								blockAt.At(i),
								ports.At(i),
								top,
								gate_program.NestedField.At(input, offset, b.TermAs[Nat]("2 * d + 2"),
									b.TermAs[Nat]("2 + d"), d),
								nat_arith.AddAssoc.At(offset, two, d),
								nat_div_mod.ModLessThan.At(Z.Apply(i), b.TermAs[Nat]("2 ^ d"))))))
			}))
		arg.Show(
			"the bound, the name, the label and the four ports",
			By(bound, nameField, labelField, reads))
	}),
})}

// RoundsKeyProgram — the key a label of n quantile rounds gives is read off the label by a
// program of d = 7177·w·n gates on its d bits: it is the w-bit field 8 of the last record,
// which ends inside the label, written as a word of d bits (FieldProgram).
var RoundsKeyProgram = roundsKeyProgramThm{family.Add(registry.ProofEntry{
	Name: "RoundsKeyProgram",
	Key:  "prop_1f6f5664ca99f9f5",
	Build: family.Theorem(Statement{
		Binders: "∀w n:num.",
		Hypotheses: []string{
			"0 < w",
			"0 < n",
		},
		Conclusion: "diag_program(«d», «d», «d», port_rounds_key(w, n))",
		Abbrev: Abbrev{
			{Name: "d", Text: "7177 * w * n"},
		},
	}, func(a *Argument, w, n *Expr[Nat], positive Fact) {
		d := a.TermAs[Nat]("«d»")
		offset := a.TermAs[Nat]("7177 * w * (n - 1) + 8 * w")
		grows := a.Have(
			"w is at most w·n",
			"w ≤ w * n",
			ByArith(positive))
		shifted := a.Have(
			"w·(n − 1) and w more make w·n",
			"w * (n - 1) + w = w * n",
			ByArith(grows, nat_monus.LeftSubDistrib.At(w, n, a.TermAs[Nat]("1"))))
		sizes := a.Have(
			"field 8 of the last record lies inside the d bits of the label",
			"0 < «d» ∧ w ≤ «d» ∧ 7177 * w * (n - 1) + 8 * w + w ≤ «d»",
			ByArith(positive, grows, shifted))
		field := a.Have(
			"that field, as a word of d bits, has a program of d gates",
			"diag_program(«d», «d», «d», λx:num. rem(div(x, 2 ^ (7177 * w * (n - 1) + 8 * w)), 2 ^ w))",
			By(sizes, gate_program.FieldProgram.At(d, d, w, offset, d)))
		reads := a.Have(
			"the field is the key the label gives",
			Statement{
				Binders:    "∀x:num.",
				Hypotheses: []string{"x < 2 ^ «d»"},
				Conclusion: "rem(div(x, 2 ^ (7177 * w * (n - 1) + 8 * w)), 2 ^ w) = port_rounds_key(w, n, x)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Nat]("x")
				b.Assume()
				two := b.TermAs[Nat]("2")
				power := b.TermAs[Nat]("2 ^ w")
				records := b.Have(
					"the base of the records is (2^w)^7177",
					"2 ^ (7177 * w) = (2 ^ w) ^ 7177",
					By(
						nat_arith.PowPow.At(two, w, b.TermAs[Nat]("7177")),
						nat_arith.MulSym.At(b.TermAs[Nat]("7177"), w)))
				b.Show(
					"entry 8 of record n − 1 is entry 7177(n − 1) + 8",
					Unfold(quantile_separator.PortRoundsKeyDef),
					records.Rw(),
					ByArith(
						nat_div_mod.DigitOfDigit.At(
							power, b.TermAs[Nat]("7177"), x, b.TermAs[Nat]("n - 1"), b.TermAs[Nat]("8")),
						nat_div_mod.DigitPowBase.At(two, w, x, b.TermAs[Nat]("7177 * (n - 1) + 8"))))
			}))
		a.Show(
			"the key reader is that program",
			By(
				reads,
				field,
				gate_program.DiagProgramAgrees.At(
					d,
					d,
					d,
					a.TermAs[Fun[Nat, Nat]]("λx:num. rem(div(x, 2 ^ (7177 * w * (n - 1) + 8 * w)), 2 ^ w)"),
					a.TermAs[Fun[Nat, Nat]]("port_rounds_key(w, n)"))))
	}),
})}

// RoundsInputReaders — round k's test reads its inputs off the test input as port_round_inputs
// asks, at d = 7177·w·n bits for a name or key and 2w + 12 for a port or a field: the vertex's
// name, the key record k − 1 merged to, the fields of record k of its label, and behind each
// port the reverse port, the name, the key and the fields of record k, each a field of the
// test input read in one narrow unit.
var RoundsInputReaders = roundsInputReadersThm{family.Add(registry.ProofEntry{
	Name: "RoundsInputReaders",
	Key:  "prop_fbe833bcad7d6841",
	Build: family.Theorem(Statement{
		Binders: "∀w n k:num.",
		Hypotheses: []string{
			"0 < w",
			"k < n",
		},
		Conclusion: "port_round_inputs(«m», " +
			"    «d», " +
			"    2 * w + 12, " +
			"    «Tw», " +
			"    «tn», " +
			"    w, " +
			"    «own name», " +
			"    λy:num. «old»(«own name»(y), «own label»(y), k), " +
			"    λy:num. «record»(«own label»(y), k), " +
			"    «reverse port», " +
			"    «names behind», " +
			"    λy i:num. «old»(«names behind»(y, i), «labels behind»(y, i), k), " +
			"    λy i:num. «record»(«labels behind»(y, i), k))",
		Abbrev: Abbrev{
			{Name: "d", Text: "7177 * w * n"},
			{Name: "m", Text: "10 * «d» + 8"},
			{Name: "Tw", Text: "256 * («d» + 1) + 514"},
			{Name: "tn", Text: "256 * (2 * w + 12 + 1) + 514"},
			{Name: "own name", Text: "λy:num. rem(div(y, 2 ^ 0), 2 ^ «d»)"},
			{Name: "own label", Text: "λy:num. rem(div(y, 2 ^ «d»), 2 ^ «d»)"},
			{Name: "reverse port", Text: "λy i:num. " +
				"    COND(i < 4, rem(div(y, 2 ^ (2 * «d» + (2 * «d» + 2) * i)), 2 ^ 2), 0)"},
			{Name: "names behind", Text: "λy i:num. " +
				"    COND(i < 4, rem(div(y, 2 ^ (2 * «d» + (2 * «d» + 2) * i + 2)), 2 ^ «d»), 0)"},
			{Name: "labels behind", Text: "λy i:num. " +
				"    COND(i < 4, rem(div(y, 2 ^ (2 * «d» + (2 * «d» + 2) * i + 2 + «d»)), 2 ^ «d»), 0)"},
		},
	}, func(arg *Argument, w, n, k *Expr[Nat], positiveWord, current Fact) {
		positive := arg.Have(
			"the input has bits and a read costs a unit",
			"0 < «m» ∧ 0 < 0 * «Tw» + 1 * «tn»",
			ByArith())
		wide := arg.Have(
			"a name has at least w bits",
			"w ≤ «d»",
			ByArith(current, nat_order.LessEqMulMono.At(arg.TermAs[Nat]("7177 * w"), arg.TermAs[Nat]("1"), n)))
		field := arg.Have(
			"a field of the input is read in one unit",
			Statement{
				Binders: "∀W l o:num.",
				Hypotheses: []string{
					"l ≤ W",
					"o + l ≤ «m»",
				},
				Conclusion: "diag_program(«m», W, 0 * «Tw» + 1 * «tn», λx:num. rem(div(x, 2 ^ o), 2 ^ l))",
			},
			Derive(func(b *Argument) {
				W := b.FixAs[Nat]("W")
				l := b.FixAs[Nat]("l")
				o := b.FixAs[Nat]("o")
				fits := b.Assume()
				b.Show(
					"a field read",
					By(
						positive,
						fits,
						gate_program.FieldProgram.At(
							b.TermAs[Nat]("«m»"), W, l, o, b.TermAs[Nat]("0 * «Tw» + 1 * «tn»"))))
			}))
		inside := arg.Have(
			"record k lies inside a label",
			"7177 * w * k + 7177 * w ≤ «d»",
			ByArith(
				current,
				nat_order.LessEqMulMono.At(arg.TermAs[Nat]("7177 * w"), arg.TermAs[Nat]("k + 1"), n)))
		back := arg.Have(
			"after the first round, k − 1 + 1 is k",
			"k ≠ 0 ⇒ k - 1 + 1 ≤ n",
			ByArith(current))
		before := arg.Have(
			"after the first round, record k − 1 lies inside a label",
			"k ≠ 0 ⇒ 7177 * w * (k - 1) + 7177 * w ≤ «d»",
			ByArith(
				back,
				nat_order.LessEqMulMono.At(arg.TermAs[Nat]("7177 * w"), arg.TermAs[Nat]("k - 1 + 1"), n)))
		eight := arg.Have(
			"field 8 lies inside a record",
			"8 * w + w ≤ 7177 * w",
			ByArith())
		lowest := arg.Have(
			"the lowest d bits lie inside the input: a field read's hypotheses at l = W = d, o = 0",
			"«d» ≤ «d» ∧ 0 + «d» ≤ «m»",
			ByArith())
		name := arg.Have(
			"the vertex's name is the lowest field",
			"diag_program(«m», «d», 0 * «Tw» + 1 * «tn», «own name»)",
			By(lowest, field.At(arg.TermAs[Nat]("«d»"), arg.TermAs[Nat]("«d»"), arg.TermAs[Nat]("0"))))
		key := arg.Have(
			"the key the record before gives is read in one unit",
			"diag_program(«m», «d», 0 * «Tw» + 1 * «tn», λy:num. «old»(«own name»(y), «own label»(y), k))",
			Derive(func(b *Argument) {
				b.Cases(b.Term("k = 0"))
				b.When(
					"in the first round it is the name",
					func(c *Argument, first Fact) {
						same := c.Have(
							"the old key is the name",
							"∀x:num. x < 2 ^ «m» ⇒ «own name»(x) = «old»(«own name»(x), «own label»(x), k)",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("x")
								d.Assume()
								d.Show(
									"the first round",
									By(first))
							}))
						c.Show(
							"so it is read as the name",
							By(
								name,
								same,
								gate_program.DiagProgramAgrees.At(
									c.TermAs[Nat]("«m»"),
									c.TermAs[Nat]("«d»"),
									c.TermAs[Nat]("0 * «Tw» + 1 * «tn»"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. «own name»(y)"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. «old»(«own name»(y), «own label»(y), k)"))))
					})
				b.Otherwise(
					"later it is field 8 of the record before",
					func(c *Argument, later Fact) {
						inside := c.Have(
							"record k − 1 lies inside a label",
							"7177 * w * (k - 1) + 7177 * w ≤ «d»",
							By(later, before))
						fits := c.Have(
							"field 8 of it lies inside the input",
							"w ≤ «d» ∧ «d» + 7177 * w * (k - 1) + 8 * w + w ≤ «m»",
							ByArith(inside, eight))
						same := c.Have(
							"read straight off the input",
							Statement{
								Binders: "∀x:num.",
								Hypotheses: []string{
									"x < 2 ^ «m»",
								},
								Conclusion: "rem(div(x, 2 ^ («d» + 7177 * w * (k - 1) + 8 * w)), 2 ^ w) = " +
									"«old»(«own name»(x), «own label»(x), k)",
							},
							Derive(func(d *Argument) {
								x := d.FixAs[Nat]("x")
								d.Assume()
								d.Show(
									"a field of a field of a field",
									Simp(Fwd(nat_div_mod.DigitPowBase)),
									By(
										nat_arith.MulSym.At(d.TermAs[Nat]("8"), w),
										later,
										inside,
										eight,
										gate_program.NestedField.At(
											x,
											d.TermAs[Nat]("«d»"),
											d.TermAs[Nat]("«d»"),
											d.TermAs[Nat]("7177 * w * (k - 1)"),
											d.TermAs[Nat]("7177 * w")),
										gate_program.NestedField.At(
											x,
											d.TermAs[Nat]("«d» + 7177 * w * (k - 1)"),
											d.TermAs[Nat]("7177 * w"),
											d.TermAs[Nat]("8 * w"),
											w)))
							}))
						c.Show(
							"so it is a field read",
							By(
								fits,
								same,
								field.At(
									c.TermAs[Nat]("«d»"), c.TermAs[Nat]("w"), c.TermAs[Nat]("«d» + 7177 * w * (k - 1) + 8 * w")),
								gate_program.DiagProgramAgrees.At(
									c.TermAs[Nat]("«m»"),
									c.TermAs[Nat]("«d»"),
									c.TermAs[Nat]("0 * «Tw» + 1 * «tn»"),
									c.TermAs[Fun[Nat, Nat]]("λx:num. rem(div(x, 2 ^ («d» + 7177 * w * (k - 1) + 8 * w)), 2 ^ w)"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. «old»(«own name»(y), «own label»(y), k)"))))
					})
			}))
		fields := arg.Have(
			"the fields of record k are read in one unit",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j < 7177",
				},
				Conclusion: "diag_program(«m», " +
					"    2 * w + 12, " +
					"    0 * «Tw» + 1 * «tn», " +
					"    λy:num. «entry»(«record»(«own label»(y), k), j)) ∧ " +
					"diag_program(«m», «d», 0 * «Tw» + 1 * «tn», λy:num. «entry»(«record»(«own label»(y), k), j))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				below := b.Assume()
				inRecord := b.Have(
					"field j lies inside a record",
					"w * j + w ≤ 7177 * w",
					ByArith(below, nat_order.LessEqMulMono.At(w, b.TermAs[Nat]("j + 1"), b.TermAs[Nat]("7177"))))
				fits := b.Have(
					"and inside the input",
					"w ≤ 2 * w + 12 ∧ w ≤ «d» ∧ «d» + 7177 * w * k + w * j + w ≤ «m»",
					ByArith(inside, inRecord, wide))
				same := b.Have(
					"read straight off the input",
					Statement{
						Binders: "∀x:num.",
						Hypotheses: []string{
							"x < 2 ^ «m»",
						},
						Conclusion: "rem(div(x, 2 ^ («d» + 7177 * w * k + w * j)), 2 ^ w) = " +
							"«entry»(«record»(«own label»(x), k), j)",
					},
					Derive(func(c *Argument) {
						x := c.FixAs[Nat]("x")
						c.Assume()
						c.Show(
							"a field of a field of a field",
							Simp(Fwd(nat_div_mod.DigitPowBase)),
							By(
								inside,
								inRecord,
								gate_program.NestedField.At(
									x,
									c.TermAs[Nat]("«d»"),
									c.TermAs[Nat]("«d»"),
									c.TermAs[Nat]("7177 * w * k"),
									c.TermAs[Nat]("7177 * w")),
								gate_program.NestedField.At(
									x,
									c.TermAs[Nat]("«d» + 7177 * w * k"),
									c.TermAs[Nat]("7177 * w"),
									c.TermAs[Nat]("w * j"),
									w)))
					}))
				narrow := b.Have(
					"as a narrow word",
					"diag_program(«m», "+
						"    2 * w + 12, "+
						"    0 * «Tw» + 1 * «tn», "+
						"    λy:num. «entry»(«record»(«own label»(y), k), j))",
					By(
						fits,
						same,
						field.At(
							b.TermAs[Nat]("2 * w + 12"), b.TermAs[Nat]("w"), b.TermAs[Nat]("«d» + 7177 * w * k + w * j")),
						gate_program.DiagProgramAgrees.At(
							b.TermAs[Nat]("«m»"),
							b.TermAs[Nat]("2 * w + 12"),
							b.TermAs[Nat]("0 * «Tw» + 1 * «tn»"),
							b.TermAs[Fun[Nat, Nat]]("λx:num. rem(div(x, 2 ^ («d» + 7177 * w * k + w * j)), 2 ^ w)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(«record»(«own label»(y), k), j)"))))
				b.Show(
					"and as a wide word",
					By(
						narrow,
						fits,
						same,
						field.At(b.TermAs[Nat]("«d»"), b.TermAs[Nat]("w"), b.TermAs[Nat]("«d» + 7177 * w * k + w * j")),
						gate_program.DiagProgramAgrees.At(
							b.TermAs[Nat]("«m»"),
							b.TermAs[Nat]("«d»"),
							b.TermAs[Nat]("0 * «Tw» + 1 * «tn»"),
							b.TermAs[Fun[Nat, Nat]]("λx:num. rem(div(x, 2 ^ («d» + 7177 * w * k + w * j)), 2 ^ w)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(«record»(«own label»(y), k), j)"))))
			}))
		ports := arg.Have(
			"at each port, the reverse port, the name, the old key and "+
				"the fields of the record behind it are read in one unit",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i < 4",
				},
				Conclusion: "diag_program(«m», 2 * w + 12, 0 * «Tw» + 1 * «tn», λy:num. «reverse port»(y, i)) ∧ " +
					"diag_program(«m», «d», 0 * «Tw» + 1 * «tn», λy:num. «names behind»(y, i)) ∧ " +
					"diag_program(«m», " +
					"    «d», " +
					"    0 * «Tw» + 1 * «tn», " +
					"    λy:num. «old»(«names behind»(y, i), «labels behind»(y, i), k)) ∧ " +
					"(∀j:num. " +
					"    j < 7177 ⇒ " +
					"    diag_program(«m», " +
					"        2 * w + 12, " +
					"        0 * «Tw» + 1 * «tn», " +
					"        λy:num. «entry»(«record»(«labels behind»(y, i), k), j)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				port := b.Assume()
				fits := b.Have(
					"the port's block lies inside the input, in the form of the field reads' hypotheses",
					"2 ≤ 2 * w + 12 ∧ "+
						"«d» ≤ «d» ∧ "+
						"2 * «d» + (2 * «d» + 2) * i + 2 ≤ «m» ∧ "+
						"2 * «d» + (2 * «d» + 2) * i + 2 + «d» ≤ «m» ∧ "+
						"2 * «d» + (2 * «d» + 2) * i + 2 + «d» + «d» ≤ «m»",
					ByArith(port, wide))
				reverse := b.Have(
					"the reverse port read",
					Statement{
						Binders: "∀x:num.",
						Hypotheses: []string{
							"x < 2 ^ «m»",
						},
						Conclusion: "rem(div(x, 2 ^ (2 * «d» + (2 * «d» + 2) * i)), 2 ^ 2) = «reverse port»(x, i)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("x")
						c.Assume()
						c.Show(
							"a port below 4",
							By(port))
					}))
				name := b.Have(
					"the name read",
					Statement{
						Binders: "∀x:num.",
						Hypotheses: []string{
							"x < 2 ^ «m»",
						},
						Conclusion: "rem(div(x, 2 ^ (2 * «d» + (2 * «d» + 2) * i + 2)), 2 ^ «d») = «names behind»(x, i)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("x")
						c.Assume()
						c.Show(
							"a port below 4",
							By(port))
					}))
				reversed := b.Have(
					"the reverse port",
					"diag_program(«m», 2 * w + 12, 0 * «Tw» + 1 * «tn», λy:num. «reverse port»(y, i))",
					By(
						fits,
						reverse,
						field.At(
							b.TermAs[Nat]("2 * w + 12"), b.TermAs[Nat]("2"), b.TermAs[Nat]("2 * «d» + (2 * «d» + 2) * i")),
						gate_program.DiagProgramAgrees.At(
							b.TermAs[Nat]("«m»"),
							b.TermAs[Nat]("2 * w + 12"),
							b.TermAs[Nat]("0 * «Tw» + 1 * «tn»"),
							b.TermAs[Fun[Nat, Nat]]("λx:num. rem(div(x, 2 ^ (2 * «d» + (2 * «d» + 2) * i)), 2 ^ 2)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «reverse port»(y, i)"))))
				named := b.Have(
					"the name behind it",
					"diag_program(«m», «d», 0 * «Tw» + 1 * «tn», λy:num. «names behind»(y, i))",
					By(
						fits,
						name,
						field.At(
							b.TermAs[Nat]("«d»"), b.TermAs[Nat]("«d»"), b.TermAs[Nat]("2 * «d» + (2 * «d» + 2) * i + 2")),
						gate_program.DiagProgramAgrees.At(
							b.TermAs[Nat]("«m»"),
							b.TermAs[Nat]("«d»"),
							b.TermAs[Nat]("0 * «Tw» + 1 * «tn»"),
							b.TermAs[Fun[Nat, Nat]]("λx:num. rem(div(x, 2 ^ (2 * «d» + (2 * «d» + 2) * i + 2)), 2 ^ «d»)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «names behind»(y, i)"))))
				oldKey := b.Have(
					"the old key behind it",
					"diag_program(«m», "+
						"    «d», "+
						"    0 * «Tw» + 1 * «tn», "+
						"    λy:num. «old»(«names behind»(y, i), «labels behind»(y, i), k))",
					Derive(func(c *Argument) {
						c.Cases(c.Term("k = 0"))
						c.When(
							"in the first round it is the name",
							func(d *Argument, first Fact) {
								same := d.Have(
									"the old key is the name",
									Statement{
										Binders: "∀x:num.",
										Hypotheses: []string{
											"x < 2 ^ «m»",
										},
										Conclusion: "«names behind»(x, i) = «old»(«names behind»(x, i), «labels behind»(x, i), k)",
									},
									Derive(func(e *Argument) {
										e.FixAs[Nat]("x")
										e.Assume()
										e.Show(
											"the first round",
											By(first))
									}))
								d.Show(
									"so it is read as the name",
									By(
										named,
										same,
										gate_program.DiagProgramAgrees.At(
											d.TermAs[Nat]("«m»"),
											d.TermAs[Nat]("«d»"),
											d.TermAs[Nat]("0 * «Tw» + 1 * «tn»"),
											d.TermAs[Fun[Nat, Nat]]("λy:num. «names behind»(y, i)"),
											d.TermAs[Fun[Nat, Nat]]("λy:num. «old»(«names behind»(y, i), «labels behind»(y, i), k)"))))
							})
						c.Otherwise(
							"later it is field 8 of the record before",
							func(d *Argument, later Fact) {
								inside := d.Have(
									"record k − 1 lies inside a label",
									"7177 * w * (k - 1) + 7177 * w ≤ «d»",
									By(later, before))
								fits := d.Have(
									"field 8 of it lies inside the input",
									"w ≤ «d» ∧ 2 * «d» + (2 * «d» + 2) * i + 2 + «d» + 7177 * w * (k - 1) + 8 * w + w ≤ «m»",
									ByArith(port, inside, eight))
								same := d.Have(
									"read straight off the input",
									Statement{
										Binders: "∀x:num.",
										Hypotheses: []string{
											"x < 2 ^ «m»",
										},
										Conclusion: "rem( " +
											"    div(x, 2 ^ (2 * «d» + (2 * «d» + 2) * i + 2 + «d» + 7177 * w * (k - 1) + 8 * w)), 2 ^ w) = " +
											"«old»(«names behind»(x, i), «labels behind»(x, i), k)",
									},
									Derive(func(e *Argument) {
										x := e.FixAs[Nat]("x")
										e.Assume()
										e.Show(
											"a field of a field of a field",
											Simp(Fwd(nat_div_mod.DigitPowBase)),
											By(
												nat_arith.MulSym.At(e.TermAs[Nat]("8"), w),
												port,
												later,
												inside,
												eight,
												gate_program.NestedField.At(
													x,
													e.TermAs[Nat]("2 * «d» + (2 * «d» + 2) * i + 2 + «d»"),
													e.TermAs[Nat]("«d»"),
													e.TermAs[Nat]("7177 * w * (k - 1)"),
													e.TermAs[Nat]("7177 * w")),
												gate_program.NestedField.At(
													x,
													e.TermAs[Nat]("2 * «d» + (2 * «d» + 2) * i + 2 + «d» + 7177 * w * (k - 1)"),
													e.TermAs[Nat]("7177 * w"),
													e.TermAs[Nat]("8 * w"),
													w)))
									}))
								d.Show(
									"so it is a field read",
									By(
										fits,
										same,
										field.At(
											d.TermAs[Nat]("«d»"),
											d.TermAs[Nat]("w"),
											d.TermAs[Nat]("2 * «d» + (2 * «d» + 2) * i + 2 + «d» + 7177 * w * (k - 1) + 8 * w")),
										gate_program.DiagProgramAgrees.At(
											d.TermAs[Nat]("«m»"),
											d.TermAs[Nat]("«d»"),
											d.TermAs[Nat]("0 * «Tw» + 1 * «tn»"),
											d.TermAs[Fun[Nat, Nat]](
												"λx:num. "+
													"    rem(div(x, 2 ^ (2 * «d» + (2 * «d» + 2) * i + 2 + «d» + 7177 * w * (k - 1) + 8 * w)), 2 ^ w)"),
											d.TermAs[Fun[Nat, Nat]]("λy:num. «old»(«names behind»(y, i), «labels behind»(y, i), k)"))))
							})
					}))
				behind := b.Have(
					"the fields of its record k",
					Statement{
						Binders: "∀j:num.",
						Hypotheses: []string{
							"j < 7177",
						},
						Conclusion: "diag_program(«m», " +
							"    2 * w + 12, " +
							"    0 * «Tw» + 1 * «tn», " +
							"    λy:num. «entry»(«record»(«labels behind»(y, i), k), j)) ∧ " +
							"diag_program(«m», " +
							"    «d», " +
							"    0 * «Tw» + 1 * «tn», " +
							"    λy:num. «entry»(«record»(«labels behind»(y, i), k), j))",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("j")
						below := c.Assume()
						inRecord := c.Have(
							"field j lies inside a record",
							"w * j + w ≤ 7177 * w",
							ByArith(below, nat_order.LessEqMulMono.At(w, c.TermAs[Nat]("j + 1"), c.TermAs[Nat]("7177"))))
						fits := c.Have(
							"and inside the input",
							"w ≤ 2 * w + 12 ∧ w ≤ «d» ∧ 2 * «d» + (2 * «d» + 2) * i + 2 + «d» + 7177 * w * k + w * j + w ≤ «m»",
							ByArith(port, inside, inRecord, wide))
						same := c.Have(
							"read straight off the input",
							Statement{
								Binders: "∀x:num.",
								Hypotheses: []string{
									"x < 2 ^ «m»",
								},
								Conclusion: "rem(div(x, 2 ^ (2 * «d» + (2 * «d» + 2) * i + 2 + «d» + 7177 * w * k + w * j)), " +
									"    2 ^ w) = " +
									"«entry»(«record»(«labels behind»(x, i), k), j)",
							},
							Derive(func(d *Argument) {
								x := d.FixAs[Nat]("x")
								d.Assume()
								d.Show(
									"a field of a field of a field",
									Simp(Fwd(nat_div_mod.DigitPowBase)),
									By(
										port,
										inside,
										inRecord,
										gate_program.NestedField.At(
											x,
											d.TermAs[Nat]("2 * «d» + (2 * «d» + 2) * i + 2 + «d»"),
											d.TermAs[Nat]("«d»"),
											d.TermAs[Nat]("7177 * w * k"),
											d.TermAs[Nat]("7177 * w")),
										gate_program.NestedField.At(
											x,
											d.TermAs[Nat]("2 * «d» + (2 * «d» + 2) * i + 2 + «d» + 7177 * w * k"),
											d.TermAs[Nat]("7177 * w"),
											d.TermAs[Nat]("w * j"),
											w)))
							}))
						narrow := c.Have(
							"as a narrow word",
							"diag_program(«m», "+
								"    2 * w + 12, "+
								"    0 * «Tw» + 1 * «tn», "+
								"    λy:num. «entry»(«record»(«labels behind»(y, i), k), j))",
							By(
								fits,
								same,
								field.At(
									c.TermAs[Nat]("2 * w + 12"),
									c.TermAs[Nat]("w"),
									c.TermAs[Nat]("2 * «d» + (2 * «d» + 2) * i + 2 + «d» + 7177 * w * k + w * j")),
								gate_program.DiagProgramAgrees.At(
									c.TermAs[Nat]("«m»"),
									c.TermAs[Nat]("2 * w + 12"),
									c.TermAs[Nat]("0 * «Tw» + 1 * «tn»"),
									c.TermAs[Fun[Nat, Nat]](
										"λx:num. rem(div(x, 2 ^ (2 * «d» + (2 * «d» + 2) * i + 2 + «d» + 7177 * w * k + w * j)), 2 ^ w)"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(«record»(«labels behind»(y, i), k), j)"))))
						c.Show(
							"and as a wide word",
							By(
								narrow,
								fits,
								same,
								field.At(
									c.TermAs[Nat]("«d»"),
									c.TermAs[Nat]("w"),
									c.TermAs[Nat]("2 * «d» + (2 * «d» + 2) * i + 2 + «d» + 7177 * w * k + w * j")),
								gate_program.DiagProgramAgrees.At(
									c.TermAs[Nat]("«m»"),
									c.TermAs[Nat]("«d»"),
									c.TermAs[Nat]("0 * «Tw» + 1 * «tn»"),
									c.TermAs[Fun[Nat, Nat]](
										"λx:num. rem(div(x, 2 ^ (2 * «d» + (2 * «d» + 2) * i + 2 + «d» + 7177 * w * k + w * j)), 2 ^ w)"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(«record»(«labels behind»(y, i), k), j)"))))
					}))
				b.Show(
					"the four reads at port i",
					By(reversed, named, oldKey, behind))
			}))
		sizes := arg.Have(
			"the sizes of the round: the input, the words of d and of 2w + 12 bits, the two gate units",
			"0 < «m» ∧ "+
				"0 < «d» ∧ "+
				"2 * w + 12 ≤ 2 * w + 12 ∧ "+
				"256 * («d» + 1) + 514 ≤ «Tw» ∧ "+
				"256 * (2 * w + 12 + 1) + 514 ≤ «tn»",
			ByArith(positiveWord, current))
		arg.Show(
			"the sizes and the reads of the round",
			By(sizes, name, key, fields, ports, PortRoundInputsDef))
	}),
})}

// RoundsTestProgram — the quantile rounds compile: on d = 7177·w·n bits the key
// reader is a wiring and, for a load factor Q = 2^q, the test a program of at most
// n²·2^40·(w + 1) two-input gates over the 10d + 8 bits of port_test_input.
var RoundsTestProgram = roundsTestProgramThm{family.Add(registry.ProofEntry{
	Name: "RoundsTestProgram",
	Key:  "prop_c5e86fe1ba795794",
	Reading: "The key reader of n quantile rounds is a program of d bits and, for a load " +
		"factor Q = 2^q with q < w, the round test a program of n²·2^40·(w + 1) gates on the " +
		"test input, d = 7177·w·n. The test is linear in w because Q = 2^q makes Q times the " +
		"leaving darts and 1024·Q times the darts at the key shifts, which are wirings.",
	Build: family.Theorem(Statement{
		Binders: "∀w n q:num.",
		Hypotheses: []string{
			"0 < w",
			"0 < n",
			"q < w",
		},
		Conclusion: "diag_program(«d», «d», «d», port_rounds_key(w, n)) ∧ " +
			"(∃g:(num → num). " +
			"    diag_program(10 * «d» + 8, 1, n ^ 2 * 2 ^ 40 * (w + 1), g) ∧ " +
			"    (∀a x:num. ∀P N Z:(num → num). " +
			"        a < 2 ^ «d» ∧ " +
			"        x < 2 ^ «d» ∧ " +
			"        (∀i:num. i < 4 ⇒ P(i) < 4 ∧ N(i) < 2 ^ «d» ∧ Z(i) < 2 ^ «d») ∧ " +
			"        (∀i:num. 4 ≤ i ⇒ P(i) = 0 ∧ N(i) = 0 ∧ Z(i) = 0) ⇒ " +
			"        g(port_test_input(«d», a, x, P, N, Z)) = " +
			"        bit_value(port_rounds_test(2 ^ q, w, n, a, x, P, N, Z))))",
		Abbrev: Abbrev{
			{Name: "d", Text: "7177 * w * n"},
			{Name: "m", Text: "10 * «d» + 8"},
			{Name: "Tw", Text: "256 * («d» + 1) + 514"},
			{Name: "tn", Text: "256 * (2 * w + 12 + 1) + 514"},
			{Name: "own name", Text: "λy:num. rem(div(y, 2 ^ 0), 2 ^ «d»)"},
			{Name: "own label", Text: "λy:num. rem(div(y, 2 ^ «d»), 2 ^ «d»)"},
			{Name: "reverse port", Text: "λy i:num. " +
				"    COND(i < 4, rem(div(y, 2 ^ (2 * «d» + (2 * «d» + 2) * i)), 2 ^ 2), 0)"},
			{Name: "names behind", Text: "λy i:num. " +
				"    COND(i < 4, rem(div(y, 2 ^ (2 * «d» + (2 * «d» + 2) * i + 2)), 2 ^ «d»), 0)"},
			{Name: "labels behind", Text: "λy i:num. " +
				"    COND(i < 4, rem(div(y, 2 ^ (2 * «d» + (2 * «d» + 2) * i + 2 + «d»)), 2 ^ «d»), 0)"},
			{Name: "round", Text: "λu k:num. " +
				"    port_round_test(2 ^ q, " +
				"        w, " +
				"        «own name»(u), " +
				"        «old»(«own name»(u), «own label»(u), k), " +
				"        «record»(«own label»(u), k), " +
				"        λi:num. «reverse port»(u, i), " +
				"        λi:num. «names behind»(u, i), " +
				"        λi:num. «old»(«names behind»(u, i), «labels behind»(u, i), k), " +
				"        λi:num. «record»(«labels behind»(u, i), k))"},
			{Name: "X", Text: "port_test_input(«d», a, x, P, N, Z)"},
		},
	}, func(arg *Argument, w, n, q *Expr[Nat], positiveWord, nonempty, below Fact) {
		key := arg.Have(
			"the key reader is a wiring",
			"diag_program(«d», «d», «d», port_rounds_key(w, n))",
			By(positiveWord, nonempty, RoundsKeyProgram.At(w, n)))
		sizes := arg.Have(
			"the input has bits, and a gate fits in the narrow unit",
			"0 < «m» ∧ 514 ≤ «tn»",
			ByArith())
		rounds := arg.Have(
			"each round is a program of the test input",
			Statement{
				Binders: "∀k:num.",
				Hypotheses: []string{
					"k < n",
				},
				Conclusion: "diag_program(«m», 1, 86092 * «Tw» + 883450 * «tn», λu:num. bit_value(«round»(u, k)))",
			},
			Derive(func(b *Argument) {
				k := b.FixAs[Nat]("k")
				current := b.Assume()
				b.Show(
					"so round k is a program",
					By(
						positiveWord,
						current,
						below,
						RoundsInputReaders.At(w, n, k),
						RoundTestProgram.At(
							b.TermAs[Nat]("«m»"),
							b.TermAs[Nat]("«d»"),
							b.TermAs[Nat]("2 * w + 12"),
							b.TermAs[Nat]("«Tw»"),
							b.TermAs[Nat]("«tn»"),
							w,
							q,
							b.TermAs[Fun[Nat, Nat]]("«own name»"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «old»(«own name»(y), «own label»(y), k)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «record»(«own label»(y), k)"),
							b.TermAs[Fun[Nat, Fun[Nat, Nat]]]("«reverse port»"),
							b.TermAs[Fun[Nat, Fun[Nat, Nat]]]("«names behind»"),
							b.TermAs[Fun[Nat, Fun[Nat, Nat]]](
								"λy i:num. «old»(«names behind»(y, i), «labels behind»(y, i), k)"),
							b.TermAs[Fun[Nat, Fun[Nat, Nat]]]("λy i:num. «record»(«labels behind»(y, i), k)"))))
			}))
		all := arg.Have(
			"all n rounds",
			"diag_program(«m», "+
				"    1, "+
				"    n * 86092 * «Tw» + (n * (883450 + 1) + 1) * «tn», "+
				"    λu:num. bit_value(∀k:num. k < n ⇒ «round»(u, k)))",
			By(
				sizes,
				rounds,
				gate_program.RatedForallTest.At(
					arg.TermAs[Nat]("«m»"),
					arg.TermAs[Nat]("«Tw»"),
					arg.TermAs[Nat]("«tn»"),
					arg.TermAs[Nat]("86092"),
					arg.TermAs[Nat]("883450"),
					arg.TermAs[Fun[Nat, Fun[Nat, Bool]]](
						"λk u:num. «round»(u, k)"),
					n)))
		power := arg.Have(
			"2^40 is 2^20·2^20",
			"2 ^ 40 = 2 ^ 20 * 2 ^ 20",
			By(nat_arith.PowAdd.At(arg.TermAs[Nat]("2"), arg.TermAs[Nat]("20"), arg.TermAs[Nat]("20"))))
		square := arg.Have(
			"n, w·n and w are at most n², w·n² and w·n²",
			"n ≤ n * n ∧ w * n ≤ w * (n * n) ∧ w ≤ w * (n * n)",
			ByArith(
				nonempty,
				nat_order.LessEqMulMono.At(n, arg.TermAs[Nat]("1"), n),
				nat_order.LessEqMulMono.At(w, n, arg.TermAs[Nat]("n * n")),
				nat_order.LessEqMulMono.At(w, arg.TermAs[Nat]("1"), arg.TermAs[Nat]("n * n"))))
		fits := arg.Have(
			"86092·Tw ≤ 2^38·w·n and (883451n + 1)·tn ≤ 2^32·n·(w "+
				"+ 1), so the n rounds fit in n²·2^40·(w + 1) gates",
			"n * 86092 * «Tw» + (n * (883450 + 1) + 1) * «tn» ≤ n ^ 2 * 2 ^ 40 * (w + 1)",
			ByArith(positiveWord, nonempty, power, square))
		padded := arg.Have(
			"padded to n²·2^40·(w + 1) gates",
			"diag_program(«m», 1, n ^ 2 * 2 ^ 40 * (w + 1), λu:num. bit_value(∀k:num. k < n ⇒ «round»(u, k)))",
			By(
				all,
				fits,
				gate_program.GatePadding.At(
					arg.TermAs[Nat]("«m»"),
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("n * 86092 * «Tw» + (n * (883450 + 1) + 1) * «tn»"),
					arg.TermAs[Nat]("n ^ 2 * 2 ^ 40 * (w + 1)"),
					arg.TermAs[Fun[Nat, Nat]](
						"λu:num. bit_value(∀k:num. k < n ⇒ «round»(u, k))"))))
		readback := arg.Have(
			"on a legal input the program reads the rounds test",
			Statement{
				Binders: "∀a x:num. ∀P N Z:(num → num).",
				Hypotheses: []string{
					"a < 2 ^ «d»",
					"x < 2 ^ «d»",
					"∀i:num. i < 4 ⇒ P(i) < 4 ∧ N(i) < 2 ^ «d» ∧ Z(i) < 2 ^ «d»",
					"∀i:num. 4 ≤ i ⇒ P(i) = 0 ∧ N(i) = 0 ∧ Z(i) = 0",
				},
				Conclusion: "bit_value(∀k:num. k < n ⇒ «round»(port_test_input(«d», a, x, P, N, Z), k)) = " +
					"bit_value(port_rounds_test(2 ^ q, w, n, a, x, P, N, Z))",
			},
			Derive(func(b *Argument) {
				a := b.FixAs[Nat]("a")
				x := b.FixAs[Nat]("x")
				P := b.FixAs[Fun[Nat, Nat]]("P")
				N := b.FixAs[Fun[Nat, Nat]]("N")
				Z := b.FixAs[Fun[Nat, Nat]]("Z")
				legal := b.Assume()
				read := b.Have(
					"the input reads back",
					"«X» < 2 ^ (10 * «d» + 8) ∧ "+
						"rem(«X», 2 ^ «d») = a ∧ "+
						"rem(div(«X», 2 ^ «d»), 2 ^ «d») = x ∧ "+
						"(∀i:num. "+
						"    i < 4 ⇒ "+
						"    rem(div(«X», 2 ^ (2 * «d» + (2 * «d» + 2) * i)), 4) = P(i) ∧ "+
						"    rem(div(«X», 2 ^ (2 * «d» + (2 * «d» + 2) * i + 2)), 2 ^ «d») = N(i) ∧ "+
						"    rem(div(«X», 2 ^ (2 * «d» + (2 * «d» + 2) * i + 2 + «d»)), 2 ^ «d») = Z(i))",
					By(legal, PortTestInputFields.At(b.TermAs[Nat]("«d»"), a, x, P, N, Z)))
				lowest := b.Have(
					"its lowest d bits",
					"rem(«X», 2 ^ «d») = a",
					By(read))
				unit := b.Have(
					"2^0 is 1 and 2^2 is 4",
					"2 ^ 0 = 1 ∧ 2 ^ 2 = 4",
					ByArith())
				name := b.Have(
					"its name",
					"«own name»(«X») = a",
					By(lowest, unit, nat_div_mod.DivOne.At(b.TermAs[Nat]("«X»"))))
				label := b.Have(
					"its label",
					"«own label»(«X») = x",
					By(read))
				behind := b.Have(
					"the reverse ports, and the names and the labels behind them",
					"∀i:num. "+
						"    «reverse port»(«X», i) = P(i) ∧ "+
						"    «names behind»(«X», i) = N(i) ∧ "+
						"    «labels behind»(«X», i) = Z(i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						c.Cases(c.Term("i < 4"))
						c.When(
							"a port is read off the input",
							func(d *Argument, port Fact) {
								d.Show(
									"read back",
									By(port, unit, read))
							})
						c.Otherwise(
							"past the four ports the input holds 0",
							func(d *Argument, outside Fact) {
								d.Show(
									"a legal input",
									By(outside, legal, nat_order.NotLessThan.At(i, d.TermAs[Nat]("4"))))
							})
					}))
				b.Show(
					"the rounds test, read at the input",
					Simp(Fwd(name), Fwd(label), Fwd(behind)),
					By(quantile_separator.PortRoundsTestDef.At(b.TermAs[Nat]("2 ^ q"), w, n, a, x, P, N, Z)))
			}))
		program := arg.Have(
			"a program of the rounds test",
			"∃g:(num → num). "+
				"    diag_program(10 * «d» + 8, 1, n ^ 2 * 2 ^ 40 * (w + 1), g) ∧ "+
				"    (∀a x:num. ∀P N Z:(num → num). "+
				"        a < 2 ^ «d» ∧ "+
				"        x < 2 ^ «d» ∧ "+
				"        (∀i:num. i < 4 ⇒ P(i) < 4 ∧ N(i) < 2 ^ «d» ∧ Z(i) < 2 ^ «d») ∧ "+
				"        (∀i:num. 4 ≤ i ⇒ P(i) = 0 ∧ N(i) = 0 ∧ Z(i) = 0) ⇒ "+
				"        g(port_test_input(«d», a, x, P, N, Z)) = "+
				"        bit_value(port_rounds_test(2 ^ q, w, n, a, x, P, N, Z)))",
			Derive(func(b *Argument) {
				b.Take(b.TermAs[Fun[Nat, Nat]](
					"λu:num. bit_value(∀k:num. k < n ⇒ «round»(u, k))"))
				b.Show(
					"the padded program reads the rounds test",
					By(padded, readback))
			}))
		arg.Show(
			"the key reader and the rounds test",
			By(key, program))
	}),
})}
