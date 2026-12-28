package fast_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/quantile_separator"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/words/gate_program"
	"github.com/euc-ai/xugo/library/registry"
)

// RoundMergeTest — the merge of a quantile round, as a program on an input that reads the
// round's fields: a slot is a candidate where the cluster has leaving darts, the slot's
// cluster merges into itself, the slot's cluster is heavier than the cluster here or as heavy
// with a smaller key, and the load here is below 1024·Q times the slot's darts at its key; the
// merged key is the least candidate key where there is one, and κ where there is none.
var RoundMergeTest = roundMergeTestThm{family.Add(registry.ProofEntry{
	Name: "RoundMergeTest",
	Key:  "prop_995d503e4a7fef1a",
	Build: family.Theorem(Statement{
		Binders: "∀m D E Tw tn w q:num. ∀κ x:(num → num).",
		Hypotheses: []string{
			"0 < m",
			"q < w",
			"0 < D",
			"2 * w + 12 ≤ E",
			"256 * (D + 1) + 514 ≤ Tw",
			"256 * (E + 1) + 514 ≤ tn",
			"diag_program(m, D, 0 * Tw + 1 * tn, κ)",
			"∀j:num. " +
				"    j < 7177 ⇒ " +
				"    «narrow entry»(x, j) ∧ diag_program(m, D, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), j))",
		},
		Conclusion: "diag_program(m, " +
			"    1, " +
			"    3 * 1024 * Tw + (1024 * (30 + 34 + 36) + 9) * tn, " +
			"    λy:num. " +
			"        bit_value((∃s:num. s < 1024 ∧ «cand»(y, s)) ⇒ " +
			"            (∃s:num. s < 1024 ∧ «cand»(y, s) ∧ «entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s)) ∧ " +
			"            (∀s:num. s < 1024 ∧ «cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s)))) ∧ " +
			"diag_program(m, " +
			"    1, " +
			"    (1024 + 1) * Tw + (1024 * 30 + 8) * tn, " +
			"    λy:num. bit_value(¬(∃s:num. s < 1024 ∧ «cand»(y, s)) ⇒ «entry»(x(y), 8) = κ(y)))",
		Abbrev: Abbrev{
			{Name: "narrow entry", Text: "λz:(num → num). λj:num. " +
				"    diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(z(y), j))"},
			{Name: "cand", Text: "λy s:num. " +
				"    0 < «entry»(x(y), 6) ∧ " +
				"    «entry»(x(y), 15 + 7 * s) = «entry»(x(y), 9 + 7 * s) ∧ " +
				"    («entry»(x(y), 7) < «entry»(x(y), 14 + 7 * s) ∨ " +
				"        («entry»(x(y), 7) = «entry»(x(y), 14 + 7 * s) ∧ «entry»(x(y), 9 + 7 * s) < κ(y))) ∧ " +
				"    «entry»(x(y), 7) < 1024 * 2 ^ q * «entry»(x(y), 13 + 7 * s)"},
		},
	}, func(
		arg *Argument,
		m, D, E, Tw, tn, w, q *Expr[Nat],
		κ, x *Arrow[Nat, Nat],
		positive, qBits, wideBits, narrowBits, wideRate, narrowRate, keys, record Fact,
	) {
		rates := arg.Have(
			"a gate fits in the narrow unit, and narrow words have bits",
			"514 ≤ tn ∧ 0 < E",
			ByArith(narrowRate, narrowBits))
		room := arg.Have(
			"a narrow word holds 4096·(2^w)²",
			"4096 * (2 ^ w * 2 ^ w) ≤ 2 ^ E",
			By(narrowBits, quantile_separator.NarrowWordRoom.At(w, E)))
		constants := arg.Have(
			"the constants 0 and 1",
			"diag_program(m, E, 0 * Tw + 2 * tn, λy:num. 0) ∧ diag_program(m, E, 0 * Tw + 2 * tn, λy:num. 1)",
			ByArith(
				positive,
				rates,
				narrowRate,
				room,
				gate_program.RatedConstant.At(m, E, Tw, tn, arg.TermAs[Nat]("0")),
				gate_program.RatedConstant.At(m, E, Tw, tn, arg.TermAs[Nat]("1"))))
		zero := arg.Have(
			"the constant 0",
			"diag_program(m, E, 0 * Tw + 2 * tn, λy:num. 0)",
			By(constants))
		qle := arg.Have(
			"q is at most w",
			"q ≤ w",
			ByArith(qBits))
		qw := arg.Have(
			"Q = 2^q is at most 2^w",
			"2 ^ q ≤ 2 ^ w",
			By(qle, nat_order.PowTwoMonotone.At(q, w)))
		merged := arg.Have(
			"the merged key here, as a narrow and as a wide word",
			"«narrow entry»(x, 8) ∧ diag_program(m, D, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 8))",
			By(record))
		perSlot := arg.Have(
			"each slot's candidate tests",
			Statement{
				Binders: "∀s:num.",
				Hypotheses: []string{
					"s < 1024",
				},
				Conclusion: "diag_program(m, 1, 1 * Tw + 28 * tn, λy:num. bit_value(«cand»(y, s))) ∧ " +
					"diag_program(m, " +
					"    1, " +
					"    1 * Tw + 32 * tn, " +
					"    λy:num. bit_value(«cand»(y, s) ∧ «entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s))) ∧ " +
					"diag_program(m, " +
					"    1, " +
					"    1 * Tw + 35 * tn, " +
					"    λy:num. bit_value(«cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("s")
				below := b.Assume()
				inRecord := b.Have(
					"the slot's fields are fields of the record",
					"9 + 7 * s < 7177 ∧ 13 + 7 * s < 7177 ∧ 14 + 7 * s < 7177 ∧ 15 + 7 * s < 7177",
					ByArith(below))
				field6 := b.Have(
					"the number of leaving darts",
					"diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 6))",
					By(record))
				field7 := b.Have(
					"the load here",
					"diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 7))",
					By(record))
				field9 := b.Have(
					"the slot's key",
					"diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 9 + 7 * s))",
					By(record, inRecord))
				field13 := b.Have(
					"the slot's darts at its key",
					"diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 13 + 7 * s))",
					By(record, inRecord))
				field14 := b.Have(
					"the slot's load",
					"diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 14 + 7 * s))",
					By(record, inRecord))
				field15 := b.Have(
					"the slot's merged key",
					"diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 15 + 7 * s))",
					By(record, inRecord))
				wideKey := b.Have(
					"the slot's key as a wide word",
					"diag_program(m, D, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 9 + 7 * s))",
					By(record, inRecord))
				hasDarts := b.Have(
					"whether the cluster has leaving darts",
					"diag_program(m, 1, 0 * Tw + 4 * tn, λy:num. bit_value(0 < «entry»(x(y), 6)))",
					By(
						rates,
						narrowRate,
						zero,
						field6,
						gate_program.RatedLessTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("2"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. 0"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 6)"))))
				mergesItself := b.Have(
					"whether the slot's cluster is merged into itself",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 3 * tn, "+
						"    λy:num. bit_value(«entry»(x(y), 15 + 7 * s) = «entry»(x(y), 9 + 7 * s)))",
					By(
						rates,
						narrowRate,
						field15,
						field9,
						gate_program.RatedEqualTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 15 + 7 * s)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 9 + 7 * s)"))))
				heavier := b.Have(
					"whether the load here is below the slot's",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 3 * tn, "+
						"    λy:num. bit_value(«entry»(x(y), 7) < «entry»(x(y), 14 + 7 * s)))",
					By(
						rates,
						narrowRate,
						field7,
						field14,
						gate_program.RatedLessTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 7)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 14 + 7 * s)"))))
				asHeavy := b.Have(
					"whether the loads are equal",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 3 * tn, "+
						"    λy:num. bit_value(«entry»(x(y), 7) = «entry»(x(y), 14 + 7 * s)))",
					By(
						rates,
						narrowRate,
						field7,
						field14,
						gate_program.RatedEqualTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 7)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 14 + 7 * s)"))))
				smallerKey := b.Have(
					"whether the slot's key is below κ",
					"diag_program(m, 1, 1 * Tw + 2 * tn, λy:num. bit_value(«entry»(x(y), 9 + 7 * s) < κ(y)))",
					By(
						wideBits,
						wideRate,
						wideKey,
						keys,
						gate_program.RatedLessTestWide.At(
							m,
							D,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 9 + 7 * s)"),
							κ)))
				tie := b.Have(
					"equal loads, and the smaller key",
					"diag_program(m, "+
						"    1, "+
						"    1 * Tw + 6 * tn, "+
						"    λy:num. "+
						"        bit_value( "+
						"            «entry»(x(y), 7) = «entry»(x(y), 14 + 7 * s) ∧ «entry»(x(y), 9 + 7 * s) < κ(y)))",
					By(
						rates,
						asHeavy,
						smallerKey,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("3"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("2"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 7) = «entry»(x(y), 14 + 7 * s)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 9 + 7 * s) < κ(y)"))))
				notHeavier := b.Have(
					"whether the load here is not below",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 4 * tn, "+
						"    λy:num. bit_value(¬(«entry»(x(y), 7) < «entry»(x(y), 14 + 7 * s))))",
					By(
						positive,
						rates,
						heavier,
						gate_program.RatedNotTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("3"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 7) < «entry»(x(y), 14 + 7 * s)"))))
				heavierOrTie := b.Have(
					"the slot's cluster is heavier, or as heavy with a smaller key",
					"diag_program(m, "+
						"    1, "+
						"    1 * Tw + 13 * tn, "+
						"    λy:num. "+
						"        bit_value((¬(«entry»(x(y), 7) < «entry»(x(y), 14 + 7 * s))) ⇒ "+
						"            «entry»(x(y), 7) = «entry»(x(y), 14 + 7 * s) ∧ «entry»(x(y), 9 + 7 * s) < κ(y)))",
					By(
						positive,
						rates,
						notHeavier,
						tie,
						gate_program.RatedImpliesTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("4"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("6"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. ¬(«entry»(x(y), 7) < «entry»(x(y), 14 + 7 * s))"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. «entry»(x(y), 7) = «entry»(x(y), 14 + 7 * s) ∧ «entry»(x(y), 9 + 7 * s) < κ(y)"))))
				scaledSmall := b.Have(
					"Q times field 13 + 7s is a narrow word",
					"∀y:num. y < 2 ^ m ⇒ 2 ^ q * «entry»(x(y), 13 + 7 * s) < 2 ^ E",
					Derive(func(by *Argument) {
						by.FixAs[Nat]("y")
						by.Assume()
						by.Show(
							"below 2^E",
							ByArith(
								room,
								qw,
								quantile_separator.EntryBelow.At(w, by.TermAs[Nat]("x(y)"), by.TermAs[Nat]("13 + 7 * s"))))
					}))
				scaled := b.Have(
					"Q times the slot's darts at its key",
					"diag_program(m, E, 0 * Tw + 2 * tn, λy:num. 2 ^ q * «entry»(x(y), 13 + 7 * s))",
					By(
						positive,
						rates,
						narrowRate,
						field13,
						scaledSmall,
						gate_program.RatedShiftProgram.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("q"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 13 + 7 * s)"))))
				cappedSmall := b.Have(
					"1024·Q times field 13 + 7s is a narrow word",
					"∀y:num. y < 2 ^ m ⇒ 2 ^ 10 * (2 ^ q * «entry»(x(y), 13 + 7 * s)) < 2 ^ E",
					Derive(func(by *Argument) {
						by.FixAs[Nat]("y")
						by.Assume()
						by.Show(
							"below 2^E",
							ByArith(
								room,
								qw,
								quantile_separator.EntryBelow.At(w, by.TermAs[Nat]("x(y)"), by.TermAs[Nat]("13 + 7 * s"))))
					}))
				capped := b.Have(
					"1024·Q times the slot's darts at its key",
					"diag_program(m, E, 0 * Tw + 3 * tn, λy:num. 2 ^ 10 * (2 ^ q * «entry»(x(y), 13 + 7 * s)))",
					By(
						positive,
						rates,
						narrowRate,
						scaled,
						cappedSmall,
						gate_program.RatedShiftProgram.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("2"),
							b.TermAs[Nat]("10"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. 2 ^ q * «entry»(x(y), 13 + 7 * s)"))))
				belowCap := b.Have(
					"whether the load here is below 1024·Q times them",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 5 * tn, "+
						"    λy:num. bit_value(«entry»(x(y), 7) < 2 ^ 10 * (2 ^ q * «entry»(x(y), 13 + 7 * s))))",
					By(
						rates,
						narrowRate,
						field7,
						capped,
						gate_program.RatedLessTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("3"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 7)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. 2 ^ 10 * (2 ^ q * «entry»(x(y), 13 + 7 * s))"))))
				dartsAndSelf := b.Have(
					"leaving darts, and the slot merged into itself",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 8 * tn, "+
						"    λy:num. "+
						"        bit_value(0 < «entry»(x(y), 6) ∧ «entry»(x(y), 15 + 7 * s) = «entry»(x(y), 9 + 7 * s)))",
					By(
						rates,
						hasDarts,
						mergesItself,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("4"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("3"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. 0 < «entry»(x(y), 6)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 15 + 7 * s) = «entry»(x(y), 9 + 7 * s)"))))
				andHeavier := b.Have(
					"and heavier",
					"diag_program(m, "+
						"    1, "+
						"    1 * Tw + 22 * tn, "+
						"    λy:num. "+
						"        bit_value(0 < «entry»(x(y), 6) ∧ "+
						"            «entry»(x(y), 15 + 7 * s) = «entry»(x(y), 9 + 7 * s) ∧ "+
						"            ((¬(«entry»(x(y), 7) < «entry»(x(y), 14 + 7 * s))) ⇒ "+
						"                «entry»(x(y), 7) = «entry»(x(y), 14 + 7 * s) ∧ «entry»(x(y), 9 + 7 * s) < κ(y))))",
					By(
						rates,
						dartsAndSelf,
						heavierOrTie,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("8"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("13"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. 0 < «entry»(x(y), 6) ∧ «entry»(x(y), 15 + 7 * s) = «entry»(x(y), 9 + 7 * s)"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. "+
									"    (¬(«entry»(x(y), 7) < «entry»(x(y), 14 + 7 * s))) ⇒ "+
									"    «entry»(x(y), 7) = «entry»(x(y), 14 + 7 * s) ∧ «entry»(x(y), 9 + 7 * s) < κ(y)"))))
				candidateParts := b.Have(
					"and below the cap",
					"diag_program(m, "+
						"    1, "+
						"    1 * Tw + 28 * tn, "+
						"    λy:num. "+
						"        bit_value(0 < «entry»(x(y), 6) ∧ "+
						"            «entry»(x(y), 15 + 7 * s) = «entry»(x(y), 9 + 7 * s) ∧ "+
						"            ((¬(«entry»(x(y), 7) < «entry»(x(y), 14 + 7 * s))) ⇒ "+
						"                «entry»(x(y), 7) = «entry»(x(y), 14 + 7 * s) ∧ "+
						"                «entry»(x(y), 9 + 7 * s) < κ(y)) ∧ "+
						"            «entry»(x(y), 7) < 2 ^ 10 * (2 ^ q * «entry»(x(y), 13 + 7 * s))))",
					By(
						rates,
						andHeavier,
						belowCap,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("22"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("5"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. "+
									"    0 < «entry»(x(y), 6) ∧ "+
									"    «entry»(x(y), 15 + 7 * s) = «entry»(x(y), 9 + 7 * s) ∧ "+
									"    ((¬(«entry»(x(y), 7) < «entry»(x(y), 14 + 7 * s))) ⇒ "+
									"        «entry»(x(y), 7) = «entry»(x(y), 14 + 7 * s) ∧ «entry»(x(y), 9 + 7 * s) < κ(y))"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. «entry»(x(y), 7) < 2 ^ 10 * (2 ^ q * «entry»(x(y), 13 + 7 * s))"))))
				candRead := b.Have(
					"read with ∨ and 1024·Q",
					Statement{
						Binders: "∀y:num.",
						Hypotheses: []string{
							"y < 2 ^ m",
						},
						Conclusion: "0 < «entry»(x(y), 6) ∧ " +
							"«entry»(x(y), 15 + 7 * s) = «entry»(x(y), 9 + 7 * s) ∧ " +
							"(¬(«entry»(x(y), 7) < «entry»(x(y), 14 + 7 * s)) ⇒ " +
							"    «entry»(x(y), 7) = «entry»(x(y), 14 + 7 * s) ∧ «entry»(x(y), 9 + 7 * s) < κ(y)) ∧ " +
							"«entry»(x(y), 7) < 2 ^ 10 * (2 ^ q * «entry»(x(y), 13 + 7 * s)) ⇔ " +
							"0 < «entry»(x(y), 6) ∧ " +
							"«entry»(x(y), 15 + 7 * s) = «entry»(x(y), 9 + 7 * s) ∧ " +
							"(«entry»(x(y), 7) < «entry»(x(y), 14 + 7 * s) ∨ " +
							"    («entry»(x(y), 7) = «entry»(x(y), 14 + 7 * s) ∧ «entry»(x(y), 9 + 7 * s) < κ(y))) ∧ " +
							"«entry»(x(y), 7) < 1024 * 2 ^ q * «entry»(x(y), 13 + 7 * s)",
					},
					Derive(func(by *Argument) {
						by.FixAs[Nat]("y")
						by.Assume()
						by.Show(
							"the same comparison",
							ByArith())
					}))
				candidate := b.Have(
					"whether the slot's key is a candidate",
					"diag_program(m, 1, 1 * Tw + 28 * tn, λy:num. bit_value(«cand»(y, s)))",
					By(
						candidateParts,
						candRead,
						gate_program.TestAgrees.At(
							m,
							b.TermAs[Nat]("1 * Tw + 28 * tn"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. "+
									"    0 < «entry»(x(y), 6) ∧ "+
									"    «entry»(x(y), 15 + 7 * s) = «entry»(x(y), 9 + 7 * s) ∧ "+
									"    ((¬(«entry»(x(y), 7) < «entry»(x(y), 14 + 7 * s))) ⇒ "+
									"        «entry»(x(y), 7) = «entry»(x(y), 14 + 7 * s) ∧ «entry»(x(y), 9 + 7 * s) < κ(y)) ∧ "+
									"    «entry»(x(y), 7) < 2 ^ 10 * (2 ^ q * «entry»(x(y), 13 + 7 * s))"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «cand»(y, s)"))))
				atMerged := b.Have(
					"whether the merged key here is the slot's key",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 3 * tn, "+
						"    λy:num. bit_value(«entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s)))",
					By(
						rates,
						narrowRate,
						merged,
						field9,
						gate_program.RatedEqualTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 8)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 9 + 7 * s)"))))
				candidateAtMerged := b.Have(
					"a candidate that is the merged key",
					"diag_program(m, "+
						"    1, "+
						"    1 * Tw + 32 * tn, "+
						"    λy:num. bit_value(«cand»(y, s) ∧ «entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s)))",
					By(
						rates,
						candidate,
						atMerged,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("28"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("3"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «cand»(y, s)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s)"))))
				belowMerged := b.Have(
					"whether the slot's key is below the merged key",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 3 * tn, "+
						"    λy:num. bit_value(«entry»(x(y), 9 + 7 * s) < «entry»(x(y), 8)))",
					By(
						rates,
						narrowRate,
						field9,
						merged,
						gate_program.RatedLessTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 9 + 7 * s)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 8)"))))
				notBelowMerged := b.Have(
					"whether it is not",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 4 * tn, "+
						"    λy:num. bit_value(¬(«entry»(x(y), 9 + 7 * s) < «entry»(x(y), 8))))",
					By(
						positive,
						rates,
						belowMerged,
						gate_program.RatedNotTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("3"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 9 + 7 * s) < «entry»(x(y), 8)"))))
				leastParts := b.Have(
					"a candidate is not below the merged key",
					"diag_program(m, "+
						"    1, "+
						"    1 * Tw + 35 * tn, "+
						"    λy:num. bit_value(«cand»(y, s) ⇒ ¬(«entry»(x(y), 9 + 7 * s) < «entry»(x(y), 8))))",
					By(
						positive,
						rates,
						candidate,
						notBelowMerged,
						gate_program.RatedImpliesTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("28"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("4"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «cand»(y, s)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. ¬(«entry»(x(y), 9 + 7 * s) < «entry»(x(y), 8))"))))
				leastRead := b.Have(
					"read as ≤",
					Statement{
						Binders: "∀y:num.",
						Hypotheses: []string{
							"y < 2 ^ m",
						},
						Conclusion: "«cand»(y, s) ⇒ ¬(«entry»(x(y), 9 + 7 * s) < «entry»(x(y), 8)) ⇔ " +
							"«cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s)",
					},
					Derive(func(by *Argument) {
						by.FixAs[Nat]("y")
						by.Assume()
						by.Show(
							"the same comparison",
							ByArith())
					}))
				leastCheck := b.Have(
					"whether no candidate is below the merged key",
					"diag_program(m, "+
						"    1, "+
						"    1 * Tw + 35 * tn, "+
						"    λy:num. bit_value(«cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s)))",
					By(
						leastParts,
						leastRead,
						gate_program.TestAgrees.At(
							m,
							b.TermAs[Nat]("1 * Tw + 35 * tn"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «cand»(y, s) ⇒ ¬(«entry»(x(y), 9 + 7 * s) < «entry»(x(y), 8))"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s)"))))
				b.Show(
					"the three tests of slot s",
					By(candidate, candidateAtMerged, leastCheck))
			}))
		cands := arg.Have(
			"whether each slot is a candidate",
			"∀s:num. s < 1024 ⇒ diag_program(m, 1, 1 * Tw + 28 * tn, λy:num. bit_value(«cand»(y, s)))",
			By(perSlot))
		hits := arg.Have(
			"whether each slot is a candidate at the merged key",
			Statement{
				Binders: "∀s:num.",
				Hypotheses: []string{
					"s < 1024",
				},
				Conclusion: "diag_program(m, " +
					"    1, " +
					"    1 * Tw + 32 * tn, " +
					"    λy:num. bit_value(«cand»(y, s) ∧ «entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s)))",
			},
			By(perSlot))
		leasts := arg.Have(
			"whether each candidate is at least the merged key",
			Statement{
				Binders: "∀s:num.",
				Hypotheses: []string{
					"s < 1024",
				},
				Conclusion: "diag_program(m, " +
					"    1, " +
					"    1 * Tw + 35 * tn, " +
					"    λy:num. bit_value(«cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s)))",
			},
			By(perSlot))
		some := arg.Have(
			"whether some slot is a candidate",
			"diag_program(m, 1, 1024 * Tw + 30722 * tn, λy:num. bit_value(∃s:num. s < 1024 ∧ «cand»(y, s)))",
			By(
				positive,
				rates,
				cands,
				gate_program.RatedExistsTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("28"),
					arg.TermAs[Fun[Nat, Fun[Nat, Bool]]]("λs y:num. «cand»(y, s)"),
					arg.TermAs[Nat]("1024"))))
		someAtMergedParts := arg.Have(
			"whether some candidate is the merged key",
			"diag_program(m, "+
				"    1, "+
				"    1024 * Tw + 34818 * tn, "+
				"    λy:num. "+
				"        bit_value( "+
				"            ∃s:num. s < 1024 ∧ («cand»(y, s) ∧ «entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s))))",
			By(
				positive,
				rates,
				hits,
				gate_program.RatedExistsTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("32"),
					arg.TermAs[Fun[Nat, Fun[Nat, Bool]]](
						"λs y:num. «cand»(y, s) ∧ «entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s)"),
					arg.TermAs[Nat]("1024"))))
		someRead := arg.Have(
			"a slot below 1024 that is a candidate at the merged key is one condition",
			Statement{
				Binders: "∀y:num.",
				Hypotheses: []string{
					"y < 2 ^ m",
				},
				Conclusion: "(∃s:num. s < 1024 ∧ («cand»(y, s) ∧ «entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s))) ⇔ " +
					"∃s:num. s < 1024 ∧ «cand»(y, s) ∧ «entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s)",
			},
			Derive(func(argy *Argument) {
				argy.FixAs[Nat]("y")
				argy.Assume()
				argy.Iff()
				argy.Forward(
					"read port by port",
					func(d *Argument, each Fact) {
						d.Show(
							"the same condition",
							By(each))
					})
				argy.Backward(
					"and back",
					func(d *Argument, each Fact) {
						d.Show(
							"the same condition",
							By(each))
					})
			}))
		someAtMerged := arg.Have(
			"whether some candidate is the merged key, read as one condition",
			"diag_program(m, "+
				"    1, "+
				"    1024 * Tw + 34818 * tn, "+
				"    λy:num. "+
				"        bit_value(∃s:num. s < 1024 ∧ «cand»(y, s) ∧ «entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s)))",
			By(
				someAtMergedParts,
				someRead,
				gate_program.TestAgrees.At(
					m,
					arg.TermAs[Nat]("1024 * Tw + 34818 * tn"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. ∃s:num. s < 1024 ∧ («cand»(y, s) ∧ «entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s))"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. ∃s:num. s < 1024 ∧ «cand»(y, s) ∧ «entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s)"))))
		allLeast := arg.Have(
			"whether every candidate is at least the merged key",
			"diag_program(m, "+
				"    1, "+
				"    1024 * Tw + 36865 * tn, "+
				"    λy:num. "+
				"        bit_value( "+
				"            ∀s:num. s < 1024 ⇒ («cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s))))",
			By(
				positive,
				rates,
				leasts,
				gate_program.RatedForallTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("35"),
					arg.TermAs[Fun[Nat, Fun[Nat, Bool]]](
						"λs y:num. «cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s)"),
					arg.TermAs[Nat]("1024"))))
		allRead := arg.Have(
			"a slot below 1024 that is a candidate is one condition",
			Statement{
				Binders: "∀y:num.",
				Hypotheses: []string{
					"y < 2 ^ m",
				},
				Conclusion: "(∀s:num. s < 1024 ⇒ («cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s))) ⇔ " +
					"∀s:num. s < 1024 ∧ «cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s)",
			},
			Derive(func(argy *Argument) {
				argy.FixAs[Nat]("y")
				argy.Assume()
				argy.Iff()
				argy.Forward(
					"read port by port",
					func(d *Argument, each Fact) {
						d.Show(
							"the same condition",
							By(each))
					})
				argy.Backward(
					"and back",
					func(d *Argument, each Fact) {
						d.Show(
							"the same condition",
							By(each))
					})
			}))
		noneBelow := arg.Have(
			"whether no candidate is below the merged key",
			"diag_program(m, "+
				"    1, "+
				"    1024 * Tw + 36865 * tn, "+
				"    λy:num. "+
				"        bit_value(∀s:num. s < 1024 ∧ «cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s)))",
			By(
				allLeast,
				allRead,
				gate_program.TestAgrees.At(
					m,
					arg.TermAs[Nat]("1024 * Tw + 36865 * tn"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. ∀s:num. s < 1024 ⇒ («cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s))"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. ∀s:num. s < 1024 ∧ «cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s)"))))
		leastCandidate := arg.Have(
			"the merged key is the least candidate",
			"diag_program(m, "+
				"    1, "+
				"    2048 * Tw + 71684 * tn, "+
				"    λy:num. "+
				"        bit_value( "+
				"            (∃s:num. s < 1024 ∧ «cand»(y, s) ∧ «entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s)) ∧ "+
				"            (∀s:num. s < 1024 ∧ «cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s))))",
			By(
				rates,
				someAtMerged,
				noneBelow,
				gate_program.RatedAndTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("1024"),
					arg.TermAs[Nat]("34818"),
					arg.TermAs[Nat]("1024"),
					arg.TermAs[Nat]("36865"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. ∃s:num. s < 1024 ∧ «cand»(y, s) ∧ «entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s)"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. ∀s:num. s < 1024 ∧ «cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s)"))))
		leastMerged := arg.Have(
			"if there is a candidate, the merged key is the least",
			"diag_program(m, "+
				"    1, "+
				"    3072 * Tw + 102409 * tn, "+
				"    λy:num. "+
				"        bit_value((∃s:num. s < 1024 ∧ «cand»(y, s)) ⇒ "+
				"            ((∃s:num. s < 1024 ∧ «cand»(y, s) ∧ «entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s)) ∧ "+
				"                (∀s:num. "+
				"                    s < 1024 ∧ «cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s)))))",
			By(
				positive,
				rates,
				some,
				leastCandidate,
				gate_program.RatedImpliesTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("1024"),
					arg.TermAs[Nat]("30722"),
					arg.TermAs[Nat]("2048"),
					arg.TermAs[Nat]("71684"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. ∃s:num. s < 1024 ∧ «cand»(y, s)"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. "+
							"    (∃s:num. s < 1024 ∧ «cand»(y, s) ∧ «entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s)) ∧ "+
							"    (∀s:num. s < 1024 ∧ «cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s))"))))
		noCandidate := arg.Have(
			"whether there is no candidate",
			"diag_program(m, 1, 1024 * Tw + 30723 * tn, λy:num. bit_value(¬(∃s:num. s < 1024 ∧ «cand»(y, s))))",
			By(
				positive,
				rates,
				some,
				gate_program.RatedNotTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("1024"),
					arg.TermAs[Nat]("30722"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. ∃s:num. s < 1024 ∧ «cand»(y, s)"))))
		wideMerged := arg.Have(
			"the merged key as a wide word",
			"diag_program(m, D, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 8))",
			By(merged))
		keepsKey := arg.Have(
			"whether the merged key is κ",
			"diag_program(m, 1, 1 * Tw + 2 * tn, λy:num. bit_value(«entry»(x(y), 8) = κ(y)))",
			By(
				wideBits,
				wideRate,
				wideMerged,
				keys,
				gate_program.RatedEqualTestWide.At(
					m,
					D,
					Tw,
					tn,
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("1"),
					arg.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 8)"),
					κ)))
		unmerged := arg.Have(
			"without a candidate, the merged key is κ",
			"diag_program(m, "+
				"    1, "+
				"    1025 * Tw + 30728 * tn, "+
				"    λy:num. bit_value((¬(∃s:num. s < 1024 ∧ «cand»(y, s))) ⇒ «entry»(x(y), 8) = κ(y)))",
			By(
				positive,
				rates,
				noCandidate,
				keepsKey,
				gate_program.RatedImpliesTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("1024"),
					arg.TermAs[Nat]("30723"),
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("2"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. ¬(∃s:num. s < 1024 ∧ «cand»(y, s))"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 8) = κ(y)"))))
		arg.Show(
			"the merge test",
			By(leastMerged, unmerged))
	}),
})}
