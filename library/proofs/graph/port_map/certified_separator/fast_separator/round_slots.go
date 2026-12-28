package fast_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/quantile_separator"
	"github.com/euc-ai/xugo/library/proofs/words/gate_program"
	"github.com/euc-ai/xugo/library/registry"
)

// RoundSlotsTest — the 1024 quantile slots of a round, as one program on an input that reads
// the round's fields: each slot asks that its five constant fields agree across the cluster's
// edges, that its two counts add up along the tree and are totalled at the root, that the rank
// s·D of the slot falls between 1024 times the darts below its key and 1024 times those up to
// it, that an empty cluster has empty slots, and that every port at the slot's key shows its
// load and merged key.
var RoundSlotsTest = roundSlotsTestThm{family.Add(registry.ProofEntry{
	Name: "RoundSlotsTest",
	Key:  "prop_2ec5075f718eb8d8",
	Build: family.Theorem(Statement{
		Binders: "∀m D E Tw tn w:num. ∀a κ x:(num → num). ∀P N K X:(num → num → num).",
		Hypotheses: []string{
			"port_round_inputs(m, D, E, Tw, tn, w, a, κ, x, P, N, K, X)",
		},
		Conclusion: "diag_program(m, " +
			"    1, " +
			"    1024 * 80 * Tw + (1024 * (731 + 1) + 1) * tn, " +
			"    λy:num. bit_value(∀s:num. s < 1024 ⇒ «slot»(y, s)))",
		Abbrev: Abbrev{
			{Name: "narrow entry", Text: "λz:(num → num). λj:num. " +
				"    diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(z(y), j))"},
			{Name: "edge", Text: "λy i:num. K(y, i) = κ(y) ∧ N(y, i) ≠ a(y)"},
			{Name: "to child", Text: "λy i:num. " +
				"    «edge»(y, i) ∧ «entry»(X(y, i), 2) = «entry»(x(y), 2) + 1 ∧ «entry»(X(y, i), 3) = P(y, i)"},
			{Name: "child fields", Text: "λy j:num. Σ_{i<4} COND(«to child»(y, i), «entry»(X(y, i), j), 0)"},
			{Name: "const", Text: "λy j:num. ∀i:num. " +
				"    i < 4 ∧ «edge»(y, i) ⇒ «entry»(X(y, i), j) = «entry»(x(y), j)"},
			{Name: "sums", Text: "λy j c:num. «entry»(x(y), j) = c + «child fields»(y, j)"},
			{Name: "at root", Text: "λy j l:num. «entry»(x(y), 2) = 0 ⇒ «entry»(x(y), l) = «entry»(x(y), j)"},
			{Name: "slot", Text: "λy s:num. " +
				"    «const»(y, 9 + 7 * s) ∧ " +
				"    «const»(y, 11 + 7 * s) ∧ " +
				"    «const»(y, 13 + 7 * s) ∧ " +
				"    «const»(y, 14 + 7 * s) ∧ " +
				"    «const»(y, 15 + 7 * s) ∧ " +
				"    «sums»(y, " +
				"        10 + 7 * s, " +
				"        Σ_{i<4} COND(K(y, i) ≠ κ(y) ∧ K(y, i) < «entry»(x(y), 9 + 7 * s), 1, 0)) ∧ " +
				"    «at root»(y, 10 + 7 * s, 11 + 7 * s) ∧ " +
				"    «sums»(y, " +
				"        12 + 7 * s, " +
				"        Σ_{i<4} COND(K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s), 1, 0)) ∧ " +
				"    «at root»(y, 12 + 7 * s, 13 + 7 * s) ∧ " +
				"    (0 < «entry»(x(y), 6) ⇒ " +
				"        1024 * «entry»(x(y), 11 + 7 * s) ≤ s * «entry»(x(y), 6) ∧ " +
				"        s * «entry»(x(y), 6) < " +
				"        1024 * («entry»(x(y), 11 + 7 * s) + «entry»(x(y), 13 + 7 * s))) ∧ " +
				"    («entry»(x(y), 6) = 0 ⇒ " +
				"        «entry»(x(y), 9 + 7 * s) = 0 ∧ " +
				"        «entry»(x(y), 14 + 7 * s) = 0 ∧ " +
				"        «entry»(x(y), 15 + 7 * s) = 0) ∧ " +
				"    (∀i:num. " +
				"        i < 4 ∧ K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s) ⇒ " +
				"        «entry»(X(y, i), 7) = «entry»(x(y), 14 + 7 * s) ∧ " +
				"        «entry»(X(y, i), 8) = «entry»(x(y), 15 + 7 * s))"},
		},
	}, func(
		arg *Argument,
		m, D, E, Tw, tn, w *Expr[Nat],
		a, κ, x *Arrow[Nat, Nat],
		P, N, K, X *Arrow2[Nat, Nat, Nat],
		inputs Fact,
	) {
		positive, wideBits, narrowBits, wideRate, narrowRate, _, keys, record, ports := roundInputs(
			arg, inputs)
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
		fieldTests := arg.Have(
			"the field tests",
			"(∀j:num. "+
				"    j < 7177 ⇒ "+
				"    diag_program(m, "+
				"        1, "+
				"        8 * Tw + 53 * tn, "+
				"        λy:num. "+
				"            bit_value( "+
				"                ∀i:num. i < 4 ∧ «edge»(y, i) ⇒ «entry»(X(y, i), j) = «entry»(x(y), j)))) ∧ "+
				"(∀j l:num. "+
				"    j < 7177 ∧ l < 7177 ⇒ "+
				"    diag_program(m, "+
				"        1, "+
				"        0 * Tw + 10 * tn, "+
				"        λy:num. bit_value(«entry»(x(y), 2) = 0 ⇒ «entry»(x(y), l) = «entry»(x(y), j)))) ∧ "+
				"(∀j:num. ∀C:(num → num → bool). "+
				"    j < 7177 ∧ "+
				"    (∀i:num. i < 4 ⇒ diag_program(m, 1, 2 * Tw + 6 * tn, λy:num. bit_value(C(y, i)))) ⇒ "+
				"    diag_program(m, "+
				"        1, "+
				"        16 * Tw + 143 * tn, "+
				"        λy:num. "+
				"            bit_value(«entry»(x(y), j) = Σ_{i<4} COND(C(y, i), 1, 0) + «child fields»(y, j))))",
			By(inputs, RoundFieldTests.At(m, D, E, Tw, tn, w, a, κ, x, P, N, K, X)))
		fields := arg.Conjuncts(
			fieldTests,
			"a field agrees across edges",
			"at the root one field is another",
			"a field is a count plus the children's sum")
		agreeing, atRoot, summing := fields[0], fields[1], fields[2]
		zero := arg.Have(
			"the constant 0",
			"diag_program(m, E, 0 * Tw + 2 * tn, λy:num. 0)",
			By(constants))
		slots := arg.Have(
			"each slot has a test",
			"∀s:num. s < 1024 ⇒ diag_program(m, 1, 80 * Tw + 731 * tn, λy:num. bit_value(«slot»(y, s)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("s")
				below := b.Assume()
				inRecord := b.Have(
					"the slot's fields are fields of the record",
					"9 + 7 * s < 7177 ∧ "+
						"10 + 7 * s < 7177 ∧ "+
						"11 + 7 * s < 7177 ∧ "+
						"12 + 7 * s < 7177 ∧ "+
						"13 + 7 * s < 7177 ∧ "+
						"14 + 7 * s < 7177 ∧ "+
						"15 + 7 * s < 7177",
					ByArith(below))
				const9 := b.Have(
					"field 9 + 7 * s agrees across edges",
					"diag_program(m, 1, 8 * Tw + 53 * tn, λy:num. bit_value(«const»(y, 9 + 7 * s)))",
					By(inRecord, agreeing.At(b.TermAs[Nat]("9 + 7 * s"))))
				const11 := b.Have(
					"field 11 + 7 * s agrees across edges",
					"diag_program(m, 1, 8 * Tw + 53 * tn, λy:num. bit_value(«const»(y, 11 + 7 * s)))",
					By(inRecord, agreeing.At(b.TermAs[Nat]("11 + 7 * s"))))
				const13 := b.Have(
					"field 13 + 7 * s agrees across edges",
					"diag_program(m, 1, 8 * Tw + 53 * tn, λy:num. bit_value(«const»(y, 13 + 7 * s)))",
					By(inRecord, agreeing.At(b.TermAs[Nat]("13 + 7 * s"))))
				const14 := b.Have(
					"field 14 + 7 * s agrees across edges",
					"diag_program(m, 1, 8 * Tw + 53 * tn, λy:num. bit_value(«const»(y, 14 + 7 * s)))",
					By(inRecord, agreeing.At(b.TermAs[Nat]("14 + 7 * s"))))
				const15 := b.Have(
					"field 15 + 7 * s agrees across edges",
					"diag_program(m, 1, 8 * Tw + 53 * tn, λy:num. bit_value(«const»(y, 15 + 7 * s)))",
					By(inRecord, agreeing.At(b.TermAs[Nat]("15 + 7 * s"))))
				wideKey := b.Have(
					"the slot's key as a wide word",
					"diag_program(m, D, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 9 + 7 * s))",
					By(record, inRecord))
				field14 := b.Have(
					"field 14 + 7 * s here",
					"diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 14 + 7 * s))",
					By(record, inRecord))
				field15 := b.Have(
					"field 15 + 7 * s here",
					"diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 15 + 7 * s))",
					By(record, inRecord))
				perPort := b.Have(
					"at each port, the key's tests against κ and the slot's key",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < 4",
						},
						Conclusion: "diag_program(m, " +
							"    1, " +
							"    2 * Tw + 6 * tn, " +
							"    λy:num. bit_value(K(y, i) ≠ κ(y) ∧ K(y, i) < «entry»(x(y), 9 + 7 * s))) ∧ " +
							"diag_program(m, " +
							"    1, " +
							"    2 * Tw + 6 * tn, " +
							"    λy:num. bit_value(K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s))) ∧ " +
							"diag_program(m, " +
							"    1, " +
							"    2 * Tw + 16 * tn, " +
							"    λy:num. " +
							"        bit_value(K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s) ⇒ " +
							"            «entry»(X(y, i), 7) = «entry»(x(y), 14 + 7 * s) ∧ " +
							"            «entry»(X(y, i), 8) = «entry»(x(y), 15 + 7 * s)))",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						port := c.Assume()
						key := c.Have(
							"the key behind port i",
							"diag_program(m, D, 0 * Tw + 1 * tn, λy:num. K(y, i))",
							By(ports, port))
						behind := c.Have(
							"fields 7 and 8 of the record behind port i",
							"«narrow entry»(λy:num. X(y, i), 7) ∧ «narrow entry»(λy:num. X(y, i), 8)",
							By(ports, port))
						sameKey := c.Have(
							"whether it is κ",
							"diag_program(m, 1, 1 * Tw + 2 * tn, λy:num. bit_value(K(y, i) = κ(y)))",
							By(
								wideBits,
								wideRate,
								key,
								keys,
								gate_program.RatedEqualTestWide.At(
									m,
									D,
									Tw,
									tn,
									c.TermAs[Nat]("0"),
									c.TermAs[Nat]("1"),
									c.TermAs[Nat]("0"),
									c.TermAs[Nat]("1"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. K(y, i)"),
									κ)))
						otherKey := c.Have(
							"whether it is another key",
							"diag_program(m, 1, 1 * Tw + 3 * tn, λy:num. bit_value(¬(K(y, i) = κ(y))))",
							By(
								positive,
								rates,
								sameKey,
								gate_program.RatedNotTest.At(
									m,
									Tw,
									tn,
									c.TermAs[Nat]("1"),
									c.TermAs[Nat]("2"),
									c.TermAs[Fun[Nat, Bool]]("λy:num. K(y, i) = κ(y)"))))
						belowSlotKey := c.Have(
							"whether it is below the slot's key",
							"diag_program(m, 1, 1 * Tw + 2 * tn, λy:num. bit_value(K(y, i) < «entry»(x(y), 9 + 7 * s)))",
							By(
								wideBits,
								wideRate,
								key,
								wideKey,
								gate_program.RatedLessTestWide.At(
									m,
									D,
									Tw,
									tn,
									c.TermAs[Nat]("0"),
									c.TermAs[Nat]("1"),
									c.TermAs[Nat]("0"),
									c.TermAs[Nat]("1"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. K(y, i)"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 9 + 7 * s)"))))
						atSlotKey := c.Have(
							"whether it is the slot's key",
							"diag_program(m, 1, 1 * Tw + 2 * tn, λy:num. bit_value(K(y, i) = «entry»(x(y), 9 + 7 * s)))",
							By(
								wideBits,
								wideRate,
								key,
								wideKey,
								gate_program.RatedEqualTestWide.At(
									m,
									D,
									Tw,
									tn,
									c.TermAs[Nat]("0"),
									c.TermAs[Nat]("1"),
									c.TermAs[Nat]("0"),
									c.TermAs[Nat]("1"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. K(y, i)"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 9 + 7 * s)"))))
						otherBelow := c.Have(
							"another key below the slot's key",
							"diag_program(m, "+
								"    1, "+
								"    2 * Tw + 6 * tn, "+
								"    λy:num. bit_value(K(y, i) ≠ κ(y) ∧ K(y, i) < «entry»(x(y), 9 + 7 * s)))",
							By(
								rates,
								otherKey,
								belowSlotKey,
								gate_program.RatedAndTest.At(
									m,
									Tw,
									tn,
									c.TermAs[Nat]("1"),
									c.TermAs[Nat]("3"),
									c.TermAs[Nat]("1"),
									c.TermAs[Nat]("2"),
									c.TermAs[Fun[Nat, Bool]]("λy:num. K(y, i) ≠ κ(y)"),
									c.TermAs[Fun[Nat, Bool]]("λy:num. K(y, i) < «entry»(x(y), 9 + 7 * s)"))))
						otherAt := c.Have(
							"another key that is the slot's key",
							"diag_program(m, "+
								"    1, "+
								"    2 * Tw + 6 * tn, "+
								"    λy:num. bit_value(K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s)))",
							By(
								rates,
								otherKey,
								atSlotKey,
								gate_program.RatedAndTest.At(
									m,
									Tw,
									tn,
									c.TermAs[Nat]("1"),
									c.TermAs[Nat]("3"),
									c.TermAs[Nat]("1"),
									c.TermAs[Nat]("2"),
									c.TermAs[Fun[Nat, Bool]]("λy:num. K(y, i) ≠ κ(y)"),
									c.TermAs[Fun[Nat, Bool]]("λy:num. K(y, i) = «entry»(x(y), 9 + 7 * s)"))))
						sameLoad := c.Have(
							"whether its load is the slot's load",
							"diag_program(m, "+
								"    1, "+
								"    0 * Tw + 3 * tn, "+
								"    λy:num. bit_value(«entry»(X(y, i), 7) = «entry»(x(y), 14 + 7 * s)))",
							By(
								rates,
								narrowRate,
								behind,
								field14,
								gate_program.RatedEqualTestNarrow.At(
									m,
									E,
									Tw,
									tn,
									c.TermAs[Nat]("0"),
									c.TermAs[Nat]("1"),
									c.TermAs[Nat]("0"),
									c.TermAs[Nat]("1"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(X(y, i), 7)"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 14 + 7 * s)"))))
						sameMerged := c.Have(
							"whether its merged key is the slot's merged key",
							"diag_program(m, "+
								"    1, "+
								"    0 * Tw + 3 * tn, "+
								"    λy:num. bit_value(«entry»(X(y, i), 8) = «entry»(x(y), 15 + 7 * s)))",
							By(
								rates,
								narrowRate,
								behind,
								field15,
								gate_program.RatedEqualTestNarrow.At(
									m,
									E,
									Tw,
									tn,
									c.TermAs[Nat]("0"),
									c.TermAs[Nat]("1"),
									c.TermAs[Nat]("0"),
									c.TermAs[Nat]("1"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(X(y, i), 8)"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 15 + 7 * s)"))))
						slotShown := c.Have(
							"whether the load and merged key behind port i are the slot's",
							"diag_program(m, "+
								"    1, "+
								"    0 * Tw + 7 * tn, "+
								"    λy:num. "+
								"        bit_value(«entry»(X(y, i), 7) = «entry»(x(y), 14 + 7 * s) ∧ "+
								"            «entry»(X(y, i), 8) = «entry»(x(y), 15 + 7 * s)))",
							By(
								rates,
								sameLoad,
								sameMerged,
								gate_program.RatedAndTest.At(
									m,
									Tw,
									tn,
									c.TermAs[Nat]("0"),
									c.TermAs[Nat]("3"),
									c.TermAs[Nat]("0"),
									c.TermAs[Nat]("3"),
									c.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(X(y, i), 7) = «entry»(x(y), 14 + 7 * s)"),
									c.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(X(y, i), 8) = «entry»(x(y), 15 + 7 * s)"))))
						shownAtKey := c.Have(
							"at the slot's key",
							"diag_program(m, "+
								"    1, "+
								"    2 * Tw + 16 * tn, "+
								"    λy:num. "+
								"        bit_value((K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s)) ⇒ "+
								"            «entry»(X(y, i), 7) = «entry»(x(y), 14 + 7 * s) ∧ "+
								"            «entry»(X(y, i), 8) = «entry»(x(y), 15 + 7 * s)))",
							By(
								positive,
								rates,
								otherAt,
								slotShown,
								gate_program.RatedImpliesTest.At(
									m,
									Tw,
									tn,
									c.TermAs[Nat]("2"),
									c.TermAs[Nat]("6"),
									c.TermAs[Nat]("0"),
									c.TermAs[Nat]("7"),
									c.TermAs[Fun[Nat, Bool]]("λy:num. K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s)"),
									c.TermAs[Fun[Nat, Bool]](
										"λy:num. "+
											"    «entry»(X(y, i), 7) = «entry»(x(y), 14 + 7 * s) ∧ "+
											"    «entry»(X(y, i), 8) = «entry»(x(y), 15 + 7 * s)"))))
						c.Show(
							"the three tests at port i",
							By(otherBelow, otherAt, shownAtKey))
					}))
				lessKeys := b.Have(
					"another key below the slot's key, at each port",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < 4",
						},
						Conclusion: "diag_program(m, " +
							"    1, " +
							"    2 * Tw + 6 * tn, " +
							"    λy:num. bit_value(K(y, i) ≠ κ(y) ∧ K(y, i) < «entry»(x(y), 9 + 7 * s)))",
					},
					By(perPort))
				equalKeys := b.Have(
					"another key that is the slot's key, at each port",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < 4",
						},
						Conclusion: "diag_program(m, " +
							"    1, " +
							"    2 * Tw + 6 * tn, " +
							"    λy:num. bit_value(K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s)))",
					},
					By(perPort))
				checks := b.Have(
					"the check at the slot's key, at each port",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < 4",
						},
						Conclusion: "diag_program(m, " +
							"    1, " +
							"    2 * Tw + 16 * tn, " +
							"    λy:num. " +
							"        bit_value(K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s) ⇒ " +
							"            «entry»(X(y, i), 7) = «entry»(x(y), 14 + 7 * s) ∧ " +
							"            «entry»(X(y, i), 8) = «entry»(x(y), 15 + 7 * s)))",
					},
					By(perPort))
				below10 := b.Have(
					"field 10 + 7s counts the darts below the slot's key",
					"diag_program(m, "+
						"    1, "+
						"    16 * Tw + 143 * tn, "+
						"    λy:num. "+
						"        bit_value(«sums»(y, "+
						"                10 + 7 * s, "+
						"                Σ_{i<4} COND(K(y, i) ≠ κ(y) ∧ K(y, i) < «entry»(x(y), 9 + 7 * s), 1, 0))))",
					By(
						inRecord,
						lessKeys,
						summing.At(
							b.TermAs[Nat]("10 + 7 * s"),
							b.TermAs[Fun[Nat, Fun[Nat, Bool]]](
								"λy i:num. K(y, i) ≠ κ(y) ∧ K(y, i) < «entry»(x(y), 9 + 7 * s)"))))
				root11 := b.Have(
					"at the root, field 11 + 7s is field 10 + 7s",
					"diag_program(m, 1, 0 * Tw + 10 * tn, λy:num. bit_value(«at root»(y, 10 + 7 * s, 11 + 7 * s)))",
					By(inRecord, atRoot.At(b.TermAs[Nat]("10 + 7 * s"), b.TermAs[Nat]("11 + 7 * s"))))
				at12 := b.Have(
					"field 12 + 7s counts the darts at the slot's key",
					"diag_program(m, "+
						"    1, "+
						"    16 * Tw + 143 * tn, "+
						"    λy:num. "+
						"        bit_value(«sums»(y, "+
						"                12 + 7 * s, "+
						"                Σ_{i<4} COND(K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s), 1, 0))))",
					By(
						inRecord,
						equalKeys,
						summing.At(
							b.TermAs[Nat]("12 + 7 * s"),
							b.TermAs[Fun[Nat, Fun[Nat, Bool]]](
								"λy i:num. K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s)"))))
				root13 := b.Have(
					"at the root, field 13 + 7s is field 12 + 7s",
					"diag_program(m, 1, 0 * Tw + 10 * tn, λy:num. bit_value(«at root»(y, 12 + 7 * s, 13 + 7 * s)))",
					By(inRecord, atRoot.At(b.TermAs[Nat]("12 + 7 * s"), b.TermAs[Nat]("13 + 7 * s"))))
				field6 := b.Have(
					"field 6 here",
					"diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 6))",
					By(record))
				field11 := b.Have(
					"field 11 + 7 * s here",
					"diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 11 + 7 * s))",
					By(record, inRecord))
				field13 := b.Have(
					"field 13 + 7 * s here",
					"diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 13 + 7 * s))",
					By(record, inRecord))
				field9 := b.Have(
					"field 9 + 7 * s here",
					"diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 9 + 7 * s))",
					By(record, inRecord))
				small := b.Have(
					"s is below 2^10",
					"s < 2 ^ 10",
					ByArith(below))
				rankSmall := b.Have(
					"s·D is a narrow word",
					"∀y:num. y < 2 ^ m ⇒ s * «entry»(x(y), 6) < 2 ^ E",
					Derive(func(by *Argument) {
						by.FixAs[Nat]("y")
						by.Assume()
						by.Show(
							"below 2^E",
							ByArith(
								room,
								below,
								quantile_separator.EntryBelow.At(w, by.TermAs[Nat]("x(y)"), by.TermAs[Nat]("6"))))
					}))
				rank := b.Have(
					"the rank s·D of the slot",
					"diag_program(m, E, 0 * Tw + 21 * tn, λy:num. s * «entry»(x(y), 6))",
					By(
						positive,
						rates,
						narrowRate,
						small,
						field6,
						rankSmall,
						gate_program.RatedConstantMultiple.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("10"),
							b.TermAs[Nat]("s"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 6)"))))
				lowSmall := b.Have(
					"1024 times field 11 + 7s is a narrow word",
					"∀y:num. y < 2 ^ m ⇒ 2 ^ 10 * «entry»(x(y), 11 + 7 * s) < 2 ^ E",
					Derive(func(by *Argument) {
						by.FixAs[Nat]("y")
						by.Assume()
						by.Show(
							"below 2^E",
							ByArith(
								room,
								quantile_separator.EntryBelow.At(w, by.TermAs[Nat]("x(y)"), by.TermAs[Nat]("11 + 7 * s"))))
					}))
				lowRank := b.Have(
					"1024 times the darts below the slot's key",
					"diag_program(m, E, 0 * Tw + 2 * tn, λy:num. 2 ^ 10 * «entry»(x(y), 11 + 7 * s))",
					By(
						positive,
						rates,
						narrowRate,
						field11,
						lowSmall,
						gate_program.RatedShiftProgram.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("10"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 11 + 7 * s)"))))
				upSmall := b.Have(
					"fields 11 and 13 + 7s together are a narrow word",
					"∀y:num. y < 2 ^ m ⇒ «entry»(x(y), 11 + 7 * s) + «entry»(x(y), 13 + 7 * s) < 2 ^ E",
					Derive(func(by *Argument) {
						by.FixAs[Nat]("y")
						by.Assume()
						by.Show(
							"below 2^E",
							ByArith(
								room,
								quantile_separator.EntryBelow.At(w, by.TermAs[Nat]("x(y)"), by.TermAs[Nat]("11 + 7 * s")),
								quantile_separator.EntryBelow.At(w, by.TermAs[Nat]("x(y)"), by.TermAs[Nat]("13 + 7 * s"))))
					}))
				upToKey := b.Have(
					"the darts below and at the slot's key",
					"diag_program(m, "+
						"    E, "+
						"    0 * Tw + 3 * tn, "+
						"    λy:num. «entry»(x(y), 11 + 7 * s) + «entry»(x(y), 13 + 7 * s))",
					By(
						rates,
						narrowRate,
						field11,
						field13,
						upSmall,
						gate_program.RatedSumProgram.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 11 + 7 * s)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 13 + 7 * s)"))))
				upperSmall := b.Have(
					"1024 times that is a narrow word",
					"∀y:num. y < 2 ^ m ⇒ 2 ^ 10 * («entry»(x(y), 11 + 7 * s) + «entry»(x(y), 13 + 7 * s)) < 2 ^ E",
					Derive(func(by *Argument) {
						by.FixAs[Nat]("y")
						by.Assume()
						by.Show(
							"below 2^E",
							ByArith(
								room,
								quantile_separator.EntryBelow.At(w, by.TermAs[Nat]("x(y)"), by.TermAs[Nat]("11 + 7 * s")),
								quantile_separator.EntryBelow.At(w, by.TermAs[Nat]("x(y)"), by.TermAs[Nat]("13 + 7 * s"))))
					}))
				highRank := b.Have(
					"1024 times the darts below and at the slot's key",
					"diag_program(m, "+
						"    E, "+
						"    0 * Tw + 4 * tn, "+
						"    λy:num. 2 ^ 10 * («entry»(x(y), 11 + 7 * s) + «entry»(x(y), 13 + 7 * s)))",
					By(
						positive,
						rates,
						narrowRate,
						upToKey,
						upperSmall,
						gate_program.RatedShiftProgram.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("3"),
							b.TermAs[Nat]("10"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 11 + 7 * s) + «entry»(x(y), 13 + 7 * s)"))))
				belowLow := b.Have(
					"whether the rank is below them",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 24 * tn, "+
						"    λy:num. bit_value(s * «entry»(x(y), 6) < 2 ^ 10 * «entry»(x(y), 11 + 7 * s)))",
					By(
						rates,
						narrowRate,
						rank,
						lowRank,
						gate_program.RatedLessTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("21"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("2"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. s * «entry»(x(y), 6)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. 2 ^ 10 * «entry»(x(y), 11 + 7 * s)"))))
				notBelowLow := b.Have(
					"whether it is not",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 25 * tn, "+
						"    λy:num. bit_value(¬(s * «entry»(x(y), 6) < 2 ^ 10 * «entry»(x(y), 11 + 7 * s))))",
					By(
						positive,
						rates,
						belowLow,
						gate_program.RatedNotTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("24"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. s * «entry»(x(y), 6) < 2 ^ 10 * «entry»(x(y), 11 + 7 * s)"))))
				belowHigh := b.Have(
					"whether the rank is below the darts up to the slot's key",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 26 * tn, "+
						"    λy:num. "+
						"        bit_value(s * «entry»(x(y), 6) < "+
						"            2 ^ 10 * («entry»(x(y), 11 + 7 * s) + «entry»(x(y), 13 + 7 * s))))",
					By(
						rates,
						narrowRate,
						rank,
						highRank,
						gate_program.RatedLessTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("21"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("4"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. s * «entry»(x(y), 6)"),
							b.TermAs[Fun[Nat, Nat]](
								"λy:num. 2 ^ 10 * («entry»(x(y), 11 + 7 * s) + «entry»(x(y), 13 + 7 * s))"))))
				rankAtKey := b.Have(
					"the rank falls at the slot's key",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 52 * tn, "+
						"    λy:num. "+
						"        bit_value(¬(s * «entry»(x(y), 6) < 2 ^ 10 * «entry»(x(y), 11 + 7 * s)) ∧ "+
						"            s * «entry»(x(y), 6) < "+
						"            2 ^ 10 * («entry»(x(y), 11 + 7 * s) + «entry»(x(y), 13 + 7 * s))))",
					By(
						rates,
						notBelowLow,
						belowHigh,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("25"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("26"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. ¬(s * «entry»(x(y), 6) < 2 ^ 10 * «entry»(x(y), 11 + 7 * s))"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. "+
									"    s * «entry»(x(y), 6) < 2 ^ 10 * («entry»(x(y), 11 + 7 * s) + «entry»(x(y), 13 + 7 * s))"))))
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
				rankCheck := b.Have(
					"with leaving darts, the rank falls at the slot's key",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 59 * tn, "+
						"    λy:num. "+
						"        bit_value(0 < «entry»(x(y), 6) ⇒ "+
						"            ¬(s * «entry»(x(y), 6) < 2 ^ 10 * «entry»(x(y), 11 + 7 * s)) ∧ "+
						"            s * «entry»(x(y), 6) < "+
						"            2 ^ 10 * («entry»(x(y), 11 + 7 * s) + «entry»(x(y), 13 + 7 * s))))",
					By(
						positive,
						rates,
						hasDarts,
						rankAtKey,
						gate_program.RatedImpliesTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("4"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("52"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. 0 < «entry»(x(y), 6)"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. "+
									"    ¬(s * «entry»(x(y), 6) < 2 ^ 10 * «entry»(x(y), 11 + 7 * s)) ∧ "+
									"    s * «entry»(x(y), 6) < 2 ^ 10 * («entry»(x(y), 11 + 7 * s) + «entry»(x(y), 13 + 7 * s))"))))
				rankRead := b.Have(
					"read with 1024 for 2^10 and ≤ for ¬>",
					Statement{
						Binders: "∀y:num.",
						Hypotheses: []string{
							"y < 2 ^ m",
						},
						Conclusion: "0 < «entry»(x(y), 6) ⇒ " +
							"¬(s * «entry»(x(y), 6) < 2 ^ 10 * «entry»(x(y), 11 + 7 * s)) ∧ " +
							"s * «entry»(x(y), 6) < 2 ^ 10 * («entry»(x(y), 11 + 7 * s) + «entry»(x(y), 13 + 7 * s)) ⇔ " +
							"0 < «entry»(x(y), 6) ⇒ " +
							"1024 * «entry»(x(y), 11 + 7 * s) ≤ s * «entry»(x(y), 6) ∧ " +
							"s * «entry»(x(y), 6) < 1024 * («entry»(x(y), 11 + 7 * s) + «entry»(x(y), 13 + 7 * s))",
					},
					Derive(func(by *Argument) {
						by.FixAs[Nat]("y")
						by.Assume()
						by.Show(
							"the same comparison",
							ByArith())
					}))
				rankCondition := b.Have(
					"the slot's rank condition",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 59 * tn, "+
						"    λy:num. "+
						"        bit_value(0 < «entry»(x(y), 6) ⇒ "+
						"            1024 * «entry»(x(y), 11 + 7 * s) ≤ s * «entry»(x(y), 6) ∧ "+
						"            s * «entry»(x(y), 6) < "+
						"            1024 * («entry»(x(y), 11 + 7 * s) + «entry»(x(y), 13 + 7 * s))))",
					By(
						rankCheck,
						rankRead,
						gate_program.TestAgrees.At(
							m,
							b.TermAs[Nat]("0 * Tw + 59 * tn"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. "+
									"    0 < «entry»(x(y), 6) ⇒ "+
									"    ¬(s * «entry»(x(y), 6) < 2 ^ 10 * «entry»(x(y), 11 + 7 * s)) ∧ "+
									"    s * «entry»(x(y), 6) < 2 ^ 10 * («entry»(x(y), 11 + 7 * s) + «entry»(x(y), 13 + 7 * s))"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. "+
									"    0 < «entry»(x(y), 6) ⇒ "+
									"    1024 * «entry»(x(y), 11 + 7 * s) ≤ s * «entry»(x(y), 6) ∧ "+
									"    s * «entry»(x(y), 6) < 1024 * («entry»(x(y), 11 + 7 * s) + «entry»(x(y), 13 + 7 * s))"))))
				noDarts := b.Have(
					"whether the cluster has no leaving darts",
					"diag_program(m, 1, 0 * Tw + 4 * tn, λy:num. bit_value(«entry»(x(y), 6) = 0))",
					By(
						rates,
						narrowRate,
						field6,
						zero,
						gate_program.RatedEqualTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("2"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 6)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. 0"))))
				keyZero := b.Have(
					"whether the slot's key is 0",
					"diag_program(m, 1, 0 * Tw + 4 * tn, λy:num. bit_value(«entry»(x(y), 9 + 7 * s) = 0))",
					By(
						rates,
						narrowRate,
						field9,
						zero,
						gate_program.RatedEqualTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("2"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 9 + 7 * s)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. 0"))))
				loadZero := b.Have(
					"whether its load is 0",
					"diag_program(m, 1, 0 * Tw + 4 * tn, λy:num. bit_value(«entry»(x(y), 14 + 7 * s) = 0))",
					By(
						rates,
						narrowRate,
						field14,
						zero,
						gate_program.RatedEqualTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("2"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 14 + 7 * s)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. 0"))))
				mergedZero := b.Have(
					"whether its merged key is 0",
					"diag_program(m, 1, 0 * Tw + 4 * tn, λy:num. bit_value(«entry»(x(y), 15 + 7 * s) = 0))",
					By(
						rates,
						narrowRate,
						field15,
						zero,
						gate_program.RatedEqualTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("2"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 15 + 7 * s)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. 0"))))
				keyLoadZero := b.Have(
					"key and load 0",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 9 * tn, "+
						"    λy:num. bit_value(«entry»(x(y), 9 + 7 * s) = 0 ∧ «entry»(x(y), 14 + 7 * s) = 0))",
					By(
						rates,
						keyZero,
						loadZero,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("4"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("4"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 9 + 7 * s) = 0"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 14 + 7 * s) = 0"))))
				slotEmpty := b.Have(
					"the slot empty",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 14 * tn, "+
						"    λy:num. "+
						"        bit_value(«entry»(x(y), 9 + 7 * s) = 0 ∧ "+
						"            «entry»(x(y), 14 + 7 * s) = 0 ∧ "+
						"            «entry»(x(y), 15 + 7 * s) = 0))",
					By(
						rates,
						keyLoadZero,
						mergedZero,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("9"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("4"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 9 + 7 * s) = 0 ∧ «entry»(x(y), 14 + 7 * s) = 0"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 15 + 7 * s) = 0"))))
				emptySlot := b.Have(
					"without leaving darts the slot is empty",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 21 * tn, "+
						"    λy:num. "+
						"        bit_value(«entry»(x(y), 6) = 0 ⇒ "+
						"            «entry»(x(y), 9 + 7 * s) = 0 ∧ "+
						"            «entry»(x(y), 14 + 7 * s) = 0 ∧ "+
						"            «entry»(x(y), 15 + 7 * s) = 0))",
					By(
						positive,
						rates,
						noDarts,
						slotEmpty,
						gate_program.RatedImpliesTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("4"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("14"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 6) = 0"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. "+
									"    «entry»(x(y), 9 + 7 * s) = 0 ∧ "+
									"    «entry»(x(y), 14 + 7 * s) = 0 ∧ "+
									"    «entry»(x(y), 15 + 7 * s) = 0"))))
				allPorts := b.Have(
					"the check at the slot's key at all four ports",
					"diag_program(m, "+
						"    1, "+
						"    8 * Tw + 69 * tn, "+
						"    λy:num. "+
						"        bit_value(∀i:num. "+
						"                i < 4 ⇒ "+
						"                (K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s) ⇒ "+
						"                    «entry»(X(y, i), 7) = «entry»(x(y), 14 + 7 * s) ∧ "+
						"                    «entry»(X(y, i), 8) = «entry»(x(y), 15 + 7 * s))))",
					By(
						positive,
						rates,
						checks,
						gate_program.RatedForallTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("2"),
							b.TermAs[Nat]("16"),
							b.TermAs[Fun[Nat, Fun[Nat, Bool]]](
								"λi y:num. "+
									"    K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s) ⇒ "+
									"    «entry»(X(y, i), 7) = «entry»(x(y), 14 + 7 * s) ∧ "+
									"    «entry»(X(y, i), 8) = «entry»(x(y), 15 + 7 * s)"),
							b.TermAs[Nat]("4"))))
				portsRead := b.Have(
					"a port below 4 at the slot's key is one condition",
					Statement{
						Binders: "∀y:num.",
						Hypotheses: []string{
							"y < 2 ^ m",
						},
						Conclusion: "(∀i:num. " +
							"    i < 4 ⇒ " +
							"    (K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s) ⇒ " +
							"        «entry»(X(y, i), 7) = «entry»(x(y), 14 + 7 * s) ∧ " +
							"        «entry»(X(y, i), 8) = «entry»(x(y), 15 + 7 * s))) ⇔ " +
							"∀i:num. " +
							"    i < 4 ∧ K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s) ⇒ " +
							"    «entry»(X(y, i), 7) = «entry»(x(y), 14 + 7 * s) ∧ " +
							"    «entry»(X(y, i), 8) = «entry»(x(y), 15 + 7 * s)",
					},
					Derive(func(by *Argument) {
						by.FixAs[Nat]("y")
						by.Assume()
						by.Iff()
						by.Forward(
							"read port by port",
							func(d *Argument, each Fact) {
								d.Show(
									"the same condition",
									By(each))
							})
						by.Backward(
							"and back",
							func(d *Argument, each Fact) {
								d.Show(
									"the same condition",
									By(each))
							})
					}))
				portChecks := b.Have(
					"the slot's check at every port",
					"diag_program(m, "+
						"    1, "+
						"    8 * Tw + 69 * tn, "+
						"    λy:num. "+
						"        bit_value(∀i:num. "+
						"                i < 4 ∧ K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s) ⇒ "+
						"                «entry»(X(y, i), 7) = «entry»(x(y), 14 + 7 * s) ∧ "+
						"                «entry»(X(y, i), 8) = «entry»(x(y), 15 + 7 * s)))",
					By(
						allPorts,
						portsRead,
						gate_program.TestAgrees.At(
							m,
							b.TermAs[Nat]("8 * Tw + 69 * tn"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. ∀i:num. "+
									"    i < 4 ⇒ "+
									"    (K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s) ⇒ "+
									"        «entry»(X(y, i), 7) = «entry»(x(y), 14 + 7 * s) ∧ "+
									"        «entry»(X(y, i), 8) = «entry»(x(y), 15 + 7 * s))"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. ∀i:num. "+
									"    i < 4 ∧ K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s) ⇒ "+
									"    «entry»(X(y, i), 7) = «entry»(x(y), 14 + 7 * s) ∧ "+
									"    «entry»(X(y, i), 8) = «entry»(x(y), 15 + 7 * s)"))))
				b.Let("keyAgrees", b.TermAs[Fun[Nat, Bool]]("λy:num. «const»(y, 9 + 7 * s)"))
				b.Let("belowAgrees", b.TermAs[Fun[Nat, Bool]]("λy:num. «const»(y, 11 + 7 * s)"))
				b.Let("atAgrees", b.TermAs[Fun[Nat, Bool]]("λy:num. «const»(y, 13 + 7 * s)"))
				b.Let("loadAgrees", b.TermAs[Fun[Nat, Bool]]("λy:num. «const»(y, 14 + 7 * s)"))
				b.Let("mergedAgrees", b.TermAs[Fun[Nat, Bool]]("λy:num. «const»(y, 15 + 7 * s)"))
				b.Let(
					"belowSum",
					b.TermAs[Fun[Nat, Bool]](
						"λy:num. "+
							"    «sums»(y, "+
							"        10 + 7 * s, "+
							"        Σ_{i<4} COND(K(y, i) ≠ κ(y) ∧ K(y, i) < «entry»(x(y), 9 + 7 * s), 1, 0))"))
				b.Let("belowTotal", b.TermAs[Fun[Nat, Bool]]("λy:num. «at root»(y, 10 + 7 * s, 11 + 7 * s)"))
				b.Let(
					"atSum",
					b.TermAs[Fun[Nat, Bool]](
						"λy:num. "+
							"    «sums»(y, "+
							"        12 + 7 * s, "+
							"        Σ_{i<4} COND(K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s), 1, 0))"))
				b.Let("atTotal", b.TermAs[Fun[Nat, Bool]]("λy:num. «at root»(y, 12 + 7 * s, 13 + 7 * s)"))
				b.Let(
					"rankFalls",
					b.TermAs[Fun[Nat, Bool]](
						"λy:num. "+
							"    (0 < «entry»(x(y), 6) ⇒ "+
							"        1024 * «entry»(x(y), 11 + 7 * s) ≤ s * «entry»(x(y), 6) ∧ "+
							"        s * «entry»(x(y), 6) < 1024 * («entry»(x(y), 11 + 7 * s) + «entry»(x(y), 13 + 7 * s)))"))
				b.Let(
					"empty",
					b.TermAs[Fun[Nat, Bool]](
						"λy:num. "+
							"    («entry»(x(y), 6) = 0 ⇒ "+
							"        «entry»(x(y), 9 + 7 * s) = 0 ∧ "+
							"        «entry»(x(y), 14 + 7 * s) = 0 ∧ "+
							"        «entry»(x(y), 15 + 7 * s) = 0)"))
				b.Let(
					"shown",
					b.TermAs[Fun[Nat, Bool]](
						"λy:num. "+
							"    (∀i:num. "+
							"        i < 4 ∧ K(y, i) ≠ κ(y) ∧ K(y, i) = «entry»(x(y), 9 + 7 * s) ⇒ "+
							"        «entry»(X(y, i), 7) = «entry»(x(y), 14 + 7 * s) ∧ "+
							"        «entry»(X(y, i), 8) = «entry»(x(y), 15 + 7 * s))"))
				upTo2 := b.Have(
					"fields 9 + 7s and 11 + 7s agree across edges",
					"diag_program(m, 1, 16 * Tw + 107 * tn, λy:num. bit_value(keyAgrees(y) ∧ belowAgrees(y)))",
					By(
						rates,
						const9,
						const11,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("8"),
							b.TermAs[Nat]("53"),
							b.TermAs[Nat]("8"),
							b.TermAs[Nat]("53"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. keyAgrees(y)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. belowAgrees(y)"))))
				upTo3 := b.Have(
					"and field 13 + 7s agrees",
					"diag_program(m, "+
						"    1, "+
						"    24 * Tw + 161 * tn, "+
						"    λy:num. bit_value(keyAgrees(y) ∧ belowAgrees(y) ∧ atAgrees(y)))",
					By(
						rates,
						upTo2,
						const13,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("16"),
							b.TermAs[Nat]("107"),
							b.TermAs[Nat]("8"),
							b.TermAs[Nat]("53"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. keyAgrees(y) ∧ belowAgrees(y)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. atAgrees(y)"))))
				upTo4 := b.Have(
					"and field 14 + 7s agrees",
					"diag_program(m, "+
						"    1, "+
						"    32 * Tw + 215 * tn, "+
						"    λy:num. bit_value(keyAgrees(y) ∧ belowAgrees(y) ∧ atAgrees(y) ∧ loadAgrees(y)))",
					By(
						rates,
						upTo3,
						const14,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("24"),
							b.TermAs[Nat]("161"),
							b.TermAs[Nat]("8"),
							b.TermAs[Nat]("53"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. keyAgrees(y) ∧ belowAgrees(y) ∧ atAgrees(y)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. loadAgrees(y)"))))
				upTo5 := b.Have(
					"and field 15 + 7s agrees",
					"diag_program(m, "+
						"    1, "+
						"    40 * Tw + 269 * tn, "+
						"    λy:num. "+
						"        bit_value(keyAgrees(y) ∧ belowAgrees(y) ∧ atAgrees(y) ∧ loadAgrees(y) ∧ mergedAgrees(y)))",
					By(
						rates,
						upTo4,
						const15,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("32"),
							b.TermAs[Nat]("215"),
							b.TermAs[Nat]("8"),
							b.TermAs[Nat]("53"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. keyAgrees(y) ∧ belowAgrees(y) ∧ atAgrees(y) ∧ loadAgrees(y)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. mergedAgrees(y)"))))
				upTo6 := b.Have(
					"and the darts below the slot's key add up",
					"diag_program(m, "+
						"    1, "+
						"    56 * Tw + 413 * tn, "+
						"    λy:num. "+
						"        bit_value(keyAgrees(y) ∧ "+
						"            belowAgrees(y) ∧ "+
						"            atAgrees(y) ∧ "+
						"            loadAgrees(y) ∧ "+
						"            mergedAgrees(y) ∧ "+
						"            belowSum(y)))",
					By(
						rates,
						upTo5,
						below10,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("40"),
							b.TermAs[Nat]("269"),
							b.TermAs[Nat]("16"),
							b.TermAs[Nat]("143"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. keyAgrees(y) ∧ belowAgrees(y) ∧ atAgrees(y) ∧ loadAgrees(y) ∧ mergedAgrees(y)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. belowSum(y)"))))
				upTo7 := b.Have(
					"and are totalled at the root",
					"diag_program(m, "+
						"    1, "+
						"    56 * Tw + 424 * tn, "+
						"    λy:num. "+
						"        bit_value(keyAgrees(y) ∧ "+
						"            belowAgrees(y) ∧ "+
						"            atAgrees(y) ∧ "+
						"            loadAgrees(y) ∧ "+
						"            mergedAgrees(y) ∧ "+
						"            belowSum(y) ∧ "+
						"            belowTotal(y)))",
					By(
						rates,
						upTo6,
						root11,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("56"),
							b.TermAs[Nat]("413"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("10"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. "+
									"    keyAgrees(y) ∧ belowAgrees(y) ∧ atAgrees(y) ∧ loadAgrees(y) ∧ mergedAgrees(y) ∧ belowSum(y)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. belowTotal(y)"))))
				upTo8 := b.Have(
					"and the darts at it add up",
					"diag_program(m, "+
						"    1, "+
						"    72 * Tw + 568 * tn, "+
						"    λy:num. "+
						"        bit_value(keyAgrees(y) ∧ "+
						"            belowAgrees(y) ∧ "+
						"            atAgrees(y) ∧ "+
						"            loadAgrees(y) ∧ "+
						"            mergedAgrees(y) ∧ "+
						"            belowSum(y) ∧ "+
						"            belowTotal(y) ∧ "+
						"            atSum(y)))",
					By(
						rates,
						upTo7,
						at12,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("56"),
							b.TermAs[Nat]("424"),
							b.TermAs[Nat]("16"),
							b.TermAs[Nat]("143"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. "+
									"    keyAgrees(y) ∧ "+
									"    belowAgrees(y) ∧ "+
									"    atAgrees(y) ∧ "+
									"    loadAgrees(y) ∧ "+
									"    mergedAgrees(y) ∧ "+
									"    belowSum(y) ∧ "+
									"    belowTotal(y)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. atSum(y)"))))
				upTo9 := b.Have(
					"and are totalled at the root",
					"diag_program(m, "+
						"    1, "+
						"    72 * Tw + 579 * tn, "+
						"    λy:num. "+
						"        bit_value(keyAgrees(y) ∧ "+
						"            belowAgrees(y) ∧ "+
						"            atAgrees(y) ∧ "+
						"            loadAgrees(y) ∧ "+
						"            mergedAgrees(y) ∧ "+
						"            belowSum(y) ∧ "+
						"            belowTotal(y) ∧ "+
						"            atSum(y) ∧ "+
						"            atTotal(y)))",
					By(
						rates,
						upTo8,
						root13,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("72"),
							b.TermAs[Nat]("568"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("10"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. "+
									"    keyAgrees(y) ∧ "+
									"    belowAgrees(y) ∧ "+
									"    atAgrees(y) ∧ "+
									"    loadAgrees(y) ∧ "+
									"    mergedAgrees(y) ∧ "+
									"    belowSum(y) ∧ "+
									"    belowTotal(y) ∧ "+
									"    atSum(y)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. atTotal(y)"))))
				upTo10 := b.Have(
					"and the rank falls at the slot's key",
					"diag_program(m, "+
						"    1, "+
						"    72 * Tw + 639 * tn, "+
						"    λy:num. "+
						"        bit_value(keyAgrees(y) ∧ "+
						"            belowAgrees(y) ∧ "+
						"            atAgrees(y) ∧ "+
						"            loadAgrees(y) ∧ "+
						"            mergedAgrees(y) ∧ "+
						"            belowSum(y) ∧ "+
						"            belowTotal(y) ∧ "+
						"            atSum(y) ∧ "+
						"            atTotal(y) ∧ "+
						"            rankFalls(y)))",
					By(
						rates,
						upTo9,
						rankCondition,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("72"),
							b.TermAs[Nat]("579"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("59"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. "+
									"    keyAgrees(y) ∧ "+
									"    belowAgrees(y) ∧ "+
									"    atAgrees(y) ∧ "+
									"    loadAgrees(y) ∧ "+
									"    mergedAgrees(y) ∧ "+
									"    belowSum(y) ∧ "+
									"    belowTotal(y) ∧ "+
									"    atSum(y) ∧ "+
									"    atTotal(y)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. rankFalls(y)"))))
				upTo11 := b.Have(
					"and an empty cluster has an empty slot",
					"diag_program(m, "+
						"    1, "+
						"    72 * Tw + 661 * tn, "+
						"    λy:num. "+
						"        bit_value(keyAgrees(y) ∧ "+
						"            belowAgrees(y) ∧ "+
						"            atAgrees(y) ∧ "+
						"            loadAgrees(y) ∧ "+
						"            mergedAgrees(y) ∧ "+
						"            belowSum(y) ∧ "+
						"            belowTotal(y) ∧ "+
						"            atSum(y) ∧ "+
						"            atTotal(y) ∧ "+
						"            rankFalls(y) ∧ "+
						"            empty(y)))",
					By(
						rates,
						upTo10,
						emptySlot,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("72"),
							b.TermAs[Nat]("639"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("21"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. "+
									"    keyAgrees(y) ∧ "+
									"    belowAgrees(y) ∧ "+
									"    atAgrees(y) ∧ "+
									"    loadAgrees(y) ∧ "+
									"    mergedAgrees(y) ∧ "+
									"    belowSum(y) ∧ "+
									"    belowTotal(y) ∧ "+
									"    atSum(y) ∧ "+
									"    atTotal(y) ∧ "+
									"    rankFalls(y)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. empty(y)"))))
				b.Show(
					"and the ports at the slot's key: the slot's test",
					By(
						rates,
						upTo11,
						portChecks,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("72"),
							b.TermAs[Nat]("661"),
							b.TermAs[Nat]("8"),
							b.TermAs[Nat]("69"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. "+
									"    keyAgrees(y) ∧ "+
									"    belowAgrees(y) ∧ "+
									"    atAgrees(y) ∧ "+
									"    loadAgrees(y) ∧ "+
									"    mergedAgrees(y) ∧ "+
									"    belowSum(y) ∧ "+
									"    belowTotal(y) ∧ "+
									"    atSum(y) ∧ "+
									"    atTotal(y) ∧ "+
									"    rankFalls(y) ∧ "+
									"    empty(y)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. shown(y)"))))
			}))
		arg.Show(
			"all 1024 slots",
			By(
				positive,
				rates,
				slots,
				gate_program.RatedForallTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("80"),
					arg.TermAs[Nat]("731"),
					arg.TermAs[Fun[Nat, Fun[Nat, Bool]]]("λs y:num. «slot»(y, s)"),
					arg.TermAs[Nat]("1024"))))
	}),
})}
