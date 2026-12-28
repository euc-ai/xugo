package fast_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/quantile_separator"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/words/gate_program"
	"github.com/euc-ai/xugo/library/registry"
)

// RoundTestProgram — one quantile round as a program on an input that reads the round's fields
// at one narrow unit each: the conjunction of the tree test, the leaving-dart count and its
// constants, the load, the 1024 slots and the merge, of 86092 wide and 883450 narrow units.
// The round members count a program's cost in two units, Tw for an operation on a wide word
// of D bits and tn for one on a narrow word of E bits: the T and t of the rated programs.
var RoundTestProgram = roundTestProgramThm{family.Add(registry.ProofEntry{
	Name: "RoundTestProgram",
	Key:  "prop_f38e6d892123d350",
	Build: family.Theorem(Statement{
		Binders: "∀m D E Tw tn w q:num. ∀a κ x:(num → num). ∀P N K X:(num → num → num).",
		Hypotheses: []string{
			"port_round_inputs(m, D, E, Tw, tn, w, a, κ, x, P, N, K, X)",
			"q < w",
		},
		Conclusion: "diag_program(m, " +
			"    1, " +
			"    (35 + 16 + 8 + 0 + 8 + 0 + 8 + 81920 + 3072 + 1025) * Tw + " +
			"    (417 + 143 + 53 + 10 + 53 + 6 + 53 + 749569 + 102409 + 30728 + 9) * tn, " +
			"    λy:num. bit_value(port_round_test(2 ^ q, w, a(y), κ(y), x(y), P(y), N(y), K(y), X(y))))",
		Abbrev: Abbrev{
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
		a, κ, x *Arrow[Nat, Nat],
		P, N, K, X *Arrow2[Nat, Nat, Nat],
		inputs, qBits Fact,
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
		qle := arg.Have(
			"q is at most w",
			"q ≤ w",
			ByArith(qBits))
		qw := arg.Have(
			"Q = 2^q is at most 2^w",
			"2 ^ q ≤ 2 ^ w",
			By(qle, nat_order.PowTwoMonotone.At(q, w)))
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
		tree := arg.Have(
			"the tree test",
			"diag_program(m, "+
				"    1, "+
				"    35 * Tw + 417 * tn, "+
				"    λy:num. "+
				"        bit_value(port_tree_test(2 ^ w, "+
				"                a(y), "+
				"                rem(x(y), 2 ^ (5 * w)), "+
				"                P(y), "+
				"                λi:num. COND(K(y, i) = κ(y), N(y, i), a(y)), "+
				"                λi:num. rem(X(y, i), 2 ^ (5 * w)))))",
			By(inputs, RoundTreeTest.At(m, D, E, Tw, tn, w, a, κ, x, P, N, K, X)))
		slots := arg.Have(
			"the slot tests",
			"diag_program(m, "+
				"    1, "+
				"    81920 * Tw + 749569 * tn, "+
				"    λy:num. bit_value((∀s:num. s < 1024 ⇒ «slot»(y, s))))",
			By(inputs, RoundSlotsTest.At(m, D, E, Tw, tn, w, a, κ, x, P, N, K, X)))
		mergeTests := arg.Have(
			"the merge tests",
			"diag_program(m, "+
				"    1, "+
				"    3072 * Tw + 102409 * tn, "+
				"    λy:num. "+
				"        bit_value((∃s:num. s < 1024 ∧ «cand»(y, s)) ⇒ "+
				"            (∃s:num. s < 1024 ∧ «cand»(y, s) ∧ «entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s)) ∧ "+
				"            (∀s:num. s < 1024 ∧ «cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s)))) ∧ "+
				"diag_program(m, "+
				"    1, "+
				"    1025 * Tw + 30728 * tn, "+
				"    λy:num. bit_value(¬(∃s:num. s < 1024 ∧ «cand»(y, s)) ⇒ «entry»(x(y), 8) = κ(y)))",
			By(
				positive,
				qBits,
				wideBits,
				narrowBits,
				wideRate,
				narrowRate,
				keys,
				record,
				RoundMergeTest.At(m, D, E, Tw, tn, w, q, κ, x)))
		merges := arg.Conjuncts(
			mergeTests,
			"the merged key is the least candidate",
			"without a candidate the key stays")
		merged, unmerged := merges[0], merges[1]
		otherKeys := arg.Have(
			"at each port, whether the key behind it is another",
			"∀i:num. i < 4 ⇒ diag_program(m, 1, 2 * Tw + 6 * tn, λy:num. bit_value(K(y, i) ≠ κ(y)))",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("i")
				port := c.Assume()
				key := c.Have(
					"the key behind port i",
					"diag_program(m, D, 0 * Tw + 1 * tn, λy:num. K(y, i))",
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
				padded := c.Have(
					"padded to the 2·Tw + 6·tn gates RoundFieldTests asks of a counted condition at a port",
					"1 * Tw + 3 * tn ≤ 2 * Tw + 6 * tn",
					ByArith())
				c.Show(
					"padded",
					By(
						otherKey,
						padded,
						gate_program.GatePadding.At(
							m,
							c.TermAs[Nat]("1"),
							c.TermAs[Nat]("1 * Tw + 3 * tn"),
							c.TermAs[Nat]("2 * Tw + 6 * tn"),
							c.TermAs[Fun[Nat, Nat]]("λy:num. bit_value(K(y, i) ≠ κ(y))"))))
			}))
		leaving := arg.Have(
			"field 5 counts the darts leaving the subtree and the cluster",
			"diag_program(m, "+
				"    1, "+
				"    16 * Tw + 143 * tn, "+
				"    λy:num. bit_value(«sums»(y, 5, Σ_{i<4} COND(K(y, i) ≠ κ(y), 1, 0))))",
			By(
				otherKeys,
				summing.At(arg.TermAs[Nat]("5"), arg.TermAs[Fun[Nat, Fun[Nat, Bool]]]("λy i:num. K(y, i) ≠ κ(y)"))))
		const6 := arg.Have(
			"field 6 agrees across edges",
			"diag_program(m, 1, 8 * Tw + 53 * tn, λy:num. bit_value(«const»(y, 6)))",
			By(agreeing.At(arg.TermAs[Nat]("6"))))
		root6 := arg.Have(
			"at the root, field 6 is field 5",
			"diag_program(m, 1, 0 * Tw + 10 * tn, λy:num. bit_value(«at root»(y, 5, 6)))",
			By(atRoot.At(arg.TermAs[Nat]("5"), arg.TermAs[Nat]("6"))))
		const7 := arg.Have(
			"field 7 agrees across edges",
			"diag_program(m, 1, 8 * Tw + 53 * tn, λy:num. bit_value(«const»(y, 7)))",
			By(agreeing.At(arg.TermAs[Nat]("7"))))
		const8 := arg.Have(
			"field 8 agrees across edges",
			"diag_program(m, 1, 8 * Tw + 53 * tn, λy:num. bit_value(«const»(y, 8)))",
			By(agreeing.At(arg.TermAs[Nat]("8"))))
		field0 := arg.Have(
			"the size here",
			"diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 0))",
			By(record))
		field6 := arg.Have(
			"the darts leaving the cluster",
			"diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 6))",
			By(record))
		field7 := arg.Have(
			"the load here",
			"diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 7))",
			By(record))
		scaledSmall := arg.Have(
			"Q times field 6 is a narrow word",
			"∀y:num. y < 2 ^ m ⇒ 2 ^ q * «entry»(x(y), 6) < 2 ^ E",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("y")
				c.Assume()
				c.Show(
					"below 2^E",
					ByArith(room, qw, quantile_separator.EntryBelow.At(w, c.TermAs[Nat]("x(y)"), c.TermAs[Nat]("6"))))
			}))
		scaled := arg.Have(
			"Q times the darts leaving the cluster",
			"diag_program(m, E, 0 * Tw + 2 * tn, λy:num. 2 ^ q * «entry»(x(y), 6))",
			By(
				positive,
				rates,
				narrowRate,
				field6,
				scaledSmall,
				gate_program.RatedShiftProgram.At(
					m,
					E,
					Tw,
					tn,
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("q"),
					arg.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 6)"))))
		loadSmall := arg.Have(
			"the size plus that is a narrow word",
			"∀y:num. y < 2 ^ m ⇒ «entry»(x(y), 0) + 2 ^ q * «entry»(x(y), 6) < 2 ^ E",
			Derive(func(c *Argument) {
				c.FixAs[Nat]("y")
				c.Assume()
				c.Show(
					"below 2^E",
					ByArith(
						room,
						qw,
						quantile_separator.EntryBelow.At(w, c.TermAs[Nat]("x(y)"), c.TermAs[Nat]("0")),
						quantile_separator.EntryBelow.At(w, c.TermAs[Nat]("x(y)"), c.TermAs[Nat]("6"))))
			}))
		load := arg.Have(
			"the size plus Q times the leaving darts",
			"diag_program(m, E, 0 * Tw + 4 * tn, λy:num. «entry»(x(y), 0) + 2 ^ q * «entry»(x(y), 6))",
			By(
				rates,
				narrowRate,
				field0,
				scaled,
				loadSmall,
				gate_program.RatedSumProgram.At(
					m,
					E,
					Tw,
					tn,
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("2"),
					arg.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 0)"),
					arg.TermAs[Fun[Nat, Nat]]("λy:num. 2 ^ q * «entry»(x(y), 6)"))))
		loadField := arg.Have(
			"whether field 7 is the load",
			"diag_program(m, "+
				"    1, "+
				"    0 * Tw + 6 * tn, "+
				"    λy:num. bit_value(«entry»(x(y), 7) = «entry»(x(y), 0) + 2 ^ q * «entry»(x(y), 6)))",
			By(
				rates,
				narrowRate,
				field7,
				load,
				gate_program.RatedEqualTestNarrow.At(
					m,
					E,
					Tw,
					tn,
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("4"),
					arg.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 7)"),
					arg.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 0) + 2 ^ q * «entry»(x(y), 6)"))))
		unfolded := arg.Have(
			"they are the round test, unfolded",
			Statement{
				Binders: "∀y:num.",
				Hypotheses: []string{
					"y < 2 ^ m",
				},
				Conclusion: "port_tree_test(2 ^ w, " +
					"    a(y), " +
					"    rem(x(y), 2 ^ (5 * w)), " +
					"    P(y), " +
					"    λi:num. COND(K(y, i) = κ(y), N(y, i), a(y)), " +
					"    λi:num. rem(X(y, i), 2 ^ (5 * w))) ∧ " +
					"«sums»(y, 5, Σ_{i<4} COND(K(y, i) ≠ κ(y), 1, 0)) ∧ " +
					"«const»(y, 6) ∧ " +
					"«at root»(y, 5, 6) ∧ " +
					"«const»(y, 7) ∧ " +
					"«entry»(x(y), 7) = «entry»(x(y), 0) + 2 ^ q * «entry»(x(y), 6) ∧ " +
					"«const»(y, 8) ∧ " +
					"(∀s:num. s < 1024 ⇒ «slot»(y, s)) ∧ " +
					"((∃s:num. s < 1024 ∧ «cand»(y, s)) ⇒ " +
					"    (∃s:num. s < 1024 ∧ «cand»(y, s) ∧ «entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s)) ∧ " +
					"    (∀s:num. s < 1024 ∧ «cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s))) ∧ " +
					"(¬(∃s:num. s < 1024 ∧ «cand»(y, s)) ⇒ «entry»(x(y), 8) = κ(y)) ⇔ " +
					"port_round_test(2 ^ q, w, a(y), κ(y), x(y), P(y), N(y), K(y), X(y))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("y")
				b.Assume()
				b.Show(
					"the definition of the round test at Q = 2^q",
					By(quantile_separator.PortRoundTestDef.At(
						b.TermAs[Nat]("2 ^ q"),
						w,
						b.TermAs[Nat]("a(y)"),
						b.TermAs[Nat]("κ(y)"),
						b.TermAs[Nat]("x(y)"),
						b.TermAs[Fun[Nat, Nat]]("P(y)"),
						b.TermAs[Fun[Nat, Nat]]("N(y)"),
						b.TermAs[Fun[Nat, Nat]]("K(y)"),
						b.TermAs[Fun[Nat, Nat]]("X(y)"))))
			}))
		arg.Let(
			"tree",
			arg.TermAs[Fun[Nat, Bool]](
				"λy:num. "+
					"    port_tree_test(2 ^ w, "+
					"        a(y), "+
					"        rem(x(y), 2 ^ (5 * w)), "+
					"        P(y), "+
					"        λi:num. COND(K(y, i) = κ(y), N(y, i), a(y)), "+
					"        λi:num. rem(X(y, i), 2 ^ (5 * w)))"))
		arg.Let(
			"leaving", arg.TermAs[Fun[Nat, Bool]]("λy:num. «sums»(y, 5, Σ_{i<4} COND(K(y, i) ≠ κ(y), 1, 0))"))
		arg.Let("leavingAgree", arg.TermAs[Fun[Nat, Bool]]("λy:num. «const»(y, 6)"))
		arg.Let("leavingTotal", arg.TermAs[Fun[Nat, Bool]]("λy:num. «at root»(y, 5, 6)"))
		arg.Let("loadAgrees", arg.TermAs[Fun[Nat, Bool]]("λy:num. «const»(y, 7)"))
		arg.Let(
			"loadSum",
			arg.TermAs[Fun[Nat, Bool]](
				"λy:num. «entry»(x(y), 7) = «entry»(x(y), 0) + 2 ^ q * «entry»(x(y), 6)"))
		arg.Let("mergedAgrees", arg.TermAs[Fun[Nat, Bool]]("λy:num. «const»(y, 8)"))
		arg.Let("slotTests", arg.TermAs[Fun[Nat, Bool]]("λy:num. (∀s:num. s < 1024 ⇒ «slot»(y, s))"))
		arg.Let(
			"leastCandidate",
			arg.TermAs[Fun[Nat, Bool]](
				"λy:num. "+
					"    ((∃s:num. s < 1024 ∧ «cand»(y, s)) ⇒ "+
					"        (∃s:num. s < 1024 ∧ «cand»(y, s) ∧ «entry»(x(y), 8) = «entry»(x(y), 9 + 7 * s)) ∧ "+
					"        (∀s:num. s < 1024 ∧ «cand»(y, s) ⇒ «entry»(x(y), 8) ≤ «entry»(x(y), 9 + 7 * s)))"))
		arg.Let(
			"stays",
			arg.TermAs[Fun[Nat, Bool]](
				"λy:num. (¬(∃s:num. s < 1024 ∧ «cand»(y, s)) ⇒ «entry»(x(y), 8) = κ(y))"))
		upTo2 := arg.Have(
			"and the leaving darts",
			"diag_program(m, 1, 51 * Tw + 561 * tn, λy:num. bit_value(tree(y) ∧ leaving(y)))",
			By(
				rates,
				tree,
				leaving,
				gate_program.RatedAndTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("35"),
					arg.TermAs[Nat]("417"),
					arg.TermAs[Nat]("16"),
					arg.TermAs[Nat]("143"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. tree(y)"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. leaving(y)"))))
		upTo3 := arg.Have(
			"and field 6 agrees",
			"diag_program(m, 1, 59 * Tw + 615 * tn, λy:num. bit_value(tree(y) ∧ leaving(y) ∧ leavingAgree(y)))",
			By(
				rates,
				upTo2,
				const6,
				gate_program.RatedAndTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("51"),
					arg.TermAs[Nat]("561"),
					arg.TermAs[Nat]("8"),
					arg.TermAs[Nat]("53"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. tree(y) ∧ leaving(y)"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. leavingAgree(y)"))))
		upTo4 := arg.Have(
			"and field 6 at the root",
			"diag_program(m, "+
				"    1, "+
				"    59 * Tw + 626 * tn, "+
				"    λy:num. bit_value(tree(y) ∧ leaving(y) ∧ leavingAgree(y) ∧ leavingTotal(y)))",
			By(
				rates,
				upTo3,
				root6,
				gate_program.RatedAndTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("59"),
					arg.TermAs[Nat]("615"),
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("10"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. tree(y) ∧ leaving(y) ∧ leavingAgree(y)"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. leavingTotal(y)"))))
		upTo5 := arg.Have(
			"and field 7 agrees",
			"diag_program(m, "+
				"    1, "+
				"    67 * Tw + 680 * tn, "+
				"    λy:num. bit_value(tree(y) ∧ leaving(y) ∧ leavingAgree(y) ∧ leavingTotal(y) ∧ loadAgrees(y)))",
			By(
				rates,
				upTo4,
				const7,
				gate_program.RatedAndTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("59"),
					arg.TermAs[Nat]("626"),
					arg.TermAs[Nat]("8"),
					arg.TermAs[Nat]("53"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. tree(y) ∧ leaving(y) ∧ leavingAgree(y) ∧ leavingTotal(y)"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. loadAgrees(y)"))))
		upTo6 := arg.Have(
			"and the load",
			"diag_program(m, "+
				"    1, "+
				"    67 * Tw + 687 * tn, "+
				"    λy:num. "+
				"        bit_value(tree(y) ∧ "+
				"            leaving(y) ∧ "+
				"            leavingAgree(y) ∧ "+
				"            leavingTotal(y) ∧ "+
				"            loadAgrees(y) ∧ "+
				"            loadSum(y)))",
			By(
				rates,
				upTo5,
				loadField,
				gate_program.RatedAndTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("67"),
					arg.TermAs[Nat]("680"),
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("6"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. tree(y) ∧ leaving(y) ∧ leavingAgree(y) ∧ leavingTotal(y) ∧ loadAgrees(y)"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. loadSum(y)"))))
		upTo7 := arg.Have(
			"and field 8 agrees",
			"diag_program(m, "+
				"    1, "+
				"    75 * Tw + 741 * tn, "+
				"    λy:num. "+
				"        bit_value(tree(y) ∧ "+
				"            leaving(y) ∧ "+
				"            leavingAgree(y) ∧ "+
				"            leavingTotal(y) ∧ "+
				"            loadAgrees(y) ∧ "+
				"            loadSum(y) ∧ "+
				"            mergedAgrees(y)))",
			By(
				rates,
				upTo6,
				const8,
				gate_program.RatedAndTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("67"),
					arg.TermAs[Nat]("687"),
					arg.TermAs[Nat]("8"),
					arg.TermAs[Nat]("53"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. tree(y) ∧ leaving(y) ∧ leavingAgree(y) ∧ leavingTotal(y) ∧ loadAgrees(y) ∧ loadSum(y)"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. mergedAgrees(y)"))))
		upTo8 := arg.Have(
			"and the slots",
			"diag_program(m, "+
				"    1, "+
				"    81995 * Tw + 750311 * tn, "+
				"    λy:num. "+
				"        bit_value(tree(y) ∧ "+
				"            leaving(y) ∧ "+
				"            leavingAgree(y) ∧ "+
				"            leavingTotal(y) ∧ "+
				"            loadAgrees(y) ∧ "+
				"            loadSum(y) ∧ "+
				"            mergedAgrees(y) ∧ "+
				"            slotTests(y)))",
			By(
				rates,
				upTo7,
				slots,
				gate_program.RatedAndTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("75"),
					arg.TermAs[Nat]("741"),
					arg.TermAs[Nat]("81920"),
					arg.TermAs[Nat]("749569"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. "+
							"    tree(y) ∧ "+
							"    leaving(y) ∧ "+
							"    leavingAgree(y) ∧ "+
							"    leavingTotal(y) ∧ "+
							"    loadAgrees(y) ∧ "+
							"    loadSum(y) ∧ "+
							"    mergedAgrees(y)"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. slotTests(y)"))))
		upTo9 := arg.Have(
			"and the merged key",
			"diag_program(m, "+
				"    1, "+
				"    85067 * Tw + 852721 * tn, "+
				"    λy:num. "+
				"        bit_value(tree(y) ∧ "+
				"            leaving(y) ∧ "+
				"            leavingAgree(y) ∧ "+
				"            leavingTotal(y) ∧ "+
				"            loadAgrees(y) ∧ "+
				"            loadSum(y) ∧ "+
				"            mergedAgrees(y) ∧ "+
				"            slotTests(y) ∧ "+
				"            leastCandidate(y)))",
			By(
				rates,
				upTo8,
				merged,
				gate_program.RatedAndTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("81995"),
					arg.TermAs[Nat]("750311"),
					arg.TermAs[Nat]("3072"),
					arg.TermAs[Nat]("102409"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. "+
							"    tree(y) ∧ "+
							"    leaving(y) ∧ "+
							"    leavingAgree(y) ∧ "+
							"    leavingTotal(y) ∧ "+
							"    loadAgrees(y) ∧ "+
							"    loadSum(y) ∧ "+
							"    mergedAgrees(y) ∧ "+
							"    slotTests(y)"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. leastCandidate(y)"))))
		upTo10 := arg.Have(
			"and the key without a candidate",
			"diag_program(m, "+
				"    1, "+
				"    86092 * Tw + 883450 * tn, "+
				"    λy:num. "+
				"        bit_value(tree(y) ∧ "+
				"            leaving(y) ∧ "+
				"            leavingAgree(y) ∧ "+
				"            leavingTotal(y) ∧ "+
				"            loadAgrees(y) ∧ "+
				"            loadSum(y) ∧ "+
				"            mergedAgrees(y) ∧ "+
				"            slotTests(y) ∧ "+
				"            leastCandidate(y) ∧ "+
				"            stays(y)))",
			By(
				rates,
				upTo9,
				unmerged,
				gate_program.RatedAndTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("85067"),
					arg.TermAs[Nat]("852721"),
					arg.TermAs[Nat]("1025"),
					arg.TermAs[Nat]("30728"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. "+
							"    tree(y) ∧ "+
							"    leaving(y) ∧ "+
							"    leavingAgree(y) ∧ "+
							"    leavingTotal(y) ∧ "+
							"    loadAgrees(y) ∧ "+
							"    loadSum(y) ∧ "+
							"    mergedAgrees(y) ∧ "+
							"    slotTests(y) ∧ "+
							"    leastCandidate(y)"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. stays(y)"))))
		arg.Show(
			"so the program tests the round",
			By(
				upTo10,
				unfolded,
				gate_program.TestAgrees.At(
					m,
					arg.TermAs[Nat]("86092 * Tw + 883450 * tn"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. "+
							"    tree(y) ∧ "+
							"    leaving(y) ∧ "+
							"    leavingAgree(y) ∧ "+
							"    leavingTotal(y) ∧ "+
							"    loadAgrees(y) ∧ "+
							"    loadSum(y) ∧ "+
							"    mergedAgrees(y) ∧ "+
							"    slotTests(y) ∧ "+
							"    leastCandidate(y) ∧ "+
							"    stays(y)"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. port_round_test(2 ^ q, w, a(y), κ(y), x(y), P(y), N(y), K(y), X(y))"))))
	}),
})}
