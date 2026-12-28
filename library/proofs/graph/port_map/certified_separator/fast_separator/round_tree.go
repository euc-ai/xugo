package fast_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/port_tree_label"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/quantile_separator"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/words/gate_program"
	"github.com/euc-ai/xugo/library/registry"
)

// ParentPortTest — the parent port p of a tree label, the first port that is an edge one
// level up, read as two tests over the four ports: some port below 4 is p and is such an
// edge, and no port before p is one.
var ParentPortTest = parentPortTestThm{family.Add(registry.ProofEntry{
	Name: "ParentPortTest",
	Key:  "prop_d513fe409de7d566",
	Build: family.Theorem(Statement{
		Binders: "∀p d:num. ∀ok:(num → bool). ∀h:(num → num).",
		Conclusion: "(∃i:num. i < 4 ∧ (i = p ∧ ok(i) ∧ h(i) + 1 = d)) ∧ " +
			"(∀i:num. i < 4 ⇒ (i < p ∧ ok(i) ⇒ ¬(h(i) + 1 = d))) ⇔ " +
			"p < 4 ∧ ok(p) ∧ h(p) + 1 = d ∧ (∀i:num. i < p ∧ ok(i) ⇒ h(i) + 1 ≠ d)",
	}, func(arg *Argument, p, d *Expr[Nat], ok *Arrow[Nat, Bool], h *Arrow[Nat, Nat]) {
		arg.Iff()
		arg.Forward(
			"the port found is p, and the ports before p are below 4",
			func(b *Argument, tests Fact) {
				parts := b.Conjuncts(
					tests,
					"some port is p",
					"no earlier edge is one level up")
				_, found := b.Unpack(parts[0], "j")
				atP := b.Have(
					"p is below 4, an edge, one level up",
					"p < 4 ∧ ok(p) ∧ h(p) + 1 = d",
					By(Normalized, found))
				before := b.Have(
					"the ports before p are below 4",
					"∀j:num. j < p ⇒ j < 4",
					ByArith(atP))
				b.Show(
					"no earlier edge is one level up",
					By(atP, before, parts[1]))
			})
		arg.Backward(
			"p itself is the port found",
			func(b *Argument, rule Fact) {
				b.Show(
					"p is below 4, and the earlier ports are those below p",
					By(rule))
			})
	}),
})}

// RoundTreeEdgeTest — the tree test's condition across the cluster's edges, as a program on
// an input that reads the round's fields: at each of the four ports that is an edge, the
// record behind it has the root and the size of the record here, and the depth drops by at
// most one from it to here.
var RoundTreeEdgeTest = roundTreeEdgeTestThm{family.Add(registry.ProofEntry{
	Name: "RoundTreeEdgeTest",
	Key:  "prop_730cd983e3cc29ff",
	Build: family.Theorem(Statement{
		Binders: "∀m D E Tw tn w:num. ∀a κ x:(num → num). ∀P N K X:(num → num → num).",
		Hypotheses: []string{
			"port_round_inputs(m, D, E, Tw, tn, w, a, κ, x, P, N, K, X)",
		},
		Conclusion: "diag_program(m, " +
			"    1, " +
			"    4 * 2 * Tw + (4 * (24 + 1) + 1) * tn, " +
			"    λy:num. " +
			"        bit_value(∀i:num. " +
			"                i < 4 ⇒ " +
			"                («edge»(y, i) ⇒ " +
			"                    «entry»(X(y, i), 1) = «entry»(x(y), 1) ∧ " +
			"                    «entry»(X(y, i), 0) = «entry»(x(y), 0) ∧ " +
			"                    ¬(«entry»(X(y, i), 2) + 1 < «entry»(x(y), 2)))))",
		Abbrev: Abbrev{
			{Name: "narrow entry", Text: "λz:(num → num). λj:num. " +
				"    diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(z(y), j))"},
			{Name: "edge", Text: "λy i:num. K(y, i) = κ(y) ∧ N(y, i) ≠ a(y)"},
		},
	}, func(
		arg *Argument,
		m, D, E, Tw, tn, w *Expr[Nat],
		a, κ, x *Arrow[Nat, Nat],
		P, N, K, X *Arrow2[Nat, Nat, Nat],
		inputs Fact,
	) {
		positive, _, narrowBits, _, narrowRate, _, _, record, ports := roundInputs(arg, inputs)
		rates := arg.Have(
			"a gate fits in the narrow unit, and narrow words have bits",
			"514 ≤ tn ∧ 0 < E",
			ByArith(narrowRate, narrowBits))
		room := arg.Have(
			"a narrow word holds 4096·(2^w)²",
			"4096 * (2 ^ w * 2 ^ w) ≤ 2 ^ E",
			By(narrowBits, quantile_separator.NarrowWordRoom.At(w, E)))
		entries := arg.Have(
			"every field is below 2^w",
			"∀z j:num. «entry»(z, j) < 2 ^ w",
			By(At(quantile_separator.EntryBelow, w)))
		tests := arg.Have(
			"the test of being an edge of the cluster, at each port",
			"∀i:num. i < 4 ⇒ diag_program(m, 1, 2 * Tw + 6 * tn, λy:num. bit_value(«edge»(y, i)))",
			By(inputs, RoundPortTests.At(m, D, E, Tw, tn, w, a, κ, x, P, N, K, X)))
		fields := arg.Have(
			"the size, root and depth of the record",
			"«narrow entry»(x, 0) ∧ «narrow entry»(x, 1) ∧ «narrow entry»(x, 2)",
			By(record))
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
		perEdge := arg.Have(
			"across each edge the root and size agree and the depth drops by at most one",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i < 4",
				},
				Conclusion: "diag_program(m, " +
					"    1, " +
					"    2 * Tw + 24 * tn, " +
					"    λy:num. " +
					"        bit_value(«edge»(y, i) ⇒ " +
					"            «entry»(X(y, i), 1) = «entry»(x(y), 1) ∧ " +
					"            «entry»(X(y, i), 0) = «entry»(x(y), 0) ∧ " +
					"            ¬(«entry»(X(y, i), 2) + 1 < «entry»(x(y), 2))))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				below := b.Assume()
				behind := b.Have(
					"the size, root and depth of the record behind port i",
					"«narrow entry»(λy:num. X(y, i), 0) ∧ "+
						"«narrow entry»(λy:num. X(y, i), 1) ∧ "+
						"«narrow entry»(λy:num. X(y, i), 2)",
					By(ports, below))
				edge := b.Have(
					"whether port i is an edge",
					"diag_program(m, 1, 2 * Tw + 6 * tn, λy:num. bit_value(«edge»(y, i)))",
					By(tests, below))
				sameRoot := b.Have(
					"whether the root behind it is the same",
					"diag_program(m, 1, 0 * Tw + 3 * tn, λy:num. bit_value(«entry»(X(y, i), 1) = «entry»(x(y), 1)))",
					By(
						rates,
						narrowRate,
						behind,
						fields,
						gate_program.RatedEqualTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(X(y, i), 1)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 1)"))))
				sameSize := b.Have(
					"whether the size behind it is the same",
					"diag_program(m, 1, 0 * Tw + 3 * tn, λy:num. bit_value(«entry»(X(y, i), 0) = «entry»(x(y), 0)))",
					By(
						rates,
						narrowRate,
						behind,
						fields,
						gate_program.RatedEqualTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(X(y, i), 0)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 0)"))))
				small := b.Have(
					"the depth behind it, plus one, is a narrow word",
					"∀y:num. y < 2 ^ m ⇒ «entry»(X(y, i), 2) + 1 < 2 ^ E",
					ByArith(entries, room))
				next := b.Have(
					"the depth behind it plus one",
					"diag_program(m, E, 0 * Tw + 4 * tn, λy:num. «entry»(X(y, i), 2) + 1)",
					By(
						rates,
						narrowRate,
						behind,
						constants,
						small,
						gate_program.RatedSumProgram.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("2"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(X(y, i), 2)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. 1"))))
				tooDeep := b.Have(
					"whether the depth here is more than one beyond it",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 6 * tn, "+
						"    λy:num. bit_value(«entry»(X(y, i), 2) + 1 < «entry»(x(y), 2)))",
					By(
						rates,
						narrowRate,
						next,
						fields,
						gate_program.RatedLessTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("4"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(X(y, i), 2) + 1"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 2)"))))
				shallow := b.Have(
					"whether it is not",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 7 * tn, "+
						"    λy:num. bit_value(¬(«entry»(X(y, i), 2) + 1 < «entry»(x(y), 2))))",
					By(
						positive,
						rates,
						tooDeep,
						gate_program.RatedNotTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("6"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(X(y, i), 2) + 1 < «entry»(x(y), 2)"))))
				same := b.Have(
					"whether root and size agree",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 7 * tn, "+
						"    λy:num. "+
						"        bit_value( "+
						"            «entry»(X(y, i), 1) = «entry»(x(y), 1) ∧ «entry»(X(y, i), 0) = «entry»(x(y), 0)))",
					By(
						rates,
						sameRoot,
						sameSize,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("3"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("3"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(X(y, i), 1) = «entry»(x(y), 1)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(X(y, i), 0) = «entry»(x(y), 0)"))))
				agrees := b.Have(
					"whether all three hold",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 15 * tn, "+
						"    λy:num. "+
						"        bit_value(«entry»(X(y, i), 1) = «entry»(x(y), 1) ∧ "+
						"            «entry»(X(y, i), 0) = «entry»(x(y), 0) ∧ "+
						"            ¬(«entry»(X(y, i), 2) + 1 < «entry»(x(y), 2))))",
					By(
						rates,
						same,
						shallow,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("7"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("7"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. «entry»(X(y, i), 1) = «entry»(x(y), 1) ∧ «entry»(X(y, i), 0) = «entry»(x(y), 0)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. ¬(«entry»(X(y, i), 2) + 1 < «entry»(x(y), 2))"))))
				b.Show(
					"at an edge",
					By(
						positive,
						rates,
						edge,
						agrees,
						gate_program.RatedImpliesTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("2"),
							b.TermAs[Nat]("6"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("15"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «edge»(y, i)"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. "+
									"    «entry»(X(y, i), 1) = «entry»(x(y), 1) ∧ "+
									"    «entry»(X(y, i), 0) = «entry»(x(y), 0) ∧ "+
									"    ¬(«entry»(X(y, i), 2) + 1 < «entry»(x(y), 2))"))))
			}))
		arg.Show(
			"the agreement across all four ports",
			By(
				positive,
				rates,
				perEdge,
				gate_program.RatedForallTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("2"),
					arg.TermAs[Nat]("24"),
					arg.TermAs[Fun[Nat, Fun[Nat, Bool]]](
						"λi y:num. "+
							"    «edge»(y, i) ⇒ "+
							"    «entry»(X(y, i), 1) = «entry»(x(y), 1) ∧ "+
							"    «entry»(X(y, i), 0) = «entry»(x(y), 0) ∧ "+
							"    ¬(«entry»(X(y, i), 2) + 1 < «entry»(x(y), 2))"),
					arg.TermAs[Nat]("4"))))
	}),
})}

// RoundTreeParentTest — the tree test's parent condition, as a program on an input that reads
// the round's fields: below the root, the parent port is an edge whose record is one level up
// and no earlier port is such an edge, the two tests over the four ports ParentPortTest reads
// as the first edge one level up.
var RoundTreeParentTest = roundTreeParentTestThm{family.Add(registry.ProofEntry{
	Name: "RoundTreeParentTest",
	Key:  "prop_a7e5e61390c3ae9",
	Build: family.Theorem(Statement{
		Binders: "∀m D E Tw tn w:num. ∀a κ x:(num → num). ∀P N K X:(num → num → num).",
		Hypotheses: []string{
			"port_round_inputs(m, D, E, Tw, tn, w, a, κ, x, P, N, K, X)",
		},
		Conclusion: "diag_program(m, " +
			"    1, " +
			"    16 * Tw + (4 + 172 + 3) * tn, " +
			"    λy:num. " +
			"        bit_value(0 < «entry»(x(y), 2) ⇒ " +
			"            (∃i:num. " +
			"                i < 4 ∧ " +
			"                (i = «entry»(x(y), 3) ∧ " +
			"                    «edge»(y, i) ∧ " +
			"                    «entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))) ∧ " +
			"            (∀i:num. " +
			"                i < 4 ⇒ " +
			"                (i < «entry»(x(y), 3) ∧ «edge»(y, i) ⇒ " +
			"                    ¬(«entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))))))",
		Abbrev: Abbrev{
			{Name: "narrow entry", Text: "λz:(num → num). λj:num. " +
				"    diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(z(y), j))"},
			{Name: "edge", Text: "λy i:num. K(y, i) = κ(y) ∧ N(y, i) ≠ a(y)"},
		},
	}, func(
		arg *Argument,
		m, D, E, Tw, tn, w *Expr[Nat],
		a, κ, x *Arrow[Nat, Nat],
		P, N, K, X *Arrow2[Nat, Nat, Nat],
		inputs Fact,
	) {
		positive, _, narrowBits, _, narrowRate, _, _, record, ports := roundInputs(arg, inputs)
		rates := arg.Have(
			"a gate fits in the narrow unit, and narrow words have bits",
			"514 ≤ tn ∧ 0 < E",
			ByArith(narrowRate, narrowBits))
		room := arg.Have(
			"a narrow word holds 4096·(2^w)²",
			"4096 * (2 ^ w * 2 ^ w) ≤ 2 ^ E",
			By(narrowBits, quantile_separator.NarrowWordRoom.At(w, E)))
		entries := arg.Have(
			"every field is below 2^w",
			"∀z j:num. «entry»(z, j) < 2 ^ w",
			By(At(quantile_separator.EntryBelow, w)))
		tests := arg.Have(
			"the test of being an edge of the cluster, at each port",
			"∀i:num. i < 4 ⇒ diag_program(m, 1, 2 * Tw + 6 * tn, λy:num. bit_value(«edge»(y, i)))",
			By(inputs, RoundPortTests.At(m, D, E, Tw, tn, w, a, κ, x, P, N, K, X)))
		fields := arg.Have(
			"the depth and parent port of the record",
			"«narrow entry»(x, 2) ∧ «narrow entry»(x, 3)",
			By(record))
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
		deep := arg.Have(
			"whether the depth is positive",
			"diag_program(m, 1, 0 * Tw + 4 * tn, λy:num. bit_value(0 < «entry»(x(y), 2)))",
			By(
				rates,
				narrowRate,
				constants,
				fields,
				gate_program.RatedLessTestNarrow.At(
					m,
					E,
					Tw,
					tn,
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("2"),
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("1"),
					arg.TermAs[Fun[Nat, Nat]]("λy:num. 0"),
					arg.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 2)"))))
		parentTests := arg.Have(
			"at each port, whether it is the parent port, and whether it is an earlier one",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i < 4",
				},
				Conclusion: "diag_program(m, " +
					"    1, " +
					"    2 * Tw + 18 * tn, " +
					"    λy:num. " +
					"        bit_value(i = «entry»(x(y), 3) ∧ " +
					"            «edge»(y, i) ∧ " +
					"            «entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))) ∧ " +
					"diag_program(m, " +
					"    1, " +
					"    2 * Tw + 21 * tn, " +
					"    λy:num. " +
					"        bit_value( " +
					"            i < «entry»(x(y), 3) ∧ «edge»(y, i) ⇒ ¬(«entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				below := b.Assume()
				behind := b.Have(
					"the depth behind port i",
					"«narrow entry»(λy:num. X(y, i), 2)",
					By(ports, below))
				edge := b.Have(
					"whether port i is an edge",
					"diag_program(m, 1, 2 * Tw + 6 * tn, λy:num. bit_value(«edge»(y, i)))",
					By(tests, below))
				index := b.Have(
					"the constant i",
					"diag_program(m, E, 0 * Tw + 2 * tn, λy:num. i)",
					ByArith(positive, rates, narrowRate, room, below, gate_program.RatedConstant.At(m, E, Tw, tn, i)))
				small := b.Have(
					"the depth behind it, plus one, is a narrow word",
					"∀y:num. y < 2 ^ m ⇒ «entry»(X(y, i), 2) + 1 < 2 ^ E",
					ByArith(entries, room))
				next := b.Have(
					"the depth behind it plus one",
					"diag_program(m, E, 0 * Tw + 4 * tn, λy:num. «entry»(X(y, i), 2) + 1)",
					By(
						rates,
						narrowRate,
						behind,
						constants,
						small,
						gate_program.RatedSumProgram.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("2"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(X(y, i), 2)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. 1"))))
				upward := b.Have(
					"whether the depth drops by one to it",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 6 * tn, "+
						"    λy:num. bit_value(«entry»(X(y, i), 2) + 1 = «entry»(x(y), 2)))",
					By(
						rates,
						narrowRate,
						next,
						fields,
						gate_program.RatedEqualTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("4"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(X(y, i), 2) + 1"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 2)"))))
				isPort := b.Have(
					"whether i is the parent port",
					"diag_program(m, 1, 0 * Tw + 4 * tn, λy:num. bit_value(i = «entry»(x(y), 3)))",
					By(
						rates,
						narrowRate,
						index,
						fields,
						gate_program.RatedEqualTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("2"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. i"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 3)"))))
				earlier := b.Have(
					"whether i is before the parent port",
					"diag_program(m, 1, 0 * Tw + 4 * tn, λy:num. bit_value(i < «entry»(x(y), 3)))",
					By(
						rates,
						narrowRate,
						index,
						fields,
						gate_program.RatedLessTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("2"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. i"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 3)"))))
				portEdge := b.Have(
					"the parent port, an edge",
					"diag_program(m, 1, 2 * Tw + 11 * tn, λy:num. bit_value(i = «entry»(x(y), 3) ∧ «edge»(y, i)))",
					By(
						rates,
						isPort,
						edge,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("4"),
							b.TermAs[Nat]("2"),
							b.TermAs[Nat]("6"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. i = «entry»(x(y), 3)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «edge»(y, i)"))))
				parent := b.Have(
					"the parent port, an edge one level up",
					"diag_program(m, "+
						"    1, "+
						"    2 * Tw + 18 * tn, "+
						"    λy:num. "+
						"        bit_value( "+
						"            i = «entry»(x(y), 3) ∧ «edge»(y, i) ∧ «entry»(X(y, i), 2) + 1 = «entry»(x(y), 2)))",
					By(
						rates,
						portEdge,
						upward,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("2"),
							b.TermAs[Nat]("11"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("6"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. i = «entry»(x(y), 3) ∧ «edge»(y, i)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(X(y, i), 2) + 1 = «entry»(x(y), 2)"))))
				earlierEdge := b.Have(
					"an earlier edge",
					"diag_program(m, 1, 2 * Tw + 11 * tn, λy:num. bit_value(i < «entry»(x(y), 3) ∧ «edge»(y, i)))",
					By(
						rates,
						earlier,
						edge,
						gate_program.RatedAndTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("4"),
							b.TermAs[Nat]("2"),
							b.TermAs[Nat]("6"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. i < «entry»(x(y), 3)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «edge»(y, i)"))))
				notUp := b.Have(
					"whether the depth does not drop by one to it",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 7 * tn, "+
						"    λy:num. bit_value(¬(«entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))))",
					By(
						positive,
						rates,
						upward,
						gate_program.RatedNotTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("6"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(X(y, i), 2) + 1 = «entry»(x(y), 2)"))))
				first := b.Have(
					"an earlier edge is not one level up",
					"diag_program(m, "+
						"    1, "+
						"    2 * Tw + 21 * tn, "+
						"    λy:num. "+
						"        bit_value( "+
						"            i < «entry»(x(y), 3) ∧ «edge»(y, i) ⇒ ¬(«entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))))",
					By(
						positive,
						rates,
						earlierEdge,
						notUp,
						gate_program.RatedImpliesTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("2"),
							b.TermAs[Nat]("11"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("7"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. i < «entry»(x(y), 3) ∧ «edge»(y, i)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. ¬(«entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))"))))
				b.Show(
					"both tests at port i",
					By(parent, first))
			}))
		somePort := arg.Have(
			"some port is the parent port, an edge one level up",
			"diag_program(m, "+
				"    1, "+
				"    8 * Tw + 82 * tn, "+
				"    λy:num. "+
				"        bit_value(∃i:num. "+
				"                i < 4 ∧ "+
				"                (i = «entry»(x(y), 3) ∧ "+
				"                    «edge»(y, i) ∧ "+
				"                    «entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))))",
			By(
				positive,
				rates,
				parentTests,
				gate_program.RatedExistsTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("2"),
					arg.TermAs[Nat]("18"),
					arg.TermAs[Fun[Nat, Fun[Nat, Bool]]](
						"λi y:num. i = «entry»(x(y), 3) ∧ «edge»(y, i) ∧ «entry»(X(y, i), 2) + 1 = «entry»(x(y), 2)"),
					arg.TermAs[Nat]("4"))))
		firstPort := arg.Have(
			"no earlier edge is one level up",
			"diag_program(m, "+
				"    1, "+
				"    8 * Tw + 89 * tn, "+
				"    λy:num. "+
				"        bit_value(∀i:num. "+
				"                i < 4 ⇒ "+
				"                (i < «entry»(x(y), 3) ∧ «edge»(y, i) ⇒ "+
				"                    ¬(«entry»(X(y, i), 2) + 1 = «entry»(x(y), 2)))))",
			By(
				positive,
				rates,
				parentTests,
				gate_program.RatedForallTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("2"),
					arg.TermAs[Nat]("21"),
					arg.TermAs[Fun[Nat, Fun[Nat, Bool]]](
						"λi y:num. i < «entry»(x(y), 3) ∧ «edge»(y, i) ⇒ ¬(«entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))"),
					arg.TermAs[Nat]("4"))))
		parentPort := arg.Have(
			"whether the parent port is the first edge one level up",
			"diag_program(m, "+
				"    1, "+
				"    16 * Tw + 172 * tn, "+
				"    λy:num. "+
				"        bit_value((∃i:num. "+
				"                i < 4 ∧ "+
				"                (i = «entry»(x(y), 3) ∧ "+
				"                    «edge»(y, i) ∧ "+
				"                    «entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))) ∧ "+
				"            (∀i:num. "+
				"                i < 4 ⇒ "+
				"                (i < «entry»(x(y), 3) ∧ «edge»(y, i) ⇒ "+
				"                    ¬(«entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))))))",
			By(
				rates,
				somePort,
				firstPort,
				gate_program.RatedAndTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("8"),
					arg.TermAs[Nat]("82"),
					arg.TermAs[Nat]("8"),
					arg.TermAs[Nat]("89"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. ∃i:num. "+
							"    i < 4 ∧ (i = «entry»(x(y), 3) ∧ «edge»(y, i) ∧ «entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. ∀i:num. "+
							"    i < 4 ⇒ "+
							"    (i < «entry»(x(y), 3) ∧ «edge»(y, i) ⇒ ¬(«entry»(X(y, i), 2) + 1 = «entry»(x(y), 2)))"))))
		arg.Show(
			"below the root, the parent port is the first edge one level up",
			By(
				positive,
				rates,
				deep,
				parentPort,
				gate_program.RatedImpliesTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("4"),
					arg.TermAs[Nat]("16"),
					arg.TermAs[Nat]("172"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. 0 < «entry»(x(y), 2)"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. "+
							"    (∃i:num. "+
							"        i < 4 ∧ "+
							"        (i = «entry»(x(y), 3) ∧ «edge»(y, i) ∧ «entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))) ∧ "+
							"    (∀i:num. "+
							"        i < 4 ⇒ "+
							"        (i < «entry»(x(y), 3) ∧ «edge»(y, i) ⇒ ¬(«entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))))"))))
	}),
})}

// RoundTreeTest — the tree test of a quantile round, on the first five fields of the
// record read as a tree label in base 2^w, as a program on an input that reads the round's
// fields: each of its six conditions is a test of a few field comparisons — the root is at
// most a and is a exactly at depth 0, the neighbours across edges agree (RoundTreeEdgeTest),
// the root has port 0 and size equal to its total, the parent port is the first edge one
// level up (RoundTreeParentTest), and the total adds the children's totals — and the tree
// label's fields are fields of the record. Its cost is the six tests' and five conjunctions.
var RoundTreeTest = roundTreeTestThm{family.Add(registry.ProofEntry{
	Name: "RoundTreeTest",
	Key:  "prop_951fc8669e0f8859",
	Build: family.Theorem(Statement{
		Binders: "∀m D E Tw tn w:num. ∀a κ x:(num → num). ∀P N K X:(num → num → num).",
		Hypotheses: []string{
			"port_round_inputs(m, D, E, Tw, tn, w, a, κ, x, P, N, K, X)",
		},
		Conclusion: "diag_program(m, " +
			"    1, " +
			"    (1 + 2 + 8 + 0 + 16 + 8) * Tw + (3 + 19 + 101 + 15 + 179 + 95 + 5) * tn, " +
			"    λy:num. " +
			"        bit_value(port_tree_test(2 ^ w, " +
			"                a(y), " +
			"                rem(x(y), 2 ^ (5 * w)), " +
			"                P(y), " +
			"                λi:num. «shown name»(y, i), " +
			"                λi:num. rem(X(y, i), 2 ^ (5 * w)))))",
		Abbrev: Abbrev{
			{Name: "narrow entry", Text: "λz:(num → num). λj:num. " +
				"    diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(z(y), j))"},
			{Name: "edge", Text: "λy i:num. K(y, i) = κ(y) ∧ N(y, i) ≠ a(y)"},
			{Name: "to child", Text: "λy i:num. " +
				"    «edge»(y, i) ∧ «entry»(X(y, i), 2) = «entry»(x(y), 2) + 1 ∧ «entry»(X(y, i), 3) = P(y, i)"},
			{Name: "child fields", Text: "λy j:num. Σ_{i<4} COND(«to child»(y, i), «entry»(X(y, i), j), 0)"},
			{Name: "shown name", Text: "λy i:num. COND(K(y, i) = κ(y), N(y, i), a(y))"},
			{Name: "size of", Text: "λz:num. rem(rem(z, 2 ^ (5 * w)), 2 ^ w)"},
			{Name: "root of", Text: "λz:num. rem(div(rem(z, 2 ^ (5 * w)), 2 ^ w), 2 ^ w)"},
			{Name: "depth of", Text: "λz:num. rem(div(div(rem(z, 2 ^ (5 * w)), 2 ^ w), 2 ^ w), 2 ^ w)"},
			{Name: "port of", Text: "λz:num. " +
				"    rem(div(div(div(rem(z, 2 ^ (5 * w)), 2 ^ w), 2 ^ w), 2 ^ w), 2 ^ w)"},
			{Name: "total of", Text: "λz:num. " +
				"    div(div(div(div(rem(z, 2 ^ (5 * w)), 2 ^ w), 2 ^ w), 2 ^ w), 2 ^ w)"},
			{Name: "tree child", Text: "λy i:num. " +
				"    «shown name»(y, i) ≠ a(y) ∧ " +
				"    «depth of»(X(y, i)) = «depth of»(x(y)) + 1 ∧ " +
				"    «port of»(X(y, i)) = P(y, i)"},
		},
	}, func(
		arg *Argument,
		m, D, E, Tw, tn, w *Expr[Nat],
		a, κ, x *Arrow[Nat, Nat],
		P, N, K, X *Arrow2[Nat, Nat, Nat],
		inputs Fact,
	) {
		positive, wideBits, narrowBits, wideRate, narrowRate, names, _, record, _ := roundInputs(
			arg, inputs)
		rates := arg.Have(
			"a gate fits in the narrow unit, and narrow words have bits",
			"514 ≤ tn ∧ 0 < E",
			ByArith(narrowRate, narrowBits))
		room := arg.Have(
			"a narrow word holds 4096·(2^w)²",
			"4096 * (2 ^ w * 2 ^ w) ≤ 2 ^ E",
			By(narrowBits, quantile_separator.NarrowWordRoom.At(w, E)))
		entries := arg.Have(
			"every field is below 2^w",
			"∀z j:num. «entry»(z, j) < 2 ^ w",
			By(At(quantile_separator.EntryBelow, w)))
		tests := arg.Have(
			"the edge, child and children tests at the ports",
			"(∀i:num. "+
				"    i < 4 ⇒ "+
				"    diag_program(m, 1, 2 * Tw + 6 * tn, λy:num. bit_value(«edge»(y, i))) ∧ "+
				"    diag_program(m, 1, 2 * Tw + 17 * tn, λy:num. bit_value(«to child»(y, i)))) ∧ "+
				"(∀j:num. j < 7177 ⇒ diag_program(m, E, 8 * Tw + 90 * tn, λy:num. «child fields»(y, j)))",
			By(inputs, RoundPortTests.At(m, D, E, Tw, tn, w, a, κ, x, P, N, K, X)))
		fields := arg.Have(
			"the five tree fields of the record, and its root as a wide word",
			"«narrow entry»(x, 0) ∧ "+
				"«narrow entry»(x, 1) ∧ "+
				"«narrow entry»(x, 2) ∧ "+
				"«narrow entry»(x, 3) ∧ "+
				"«narrow entry»(x, 4) ∧ "+
				"diag_program(m, D, 0 * Tw + 1 * tn, λy:num. «entry»(x(y), 1))",
			By(record))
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
		aboveRoot := arg.Have(
			"whether the root is above a",
			"diag_program(m, 1, 1 * Tw + 2 * tn, λy:num. bit_value(a(y) < «entry»(x(y), 1)))",
			By(
				wideBits,
				wideRate,
				names,
				fields,
				gate_program.RatedLessTestWide.At(
					m,
					D,
					Tw,
					tn,
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("1"),
					a,
					arg.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 1)"))))
		test1 := arg.Have(
			"the root is at most a",
			"diag_program(m, 1, 1 * Tw + 3 * tn, λy:num. bit_value(¬(a(y) < «entry»(x(y), 1))))",
			By(
				positive,
				rates,
				aboveRoot,
				gate_program.RatedNotTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("2"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. a(y) < «entry»(x(y), 1)"))))
		atRoot := arg.Have(
			"whether the depth is 0",
			"diag_program(m, 1, 0 * Tw + 4 * tn, λy:num. bit_value(«entry»(x(y), 2) = 0))",
			By(
				rates,
				narrowRate,
				fields,
				constants,
				gate_program.RatedEqualTestNarrow.At(
					m,
					E,
					Tw,
					tn,
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("2"),
					arg.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 2)"),
					arg.TermAs[Fun[Nat, Nat]]("λy:num. 0"))))
		isRoot := arg.Have(
			"whether a is the root",
			"diag_program(m, 1, 1 * Tw + 2 * tn, λy:num. bit_value(a(y) = «entry»(x(y), 1)))",
			By(
				wideBits,
				wideRate,
				names,
				fields,
				gate_program.RatedEqualTestWide.At(
					m,
					D,
					Tw,
					tn,
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("1"),
					a,
					arg.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 1)"))))
		rootIfTop := arg.Have(
			"depth 0 makes a the root",
			"diag_program(m, "+
				"    1, "+
				"    1 * Tw + 9 * tn, "+
				"    λy:num. bit_value(«entry»(x(y), 2) = 0 ⇒ a(y) = «entry»(x(y), 1)))",
			By(
				positive,
				rates,
				atRoot,
				isRoot,
				gate_program.RatedImpliesTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("4"),
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("2"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 2) = 0"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. a(y) = «entry»(x(y), 1)"))))
		topIfRoot := arg.Have(
			"the root has depth 0",
			"diag_program(m, "+
				"    1, "+
				"    1 * Tw + 9 * tn, "+
				"    λy:num. bit_value(a(y) = «entry»(x(y), 1) ⇒ «entry»(x(y), 2) = 0))",
			By(
				positive,
				rates,
				atRoot,
				isRoot,
				gate_program.RatedImpliesTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("2"),
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("4"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. a(y) = «entry»(x(y), 1)"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 2) = 0"))))
		test2 := arg.Have(
			"depth 0 exactly at the root",
			"diag_program(m, "+
				"    1, "+
				"    2 * Tw + 19 * tn, "+
				"    λy:num. "+
				"        bit_value((«entry»(x(y), 2) = 0 ⇒ a(y) = «entry»(x(y), 1)) ∧ "+
				"            (a(y) = «entry»(x(y), 1) ⇒ «entry»(x(y), 2) = 0)))",
			By(
				rates,
				rootIfTop,
				topIfRoot,
				gate_program.RatedAndTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("9"),
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("9"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 2) = 0 ⇒ a(y) = «entry»(x(y), 1)"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. a(y) = «entry»(x(y), 1) ⇒ «entry»(x(y), 2) = 0"))))
		test3 := arg.Have(
			"the agreement across all four ports",
			"diag_program(m, "+
				"    1, "+
				"    8 * Tw + 101 * tn, "+
				"    λy:num. "+
				"        bit_value(∀i:num. "+
				"                i < 4 ⇒ "+
				"                («edge»(y, i) ⇒ "+
				"                    «entry»(X(y, i), 1) = «entry»(x(y), 1) ∧ "+
				"                    «entry»(X(y, i), 0) = «entry»(x(y), 0) ∧ "+
				"                    ¬(«entry»(X(y, i), 2) + 1 < «entry»(x(y), 2)))))",
			By(inputs, RoundTreeEdgeTest.At(m, D, E, Tw, tn, w, a, κ, x, P, N, K, X)))
		portZero := arg.Have(
			"whether the parent port is 0",
			"diag_program(m, 1, 0 * Tw + 4 * tn, λy:num. bit_value(«entry»(x(y), 3) = 0))",
			By(
				rates,
				narrowRate,
				fields,
				constants,
				gate_program.RatedEqualTestNarrow.At(
					m,
					E,
					Tw,
					tn,
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("2"),
					arg.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 3)"),
					arg.TermAs[Fun[Nat, Nat]]("λy:num. 0"))))
		sizeTotal := arg.Have(
			"whether the size is the total",
			"diag_program(m, 1, 0 * Tw + 3 * tn, λy:num. bit_value(«entry»(x(y), 0) = «entry»(x(y), 4)))",
			By(
				rates,
				narrowRate,
				fields,
				gate_program.RatedEqualTestNarrow.At(
					m,
					E,
					Tw,
					tn,
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("1"),
					arg.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 0)"),
					arg.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 4)"))))
		rootFields := arg.Have(
			"whether the parent port is 0 and the size is the total",
			"diag_program(m, "+
				"    1, "+
				"    0 * Tw + 8 * tn, "+
				"    λy:num. bit_value(«entry»(x(y), 3) = 0 ∧ «entry»(x(y), 0) = «entry»(x(y), 4)))",
			By(
				rates,
				portZero,
				sizeTotal,
				gate_program.RatedAndTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("4"),
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("3"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 3) = 0"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 0) = «entry»(x(y), 4)"))))
		test4 := arg.Have(
			"at the root, port 0 and the size is the total",
			"diag_program(m, "+
				"    1, "+
				"    0 * Tw + 15 * tn, "+
				"    λy:num. "+
				"        bit_value( "+
				"            «entry»(x(y), 2) = 0 ⇒ «entry»(x(y), 3) = 0 ∧ «entry»(x(y), 0) = «entry»(x(y), 4)))",
			By(
				positive,
				rates,
				atRoot,
				rootFields,
				gate_program.RatedImpliesTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("4"),
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("8"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 2) = 0"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 3) = 0 ∧ «entry»(x(y), 0) = «entry»(x(y), 4)"))))
		test5 := arg.Have(
			"below the root, the parent port is the first edge one level up",
			"diag_program(m, "+
				"    1, "+
				"    16 * Tw + 179 * tn, "+
				"    λy:num. "+
				"        bit_value(0 < «entry»(x(y), 2) ⇒ "+
				"            (∃i:num. "+
				"                i < 4 ∧ "+
				"                (i = «entry»(x(y), 3) ∧ "+
				"                    «edge»(y, i) ∧ "+
				"                    «entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))) ∧ "+
				"            (∀i:num. "+
				"                i < 4 ⇒ "+
				"                (i < «entry»(x(y), 3) ∧ «edge»(y, i) ⇒ "+
				"                    ¬(«entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))))))",
			By(inputs, RoundTreeParentTest.At(m, D, E, Tw, tn, w, a, κ, x, P, N, K, X)))
		childTotals := arg.Have(
			"the totals of the children",
			"diag_program(m, E, 8 * Tw + 90 * tn, λy:num. «child fields»(y, 4))",
			By(tests))
		totalSmall := arg.Have(
			"one more than the totals of the children is a narrow word",
			"∀y:num. y < 2 ^ m ⇒ 1 + «child fields»(y, 4) < 2 ^ E",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("y")
				b.Assume()
				each := b.Have(
					"each child total is at most 2^w",
					"∀i:num. i < 4 ⇒ COND(«to child»(y, i), «entry»(X(y, i), 4), 0) ≤ 2 ^ w",
					ByArith(entries))
				four := b.Have(
					"so the four are at most 4·2^w",
					"«child fields»(y, 4) ≤ 4 * 2 ^ w",
					By(
						each,
						nat_sum.SumBelowBound.At(
							b.TermAs[Nat]("2 ^ w"),
							b.TermAs[Fun[Nat, Nat]]("λi:num. COND(«to child»(y, i), «entry»(X(y, i), 4), 0)"),
							b.TermAs[Nat]("4"))))
				b.Show(
					"which a narrow word holds",
					ByArith(four, room))
			}))
		totalHere := arg.Have(
			"one more than the totals of the children",
			"diag_program(m, E, 8 * Tw + 93 * tn, λy:num. 1 + «child fields»(y, 4))",
			By(
				rates,
				narrowRate,
				constants,
				childTotals,
				totalSmall,
				gate_program.RatedSumProgram.At(
					m,
					E,
					Tw,
					tn,
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("2"),
					arg.TermAs[Nat]("8"),
					arg.TermAs[Nat]("90"),
					arg.TermAs[Fun[Nat, Nat]]("λy:num. 1"),
					arg.TermAs[Fun[Nat, Nat]]("λy:num. «child fields»(y, 4)"))))
		test6 := arg.Have(
			"the total is one more than the totals of the children",
			"diag_program(m, "+
				"    1, "+
				"    8 * Tw + 95 * tn, "+
				"    λy:num. bit_value(«entry»(x(y), 4) = 1 + «child fields»(y, 4)))",
			By(
				rates,
				narrowRate,
				fields,
				totalHere,
				gate_program.RatedEqualTestNarrow.At(
					m,
					E,
					Tw,
					tn,
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("8"),
					arg.TermAs[Nat]("93"),
					arg.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 4)"),
					arg.TermAs[Fun[Nat, Nat]]("λy:num. 1 + «child fields»(y, 4)"))))
		labelFields := arg.Have(
			"the size, root, depth, parent port and total of a record's tree label are its fields 0 to 4",
			"∀z:num. "+
				"    «size of»(z) = «entry»(z, 0) ∧ "+
				"    «root of»(z) = «entry»(z, 1) ∧ "+
				"    «depth of»(z) = «entry»(z, 2) ∧ "+
				"    «port of»(z) = «entry»(z, 3) ∧ "+
				"    «total of»(z) = «entry»(z, 4)",
			By(At(quantile_separator.TreeLabelEntries, w)))
		parentEdge := arg.Have(
			"the name a port shows the cluster differs from a exactly at an edge",
			"∀y i:num. «shown name»(y, i) ≠ a(y) ⇔ «edge»(y, i)",
			ByArith())
		same1 := arg.Have(
			"read in the fields, the test of the root is at most a is the tree test's",
			"∀y:num. y < 2 ^ m ⇒ ((¬(a(y) < «entry»(x(y), 1))) ⇔ («root of»(x(y)) ≤ a(y)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("y")
				b.Assume()
				here := b.TermAs[Nat]("x(y)")
				b.Show(
					"the fields read off the tree label",
					By(
						labelFields.At(here),
						nat_order.NotLessThan.At(b.TermAs[Nat]("a(y)"), b.TermAs[Nat]("«entry»(x(y), 1)"))))
			}))
		same2 := arg.Have(
			"read in the fields, the test of depth 0 exactly at the root is the tree test's",
			Statement{
				Binders: "∀y:num.",
				Hypotheses: []string{
					"y < 2 ^ m",
				},
				Conclusion: "(«entry»(x(y), 2) = 0 ⇒ a(y) = «entry»(x(y), 1)) ∧ " +
					"(a(y) = «entry»(x(y), 1) ⇒ «entry»(x(y), 2) = 0) ⇔ " +
					"(«depth of»(x(y)) = 0 ⇔ a(y) = «root of»(x(y)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("y")
				b.Assume()
				here := b.TermAs[Nat]("x(y)")
				b.Show(
					"the fields read off the tree label",
					By(labelFields.At(here)))
			}))
		same3 := arg.Have(
			"read in the fields, the test of the neighbours across edges is the tree test's",
			Statement{
				Binders: "∀y:num.",
				Hypotheses: []string{
					"y < 2 ^ m",
				},
				Conclusion: "(∀i:num. " +
					"    i < 4 ⇒ " +
					"    («edge»(y, i) ⇒ " +
					"        «entry»(X(y, i), 1) = «entry»(x(y), 1) ∧ " +
					"        «entry»(X(y, i), 0) = «entry»(x(y), 0) ∧ " +
					"        ¬(«entry»(X(y, i), 2) + 1 < «entry»(x(y), 2)))) ⇔ " +
					"∀i:num. " +
					"    i < 4 ∧ «shown name»(y, i) ≠ a(y) ⇒ " +
					"    «root of»(X(y, i)) = «root of»(x(y)) ∧ " +
					"    «size of»(X(y, i)) = «size of»(x(y)) ∧ " +
					"    «depth of»(x(y)) ≤ «depth of»(X(y, i)) + 1",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Nat]("y")
				b.Assume()
				here := b.TermAs[Nat]("x(y)")
				b.Iff()
				b.Forward(
					"at an edge, with the fields read off the labels",
					func(c *Argument, agree Fact) {
						i := c.FixAs[Nat]("i")
						behind := c.TermAs[Nat]("X(y, i)")
						port := c.Assume()
						edge := c.Have(
							"port i is an edge",
							"«edge»(y, i)",
							By(port, parentEdge.At(y, i)))
						fields := c.Have(
							"so the fields agree",
							"«entry»(X(y, i), 1) = «entry»(x(y), 1) ∧ "+
								"«entry»(X(y, i), 0) = «entry»(x(y), 0) ∧ "+
								"¬(«entry»(X(y, i), 2) + 1 < «entry»(x(y), 2))",
							By(port, edge, agree.At(i)))
						c.Show(
							"the fields of both labels",
							By(
								fields,
								labelFields.At(behind),
								labelFields.At(here),
								nat_order.NotLessThan.At(
									c.TermAs[Nat]("«entry»(X(y, i), 2) + 1"), c.TermAs[Nat]("«entry»(x(y), 2)"))))
					})
				b.Backward(
					"at an edge, with the fields read as fields of the labels",
					func(c *Argument, agree Fact) {
						i := c.FixAs[Nat]("i")
						behind := c.TermAs[Nat]("X(y, i)")
						below := c.Assume()
						edge := c.Assume()
						other := c.Have(
							"the name behind port i is not a",
							"«shown name»(y, i) ≠ a(y)",
							By(edge, parentEdge.At(y, i)))
						labels := c.Have(
							"so the labels agree",
							"«root of»(X(y, i)) = «root of»(x(y)) ∧ "+
								"«size of»(X(y, i)) = «size of»(x(y)) ∧ "+
								"«depth of»(x(y)) ≤ «depth of»(X(y, i)) + 1",
							By(below, other, agree.At(i)))
						c.Show(
							"the fields of both records",
							By(
								labels,
								labelFields.At(behind),
								labelFields.At(here),
								nat_order.NotLessThan.At(
									c.TermAs[Nat]("«entry»(X(y, i), 2) + 1"), c.TermAs[Nat]("«entry»(x(y), 2)"))))
					})
			}))
		same4 := arg.Have(
			"read in the fields, the test of the root's port and size is the tree test's",
			Statement{
				Binders: "∀y:num.",
				Hypotheses: []string{
					"y < 2 ^ m",
				},
				Conclusion: "«entry»(x(y), 2) = 0 ⇒ «entry»(x(y), 3) = 0 ∧ «entry»(x(y), 0) = «entry»(x(y), 4) ⇔ " +
					"«depth of»(x(y)) = 0 ⇒ «port of»(x(y)) = 0 ∧ «size of»(x(y)) = «total of»(x(y))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("y")
				b.Assume()
				here := b.TermAs[Nat]("x(y)")
				b.Show(
					"the fields read off the tree label",
					By(labelFields.At(here)))
			}))
		same5 := arg.Have(
			"read in the fields, the test of the parent port is the tree test's",
			Statement{
				Binders: "∀y:num.",
				Hypotheses: []string{
					"y < 2 ^ m",
				},
				Conclusion: "0 < «entry»(x(y), 2) ⇒ " +
					"(∃i:num. " +
					"    i < 4 ∧ " +
					"    (i = «entry»(x(y), 3) ∧ «edge»(y, i) ∧ «entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))) ∧ " +
					"(∀i:num. " +
					"    i < 4 ⇒ " +
					"    (i < «entry»(x(y), 3) ∧ «edge»(y, i) ⇒ ¬(«entry»(X(y, i), 2) + 1 = «entry»(x(y), 2)))) ⇔ " +
					"0 < «depth of»(x(y)) ⇒ " +
					"«port of»(x(y)) < 4 ∧ " +
					"«shown name»(y, «port of»(x(y))) ≠ a(y) ∧ " +
					"«depth of»(X(y, «port of»(x(y)))) + 1 = «depth of»(x(y)) ∧ " +
					"(∀i:num. " +
					"    i < «port of»(x(y)) ∧ «shown name»(y, i) ≠ a(y) ⇒ «depth of»(X(y, i)) + 1 ≠ «depth of»(x(y)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("y")
				b.Assume()
				rewritten := b.Have(
					"read off the label, the tree test's parent condition is on fields",
					"(0 < «depth of»(x(y)) ⇒ "+
						"    «port of»(x(y)) < 4 ∧ "+
						"    «shown name»(y, «port of»(x(y))) ≠ a(y) ∧ "+
						"    «depth of»(X(y, «port of»(x(y)))) + 1 = «depth of»(x(y)) ∧ "+
						"    (∀i:num. "+
						"        i < «port of»(x(y)) ∧ «shown name»(y, i) ≠ a(y) ⇒ "+
						"        «depth of»(X(y, i)) + 1 ≠ «depth of»(x(y)))) ⇔ "+
						"(0 < «entry»(x(y), 2) ⇒ "+
						"    «entry»(x(y), 3) < 4 ∧ "+
						"    «edge»(y, «entry»(x(y), 3)) ∧ "+
						"    «entry»(X(y, «entry»(x(y), 3)), 2) + 1 = «entry»(x(y), 2) ∧ "+
						"    (∀i:num. i < «entry»(x(y), 3) ∧ «edge»(y, i) ⇒ «entry»(X(y, i), 2) + 1 ≠ «entry»(x(y), 2)))",
					Simp(Fwd(labelFields), Fwd(parentEdge)),
					Basic())
				found := b.Have(
					"the first edge one level up, as two tests over the ports",
					"(∃i:num. "+
						"    i < 4 ∧ "+
						"    (i = «entry»(x(y), 3) ∧ «edge»(y, i) ∧ «entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))) ∧ "+
						"(∀i:num. "+
						"    i < 4 ⇒ "+
						"    (i < «entry»(x(y), 3) ∧ «edge»(y, i) ⇒ ¬(«entry»(X(y, i), 2) + 1 = «entry»(x(y), 2)))) ⇔ "+
						"«entry»(x(y), 3) < 4 ∧ "+
						"«edge»(y, «entry»(x(y), 3)) ∧ "+
						"«entry»(X(y, «entry»(x(y), 3)), 2) + 1 = «entry»(x(y), 2) ∧ "+
						"(∀i:num. i < «entry»(x(y), 3) ∧ «edge»(y, i) ⇒ «entry»(X(y, i), 2) + 1 ≠ «entry»(x(y), 2))",
					Cite(ParentPortTest,
						b.TermAs[Nat]("«entry»(x(y), 3)"),
						b.TermAs[Nat]("«entry»(x(y), 2)"),
						b.TermAs[Fun[Nat, Bool]]("λi:num. «edge»(y, i)"),
						b.TermAs[Fun[Nat, Nat]]("λi:num. «entry»(X(y, i), 2)")))
				b.Show(
					"so the two conditions agree",
					By(rewritten, found))
			}))
		same6 := arg.Have(
			"read in the fields, the test of the subtree total is the tree test's",
			Statement{
				Binders: "∀y:num.",
				Hypotheses: []string{
					"y < 2 ^ m",
				},
				Conclusion: "«entry»(x(y), 4) = 1 + «child fields»(y, 4) ⇔ " +
					"«total of»(x(y)) = 1 + Σ_{i<4} COND(«tree child»(y, i), «total of»(X(y, i)), 0)",
			},
			Derive(func(b *Argument) {
				y := b.FixAs[Nat]("y")
				b.Assume()
				here := b.TermAs[Nat]("x(y)")
				termwise := b.Have(
					"each child term is the tree test's",
					"∀i:num. "+
						"    COND(«to child»(y, i), «entry»(X(y, i), 4), 0) = "+
						"    COND(«tree child»(y, i), «total of»(X(y, i)), 0)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						behind := c.TermAs[Nat]("X(y, i)")
						c.Show(
							"the fields of both records",
							By(parentEdge.At(y, i), labelFields.At(behind), labelFields.At(here)))
					}))
				sums := b.Have(
					"so are the sums of the four",
					"Σ_{i<4} COND(«to child»(y, i), «entry»(X(y, i), 4), 0) = "+
						"Σ_{i<4} COND(«tree child»(y, i), «total of»(X(y, i)), 0)",
					By(
						termwise,
						At(
							nat_sum.Congruence,
							b.TermAs[Set[Nat]]("{i:num | i < 4}"),
							b.TermAs[Fun[Nat, Nat]]("λi:num. COND(«to child»(y, i), «entry»(X(y, i), 4), 0)"),
							b.TermAs[Fun[Nat, Nat]]("λi:num. COND(«tree child»(y, i), «total of»(X(y, i)), 0)"))))
				b.Show(
					"and the totals",
					By(sums, labelFields.At(here)))
			}))
		tree1 := arg.Have(
			"the test of the root is at most a",
			"diag_program(m, 1, 1 * Tw + 3 * tn, λy:num. bit_value(«root of»(x(y)) ≤ a(y)))",
			By(
				test1,
				same1,
				gate_program.TestAgrees.At(
					m,
					arg.TermAs[Nat]("1 * Tw + 3 * tn"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. ¬(a(y) < «entry»(x(y), 1))"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. «root of»(x(y)) ≤ a(y)"))))
		tree2 := arg.Have(
			"the test of depth 0 exactly at the root",
			"diag_program(m, "+
				"    1, "+
				"    2 * Tw + 19 * tn, "+
				"    λy:num. bit_value(«depth of»(x(y)) = 0 ⇔ a(y) = «root of»(x(y))))",
			By(
				test2,
				same2,
				gate_program.TestAgrees.At(
					m,
					arg.TermAs[Nat]("2 * Tw + 19 * tn"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. "+
							"    («entry»(x(y), 2) = 0 ⇒ a(y) = «entry»(x(y), 1)) ∧ "+
							"    (a(y) = «entry»(x(y), 1) ⇒ «entry»(x(y), 2) = 0)"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. «depth of»(x(y)) = 0 ⇔ a(y) = «root of»(x(y))"))))
		tree3 := arg.Have(
			"the test of the neighbours across edges",
			"diag_program(m, "+
				"    1, "+
				"    8 * Tw + 101 * tn, "+
				"    λy:num. "+
				"        bit_value(∀i:num. "+
				"                i < 4 ∧ «shown name»(y, i) ≠ a(y) ⇒ "+
				"                «root of»(X(y, i)) = «root of»(x(y)) ∧ "+
				"                «size of»(X(y, i)) = «size of»(x(y)) ∧ "+
				"                «depth of»(x(y)) ≤ «depth of»(X(y, i)) + 1))",
			By(
				test3,
				same3,
				gate_program.TestAgrees.At(
					m,
					arg.TermAs[Nat]("8 * Tw + 101 * tn"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. ∀i:num. "+
							"    i < 4 ⇒ "+
							"    («edge»(y, i) ⇒ "+
							"        «entry»(X(y, i), 1) = «entry»(x(y), 1) ∧ "+
							"        «entry»(X(y, i), 0) = «entry»(x(y), 0) ∧ "+
							"        ¬(«entry»(X(y, i), 2) + 1 < «entry»(x(y), 2)))"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. ∀i:num. "+
							"    i < 4 ∧ «shown name»(y, i) ≠ a(y) ⇒ "+
							"    «root of»(X(y, i)) = «root of»(x(y)) ∧ "+
							"    «size of»(X(y, i)) = «size of»(x(y)) ∧ "+
							"    «depth of»(x(y)) ≤ «depth of»(X(y, i)) + 1"))))
		tree4 := arg.Have(
			"the test of the root's port and size",
			"diag_program(m, "+
				"    1, "+
				"    0 * Tw + 15 * tn, "+
				"    λy:num. "+
				"        bit_value( "+
				"            «depth of»(x(y)) = 0 ⇒ «port of»(x(y)) = 0 ∧ «size of»(x(y)) = «total of»(x(y))))",
			By(
				test4,
				same4,
				gate_program.TestAgrees.At(
					m,
					arg.TermAs[Nat]("0 * Tw + 15 * tn"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. «entry»(x(y), 2) = 0 ⇒ «entry»(x(y), 3) = 0 ∧ «entry»(x(y), 0) = «entry»(x(y), 4)"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. «depth of»(x(y)) = 0 ⇒ «port of»(x(y)) = 0 ∧ «size of»(x(y)) = «total of»(x(y))"))))
		tree5 := arg.Have(
			"the test of the parent port",
			"diag_program(m, "+
				"    1, "+
				"    16 * Tw + 179 * tn, "+
				"    λy:num. "+
				"        bit_value(0 < «depth of»(x(y)) ⇒ "+
				"            «port of»(x(y)) < 4 ∧ "+
				"            «shown name»(y, «port of»(x(y))) ≠ a(y) ∧ "+
				"            «depth of»(X(y, «port of»(x(y)))) + 1 = «depth of»(x(y)) ∧ "+
				"            (∀i:num. "+
				"                i < «port of»(x(y)) ∧ «shown name»(y, i) ≠ a(y) ⇒ "+
				"                «depth of»(X(y, i)) + 1 ≠ «depth of»(x(y)))))",
			By(
				test5,
				same5,
				gate_program.TestAgrees.At(
					m,
					arg.TermAs[Nat]("16 * Tw + 179 * tn"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. "+
							"    0 < «entry»(x(y), 2) ⇒ "+
							"    (∃i:num. "+
							"        i < 4 ∧ "+
							"        (i = «entry»(x(y), 3) ∧ «edge»(y, i) ∧ «entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))) ∧ "+
							"    (∀i:num. "+
							"        i < 4 ⇒ "+
							"        (i < «entry»(x(y), 3) ∧ «edge»(y, i) ⇒ ¬(«entry»(X(y, i), 2) + 1 = «entry»(x(y), 2))))"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. "+
							"    0 < «depth of»(x(y)) ⇒ "+
							"    «port of»(x(y)) < 4 ∧ "+
							"    «shown name»(y, «port of»(x(y))) ≠ a(y) ∧ "+
							"    «depth of»(X(y, «port of»(x(y)))) + 1 = «depth of»(x(y)) ∧ "+
							"    (∀i:num. "+
							"        i < «port of»(x(y)) ∧ «shown name»(y, i) ≠ a(y) ⇒ "+
							"        «depth of»(X(y, i)) + 1 ≠ «depth of»(x(y)))"))))
		tree6 := arg.Have(
			"the test of the subtree total",
			"diag_program(m, "+
				"    1, "+
				"    8 * Tw + 95 * tn, "+
				"    λy:num. "+
				"        bit_value( "+
				"            «total of»(x(y)) = 1 + Σ_{i<4} COND(«tree child»(y, i), «total of»(X(y, i)), 0)))",
			By(
				test6,
				same6,
				gate_program.TestAgrees.At(
					m,
					arg.TermAs[Nat]("8 * Tw + 95 * tn"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 4) = 1 + «child fields»(y, 4)"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. «total of»(x(y)) = 1 + Σ_{i<4} COND(«tree child»(y, i), «total of»(X(y, i)), 0)"))))
		unfolded := arg.Have(
			"they are the tree test, unfolded",
			Statement{
				Binders: "∀y:num.",
				Hypotheses: []string{
					"y < 2 ^ m",
				},
				Conclusion: "((((«root of»(x(y)) ≤ a(y) ∧ («depth of»(x(y)) = 0 ⇔ a(y) = «root of»(x(y)))) ∧ " +
					"            (∀i:num. " +
					"                i < 4 ∧ «shown name»(y, i) ≠ a(y) ⇒ " +
					"                «root of»(X(y, i)) = «root of»(x(y)) ∧ " +
					"                «size of»(X(y, i)) = «size of»(x(y)) ∧ " +
					"                «depth of»(x(y)) ≤ «depth of»(X(y, i)) + 1)) ∧ " +
					"        («depth of»(x(y)) = 0 ⇒ «port of»(x(y)) = 0 ∧ «size of»(x(y)) = «total of»(x(y)))) ∧ " +
					"    (0 < «depth of»(x(y)) ⇒ " +
					"        «port of»(x(y)) < 4 ∧ " +
					"        «shown name»(y, «port of»(x(y))) ≠ a(y) ∧ " +
					"        «depth of»(X(y, «port of»(x(y)))) + 1 = «depth of»(x(y)) ∧ " +
					"        (∀i:num. " +
					"            i < «port of»(x(y)) ∧ «shown name»(y, i) ≠ a(y) ⇒ " +
					"            «depth of»(X(y, i)) + 1 ≠ «depth of»(x(y))))) ∧ " +
					"«total of»(x(y)) = 1 + (Σ_{i<4} COND(«tree child»(y, i), «total of»(X(y, i)), 0)) ⇔ " +
					"port_tree_test(2 ^ w, " +
					"    a(y), " +
					"    rem(x(y), 2 ^ (5 * w)), " +
					"    P(y), " +
					"    λi:num. «shown name»(y, i), " +
					"    λi:num. rem(X(y, i), 2 ^ (5 * w)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("y")
				b.Assume()
				b.Show(
					"the definition of the tree test at base 2^w",
					By(port_tree_label.PortTreeTestDef.At(
						b.TermAs[Nat]("2 ^ w"),
						b.TermAs[Nat]("a(y)"),
						b.TermAs[Nat]("rem(x(y), 2 ^ (5 * w))"),
						b.TermAs[Fun[Nat, Nat]]("P(y)"),
						b.TermAs[Fun[Nat, Nat]]("λi:num. «shown name»(y, i)"),
						b.TermAs[Fun[Nat, Nat]]("λi:num. rem(X(y, i), 2 ^ (5 * w))"))))
			}))
		// The six conditions of the tree test, read on the label's fields, joined one by one.
		arg.Let("rootLeast", arg.TermAs[Fun[Nat, Bool]]("λy:num. «root of»(x(y)) ≤ a(y)"))
		arg.Let(
			"rootDepth", arg.TermAs[Fun[Nat, Bool]]("λy:num. «depth of»(x(y)) = 0 ⇔ a(y) = «root of»(x(y))"))
		arg.Let(
			"edgesAgree",
			arg.TermAs[Fun[Nat, Bool]](
				"λy:num. ∀i:num. "+
					"    i < 4 ∧ «shown name»(y, i) ≠ a(y) ⇒ "+
					"    «root of»(X(y, i)) = «root of»(x(y)) ∧ "+
					"    «size of»(X(y, i)) = «size of»(x(y)) ∧ "+
					"    «depth of»(x(y)) ≤ «depth of»(X(y, i)) + 1"))
		arg.Let(
			"rootPort",
			arg.TermAs[Fun[Nat, Bool]](
				"λy:num. «depth of»(x(y)) = 0 ⇒ «port of»(x(y)) = 0 ∧ «size of»(x(y)) = «total of»(x(y))"))
		arg.Let(
			"parentFirst",
			arg.TermAs[Fun[Nat, Bool]](
				"λy:num. "+
					"    0 < «depth of»(x(y)) ⇒ "+
					"    «port of»(x(y)) < 4 ∧ "+
					"    «shown name»(y, «port of»(x(y))) ≠ a(y) ∧ "+
					"    «depth of»(X(y, «port of»(x(y)))) + 1 = «depth of»(x(y)) ∧ "+
					"    (∀i:num. "+
					"        i < «port of»(x(y)) ∧ «shown name»(y, i) ≠ a(y) ⇒ "+
					"        «depth of»(X(y, i)) + 1 ≠ «depth of»(x(y)))"))
		arg.Let(
			"totalSum",
			arg.TermAs[Fun[Nat, Bool]](
				"λy:num. «total of»(x(y)) = 1 + Σ_{i<4} COND(«tree child»(y, i), «total of»(X(y, i)), 0)"))
		upTo2 := arg.Have(
			"the root is at most a, and has depth 0 exactly at a",
			"diag_program(m, 1, 3 * Tw + 23 * tn, λy:num. bit_value(rootLeast(y) ∧ rootDepth(y)))",
			By(
				rates,
				tree1,
				tree2,
				gate_program.RatedAndTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("1"),
					arg.TermAs[Nat]("3"),
					arg.TermAs[Nat]("2"),
					arg.TermAs[Nat]("19"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. rootLeast(y)"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. rootDepth(y)"))))
		upTo3 := arg.Have(
			"and the neighbours across edges agree",
			"diag_program(m, "+
				"    1, "+
				"    11 * Tw + 125 * tn, "+
				"    λy:num. bit_value((rootLeast(y) ∧ rootDepth(y)) ∧ edgesAgree(y)))",
			By(
				rates,
				upTo2,
				tree3,
				gate_program.RatedAndTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("3"),
					arg.TermAs[Nat]("23"),
					arg.TermAs[Nat]("8"),
					arg.TermAs[Nat]("101"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. rootLeast(y) ∧ rootDepth(y)"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. edgesAgree(y)"))))
		upTo4 := arg.Have(
			"and the root has port 0 and size its total",
			"diag_program(m, "+
				"    1, "+
				"    11 * Tw + 141 * tn, "+
				"    λy:num. bit_value(((rootLeast(y) ∧ rootDepth(y)) ∧ edgesAgree(y)) ∧ rootPort(y)))",
			By(
				rates,
				upTo3,
				tree4,
				gate_program.RatedAndTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("11"),
					arg.TermAs[Nat]("125"),
					arg.TermAs[Nat]("0"),
					arg.TermAs[Nat]("15"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. (rootLeast(y) ∧ rootDepth(y)) ∧ edgesAgree(y)"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. rootPort(y)"))))
		upTo5 := arg.Have(
			"and below the root the parent port is the first edge one level up",
			"diag_program(m, "+
				"    1, "+
				"    27 * Tw + 321 * tn, "+
				"    λy:num. "+
				"        bit_value( "+
				"            (((rootLeast(y) ∧ rootDepth(y)) ∧ edgesAgree(y)) ∧ rootPort(y)) ∧ parentFirst(y)))",
			By(
				rates,
				upTo4,
				tree5,
				gate_program.RatedAndTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("11"),
					arg.TermAs[Nat]("141"),
					arg.TermAs[Nat]("16"),
					arg.TermAs[Nat]("179"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. ((rootLeast(y) ∧ rootDepth(y)) ∧ edgesAgree(y)) ∧ rootPort(y)"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. parentFirst(y)"))))
		upTo6 := arg.Have(
			"and the total adds the children's totals: the six conditions of the tree test",
			"diag_program(m, "+
				"    1, "+
				"    35 * Tw + 417 * tn, "+
				"    λy:num. "+
				"        bit_value(((((rootLeast(y) ∧ rootDepth(y)) ∧ edgesAgree(y)) ∧ rootPort(y)) ∧ "+
				"                parentFirst(y)) ∧ "+
				"            totalSum(y)))",
			By(
				rates,
				upTo5,
				tree6,
				gate_program.RatedAndTest.At(
					m,
					Tw,
					tn,
					arg.TermAs[Nat]("27"),
					arg.TermAs[Nat]("321"),
					arg.TermAs[Nat]("8"),
					arg.TermAs[Nat]("95"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. (((rootLeast(y) ∧ rootDepth(y)) ∧ edgesAgree(y)) ∧ rootPort(y)) ∧ parentFirst(y)"),
					arg.TermAs[Fun[Nat, Bool]]("λy:num. totalSum(y)"))))
		arg.Show(
			"so the program tests the tree test",
			By(
				upTo6,
				unfolded,
				gate_program.TestAgrees.At(
					m,
					arg.TermAs[Nat]("35 * Tw + 417 * tn"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. "+
							"    ((((rootLeast(y) ∧ rootDepth(y)) ∧ edgesAgree(y)) ∧ rootPort(y)) ∧ parentFirst(y)) ∧ "+
							"    totalSum(y)"),
					arg.TermAs[Fun[Nat, Bool]](
						"λy:num. "+
							"    port_tree_test(2 ^ w, "+
							"        a(y), "+
							"        rem(x(y), 2 ^ (5 * w)), "+
							"        P(y), "+
							"        λi:num. «shown name»(y, i), "+
							"        λi:num. rem(X(y, i), 2 ^ (5 * w)))"))))
	}),
})}
