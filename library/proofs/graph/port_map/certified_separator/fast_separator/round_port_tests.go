package fast_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/quantile_separator"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/words/gate_program"
	"github.com/euc-ai/xugo/library/registry"
)

// roundInputs opens the inputs of a round's programs, port_round_inputs, into the facts
// they state: the sizes of the input, of a wide and of a narrow word, the two gate units,
// and the readers of the own name, the key, the record's fields and the four ports.
func roundInputs(
	a *Argument,
	inputs Fact,
) (positive, wideBits, narrowBits, wideRate, narrowRate, names, keys, record, ports Fact) {
	given := a.Conjuncts(
		a.Unfolded(inputs, PortRoundInputsDef),
		"the input has bits",
		"a wide word has bits",
		"a narrow word holds two fields and twelve bits more",
		"the wide unit covers a gate on wide words",
		"the narrow unit covers a gate on narrow words",
		"the own name is read",
		"the key is read",
		"each field of the record is read as a narrow and as a wide word",
		"at each port the port, the name, the key and the record behind it are read")
	return given[0], given[1], given[2], given[3], given[4], given[5], given[6], given[7], given[8]
}

// RoundPortTests — the tests a quantile round asks at each of the four ports, as programs
// on an m-bit input that reads the round's fields at one narrow unit tn each: whether the
// port is an edge of the cluster (the key behind it is κ and the name is not a), whether it
// leads to a child in the cluster's tree (an edge whose record has depth one more and names
// the reverse port as its parent), and the sum over the four ports of field j of the
// children. Keys and names are compared at the wide rate Tw, the rest at the narrow rate tn.
var RoundPortTests = roundPortTestsThm{family.Add(registry.ProofEntry{
	Name: "RoundPortTests",
	Key:  "prop_8baeeaaed986334e",
	Build: family.Theorem(Statement{
		Binders: "∀m D E Tw tn w:num. ∀a κ x:(num → num). ∀P N K X:(num → num → num).",
		Hypotheses: []string{
			"port_round_inputs(m, D, E, Tw, tn, w, a, κ, x, P, N, K, X)",
		},
		Conclusion: "(∀i:num. " +
			"    i < 4 ⇒ " +
			"    diag_program(m, 1, 2 * Tw + 6 * tn, λy:num. bit_value(«edge»(y, i))) ∧ " +
			"    diag_program(m, 1, 2 * Tw + 17 * tn, λy:num. bit_value(«to child»(y, i)))) ∧ " +
			"(∀j:num. j < 7177 ⇒ diag_program(m, E, 8 * Tw + 90 * tn, λy:num. «child fields»(y, j)))",
		Abbrev: Abbrev{
			{Name: "narrow entry", Text: "λz:(num → num). λj:num. " +
				"    diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(z(y), j))"},
			{Name: "edge", Text: "λy i:num. K(y, i) = κ(y) ∧ N(y, i) ≠ a(y)"},
			{Name: "to child", Text: "λy i:num. " +
				"    «edge»(y, i) ∧ «entry»(X(y, i), 2) = «entry»(x(y), 2) + 1 ∧ «entry»(X(y, i), 3) = P(y, i)"},
			{Name: "child fields", Text: "λy j:num. Σ_{i<4} COND(«to child»(y, i), «entry»(X(y, i), j), 0)"},
		},
	}, func(
		arg *Argument,
		m, D, E, Tw, tn, w *Expr[Nat],
		a, κ, x *Arrow[Nat, Nat],
		P, N, K, X *Arrow2[Nat, Nat, Nat],
		inputs Fact,
	) {
		positive, wideBits, narrowBits, wideRate, narrowRate, names, keys, record, ports := roundInputs(
			arg, inputs)
		zero := arg.TermAs[Nat]("0")
		one := arg.TermAs[Nat]("1")
		two := arg.TermAs[Nat]("2")
		four := arg.TermAs[Nat]("4")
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
		zeroWord := arg.Have(
			"the constant 0",
			"diag_program(m, E, 0 * Tw + 2 * tn, λy:num. 0)",
			ByArith(positive, rates, narrowRate, gate_program.RatedConstant.At(m, E, Tw, tn, zero)))
		oneWord := arg.Have(
			"the constant 1",
			"diag_program(m, E, 0 * Tw + 2 * tn, λy:num. 1)",
			ByArith(positive, rates, narrowRate, room, gate_program.RatedConstant.At(m, E, Tw, tn, one)))
		edges := arg.Have(
			"each port has a test of being an edge of the cluster",
			"∀i:num. i < 4 ⇒ diag_program(m, 1, 2 * Tw + 6 * tn, λy:num. bit_value(«edge»(y, i)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				below := b.Assume()
				port := b.Have(
					"the key and the name behind port i",
					"diag_program(m, D, 0 * Tw + 1 * tn, λy:num. K(y, i)) ∧ "+
						"diag_program(m, D, 0 * Tw + 1 * tn, λy:num. N(y, i))",
					By(ports, below))
				sameKey := b.Have(
					"whether the key behind port i is κ",
					"diag_program(m, 1, 1 * Tw + 2 * tn, λy:num. bit_value(K(y, i) = κ(y)))",
					By(
						wideBits,
						wideRate,
						port,
						keys,
						gate_program.RatedEqualTestWide.At(m, D, Tw, tn, zero, one, zero, one,
							b.TermAs[Fun[Nat, Nat]]("λy:num. K(y, i)"), κ)))
				sameName := b.Have(
					"whether the name behind port i is a",
					"diag_program(m, 1, 1 * Tw + 2 * tn, λy:num. bit_value(N(y, i) = a(y)))",
					By(
						wideBits,
						wideRate,
						port,
						names,
						gate_program.RatedEqualTestWide.At(m, D, Tw, tn, zero, one, zero, one,
							b.TermAs[Fun[Nat, Nat]]("λy:num. N(y, i)"), a)))
				otherName := b.Have(
					"whether it is another name",
					"diag_program(m, 1, 1 * Tw + 3 * tn, λy:num. bit_value(¬(N(y, i) = a(y))))",
					By(
						positive,
						rates,
						sameName,
						gate_program.RatedNotTest.At(
							m,
							Tw,
							tn,
							one,
							two,
							b.TermAs[Fun[Nat, Bool]]("λy:num. N(y, i) = a(y)"))))
				b.Show(
					"an edge has the key κ behind it and another name",
					By(
						rates,
						sameKey,
						otherName,
						gate_program.RatedAndTest.At(m, Tw, tn, one, two, one, b.TermAs[Nat]("3"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. K(y, i) = κ(y)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. ¬(N(y, i) = a(y))"))))
			}))
		children := arg.Have(
			"each port has a test of leading to a child",
			"∀i:num. i < 4 ⇒ diag_program(m, 1, 2 * Tw + 17 * tn, λy:num. bit_value(«to child»(y, i)))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				below := b.Assume()
				port := b.Have(
					"the reverse port and the fields of the record behind port i",
					"diag_program(m, E, 0 * Tw + 1 * tn, λy:num. P(y, i)) ∧ "+
						"(∀j:num. j < 7177 ⇒ «narrow entry»(λy:num. X(y, i), j))",
					By(ports, below))
				fields := b.Have(
					"its depth and parent port",
					"«narrow entry»(λy:num. X(y, i), 2) ∧ «narrow entry»(λy:num. X(y, i), 3)",
					By(port))
				depthHere := b.Have(
					"the depth here",
					"«narrow entry»(x, 2)",
					By(record))
				small := b.Have(
					"the depth here, plus one, is a narrow word",
					"∀y:num. y < 2 ^ m ⇒ «entry»(x(y), 2) + 1 < 2 ^ E",
					ByArith(entries, room))
				next := b.Have(
					"the depth one more",
					"diag_program(m, E, 0 * Tw + 4 * tn, λy:num. «entry»(x(y), 2) + 1)",
					By(
						rates,
						narrowRate,
						depthHere,
						oneWord,
						small,
						gate_program.RatedSumProgram.At(m, E, Tw, tn, zero, one, zero, two,
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 2)"), b.TermAs[Fun[Nat, Nat]]("λy:num. 1"))))
				deeper := b.Have(
					"whether the record behind port i has depth one more",
					"diag_program(m, "+
						"    1, "+
						"    0 * Tw + 6 * tn, "+
						"    λy:num. bit_value(«entry»(X(y, i), 2) = «entry»(x(y), 2) + 1))",
					By(
						rates,
						narrowRate,
						fields,
						next,
						gate_program.RatedEqualTestNarrow.At(m, E, Tw, tn, zero, one, zero, four,
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(X(y, i), 2)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), 2) + 1"))))
				parent := b.Have(
					"whether it names the reverse port as its parent",
					"diag_program(m, 1, 0 * Tw + 3 * tn, λy:num. bit_value(«entry»(X(y, i), 3) = P(y, i)))",
					By(
						rates,
						narrowRate,
						fields,
						port,
						gate_program.RatedEqualTestNarrow.At(m, E, Tw, tn, zero, one, zero, one,
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(X(y, i), 3)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. P(y, i)"))))
				edge := b.Have(
					"whether port i is an edge",
					"diag_program(m, 1, 2 * Tw + 6 * tn, λy:num. bit_value(«edge»(y, i)))",
					By(edges, below))
				deeperEdge := b.Have(
					"an edge to a record of depth one more",
					"diag_program(m, "+
						"    1, "+
						"    2 * Tw + 13 * tn, "+
						"    λy:num. bit_value(«edge»(y, i) ∧ «entry»(X(y, i), 2) = «entry»(x(y), 2) + 1))",
					By(
						rates,
						edge,
						deeper,
						gate_program.RatedAndTest.At(m, Tw, tn, two, b.TermAs[Nat]("6"), zero, b.TermAs[Nat]("6"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «edge»(y, i)"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(X(y, i), 2) = «entry»(x(y), 2) + 1"))))
				b.Show(
					"whose parent port is the reverse port",
					By(
						rates,
						deeperEdge,
						parent,
						gate_program.RatedAndTest.At(m, Tw, tn, two, b.TermAs[Nat]("13"), zero, b.TermAs[Nat]("3"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «edge»(y, i) ∧ «entry»(X(y, i), 2) = «entry»(x(y), 2) + 1"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(X(y, i), 3) = P(y, i)"))))
			}))
		sums := arg.Have(
			"each field of the children has a program of their sum",
			"∀j:num. j < 7177 ⇒ diag_program(m, E, 8 * Tw + 90 * tn, λy:num. «child fields»(y, j))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				field := b.Assume()
				terms := b.Have(
					"field j of the record behind each port, where the port leads to a child",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i < 4"},
						Conclusion: "diag_program(m, " +
							"    E, " +
							"    2 * Tw + 21 * tn, " +
							"    λy:num. COND(«to child»(y, i), «entry»(X(y, i), j), 0))",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						below := c.Assume()
						child := c.Have(
							"whether port i leads to a child",
							"diag_program(m, 1, 2 * Tw + 17 * tn, λy:num. bit_value(«to child»(y, i)))",
							By(children, below))
						value := c.Have(
							"field j behind port i",
							"«narrow entry»(λy:num. X(y, i), j)",
							By(ports, below, field))
						c.Show(
							"selected by the test",
							By(
								rates,
								narrowRate,
								child,
								value,
								zeroWord,
								gate_program.RatedSelectProgram.At(m, E, Tw, tn, two, c.TermAs[Nat]("17"), zero, one, zero, two,
									c.TermAs[Fun[Nat, Bool]]("λy:num. «to child»(y, i)"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(X(y, i), j)"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. 0"))))
					}))
				summand := b.TermAs[Fun[Nat, Fun[Nat, Nat]]](
					"λi y:num. COND(«to child»(y, i), «entry»(X(y, i), j), 0)")
				small := b.Have(
					"the sum is a narrow word",
					"∀y:num. y < 2 ^ m ⇒ «child fields»(y, j) < 2 ^ E",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("y")
						c.Assume()
						each := c.Have(
							"each term is at most 2^w",
							"∀i:num. i < 4 ⇒ COND(«to child»(y, i), «entry»(X(y, i), j), 0) ≤ 2 ^ w",
							ByArith(entries))
						total := c.Have(
							"so the four are at most 4·2^w",
							"«child fields»(y, j) ≤ 4 * 2 ^ w",
							By(
								each,
								nat_sum.SumBelowBound.At(c.TermAs[Nat]("2 ^ w"),
									c.TermAs[Fun[Nat, Nat]]("λi:num. COND(«to child»(y, i), «entry»(X(y, i), j), 0)"), four)))
						c.Show(
							"which a narrow word holds",
							ByArith(total, room))
					}))
				b.Show(
					"the sum of the four",
					By(
						positive,
						rates,
						narrowRate,
						terms,
						small,
						gate_program.RatedSumBelow.At(m, E, Tw, tn, two, b.TermAs[Nat]("21"), summand, four)))
			}))
		arg.Show(
			"the edge, child and children's tests",
			By(edges, children, sums))
	}),
})}

// RoundFieldTests — the field tests a quantile round repeats, as programs on an input that
// reads the round's fields: that field j agrees across the cluster's edges, that at the root
// field l is field j, and that field j is a count over the ports plus the children's sum of
// field j.
var RoundFieldTests = roundFieldTestsThm{family.Add(registry.ProofEntry{
	Name: "RoundFieldTests",
	Key:  "prop_f47927049df3ea75",
	Build: family.Theorem(Statement{
		Binders: "∀m D E Tw tn w:num. ∀a κ x:(num → num). ∀P N K X:(num → num → num).",
		Hypotheses: []string{
			"port_round_inputs(m, D, E, Tw, tn, w, a, κ, x, P, N, K, X)",
		},
		Conclusion: "(∀j:num. " +
			"    j < 7177 ⇒ " +
			"    diag_program(m, " +
			"        1, " +
			"        4 * 2 * Tw + (4 * (12 + 1) + 1) * tn, " +
			"        λy:num. " +
			"            bit_value( " +
			"                ∀i:num. i < 4 ∧ «edge»(y, i) ⇒ «entry»(X(y, i), j) = «entry»(x(y), j)))) ∧ " +
			"(∀j l:num. " +
			"    j < 7177 ∧ l < 7177 ⇒ " +
			"    diag_program(m, " +
			"        1, " +
			"        0 * Tw + (4 + 3 + 3) * tn, " +
			"        λy:num. bit_value(«entry»(x(y), 2) = 0 ⇒ «entry»(x(y), l) = «entry»(x(y), j)))) ∧ " +
			"(∀j:num. ∀C:(num → num → bool). " +
			"    j < 7177 ∧ " +
			"    (∀i:num. i < 4 ⇒ diag_program(m, 1, 2 * Tw + 6 * tn, λy:num. bit_value(C(y, i)))) ⇒ " +
			"    diag_program(m, " +
			"        1, " +
			"        (8 + 8) * Tw + (50 + 90 + 3) * tn, " +
			"        λy:num. " +
			"            bit_value(«entry»(x(y), j) = Σ_{i<4} COND(C(y, i), 1, 0) + «child fields»(y, j))))",
		Abbrev: Abbrev{
			{Name: "narrow entry", Text: "λz:(num → num). λj:num. " +
				"    diag_program(m, E, 0 * Tw + 1 * tn, λy:num. «entry»(z(y), j))"},
			{Name: "edge", Text: "λy i:num. K(y, i) = κ(y) ∧ N(y, i) ≠ a(y)"},
			{Name: "to child", Text: "λy i:num. " +
				"    «edge»(y, i) ∧ «entry»(X(y, i), 2) = «entry»(x(y), 2) + 1 ∧ «entry»(X(y, i), 3) = P(y, i)"},
			{Name: "child fields", Text: "λy j:num. Σ_{i<4} COND(«to child»(y, i), «entry»(X(y, i), j), 0)"},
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
		tests := arg.Have(
			"the edge, child and children tests at the ports",
			"(∀i:num. "+
				"    i < 4 ⇒ "+
				"    diag_program(m, 1, 2 * Tw + 6 * tn, λy:num. bit_value(«edge»(y, i))) ∧ "+
				"    diag_program(m, 1, 2 * Tw + 17 * tn, λy:num. bit_value(«to child»(y, i)))) ∧ "+
				"(∀j:num. j < 7177 ⇒ diag_program(m, E, 8 * Tw + 90 * tn, λy:num. «child fields»(y, j)))",
			By(inputs, RoundPortTests.At(m, D, E, Tw, tn, w, a, κ, x, P, N, K, X)))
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
		consts := arg.Have(
			"each field has a test of agreeing across the cluster's edges",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j < 7177",
				},
				Conclusion: "diag_program(m, " +
					"    1, " +
					"    8 * Tw + 53 * tn, " +
					"    λy:num. bit_value(∀i:num. i < 4 ∧ «edge»(y, i) ⇒ «entry»(X(y, i), j) = «entry»(x(y), j)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				field := b.Assume()
				here := b.Have(
					"field j here",
					"«narrow entry»(x, j)",
					By(record, field))
				perPort := b.Have(
					"at each port, an edge has field j as here",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < 4",
						},
						Conclusion: "diag_program(m, " +
							"    1, " +
							"    2 * Tw + 12 * tn, " +
							"    λy:num. bit_value(«edge»(y, i) ⇒ «entry»(X(y, i), j) = «entry»(x(y), j)))",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						below := c.Assume()
						edge := c.Have(
							"whether port i is an edge",
							"diag_program(m, 1, 2 * Tw + 6 * tn, λy:num. bit_value(«edge»(y, i)))",
							By(tests, below))
						behind := c.Have(
							"field j behind port i",
							"«narrow entry»(λy:num. X(y, i), j)",
							By(ports, below, field))
						same := c.Have(
							"whether it is field j here",
							"diag_program(m, 1, 0 * Tw + 3 * tn, λy:num. bit_value(«entry»(X(y, i), j) = «entry»(x(y), j)))",
							By(
								rates,
								narrowRate,
								behind,
								here,
								gate_program.RatedEqualTestNarrow.At(
									m,
									E,
									Tw,
									tn,
									c.TermAs[Nat]("0"),
									c.TermAs[Nat]("1"),
									c.TermAs[Nat]("0"),
									c.TermAs[Nat]("1"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(X(y, i), j)"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), j)"))))
						c.Show(
							"at an edge",
							By(
								positive,
								rates,
								edge,
								same,
								gate_program.RatedImpliesTest.At(
									m,
									Tw,
									tn,
									c.TermAs[Nat]("2"),
									c.TermAs[Nat]("6"),
									c.TermAs[Nat]("0"),
									c.TermAs[Nat]("3"),
									c.TermAs[Fun[Nat, Bool]]("λy:num. «edge»(y, i)"),
									c.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(X(y, i), j) = «entry»(x(y), j)"))))
					}))
				all := b.Have(
					"at all four ports",
					"diag_program(m, "+
						"    1, "+
						"    8 * Tw + 53 * tn, "+
						"    λy:num. bit_value(∀i:num. i < 4 ⇒ («edge»(y, i) ⇒ «entry»(X(y, i), j) = «entry»(x(y), j))))",
					By(
						positive,
						rates,
						perPort,
						gate_program.RatedForallTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("2"),
							b.TermAs[Nat]("12"),
							b.TermAs[Fun[Nat, Fun[Nat, Bool]]](
								"λi y:num. «edge»(y, i) ⇒ «entry»(X(y, i), j) = «entry»(x(y), j)"),
							b.TermAs[Nat]("4"))))
				same := b.Have(
					"a port below 4 that is an edge is one condition",
					Statement{
						Binders: "∀y:num.",
						Hypotheses: []string{
							"y < 2 ^ m",
						},
						Conclusion: "(∀i:num. i < 4 ⇒ («edge»(y, i) ⇒ «entry»(X(y, i), j) = «entry»(x(y), j))) ⇔ " +
							"∀i:num. i < 4 ∧ «edge»(y, i) ⇒ «entry»(X(y, i), j) = «entry»(x(y), j)",
					},
					Derive(func(c *Argument) {
						c.FixAs[Nat]("y")
						c.Assume()
						c.Iff()
						c.Forward(
							"an edge below 4 is a port below 4 that is an edge",
							func(d *Argument, ports Fact) {
								d.Show(
									"the same condition",
									By(ports))
							})
						c.Backward(
							"and back",
							func(d *Argument, edges Fact) {
								d.Show(
									"the same condition",
									By(edges))
							})
					}))
				b.Show(
					"so the test of a constant field",
					By(
						all,
						same,
						gate_program.TestAgrees.At(
							m,
							b.TermAs[Nat]("8 * Tw + 53 * tn"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. ∀i:num. i < 4 ⇒ («edge»(y, i) ⇒ «entry»(X(y, i), j) = «entry»(x(y), j))"),
							b.TermAs[Fun[Nat, Bool]](
								"λy:num. ∀i:num. i < 4 ∧ «edge»(y, i) ⇒ «entry»(X(y, i), j) = «entry»(x(y), j)"))))
			}))
		depth := arg.Have(
			"the depth here",
			"«narrow entry»(x, 2)",
			By(record))
		atRoot := arg.Have(
			"whether the depth is 0",
			"diag_program(m, 1, 0 * Tw + 4 * tn, λy:num. bit_value(«entry»(x(y), 2) = 0))",
			By(
				rates,
				narrowRate,
				depth,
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
		roots := arg.Have(
			"at the root, a field read off another has a test",
			Statement{
				Binders: "∀j l:num.",
				Hypotheses: []string{
					"j < 7177",
					"l < 7177",
				},
				Conclusion: "diag_program(m, " +
					"    1, " +
					"    0 * Tw + 10 * tn, " +
					"    λy:num. bit_value(«entry»(x(y), 2) = 0 ⇒ «entry»(x(y), l) = «entry»(x(y), j)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.FixAs[Nat]("l")
				fields := b.Assume()
				both := b.Have(
					"fields j and l here",
					"«narrow entry»(x, j) ∧ «narrow entry»(x, l)",
					By(record, fields))
				same := b.Have(
					"whether field l is field j",
					"diag_program(m, 1, 0 * Tw + 3 * tn, λy:num. bit_value(«entry»(x(y), l) = «entry»(x(y), j)))",
					By(
						rates,
						narrowRate,
						both,
						gate_program.RatedEqualTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), l)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), j)"))))
				b.Show(
					"at depth 0",
					By(
						positive,
						rates,
						atRoot,
						same,
						gate_program.RatedImpliesTest.At(
							m,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("4"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("3"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), 2) = 0"),
							b.TermAs[Fun[Nat, Bool]]("λy:num. «entry»(x(y), l) = «entry»(x(y), j)"))))
			}))
		sums := arg.Have(
			"a field that is a count plus the children's sum of it has a test",
			Statement{
				Binders: "∀j:num. ∀C:(num → num → bool).",
				Hypotheses: []string{
					"j < 7177",
					"∀i:num. i < 4 ⇒ diag_program(m, 1, 2 * Tw + 6 * tn, λy:num. bit_value(C(y, i)))",
				},
				Conclusion: "diag_program(m, " +
					"    1, " +
					"    16 * Tw + 143 * tn, " +
					"    λy:num. bit_value(«entry»(x(y), j) = Σ_{i<4} COND(C(y, i), 1, 0) + «child fields»(y, j)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				b.FixAs[Fun[Nat, Fun[Nat, Bool]]]("C")
				given := b.Conjuncts(
					b.Assume(),
					"j is a field",
					"the counted condition at each port")
				field, counted := given[0], given[1]
				terms := b.Have(
					"each port counts 1 where the condition holds",
					"∀i:num. i < 4 ⇒ diag_program(m, E, 2 * Tw + 11 * tn, λy:num. COND(C(y, i), 1, 0))",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						below := c.Assume()
						holds := c.Have(
							"the condition at port i",
							"diag_program(m, 1, 2 * Tw + 6 * tn, λy:num. bit_value(C(y, i)))",
							By(counted, below))
						c.Show(
							"selected by the test",
							By(
								rates,
								narrowRate,
								holds,
								constants,
								gate_program.RatedSelectProgram.At(
									m,
									E,
									Tw,
									tn,
									c.TermAs[Nat]("2"),
									c.TermAs[Nat]("6"),
									c.TermAs[Nat]("0"),
									c.TermAs[Nat]("2"),
									c.TermAs[Nat]("0"),
									c.TermAs[Nat]("2"),
									c.TermAs[Fun[Nat, Bool]]("λy:num. C(y, i)"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. 1"),
									c.TermAs[Fun[Nat, Nat]]("λy:num. 0"))))
					}))
				countSmall := b.Have(
					"the count is a narrow word",
					"∀y:num. y < 2 ^ m ⇒ Σ_{i<4} COND(C(y, i), 1, 0) < 2 ^ E",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("y")
						c.Assume()
						each := c.Have(
							"each term is at most 1",
							"∀i:num. i < 4 ⇒ COND(C(y, i), 1, 0) ≤ 1",
							ByArith())
						total := c.Have(
							"so the four are at most 4",
							"Σ_{i<4} COND(C(y, i), 1, 0) ≤ 4 * 1",
							By(
								each,
								nat_sum.SumBelowBound.At(
									c.TermAs[Nat]("1"),
									c.TermAs[Fun[Nat, Nat]]("λi:num. COND(C(y, i), 1, 0)"),
									c.TermAs[Nat]("4"))))
						c.Show(
							"which a narrow word holds",
							ByArith(total, room))
					}))
				count := b.Have(
					"the count of the ports where the condition holds",
					"diag_program(m, E, 8 * Tw + 50 * tn, λy:num. Σ_{i<4} COND(C(y, i), 1, 0))",
					By(
						positive,
						rates,
						narrowRate,
						terms,
						countSmall,
						gate_program.RatedSumBelow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("2"),
							b.TermAs[Nat]("11"),
							b.TermAs[Fun[Nat, Fun[Nat, Nat]]]("λi y:num. COND(C(y, i), 1, 0)"),
							b.TermAs[Nat]("4"))))
				children := b.Have(
					"field j of the children, summed",
					"diag_program(m, E, 8 * Tw + 90 * tn, λy:num. «child fields»(y, j))",
					By(tests, field))
				small := b.Have(
					"the count and the children's sum together are a narrow word",
					"∀y:num. y < 2 ^ m ⇒ Σ_{i<4} COND(C(y, i), 1, 0) + «child fields»(y, j) < 2 ^ E",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("y")
						c.Assume()
						each := c.Have(
							"each count term is at most 1",
							"∀i:num. i < 4 ⇒ COND(C(y, i), 1, 0) ≤ 1",
							ByArith())
						total := c.Have(
							"so the count is at most 4",
							"Σ_{i<4} COND(C(y, i), 1, 0) ≤ 4 * 1",
							By(
								each,
								nat_sum.SumBelowBound.At(
									c.TermAs[Nat]("1"),
									c.TermAs[Fun[Nat, Nat]]("λi:num. COND(C(y, i), 1, 0)"),
									c.TermAs[Nat]("4"))))
						field := c.Have(
							"each child term is at most 2^w",
							"∀i:num. i < 4 ⇒ COND(«to child»(y, i), «entry»(X(y, i), j), 0) ≤ 2 ^ w",
							Derive(func(d *Argument) {
								d.FixAs[Nat]("i")
								d.Assume()
								d.Show(
									"a field is below 2^w",
									ByArith(quantile_separator.EntryBelow.At(w, d.TermAs[Nat]("X(y, i)"), d.TermAs[Nat]("j"))))
							}))
						fields := c.Have(
							"so the children's sum is at most 4·2^w",
							"«child fields»(y, j) ≤ 4 * 2 ^ w",
							By(
								field,
								nat_sum.SumBelowBound.At(
									c.TermAs[Nat]("2 ^ w"),
									c.TermAs[Fun[Nat, Nat]]("λi:num. COND(«to child»(y, i), «entry»(X(y, i), j), 0)"),
									c.TermAs[Nat]("4"))))
						c.Show(
							"which a narrow word holds",
							ByArith(total, fields, room))
					}))
				added := b.Have(
					"the count plus the children's sum",
					"diag_program(m, "+
						"    E, "+
						"    16 * Tw + 141 * tn, "+
						"    λy:num. Σ_{i<4} COND(C(y, i), 1, 0) + «child fields»(y, j))",
					By(
						rates,
						narrowRate,
						count,
						children,
						small,
						gate_program.RatedSumProgram.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("8"),
							b.TermAs[Nat]("50"),
							b.TermAs[Nat]("8"),
							b.TermAs[Nat]("90"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. Σ_{i<4} COND(C(y, i), 1, 0)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «child fields»(y, j)"))))
				here := b.Have(
					"field j here",
					"«narrow entry»(x, j)",
					By(record, field))
				b.Show(
					"compared with field j here",
					By(
						rates,
						narrowRate,
						here,
						added,
						gate_program.RatedEqualTestNarrow.At(
							m,
							E,
							Tw,
							tn,
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("1"),
							b.TermAs[Nat]("16"),
							b.TermAs[Nat]("141"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. «entry»(x(y), j)"),
							b.TermAs[Fun[Nat, Nat]]("λy:num. Σ_{i<4} COND(C(y, i), 1, 0) + «child fields»(y, j)"))))
			}))
		arg.Show(
			"the three field tests",
			By(consts, roots, sums))
	}),
})}
