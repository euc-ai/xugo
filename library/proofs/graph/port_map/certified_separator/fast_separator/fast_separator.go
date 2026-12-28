package fast_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/quantile_separator"
	"github.com/euc-ai/xugo/library/proofs/nat_num/diagonal_scale"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/words/gate_program"
	"github.com/euc-ai/xugo/library/registry"
)

// FastSeparator — names of B(u) bits and the compression factor B(v) give a separator whose
// test and key reader are programs of width B(u + 1) and cost B(u + 2), with clusters of at
// most B(50000v) vertices: QuantileSeparator at a = B(v), Q = 2B(v), b = vT + 3 and fields of
// W = B(u) + 50000b bits, whose test and reader RoundsTestProgram compiles. Past the T at
// which 2^21·4096b ≤ 2^T, the d = 7177·W·4096b input bits and the (4096b)²·2^40·(W + 1)
// gates are below 2^T·B(u) = B(u + 1) and 2^(2T)·B(u) = B(u + 2), and the clusters, at most
// 1025^(4096b)(2^b + 1) ≤ 2^(45057b + 1), stay below B(50000v) once T ≥ 28.
var FastSeparator = fastSeparatorThm{family.Add(registry.ProofEntry{
	Name: "FastSeparator",
	Key:  "prop_789334c0010be338",
	Reading: "For names of at most B(u) bits and the compression factor B(v), the separator, " +
		"its representative key and its radius-one check have uniform encodings of width at most " +
		"B(u + 1) and evaluation cost at most B(u + 2), with clusters of at most B(50000v) vertices.",
	Build: family.Sections(Statement{
		Binders: "∀u v:num.",
		Hypotheses: []string{
			"0 < u",
			"0 < v",
		},
		Conclusion: "∃T₀:num. ∀T M:num. " +
			"    T₀ ≤ T ∧ M ≤ 2 ^ diag_budget(T, u) ⇒ " +
			"    ∃d K:num. ∃t:(num → num → (num → num) → (num → num) → (num → num) → bool). ∃r:(num → num). " +
			"        0 < d ∧ " +
			"        M ≤ 2 ^ d ∧ " +
			"        10 * d + 8 ≤ diag_budget(T, u + 1) ∧ " +
			"        K ≤ diag_budget(T, 50000 * v) ∧ " +
			"        port_scheme(diag_budget(T, v), K, M, 2 ^ d, t, r) ∧ " +
			"        diag_program(d, d, diag_budget(T, u + 2), r) ∧ " +
			"        (∃g:(num → num). " +
			"            diag_program(10 * d + 8, 1, diag_budget(T, u + 2), g) ∧ " +
			"            (∀a x:num. ∀P N Z:(num → num). " +
			"                a < M ∧ " +
			"                x < 2 ^ d ∧ " +
			"                (∀i:num. i < 4 ⇒ P(i) < 4 ∧ N(i) < M ∧ Z(i) < 2 ^ d) ∧ " +
			"                (∀i:num. 4 ≤ i ⇒ P(i) = 0 ∧ N(i) = 0 ∧ Z(i) = 0) ⇒ " +
			"                g(port_test_input(d, a, x, P, N, Z)) = bit_value(t(a, x, P, N, Z))))",
	}, func(ctx *Script, headline string) *GoalStackNode {
		// One more power of T in the exponent is one more factor 2^T.
		budgetStep := ctx.Lemma("∀T i:num. diag_budget(T, i + 1) = 2 ^ T * diag_budget(T, i)",
			func(a *Argument, T, i *Expr[Nat]) {
				exponent := a.Have(
					"(i + 1)·T is T + i·T",
					"(i + 1) * T = T + i * T",
					ByArith())
				a.Show(
					"so 2^((i + 1)T) is 2^T·2^(iT)",
					ByArith(
						exponent,
						diagonal_scale.DiagBudgetDef.At(T, a.TermAs[Nat]("i + 1")),
						diagonal_scale.DiagBudgetDef.At(T, i),
						nat_arith.PowAdd.At(a.TermAs[Nat]("2"), T, a.TermAs[Nat]("i * T"))))
			})
		// The cluster bound of 4096·b rounds at load factor 2^b/4: 1025 ≤ 2^11 and 2^b + 1 ≤ 2^(b + 1).
		clusterBound := ctx.Lemma("∀b:num. 1025 ^ (4096 * b) * (2 ^ b + 1) ≤ 2 ^ (45057 * b + 1)",
			func(a *Argument, b *Expr[Nat]) {
				rounds := a.TermAs[Nat]("4096 * b")
				two := a.TermAs[Nat]("2")
				base := a.Have(
					"1025^(4096b) ≤ 2048^(4096b) = 2^(11·4096b)",
					"1025 ^ (4096 * b) ≤ 2 ^ (11 * (4096 * b))",
					ByArith(
						nat_order.PowBaseMonotone.At(a.TermAs[Nat]("1025"), a.TermAs[Nat]("2048"), rounds),
						nat_arith.PowPow.At(two, a.TermAs[Nat]("11"), rounds)))
				load := a.Have(
					"2^b + 1 ≤ 2·2^b",
					"2 ^ b + 1 ≤ 2 ^ (b + 1)",
					ByArith(nat_arith.PowAdd.At(two, b, a.TermAs[Nat]("1"))))
				exponent := a.Have(
					"the exponents add up to 45057b + 1",
					"11 * (4096 * b) + (b + 1) = 45057 * b + 1",
					ByArith())
				a.Show(
					"the product of the two bounds",
					ByArith(
						base,
						load,
						exponent,
						nat_arith.PowAdd.At(two, a.TermAs[Nat]("11 * (4096 * b)"), a.TermAs[Nat]("b + 1"))))
			})
		return ctx.Theorem(headline, func(a *Argument, u, v *Expr[Nat], positive Fact) {
			_, linear := a.UnpackAs[Nat](
				nat_order.PowTwoOvertakesLinear.At(a.TermAs[Nat]("2 ^ 21 * (4096 * (v + 3))")),
				"I")
			a.Take(a.TermAs[Nat]("I + 28"))
			T := a.FixAs[Nat]("T")
			M := a.FixAs[Nat]("M")
			given := a.Conjuncts(
				a.Assume(),
				"T is past I + 28",
				"the names have at most B(u) bits")
			late, names := given[0], given[1]
			b, bDef := a.LetAs[Nat]("b", "v * T + 3")
			W, WDef := a.LetAs[Nat]("W", "diag_budget(T, u) + 50000 * b")

			// The programs of 4096b rounds in fields of W bits, read at the d = 7177·W·4096b input bits.
			rounds := a.TermAs[Nat]("4096 * b")
			guards := a.Have(
				"W and 4096b are positive and vT + 1 < W",
				"0 < W ∧ 0 < 4096 * b ∧ v * T + 1 < W",
				ByArith(WDef, bDef))
			programs := a.Conjuncts(
				GroupPremises(guards, RoundsTestProgram.At(W, rounds, a.TermAs[Nat]("v * T + 1"))),
				"the key reader is a program on d bits",
				"some program of (4096b)²·2^40·(W + 1) gates computes the round test")
			g, test := a.UnpackAs[Fun[Nat, Nat]](programs[1], "g")
			compiled := a.Conjuncts(
				test,
				"g is a program of (4096b)²·2^40·(W + 1) gates on the 10d + 8 input bits",
				"g computes the round test on inputs of d-bit names")
			d, dDef := a.LetAs[Nat]("d", "7177 * W * (4096 * b)")
			K, KDef := a.LetAs[Nat]("K", "1025 ^ (4096 * b) * (4 * 2 ^ (v * T + 1) + 1)")
			U := a.TermAs[Nat]("diag_budget(T, u)")
			two := a.TermAs[Nat]("2")

			// The sizes against T: the rounds are few, and B(u) is at least 2^T.
			few := a.Have(
				"past I, 2^21 times the 4096b rounds is at most 2^T",
				"2 ^ 21 * (4096 * b) ≤ 2 ^ T",
				ByArith(linear.At(T), bDef, late))
			wide := a.Have(
				"B(u) = 2^(uT) is at least 2^T",
				"2 ^ T ≤ diag_budget(T, u)",
				ByArith(
					positive,
					diagonal_scale.DiagBudgetDef.At(T, u),
					nat_order.PowTwoMonotone.At(T, a.TermAs[Nat]("u * T"))))
			sizes := a.Have(
				"b and B(u) are positive",
				"0 < b ∧ 0 < diag_budget(T, u)",
				ByArith(bDef, wide))
			narrow := a.Have(
				"50000b is far below B(u), so the fields are narrower than 2B(u)",
				"W < 2 * diag_budget(T, u)",
				ByArith(few, wide, sizes, WDef))
			width := a.Have(
				"the test input has 10d + 8 ≤ B(u + 1) bits",
				"10 * d + 8 ≤ diag_budget(T, u + 1)",
				nat_order.OrderCalc(a.Ctx()).CalcLeibniz(
					a.TermAs[Nat]("10 * d + 8"),
					LeLeg(
						a.TermAs[Nat]("2 ^ 18 * (4096 * b) * diag_budget(T, u)"),
						"W < 2B(u), and 10·7177·2 is below 2^18",
						ByArith(narrow, sizes, dDef)),
					LeLeg(
						a.TermAs[Nat]("2 ^ T * diag_budget(T, u)"),
						"2^18·4096b ≤ 2^T",
						ByArith(few)),
					EqLeg(
						a.TermAs[Nat]("diag_budget(T, u + 1)"),
						"one more factor 2^T",
						ByArith(At(budgetStep, T, u)))))
			square := a.Have(
				"(2^21·4096b)² ≤ (2^T)²",
				"2 ^ 21 * (4096 * b) * (2 ^ 21 * (4096 * b)) ≤ 2 ^ T * 2 ^ T",
				ByArith(few))
			gates := a.Have(
				"the test's (4096b)²·2^40·(W + 1) gates are at most B(u + 2)",
				"(4096 * b) ^ 2 * 2 ^ 40 * (W + 1) ≤ diag_budget(T, u + 2)",
				nat_order.OrderCalc(a.Ctx()).CalcLeibniz(
					a.TermAs[Nat]("(4096 * b) ^ 2 * 2 ^ 40 * (W + 1)"),
					LeLeg(
						a.TermAs[Nat]("(4096 * b) ^ 2 * 2 ^ 40 * (2 * diag_budget(T, u))"),
						"W + 1 ≤ 2B(u)",
						ByArith(narrow)),
					LeLeg(
						a.TermAs[Nat]("2 ^ 21 * (4096 * b) * (2 ^ 21 * (4096 * b)) * diag_budget(T, u)"),
						"2^40 = 2^20·2^20, so 2^40·2 ≤ 2^21·2^21",
						ByArith(nat_arith.PowAdd.At(two, a.TermAs[Nat]("20"), a.TermAs[Nat]("20")))),
					LeLeg(
						a.TermAs[Nat]("2 ^ T * (2 ^ T * diag_budget(T, u))"),
						"2^21·4096b ≤ 2^T, squared",
						ByArith(square)),
					EqLeg(
						a.TermAs[Nat]("diag_budget(T, u + 2)"),
						"two more factors 2^T",
						ByArith(At(budgetStep, T, a.TermAs[Nat]("u + 1")), At(budgetStep, T, u)))))
			reach := a.Have(
				"d ≤ 10d + 8 ≤ B(u + 1) ≤ B(u + 2)",
				"d ≤ diag_budget(T, u + 2)",
				ByArith(
					width,
					a.Have(
						"B(u + 2) = 2^T·B(u + 1)",
						"diag_budget(T, u + 2) = 2 ^ T * diag_budget(T, u + 1)",
						ByArith(At(budgetStep, T, a.TermAs[Nat]("u + 1"))))))

			// The load factor Q = 2^(vT + 1) is 2B(v) and 4Q = 2^b.
			load := a.Have(
				"4Q = 2^(vT + 3) = 2^b",
				"4 * 2 ^ (v * T + 1) = 2 ^ b",
				ByArith(
					a.Have(
						"the exponent vT + 1 + 2 is b",
						"v * T + 1 + 2 = b",
						ByArith(bDef)),
					nat_arith.PowAdd.At(two, a.TermAs[Nat]("v * T + 1"), two)))
			half := a.Have(
				"Q = 2^(vT)·2 = 2B(v)",
				"2 * diag_budget(T, v) = 2 ^ (v * T + 1)",
				ByArith(
					diagonal_scale.DiagBudgetDef.At(T, v),
					nat_arith.PowAdd.At(two, a.TermAs[Nat]("v * T"), a.TermAs[Nat]("1"))))

			// The clusters: K ≤ 2^(45057b + 1) ≤ B(50000v) once T ≥ 28, and the loads fit in W bits.
			clusters := a.Have(
				"K ≤ 2^(45057b + 1)",
				"K ≤ 2 ^ (45057 * b + 1)",
				By(load, KDef, At(clusterBound, b)))
			fewClusters := a.Have(
				"45057(vT + 3) + 1 ≤ 50000vT for vT ≥ 28, so K ≤ B(50000v)",
				"K ≤ diag_budget(T, 50000 * v)",
				ByArith(
					clusters,
					bDef,
					positive,
					late,
					diagonal_scale.DiagBudgetDef.At(T, a.TermAs[Nat]("50000 * v")),
					nat_order.PowTwoMonotone.At(a.TermAs[Nat]("45057 * b + 1"), a.TermAs[Nat]("50000 * v * T"))))
			room := a.Have(
				"M + 2 ≤ 2·2^B(u), so 4(M + 2) ≤ 2^(B(u) + 3)",
				"4 * (M + 2) ≤ 2 ^ (diag_budget(T, u) + 3)",
				ByArith(
					names,
					sizes,
					nat_order.PowTwoMonotone.At(a.TermAs[Nat]("1"), U),
					nat_arith.PowAdd.At(two, U, a.TermAs[Nat]("3"))))
			fits := a.Have(
				"4(M + 2)·K ≤ 2^(B(u) + 45057b + 4) ≤ 2^W",
				"4 * (M + 2) * K ≤ 2 ^ W",
				ByArith(
					room,
					clusters,
					WDef,
					sizes,
					nat_arith.PowAdd.At(two, a.TermAs[Nat]("diag_budget(T, u) + 3"), a.TermAs[Nat]("45057 * b + 1")),
					nat_order.PowTwoMonotone.At(a.TermAs[Nat]("diag_budget(T, u) + 3 + (45057 * b + 1)"), W)))
			inputs := a.Have(
				"M ≤ 2^B(u) ≤ 2^d, as B(u) ≤ W ≤ d",
				"M ≤ 2 ^ d",
				ByArith(names, WDef, dDef, sizes, nat_order.PowTwoMonotone.At(U, d)))

			// The separator and its programs.
			Q := a.TermAs[Nat]("2 ^ (v * T + 1)")
			scheme := a.Have(
				"QuantileSeparator at a = B(v), Q = 2B(v), b and W",
				"port_scheme(diag_budget(T, v), "+
					"    K, "+
					"    M, "+
					"    2 ^ d, "+
					"    port_rounds_test(2 ^ (v * T + 1), W, 4096 * b), "+
					"    port_rounds_key(W, 4096 * b))",
				ByArith(
					sizes,
					load,
					half,
					fits,
					dDef,
					KDef,
					quantile_separator.QuantileSeparator.At(a.TermAs[Nat]("diag_budget(T, v)"), Q, b, W, M)))
			budget := a.TermAs[Nat]("diag_budget(T, u + 2)")
			a.Take(d)
			a.Take(K)
			a.Take(a.TermAs[Fun[Nat, Fun[Nat, Fun3[Fun[Nat, Nat], Fun[Nat, Nat], Fun[Nat, Nat], Bool]]]](
				"port_rounds_test(2 ^ (v * T + 1), W, 4096 * b)"))
			key := a.TermAs[Fun[Nat, Nat]]("port_rounds_key(W, 4096 * b)")
			a.Take(key)
			a.Show(
				"the width, the cluster bound, the scheme and the two programs padded to B(u + 2) gates",
				SplitConjAll(
					Case(
						"d is positive",
						ByArith(guards, dDef)),
					Case(
						"the names fit in d bits",
						By(inputs)),
					Case(
						"the test input fits in B(u + 1) bits",
						By(width)),
					Case(
						"the clusters have at most B(50000v) vertices",
						By(fewClusters)),
					Case(
						"the quantile rounds give the separator",
						By(scheme)),
					Case(
						"the key reader, padded to B(u + 2) gates",
						ByArith(guards, dDef, reach, programs[0], gate_program.GatePadding.At(d, d, d, budget, key))),
					Case(
						"the test program, padded to B(u + 2) gates, computes the test on names below M",
						Derive(func(c *Argument) {
							c.Take(g)
							c.Show(
								"padded, it still computes the test",
								SplitConj(
									Case(
										"padded to B(u + 2) gates",
										By(
											gates,
											compiled[0],
											gate_program.GatePadding.At(
												c.TermAs[Nat]("10 * d + 8"),
												c.TermAs[Nat]("1"),
												c.TermAs[Nat]("(4096 * b) ^ 2 * 2 ^ 40 * (W + 1)"),
												budget,
												g))),
									Case(
										"names below M are names of d bits",
										Derive(func(e *Argument) {
											name := e.FixAs[Nat]("a")
											label := e.FixAs[Nat]("x")
											P := e.FixAs[Fun[Nat, Nat]]("P")
											N := e.FixAs[Fun[Nat, Nat]]("N")
											Z := e.FixAs[Fun[Nat, Nat]]("Z")
											legal := e.Conjuncts(
												e.Assume(),
												"the name a is below M",
												"the label x has d bits",
												"the ports carry legal fields",
												"the fields vanish from port 4 on")
											behind := e.Have(
												"the names behind the ports are below M ≤ 2^d",
												"∀i:num. i < 4 ⇒ P(i) < 4 ∧ N(i) < 2 ^ d ∧ Z(i) < 2 ^ d",
												Derive(func(f *Argument) {
													i := f.FixAs[Nat]("i")
													port := f.Assume()
													f.Show(
														"N(i) < M ≤ 2^d",
														ByArith(legal[2].At(i), port, inputs))
												}))
											e.Show(
												"RoundsTestProgram's test at these inputs",
												ByArith(compiled[1].At(name, label, P, N, Z), legal[0], legal[1], behind, legal[3], inputs))
										}))))
						}))))
		})
	}),
})}
