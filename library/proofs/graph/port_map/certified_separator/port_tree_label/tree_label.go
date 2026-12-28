package port_tree_label

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// TreeLabelBound — five digits below B packed into one label give a number
// below B⁵: each digit added below B times a number below K stays below B·K.
var TreeLabelBound = treeLabelBoundThm{family.Add(registry.ProofEntry{
	Name: "TreeLabelBound",
	Key:  "prop_24bfd22b17046e35",
	Build: family.Theorem(Statement{
		Binders: "∀B c ρ δ π s:num.",
		Hypotheses: []string{
			"c < B",
			"ρ < B",
			"δ < B",
			"π < B",
			"s < B",
		},
		Conclusion: "«packed» < B ^ 5",
	}, func(a *Argument, B, c, ρ, δ, π, s *Expr[Nat], bounds Fact) {
		digit := a.Have(
			"a digit below B over a number below K stays below B·K",
			"∀K x y:num. x < B ∧ y < K ⇒ x + B * y < B * K",
			Derive(func(a *Argument) {
				K := a.FixAs[Nat]("K")
				a.FixAs[Nat]("x")
				a.FixAs[Nat]("y")
				below := a.Assume()
				a.Show(
					"B·y + B is at most B·K",
					ByArith(below, nat_order.LessEqMulMono.At(B, a.TermAs[Nat]("y + 1"), K)))
			}))
		a.Show(
			"add the digits one at a time",
			ByArith(
				bounds,
				digit.At(B, π, s),
				digit.At(a.TermAs[Nat]("B * B"), δ, a.TermAs[Nat]("π + B * s")),
				digit.At(a.TermAs[Nat]("B * (B * B)"), ρ, a.TermAs[Nat]("δ + B * (π + B * s)")),
				digit.At(a.TermAs[Nat]("B * (B * (B * B))"), c, a.TermAs[Nat]("ρ + B * (δ + B * (π + B * s))"))))
	}),
})}

// TreeLabelFields — a label packs five fields in base B, the size in the
// lowest digit, then the root, the depth and the port, and the subtree total
// above them all; with the four lower fields below B, each is read back as its
// digit, peeled off one division by B at a time.
var TreeLabelFields = treeLabelFieldsThm{family.Add(registry.ProofEntry{
	Name: "TreeLabelFields",
	Key:  "prop_3609cf0e086f182a",
	Build: family.Theorem(Statement{
		Binders: "∀B c ρ δ π s:num.",
		Hypotheses: []string{
			"c < B",
			"ρ < B",
			"δ < B",
			"π < B",
		},
		Conclusion: "rem(«packed», B) = c ∧ " +
			"«root»(«packed») = ρ ∧ " +
			"«depth»(«packed») = δ ∧ " +
			"«port»(«packed») = π ∧ " +
			"«total»(«packed») = s",
	}, func(a *Argument, B, c, ρ, δ, π, s *Expr[Nat], bounds Fact) {
		first := a.Have(
			"dividing the label by B leaves c over the label of the four upper fields",
			"div(«packed», B) = ρ + B * (δ + B * (π + B * s)) ∧ rem(«packed», B) = c",
			ByArith(
				bounds,
				nat_div_mod.DivModUniq.At(
					a.TermAs[Nat]("«packed»"),
					B,
					a.TermAs[Nat]("ρ + B * (δ + B * (π + B * s))"),
					c)))
		second := a.Have(
			"dividing again leaves ρ",
			"div(div(«packed», B), B) = δ + B * (π + B * s) ∧ rem(div(«packed», B), B) = ρ",
			ByArith(
				first,
				bounds,
				nat_div_mod.DivModUniq.At(
					a.TermAs[Nat]("ρ + B * (δ + B * (π + B * s))"),
					B,
					a.TermAs[Nat]("δ + B * (π + B * s)"),
					ρ)))
		third := a.Have(
			"and again leaves δ",
			"div(div(div(«packed», B), B), B) = π + B * s ∧ rem(div(div(«packed», B), B), B) = δ",
			ByArith(
				second,
				bounds,
				nat_div_mod.DivModUniq.At(
					a.TermAs[Nat]("δ + B * (π + B * s)"),
					B,
					a.TermAs[Nat]("π + B * s"),
					δ)))
		fourth := a.Have(
			"and the last division leaves π under s",
			"div(div(div(div(«packed», B), B), B), B) = s ∧ rem(div(div(div(«packed», B), B), B), B) = π",
			ByArith(third, bounds, nat_div_mod.DivModUniq.At(a.TermAs[Nat]("π + B * s"), B, s, π)))
		a.Show(
			"so each field is read back",
			By(first, second, third, fourth))
	}),
})}

// TreeLabelOfFields — every number is the label of its five fields in base
// B: four divisions with remainder by B, put back together.
var TreeLabelOfFields = treeLabelOfFieldsThm{family.Add(registry.ProofEntry{
	Name: "TreeLabelOfFields",
	Key:  "prop_76ffc527bf317ee2",
	Build: family.Theorem(Statement{
		Binders: "∀B y:num.",
		Hypotheses: []string{
			"0 < B",
		},
		Conclusion: "y = rem(y, B) + B * («root»(y) + B * («depth»(y) + B * («port»(y) + B * «total»(y))))",
	}, func(a *Argument, B, y *Expr[Nat], positive Fact) {
		nonzero := a.Have(
			"B is not zero",
			"B ≠ 0",
			ByArith(positive))
		division := a.Have(
			"every number is its quotient by B times B plus its remainder",
			"∀m:num. m = div(m, B) * B + rem(m, B)",
			a.ForEach(func(m *Expr[Nat]) Action { return By(nonzero, nat_div_mod.Division.At(m, B)) }))
		q1 := a.TermAs[Nat]("div(y, B)")
		q2 := a.TermAs[Nat]("div(div(y, B), B)")
		q3 := a.TermAs[Nat]("div(div(div(y, B), B), B)")
		a.Show(
			"substitute the four divisions into one another",
			ByArith(
				division.At(y),
				Scaled(B, division.At(q1)),
				Scaled(a.TermAs[Nat]("B * B"), division.At(q2)),
				Scaled(a.TermAs[Nat]("B * B * B"), division.At(q3))))
	}),
})}

// PortTreeChecks — a labeling passes the radius-one tree checks exactly when
// it vanishes off V, stays below the alphabet bound on V, and passes the tree
// test at every vertex of V with the reverse ports, the names and the labels
// behind its ports read as plain functions of the port. The checks hand the
// test these functions cut off at 4, and the test reads them only at the four
// ports, where the two agree.
var PortTreeChecks = portTreeChecksThm{family.Add(registry.ProofEntry{
	Name: "PortTreeChecks",
	Key:  "prop_5e382b70315e19d2",
	Build: family.Sections(
		"∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀A B:num. ∀z:(num → num). "+
			"    port_checks(V, σ, p, A, port_tree_test(B), z) ⇔ "+
			"    (∀u:num. u ∉ V ⇒ z(u) = 0) ∧ "+
			"    (∀u:num. "+
			"        u ∈ V ⇒ "+
			"        z(u) < A ∧ "+
			"        port_tree_test(B, "+
			"            p(u), "+
			"            z(u), "+
			"            λi:num. snd(σ((u, i))), "+
			"            λi:num. p(fst(σ((u, i)))), "+
			"            λi:num. z(fst(σ((u, i))))))",
		func(ctx *Script, headline string) *GoalStackNode {
			// The test passes for any reverse ports, names and labels that agree
			// with passing ones at the four ports.
			carry := ctx.Lemma(Statement{
				Binders: "∀B n x:num. ∀P Q Z P₂ Q₂ Z₂:(num → num).",
				Hypotheses: []string{
					"∀i:num. i < 4 ⇒ P₂(i) = P(i) ∧ Q₂(i) = Q(i) ∧ Z₂(i) = Z(i)",
					"port_tree_test(B, n, x, P, Q, Z)",
				},
				Conclusion: "port_tree_test(B, n, x, P₂, Q₂, Z₂)",
				Abbrev: Abbrev{
					{
						Name: "tree child",
						Text: "λP Q Z:(num → num). λi:num. " +
							"    COND(Q(i) ≠ n ∧ «depth»(Z(i)) = «depth»(x) + 1 ∧ «port»(Z(i)) = P(i), «total»(Z(i)), 0)",
					},
				},
			}, func(
				a *Argument,
				B, n, x *Expr[Nat],
				P, Q, Z, P2, Q2, Z2 *Arrow[Nat, Nat],
				agree, test Fact,
			) {
				checks := a.Unfolded(test, PortTreeTestDef)
				parts := a.Conjuncts(
					checks,
					"the root is a name at most n",
					"depth 0 marks the vertex named by the root",
					"root, size and depth agree across a real edge",
					"the root has port 0 and its total is the size",
					"below the root the parent port is the first port one level up",
					"the total is one more than the children's totals")
				across := a.Have(
					"root, size and depth agree across the real edges of the new ports",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < 4",
							"Q₂(i) ≠ n",
						},
						Conclusion: "«root»(Z₂(i)) = «root»(x) ∧ " +
							"rem(Z₂(i), B) = rem(x, B) ∧ " +
							"«depth»(x) ≤ «depth»(Z₂(i)) + 1",
					},
					Derive(func(a *Argument) {
						i := a.FixAs[Nat]()
						edge := a.Assume()
						a.Show(
							"the ports behind port i are the same",
							By(Normalized, edge, agree.At(i), parts[2].At(i)))
					}))
				parent := a.Have(
					"below the root the same port is the first one level up",
					Statement{
						Hypotheses: []string{
							"0 < «depth»(x)",
						},
						Conclusion: "«port»(x) < 4 ∧ " +
							"Q₂(«port»(x)) ≠ n ∧ " +
							"«depth»(Z₂(«port»(x))) + 1 = «depth»(x) ∧ " +
							"(∀i:num. i < «port»(x) ∧ Q₂(i) ≠ n ⇒ «depth»(Z₂(i)) + 1 ≠ «depth»(x))",
					},
					Derive(func(a *Argument) {
						deep := a.Assume()
						a.Show(
							"every port before the parent port is one of the four",
							By(deep, agree, parts[4], nat_order.LessThanTrans))
					}))
				pointwise := a.Have(
					"each port contributes the same child total",
					"∀i:num. i < 4 ⇒ «tree child»(P₂, Q₂, Z₂, i) = «tree child»(P, Q, Z, i)",
					Derive(func(a *Argument) {
						i := a.FixAs[Nat]()
						below := a.Assume()
						a.Show(
							"the port's entries agree",
							By(below, agree.At(i)))
					}))
				children := a.Have(
					"so the children's totals agree",
					"sum({i:num | i < 4}, «tree child»(P₂, Q₂, Z₂)) = sum({i:num | i < 4}, «tree child»(P, Q, Z))",
					By(pointwise, nat_sum.Congruence))
				a.Show(
					"the new ports pass every check",
					Simp(Fwd(PortTreeTestDef)),
					By(checks, across, parent, children))
			})
			// Cutting the reverse ports, names and labels off at 4 does not change the test.
			local := ctx.Lemma(
				"∀B n x:num. ∀P Q Z:(num → num). "+
					"    port_tree_test(B, "+
					"        n, "+
					"        x, "+
					"        λi:num. COND(i < 4, P(i), 0), "+
					"        λi:num. COND(i < 4, Q(i), 0), "+
					"        λi:num. COND(i < 4, Z(i), 0)) ⇔ "+
					"    port_tree_test(B, n, x, P, Q, Z)",
				func(a *Argument, B, n, x *Expr[Nat], P, Q, Z *Arrow[Nat, Nat]) {
					cutP := a.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < 4, P(i), 0)")
					cutQ := a.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < 4, Q(i), 0)")
					cutZ := a.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < 4, Z(i), 0)")
					a.Iff()
					a.Forward(
						"the plain functions agree with the cut ones at the four ports",
						func(a *Argument, cut Fact) {
							a.Show(
								"carry the test across",
								By(cut, At(carry, B, n, x, cutP, cutQ, cutZ, P, Q, Z)))
						})
					a.Backward(
						"the cut functions agree with the plain ones at the four ports",
						func(a *Argument, plain Fact) {
							a.Show(
								"carry the test across",
								By(plain, At(carry, B, n, x, P, Q, Z, cutP, cutQ, cutZ)))
						})
				})
			return ctx.Theorem(headline, func(
				a *Argument,
				V *Expr[Set[Nat]],
				σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
				p *Arrow[Nat, Nat],
				A, B *Expr[Nat],
				z *Arrow[Nat, Nat],
			) {
				a.Show(
					"read the checks with the ports uncut",
					Simp(Fwd(PortChecksDef), Fwd(indexed_functions.IndexedFunctionsDef), Fwd(local)),
					SetTac())
			})
		}),
})}

// TreeTestPorts — the tree test at a vertex named a reads the reverse ports P
// and the labels Z only behind the ports whose name Q differs from a, and Q
// only by whether it does: two readings of the four ports that agree there
// pass the test together.
var TreeTestPorts = treeTestPortsThm{family.Add(registry.ProofEntry{
	Name: "TreeTestPorts",
	Key:  "prop_780e1a9f90e7733e",
	Build: family.Theorem(Statement{
		Binders: "∀B a x:num. ∀P Q Z P₂ Q₂ Z₂:(num → num).",
		Hypotheses: []string{
			"∀i:num. i < 4 ⇒ (Q(i) = a ⇔ Q₂(i) = a) ∧ (Q(i) ≠ a ⇒ P(i) = P₂(i) ∧ Z(i) = Z₂(i))",
			"port_tree_test(B, a, x, P, Q, Z)",
		},
		Conclusion: "port_tree_test(B, a, x, P₂, Q₂, Z₂)",
	}, func(
		arg *Argument,
		B, a, x *Expr[Nat],
		P, Q, Z, P2, Q2, Z2 *Arrow[Nat, Nat],
		agree, passes Fact,
	) {
		termwise := arg.Have(
			"the children's terms agree port by port",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ {i:num | i < 4}"},
				Conclusion: "COND(Q(i) ≠ a ∧ «depth»(Z(i)) = «depth»(x) + 1 ∧ «port»(Z(i)) = P(i), " +
					"    «total»(Z(i)), " +
					"    0) = " +
					"COND(Q₂(i) ≠ a ∧ «depth»(Z₂(i)) = «depth»(x) + 1 ∧ «port»(Z₂(i)) = P₂(i), «total»(Z₂(i)), 0)",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				port := b.Assume()
				b.Show(
					"where the names differ the readings agree",
					By(port, agree.At(i)))
			}))
		children := arg.Have(
			"so do the children's totals",
			"sum({i:num | i < 4}, "+
				"    λi:num. "+
				"        COND(Q(i) ≠ a ∧ «depth»(Z(i)) = «depth»(x) + 1 ∧ «port»(Z(i)) = P(i), "+
				"            «total»(Z(i)), "+
				"            0)) = "+
				"sum({i:num | i < 4}, "+
				"    λi:num. "+
				"        COND(Q₂(i) ≠ a ∧ «depth»(Z₂(i)) = «depth»(x) + 1 ∧ «port»(Z₂(i)) = P₂(i), "+
				"            «total»(Z₂(i)), "+
				"            0))",
			By(termwise, nat_sum.Congruence))
		test := arg.Conjuncts(
			arg.Unfolded(passes, PortTreeTestDef),
			"the root's name is at most a",
			"depth 0 exactly at the root's name",
			"root, size and depth across an edge",
			"the root's port and size",
			"below the root, the parent port",
			"the total adds the children's")
		arg.Show(
			"each clause of the test reads the ports where the names differ",
			Unfold(PortTreeTestDef),
			SplitConjAll(
				Case(
					"the root's name is at most a",
					By(test[0])),
				Case(
					"depth 0 exactly at the root's name",
					By(test[1])),
				Case(
					"root, size and depth across an edge",
					By(Normalized, agree, test[2])),
				Case(
					"the root's port and size",
					By(test[3])),
				Case(
					"below the root, the parent port",
					Derive(func(b *Argument) {
						deeper := b.Assume()
						below := b.Conjuncts(
							b.Have(
								"below the root the test names a parent port",
								"«port»(x) < 4 ∧ "+
									"Q(«port»(x)) ≠ a ∧ "+
									"«depth»(Z(«port»(x))) + 1 = «depth»(x) ∧ "+
									"(∀i:num. i < «port»(x) ∧ Q(i) ≠ a ⇒ «depth»(Z(i)) + 1 ≠ «depth»(x))",
								By(deeper, test[4])),
							"the parent port is a port",
							"it is a real edge",
							"it leads one level up",
							"no earlier port does")
						b.Show(
							"the parent port reads alike",
							SplitConjAll(
								Case(
									"the parent port is a port",
									By(below[0])),
								Case(
									"it is a real edge",
									By(agree, below[0], below[1])),
								Case(
									"it leads one level up",
									By(agree, below[0], below[1], below[2])),
								Case(
									"no earlier port does",
									Derive(func(c *Argument) {
										i := c.FixAs[Nat]("i")
										before := c.Assume()
										c.Show(
											"an earlier port is a port, and reads alike",
											By(
												before,
												below[0],
												below[3],
												agree.At(i),
												nat_order.LessThanTrans.At(i, c.TermAs[Nat]("«port»(x)"), c.TermAs[Nat]("4"))))
									}))))
					})),
				Case(
					"the total adds the children's",
					By(children, test[5]))))
	}),
})}
