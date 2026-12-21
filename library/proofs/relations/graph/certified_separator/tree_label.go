package certified_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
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

// PanelNames — the labels of a patch, a vertex's name plus M times the base
// n + 1 digits of the terminals at its four ports, are distinct names below
// M·(n + 1)⁴, and the digit at port j of the label of v is 0 off the boundary
// and one more than the index of the terminal (v, j) on it. Each digit sums
// the indices plus one of the terminals at its dart, of which there is at
// most one, as the terminals are distinct; the name is the remainder on
// division by M, so distinct names give distinct labels.
var PanelNames = panelNamesThm{family.Add(registry.ProofEntry{
	Name: "PanelNames",
	Key:  "prop_f6545164914dbf76",
	Build: family.Theorem(Statement{
		Binders: "∀M n:num. ∀V:set(num). ∀b:(num → prod(num, num)). ∀p:(num → num).",
		Hypotheses: []string{
			"injective_on({i:num | i < n}, b)",
			"port_names(V, M, p)",
		},
		Conclusion: "port_names(V, M * (n + 1) ^ 4, «label») ∧ " +
			"(∀v j:num. v ∈ V ∧ j < 4 ⇒ («digit»(«label»(v), j) = 0 ⇔ (v, j) ∉ port_boundary(n, b))) ∧ " +
			"(∀i:num. i < n ∧ fst(b(i)) ∈ V ∧ snd(b(i)) < 4 ⇒ «digit»(«label»(fst(b(i))), snd(b(i))) = i + 1)",
		Abbrev: Abbrev{
			{Name: "digits", Text: "λv:num. " +
				"    «at»(v, 0) + (n + 1) * («at»(v, 1) + (n + 1) * («at»(v, 2) + (n + 1) * «at»(v, 3)))"},
		},
	}, func(
		a *Argument,
		M, n *Expr[Nat],
		V *Expr[Set[Nat]],
		b *Arrow[Nat, portDart],
		p *Arrow[Nat, Nat],
		distinct, named Fact,
	) {
		names := a.Conjuncts(
			a.Unfolded(named, PortNamesDef),
			"p is one-to-one on V",
			"every name is below M")
		separates := a.Have(
			"distinct indices give distinct terminals",
			"∀x y:num. x ∈ {i:num | i < n} ∧ y ∈ {i:num | i < n} ∧ b(x) = b(y) ⇒ x = y",
			By(distinct, functions.InjectiveOnDef.At(a.TermAs[Set[Nat]]("{i:num | i < n}"), b)))
		terminal := a.Have(
			"at a dart the digit is 0 off the boundary and one more than the index of its terminal on it",
			"∀v j:num. "+
				"    («at»(v, j) = 0 ⇔ (v, j) ∉ port_boundary(n, b)) ∧ "+
				"    «at»(v, j) ≤ n ∧ "+
				"    (∀i:num. i < n ∧ b(i) = (v, j) ⇒ «at»(v, j) = i + 1)",
			Derive(func(a *Argument) {
				a.FixAs[Nat]("v")
				a.FixAs[Nat]("j")
				d := a.TermAs[portDart]("(v, j)")
				a.Cases(a.TermAs[Bool]("(v, j) ∈ port_boundary(n, b)"))
				a.When(
					"(v, j) is the terminal at one index",
					func(a *Argument, on Fact) {
						i, atI := a.ObtainAs[Nat](
							"(v, j) is the terminal at an index i",
							"∃i:num. i < n ∧ b(i) = (v, j)",
							By(on, port_map.PortBoundaryMember.At(n, b, d)))
						only := a.Have(
							"the terminals at (v, j) are i alone",
							"{i:num | i < n ∧ b(i) = (v, j)} = insert(i, ∅)",
							BySets(atI, separates))
						value := a.Have(
							"so the digit is i + 1",
							"«at»(v, j) = i + 1",
							only.Rw(),
							ByArith(
								a.Have(
									"a sum over one index more",
									"nat_sum(insert(i, ∅), λi:num. i + 1) = (i + 1) + nat_sum(∅, λi:num. i + 1)",
									By(
										nat_sum.Clauses,
										finite_set.FiniteRules,
										a.Have(
											"nothing lies in the empty set",
											"i ∉ ∅",
											BySets()))),
								a.Have(
									"the empty sum",
									"nat_sum(∅, λi:num. i + 1) = 0",
									By(nat_sum.Clauses))))
						indexed := a.Have(
							"every index of a terminal at (v, j) is i",
							"∀k:num. k < n ∧ b(k) = (v, j) ⇒ «at»(v, j) = k + 1",
							Derive(func(a *Argument) {
								k := a.FixAs[Nat]("k")
								a.Show(
									"distinct indices give distinct terminals",
									By(a.Assume(), atI, value, separates.At(k, i)))
							}))
						a.Show(
							"the digit is positive, at most n, and names i",
							By(
								indexed,
								a.Have(
									"the digit i + 1 is positive and at most n",
									"(«at»(v, j) = 0 ⇔ (v, j) ∉ port_boundary(n, b)) ∧ «at»(v, j) ≤ n",
									ByArith(on, atI, value))))
					})
				a.Otherwise(
					"no terminal lies at (v, j)",
					func(a *Argument, off Fact) {
						none := a.Have(
							"the terminals at (v, j) are none",
							"{i:num | i < n ∧ b(i) = (v, j)} = ∅",
							BySets(off, port_map.PortBoundaryMember.At(n, b, d)))
						zero := a.Have(
							"so the digit is 0",
							"«at»(v, j) = 0",
							none.Rw(),
							By(nat_sum.Clauses))
						a.Show(
							"0 is at most n, and no index names (v, j)",
							By(
								off,
								zero,
								port_map.PortBoundaryMember.At(n, b, d),
								a.Have(
									"0 is at most n",
									"0 ≤ n",
									ByArith())))
					})
			}))
		clause := a.Have(
			"one more index adds its term",
			"∀f:(num → num). ∀k:num. nat_sum({j:num | j < suc(k)}, f) = nat_sum({j:num | j < k}, f) + f(k)",
			By(nat_sum.BelowClauses))
		four := a.Have(
			"a sum over the four ports has four terms",
			"∀f:(num → num). nat_sum({j:num | j < 4}, f) = f(0) + f(1) + f(2) + f(3)",
			Derive(func(a *Argument) {
				f := a.FixAs[Fun[Nat, Nat]]("f")
				a.Show(
					"peel the indices one at a time",
					ByArith(
						clause.At(f, a.TermAs[Nat]("0")),
						clause.At(f, a.TermAs[Nat]("1")),
						clause.At(f, a.TermAs[Nat]("2")),
						clause.At(f, a.TermAs[Nat]("3")),
						nat_sum.BelowClauses))
			}))
		k := a.TermAs[Nat]("n + 1")
		read := a.Have(
			"the label of a vertex is its name plus M times the number with its four digits",
			Statement{
				Binders:    "∀v:num.",
				Hypotheses: []string{"v ∈ V"},
				Conclusion: "div(«label»(v), M) = «digits»(v) ∧ " +
					"rem(«label»(v), M) = p(v) ∧ " +
					"«digit»(«label»(v), 0) = «at»(v, 0) ∧ " +
					"«digit»(«label»(v), 1) = «at»(v, 1) ∧ " +
					"«digit»(«label»(v), 2) = «at»(v, 2) ∧ " +
					"«digit»(«label»(v), 3) = «at»(v, 3) ∧ " +
					"«label»(v) < M * (n + 1) ^ 4",
			},
			Derive(func(a *Argument) {
				v := a.FixAs[Nat]("v")
				inside := a.Assume()
				d0 := a.TermAs[Nat]("«at»(v, 0)")
				d1 := a.TermAs[Nat]("«at»(v, 1)")
				d2 := a.TermAs[Nat]("«at»(v, 2)")
				d3 := a.TermAs[Nat]("«at»(v, 3)")
				Y := a.TermAs[Nat]("«digits»(v)")
				small := a.Have(
					"each digit is below n + 1",
					"«at»(v, 0) ≤ n ∧ «at»(v, 1) ≤ n ∧ «at»(v, 2) ≤ n ∧ «at»(v, 3) ≤ n",
					By(
						terminal.At(v, a.TermAs[Nat]("0")),
						terminal.At(v, a.TermAs[Nat]("1")),
						terminal.At(v, a.TermAs[Nat]("2")),
						terminal.At(v, a.TermAs[Nat]("3"))))
				sum := a.Have(
					"the sum over the ports is the number with those digits",
					"nat_sum({j:num | j < 4}, λj:num. (n + 1) ^ j * «at»(v, j)) = «digits»(v)",
					ByArith(four.At(a.TermAs[Fun[Nat, Nat]]("λj:num. (n + 1) ^ j * «at»(v, j)"))))
				nameBelow := a.Have(
					"the name lies below M",
					"p(v) < M",
					By(inside, names[1].At(v)))
				top := a.Have(
					"division by M leaves the name and the number",
					"div(«label»(v), M) = «digits»(v) ∧ rem(«label»(v), M) = p(v)",
					ByArith(sum, nameBelow, nat_div_mod.DivModUniq.At(a.TermAs[Nat]("«label»(v)"), M, Y, p.Apply(v))))
				rest1 := a.TermAs[Nat]("«at»(v, 1) + (n + 1) * («at»(v, 2) + (n + 1) * «at»(v, 3))")
				rest2 := a.TermAs[Nat]("«at»(v, 2) + (n + 1) * «at»(v, 3)")
				first := a.Have(
					"the lowest digit is the remainder by n + 1",
					"div(«digits»(v), 1) = «digits»(v) ∧ "+
						"rem(«digits»(v), n + 1) = «at»(v, 0) ∧ "+
						"div(«digits»(v), n + 1) = «at»(v, 1) + (n + 1) * («at»(v, 2) + (n + 1) * «at»(v, 3))",
					ByArith(
						small,
						nat_div_mod.DivModUniq.At(Y, a.TermAs[Nat]("1"), Y, a.TermAs[Nat]("0")),
						nat_div_mod.DivModUniq.At(Y, k, rest1, d0)))
				second := a.Have(
					"the second digit is the remainder of the first quotient",
					"rem(«at»(v, 1) + (n + 1) * («at»(v, 2) + (n + 1) * «at»(v, 3)), n + 1) = «at»(v, 1)",
					ByArith(small, nat_div_mod.DivModUniq.At(rest1, k, rest2, d1)))
				low2 := a.Have(
					"the two lowest digits make a number below (n + 1)²",
					"«at»(v, 0) + (n + 1) * «at»(v, 1) < (n + 1) ^ 2",
					ByArith(small))
				low3 := a.Have(
					"the three lowest digits make a number below (n + 1)³",
					"«at»(v, 0) + (n + 1) * («at»(v, 1) + (n + 1) * «at»(v, 2)) < (n + 1) ^ 3",
					ByArith(
						low2,
						a.Have(
							"the third digit adds at most n·(n + 1)²",
							"(n + 1) ^ 2 * «at»(v, 2) ≤ (n + 1) ^ 2 * n",
							ByArith(small))))
				third := a.Have(
					"the third digit is the remainder of the quotient by (n + 1)²",
					"div(«digits»(v), (n + 1) ^ 2) = «at»(v, 2) + (n + 1) * «at»(v, 3) ∧ "+
						"rem(«at»(v, 2) + (n + 1) * «at»(v, 3), n + 1) = «at»(v, 2)",
					ByArith(
						small,
						low2,
						nat_div_mod.DivModUniq.At(
							Y, a.TermAs[Nat]("(n + 1) ^ 2"), rest2, a.TermAs[Nat]("«at»(v, 0) + (n + 1) * «at»(v, 1)")),
						nat_div_mod.DivModUniq.At(rest2, k, d3, d2)))
				split3 := a.Have(
					"the number is its top digit times (n + 1)³ plus its three lowest digits",
					"«digits»(v) = "+
						"«at»(v, 3) * (n + 1) ^ 3 + («at»(v, 0) + (n + 1) * («at»(v, 1) + (n + 1) * «at»(v, 2)))",
					ByArith())
				fourth := a.Have(
					"the top digit is the quotient by (n + 1)³",
					"div(«digits»(v), (n + 1) ^ 3) = «at»(v, 3) ∧ rem(«at»(v, 3), n + 1) = «at»(v, 3)",
					By(
						split3,
						low3,
						nat_div_mod.DivModUniq.At(
							Y,
							a.TermAs[Nat]("(n + 1) ^ 3"),
							d3,
							a.TermAs[Nat]("«at»(v, 0) + (n + 1) * («at»(v, 1) + (n + 1) * «at»(v, 2))")),
						nat_div_mod.ModLessThan.At(d3, k),
						a.Have(
							"the top digit is below n + 1",
							"«at»(v, 3) < n + 1",
							ByArith(small))))
				fits := a.Have(
					"the number is below (n + 1)⁴",
					"«digits»(v) < (n + 1) ^ 4",
					ByArith(
						split3,
						low3,
						a.Have(
							"the top digit adds at most n·(n + 1)³",
							"(n + 1) ^ 3 * «at»(v, 3) ≤ (n + 1) ^ 3 * n",
							ByArith(small))))
				a.Show(
					"read the digits in base n + 1, and bound the label",
					By(
						top,
						first,
						second,
						third,
						fourth,
						a.Have(
							"the first two powers",
							"(n + 1) ^ 0 = 1 ∧ (n + 1) ^ 1 = n + 1",
							ByArith()),
						a.Have(
							"the label is below M·(n + 1)⁴",
							"«label»(v) < M * (n + 1) ^ 4",
							ByArith(
								nameBelow,
								a.Have(
									"M times one more than the number is at most M·(n + 1)⁴",
									"M * (nat_sum({j:num | j < 4}, λj:num. (n + 1) ^ j * «at»(v, j)) + 1) ≤ M * (n + 1) ^ 4",
									ByArith(
										a.Have(
											"one more than the number is at most (n + 1)⁴",
											"nat_sum({j:num | j < 4}, λj:num. (n + 1) ^ j * «at»(v, j)) + 1 ≤ (n + 1) ^ 4",
											ByArith(sum, fits))))))))
			}))
		digitAt := a.Have(
			"at each of the four ports the digit of the label is the sum of the terminals there",
			"∀v j:num. v ∈ V ∧ j < 4 ⇒ «digit»(«label»(v), j) = «at»(v, j)",
			Derive(func(a *Argument) {
				v := a.FixAs[Nat]("v")
				a.FixAs[Nat]("j")
				given := a.Conjuncts(
					a.Assume(),
					"v lies in V",
					"j is a port")
				atPort := func(a *Argument, port Fact) {
					a.Show(
						"read the digit at that port",
						port.Rw(),
						By(read.At(v), given[0]))
				}
				a.Do(a.Have(
					"j is one of the four ports",
					"j = 0 ∨ (j = 1 ∨ (j = 2 ∨ j = 3))",
					ByArith(given[1])).SplitDisj(
					LeftHolds(
						"the port is 0",
						Given(atPort)),
					RightHolds(
						"the port is 1, 2 or 3",
						Given(func(a *Argument, rest Fact) {
							a.Do(rest.SplitDisj(
								LeftHolds(
									"the port is 1",
									Given(atPort)),
								RightHolds(
									"the port is 2 or 3",
									Given(func(a *Argument, last Fact) {
										a.Do(last.SplitDisj(
											LeftHolds(
												"the port is 2",
												Given(atPort)),
											RightHolds(
												"the port is 3",
												Given(atPort))))
									}))))
						}))))
			}))
		a.Do(SplitConjAll(
			Case(
				"the labels are distinct names below M·(n + 1)⁴",
				Derive(func(a *Argument) {
					a.Do(Simp(Fwd(PortNamesDef)), Simp(Fwd(functions.InjectiveOnDef)))
					a.Show(
						"equal labels have equal names, the remainders on division by M",
						By(read, names[0], functions.InjectiveOnDef))
				})),
			Case(
				"the digit at a port is 0 exactly off the boundary",
				Derive(func(a *Argument) {
					v, j := a.FixAs[Nat]("v"), a.FixAs[Nat]("j")
					given := a.Conjuncts(
						a.Assume(),
						"v lies in V",
						"j is a port")
					a.Show(
						"the digit at j is the sum of the terminals there, which is 0 exactly off the boundary",
						By(given[0], given[1], digitAt.At(v, j), terminal.At(v, j)))
				})),
			Case(
				"the digit of a terminal is its index plus one",
				Derive(func(a *Argument) {
					i := a.FixAs[Nat]("i")
					given := a.Conjuncts(
						a.Assume(),
						"i is an index",
						"its terminal is at a vertex of V",
						"at a port")
					v := a.TermAs[Nat]("fst(b(i))")
					j := a.TermAs[Nat]("snd(b(i))")
					a.Show(
						"the digit there is the sum of the terminals at b(i), which names the index of b(i)",
						By(given[0], given[1], given[2], digitAt.At(v, j), terminal.At(v, j), pairs.PairEta.At(b.Apply(i))))
				}))))
	}),
})}

// PanelCodes — the dart codes 4·label(u) + j are distinct on the darts and
// below 4M(n+1)⁴, and the boundary digit of each terminal is its index plus
// one: the labels are distinct names below M(n+1)⁴ and a port is below 4, so
// a code is read back as its label and its port.
var PanelCodes = panelCodesThm{family.Add(registry.ProofEntry{
	Name: "PanelCodes",
	Key:  "prop_898cee31a9dd8b1b",
	Build: family.Theorem(Statement{
		Binders: "∀M n:num. ∀V:set(num). ∀b:(num → prod(num, num)). ∀p:(num → num).",
		Hypotheses: []string{
			"injective_on({i:num | i < n}, b)",
			"port_names(V, M, p)",
			"port_boundary(n, b) ⊆ port_darts(V)",
		},
		Conclusion: "injective_on(port_darts(V), «code») ∧ " +
			"(∀d:prod(num, num). d ∈ port_darts(V) ⇒ «code»(d) < 4 * (M * (n + 1) ^ 4)) ∧ " +
			"(∀i:num. i < n ⇒ «terminal»(b(i)) = i + 1)",
	}, func(
		a *Argument,
		M, n *Expr[Nat],
		V *Expr[Set[Nat]],
		b *Arrow[Nat, portDart],
		p *Arrow[Nat, Nat],
		distinct, named, onDarts Fact,
	) {
		names := a.Conjuncts(
			GroupPremises(distinct, named, At(PanelNames, M, n, V, b, p)),
			"the labels are distinct names below M(n+1)⁴",
			"a port's digit is zero exactly off the boundary",
			"a terminal's digit is its index plus one")
		labels := a.Conjuncts(
			a.Unfolded(names[0], PortNamesDef),
			"distinct vertices have distinct labels",
			"every label is below M(n+1)⁴")
		apart := a.Have(
			"distinct darts have distinct codes",
			"injective_on(port_darts(V), «code»)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(a *Argument) {
				d, e := a.FixAs[portDart]("d"), a.FixAs[portDart]("e")
				given := a.Conjuncts(
					a.Assume(),
					"d is a dart",
					"e is a dart",
					"d and e have one code")
				ports := a.Have(
					"the vertices of d and e lie in V and their ports are below 4",
					"fst(d) ∈ V ∧ snd(d) < 4 ∧ fst(e) ∈ V ∧ snd(e) < 4",
					By(given[0], given[1], port_map.PortDartMember.At(V, d), port_map.PortDartMember.At(V, e)))
				same := a.Have(
					"a code is read back as its label and its port",
					"«label»(fst(d)) = «label»(fst(e)) ∧ snd(d) = snd(e)",
					ByArith(given[2], ports))
				vertex := a.Have(
					"so d and e sit at one vertex",
					"fst(d) = fst(e)",
					By(ports, same, labels[0], functions.InjectiveOnDef.At(V, a.TermAs[Fun[Nat, Nat]]("«label»"))))
				a.Show(
					"and at one port",
					By(vertex, same, pairs.PairEta.At(d), pairs.PairEta.At(e)))
			}))
		below := a.Have(
			"every code is below 4M(n+1)⁴",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ «code»(d) < 4 * (M * (n + 1) ^ 4)",
			Derive(func(a *Argument) {
				d := a.FixAs[portDart]("d")
				dart := a.Assume()
				ports := a.Have(
					"the vertex of d lies in V and its port is below 4",
					"fst(d) ∈ V ∧ snd(d) < 4",
					By(dart, port_map.PortDartMember.At(V, d)))
				a.Show(
					"the label of the vertex is below M(n+1)⁴",
					ByArith(ports, labels[1].At(a.TermAs[Nat]("fst(d)"))))
			}))
		terminals := a.Have(
			"each terminal's digit is its index plus one",
			"∀i:num. i < n ⇒ «terminal»(b(i)) = i + 1",
			Derive(func(a *Argument) {
				i := a.FixAs[Nat]("i")
				index := a.Assume()
				dart := a.Have(
					"the terminal is a dart",
					"fst(b(i)) ∈ V ∧ snd(b(i)) < 4",
					By(
						index,
						onDarts,
						port_map.PortBoundaryDef.At(n, b),
						set_basic.SubsetDef.At(
							a.TermAs[Set[portDart]]("port_boundary(n, b)"), a.TermAs[Set[portDart]]("port_darts(V)")),
						set_basic.InImage.At(b, a.TermAs[Set[Nat]]("{i:num | i < n}"), b.Apply(i)),
						port_map.PortDartMember.At(V, b.Apply(i))))
				a.Show(
					"read its digit",
					By(index, dart, names[2].At(i)))
			}))
		a.Show(
			"the three facts",
			By(apart, below, terminals))
	}),
})}

// PanelLabelBound — a tree label below A, four dart fields below E and a
// total below E, packed into one panel label, give a number below A·E⁵: each
// digit added below a base times a number below K stays below the base times K.
var PanelLabelBound = panelLabelBoundThm{family.Add(registry.ProofEntry{
	Name: "PanelLabelBound",
	Key:  "prop_dc389dd330d174b9",
	Build: family.Theorem(Statement{
		Binders: "∀A E T S:num. ∀F:(num → num).",
		Hypotheses: []string{
			"T < A",
			"∀j:num. j < 4 ⇒ F(j) < E",
			"S < E",
		},
		Conclusion: "T + A * (F(0) + E * (F(1) + E * (F(2) + E * (F(3) + E * S)))) < A * E ^ 5",
	}, func(a *Argument, A, E, T, S *Expr[Nat], F *Arrow[Nat, Nat], tree, fields, total Fact) {
		digit := a.Have(
			"a digit below a base over a number below K stays below the base times K",
			"∀D K x y:num. x < D ∧ y < K ⇒ x + D * y < D * K",
			Derive(func(a *Argument) {
				D := a.FixAs[Nat]("D")
				K := a.FixAs[Nat]("K")
				a.FixAs[Nat]("x")
				a.FixAs[Nat]("y")
				below := a.Assume()
				a.Show(
					"D·y + D is at most D·K",
					ByArith(below, nat_order.LessEqMulMono.At(D, a.TermAs[Nat]("y + 1"), K)))
			}))
		at := func(j string) Fact { return fields.At(a.TermAs[Nat](j)) }
		a.Show(
			"add the digits one at a time",
			ByArith(
				tree,
				total,
				at("0"),
				at("1"),
				at("2"),
				at("3"),
				digit.At(E, E, a.TermAs[Nat]("F(3)"), S),
				digit.At(E, a.TermAs[Nat]("E * E"), a.TermAs[Nat]("F(2)"), a.TermAs[Nat]("F(3) + E * S")),
				digit.At(
					E, a.TermAs[Nat]("E * (E * E)"), a.TermAs[Nat]("F(1)"), a.TermAs[Nat]("F(2) + E * (F(3) + E * S)")),
				digit.At(
					E,
					a.TermAs[Nat]("E * (E * (E * E))"),
					a.TermAs[Nat]("F(0)"),
					a.TermAs[Nat]("F(1) + E * (F(2) + E * (F(3) + E * S))")),
				digit.At(
					A,
					a.TermAs[Nat]("E * (E * (E * (E * E)))"),
					T,
					a.TermAs[Nat]("F(0) + E * (F(1) + E * (F(2) + E * (F(3) + E * S)))"))))
	}),
})}

// PanelLabelFields — a panel label packs a tree label T below A, four dart
// fields below E and a total S above them in base E; each dart field packs a
// kind bit, a tag below Γ and a height. Every field is read back by division:
// the dart fields and the total are the base-E digits of the quotient by A,
// and a dart field's parts are its remainder by 2 and the base-Γ digits of
// its half.
var PanelLabelFields = panelLabelFieldsThm{family.Add(registry.ProofEntry{
	Name: "PanelLabelFields",
	Key:  "prop_ed4d231b233dfcb3",
	Build: family.Theorem(Statement{
		Binders: "∀A E Γ T S:num. ∀K G H:(num → num).",
		Hypotheses: []string{
			"T < A",
			"∀j:num. j < 4 ⇒ K(j) < 2 ∧ G(j) < Γ ∧ «F»(j) < E",
		},
		Conclusion: "rem(«x», A) = T ∧ " +
			"div(div(«x», A), E ^ 4) = S ∧ " +
			"(∀j:num. " +
			"    j < 4 ⇒ " +
			"    rem(div(div(«x», A), E ^ j), E) = «F»(j) ∧ " +
			"    rem(«F»(j), 2) = K(j) ∧ " +
			"    rem(div(«F»(j), 2), Γ) = G(j) ∧ " +
			"    div(div(«F»(j), 2), Γ) = H(j))",
		Abbrev: Abbrev{
			{Name: "F", Text: "λj:num. K(j) + 2 * (G(j) + Γ * H(j))"},
			{Name: "x", Text: "T + A * («F»(0) + E * («F»(1) + E * («F»(2) + E * («F»(3) + E * S))))"},
		},
	}, func(
		a *Argument,
		A, E, Γ, T, S *Expr[Nat],
		K, G, H *Arrow[Nat, Nat],
		below, fields Fact,
	) {
		y := a.TermAs[Nat]("«F»(0) + E * («F»(1) + E * («F»(2) + E * («F»(3) + E * S)))")
		small := a.Have(
			"the four dart fields are below E",
			"«F»(0) < E ∧ «F»(1) < E ∧ «F»(2) < E ∧ «F»(3) < E",
			By(
				fields.At(a.TermAs[Nat]("0")),
				fields.At(a.TermAs[Nat]("1")),
				fields.At(a.TermAs[Nat]("2")),
				fields.At(a.TermAs[Nat]("3")),
				a.Have(
					"the ports are below 4",
					"0 < 4 ∧ 1 < 4 ∧ 2 < 4 ∧ 3 < 4",
					ByArith())))
		top := a.Have(
			"division by A leaves T and the base-E number of the other fields",
			"div(«x», A) = «F»(0) + E * («F»(1) + E * («F»(2) + E * («F»(3) + E * S))) ∧ rem(«x», A) = T",
			ByArith(below, nat_div_mod.DivModUniq.At(a.TermAs[Nat]("«x»"), A, y, T)))
		digits := a.Have(
			"the base-E digits of the quotient are the dart fields, the total above them",
			"rem(«F»(0) + E * («F»(1) + E * («F»(2) + E * («F»(3) + E * S))), E) = «F»(0) ∧ "+
				"rem(div(«F»(0) + E * («F»(1) + E * («F»(2) + E * («F»(3) + E * S))), E), E) = «F»(1) ∧ "+
				"rem(div(div(«F»(0) + E * («F»(1) + E * («F»(2) + E * («F»(3) + E * S))), E), E), E) = «F»(2) ∧ "+
				"rem(div(div(div(«F»(0) + E * («F»(1) + E * («F»(2) + E * («F»(3) + E * S))), E), E), E), E) = "+
				"«F»(3) ∧ "+
				"div(div(div(div(«F»(0) + E * («F»(1) + E * («F»(2) + E * («F»(3) + E * S))), E), E), E), E) = S",
			By(
				small,
				TreeLabelFields.At(
					E,
					a.TermAs[Nat]("«F»(0)"),
					a.TermAs[Nat]("«F»(1)"),
					a.TermAs[Nat]("«F»(2)"),
					a.TermAs[Nat]("«F»(3)"),
					S)))
		yv, _ := a.LetAs[Nat]("y", "«F»(0) + E * («F»(1) + E * («F»(2) + E * («F»(3) + E * S)))")
		powers := a.Have(
			"dividing by a power of E divides by E that many times",
			"div(y, E ^ 0) = y ∧ "+
				"div(y, E ^ 1) = div(y, E) ∧ "+
				"div(y, E ^ 2) = div(div(y, E), E) ∧ "+
				"div(y, E ^ 3) = div(div(div(y, E), E), E) ∧ "+
				"div(y, E ^ 4) = div(div(div(div(y, E), E), E), E)",
			ByArith(
				nat_div_mod.DivOne.At(yv),
				nat_div_mod.DivDiv.At(yv, E, E),
				nat_div_mod.DivDiv.At(a.TermAs[Nat]("div(y, E)"), E, E),
				nat_div_mod.DivDiv.At(yv, E, a.TermAs[Nat]("E * E")),
				nat_div_mod.DivDiv.At(a.TermAs[Nat]("div(div(y, E), E)"), E, E),
				nat_div_mod.DivDiv.At(yv, a.TermAs[Nat]("E * E"), a.TermAs[Nat]("E * E"))))
		parts := a.Have(
			"a dart field is its kind plus twice its tag and Γ times its height",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < 4"},
				Conclusion: "rem(«F»(j), 2) = K(j) ∧ rem(div(«F»(j), 2), Γ) = G(j) ∧ div(div(«F»(j), 2), Γ) = H(j)",
			},
			Derive(func(a *Argument) {
				j := a.FixAs[Nat]("j")
				port := a.Assume()
				half := a.TermAs[Nat]("G(j) + Γ * H(j)")
				a.Show(
					"divide by 2, then by Γ",
					ByArith(
						fields.At(j),
						port,
						nat_div_mod.DivModUniq.At(a.TermAs[Nat]("«F»(j)"), a.TermAs[Nat]("2"), half, K.Apply(j)),
						nat_div_mod.DivModUniq.At(half, Γ, H.Apply(j), G.Apply(j))))
			}))
		a.Do(SplitConjAll(
			Case(
				"the remainder by A is T",
				By(top)),
			Case(
				"the quotient by A, divided by E⁴, is the total",
				By(Normalized, top, digits, powers)),
			Case(
				"the digit j of the quotient is the dart field j, with its kind, tag and height",
				Derive(func(a *Argument) {
					j := a.FixAs[Nat]("j")
					port := a.Assume()
					a.Show(
						"j is one of the four ports",
						By(
							top,
							digits,
							powers,
							port,
							parts.At(j),
							a.Have(
								"the ports are 0, 1, 2 and 3",
								"j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3",
								ByArith(port))))
				}))))
	}),
})}

// PanelLabelOfFields — every number is the panel label of its fields: its
// remainder by A, the four base-E digits of its quotient by A, each split into
// its parity and the base-Γ digits of its half, and the total above them.
// Each field is a remainder and the next a quotient, so substituting the
// divisions into one another gives the number back.
var PanelLabelOfFields = panelLabelOfFieldsThm{family.Add(registry.ProofEntry{
	Name: "PanelLabelOfFields",
	Key:  "prop_6389aeb592ad77d6",
	Build: family.Theorem(Statement{
		Binders: "∀A E Γ x:num.",
		Hypotheses: []string{
			"0 < A",
			"0 < E",
			"0 < Γ",
		},
		Conclusion: "x = " +
			"rem(x, A) + A * («F»(0) + E * («F»(1) + E * («F»(2) + E * («F»(3) + E * div(div(x, A), E ^ 4)))))",
		Abbrev: Abbrev{
			{Name: "D", Text: "λj:num. rem(div(div(x, A), E ^ j), E)"},
			{Name: "F", Text: "λj:num. " +
				"    rem(«D»(j), 2) + 2 * (rem(div(«D»(j), 2), Γ) + Γ * div(div(«D»(j), 2), Γ))"},
		},
	}, func(a *Argument, A, E, Γ, x *Expr[Nat], positiveA, positiveE, positiveΓ Fact) {
		division := a.Have(
			"every number is its quotient times the divisor plus its remainder",
			"∀m d:num. 0 < d ⇒ m = div(m, d) * d + rem(m, d)",
			Derive(func(a *Argument) {
				m, d := a.FixAs[Nat]("m"), a.FixAs[Nat]("d")
				a.Show(
					"divide m by d",
					ByArith(a.Assume(), nat_div_mod.Division.At(m, d)))
			}))
		halves := a.Have(
			"a field is its parity plus twice the base-Γ digits of its half",
			"∀j:num. «D»(j) = «F»(j)",
			Derive(func(a *Argument) {
				a.FixAs[Nat]("j")
				field := a.TermAs[Nat]("«D»(j)")
				half := a.TermAs[Nat]("div(«D»(j), 2)")
				a.Show(
					"divide by 2, then by Γ",
					ByArith(division.At(field, a.TermAs[Nat]("2")), division.At(half, Γ), positiveΓ))
			}))
		y := a.TermAs[Nat]("div(x, A)")
		digits := a.Have(
			"the quotient by A is its base-E digits with the rest above them",
			"div(x, A) = "+
				"rem(div(x, A), E) + "+
				"E * "+
				"(rem(div(div(x, A), E), E) + "+
				"    E * "+
				"    (rem(div(div(div(x, A), E), E), E) + "+
				"        E * "+
				"        (rem(div(div(div(div(x, A), E), E), E), E) + "+
				"            E * div(div(div(div(div(x, A), E), E), E), E))))",
			By(positiveE, TreeLabelOfFields.At(E, y)))
		powers := a.Have(
			"dividing by a power of E divides by E that many times",
			"div(div(x, A), E ^ 0) = div(x, A) ∧ "+
				"div(div(x, A), E ^ 1) = div(div(x, A), E) ∧ "+
				"div(div(x, A), E ^ 2) = div(div(div(x, A), E), E) ∧ "+
				"div(div(x, A), E ^ 3) = div(div(div(div(x, A), E), E), E) ∧ "+
				"div(div(x, A), E ^ 4) = div(div(div(div(div(x, A), E), E), E), E)",
			ByArith(
				nat_div_mod.DivOne.At(y),
				nat_div_mod.DivDiv.At(y, E, E),
				nat_div_mod.DivDiv.At(a.TermAs[Nat]("div(div(x, A), E)"), E, E),
				nat_div_mod.DivDiv.At(y, E, a.TermAs[Nat]("E * E")),
				nat_div_mod.DivDiv.At(a.TermAs[Nat]("div(div(div(x, A), E), E)"), E, E),
				nat_div_mod.DivDiv.At(y, a.TermAs[Nat]("E * E"), a.TermAs[Nat]("E * E"))))
		a.Show(
			"substitute the divisions into one another",
			ByArith(
				division.At(x, A),
				positiveA,
				digits,
				powers,
				halves.At(a.TermAs[Nat]("0")),
				halves.At(a.TermAs[Nat]("1")),
				halves.At(a.TermAs[Nat]("2")),
				halves.At(a.TermAs[Nat]("3"))))
	}),
})}

// PanelAlphabet — with P = M + n + 2, the dart codes 4M(n+1)⁴ and the
// terminal indices fit below the tag base P⁶, a dart field 8MP⁶ and a total
// 4M + 2n + 2 fit below the field base P¹⁰, and a panel label, below
// (M(n+1)⁴ + 2)²⁰·(P¹⁰)⁵, fits below P¹⁰⁰⁰: M + 3 and n + 1 are at most P,
// so M(n+1)⁴ + 2 is at most P⁵, and P is at least 4.
var PanelAlphabet = panelAlphabetThm{family.Add(registry.ProofEntry{
	Name: "PanelAlphabet",
	Key:  "prop_30d59887d2ab9744",
	Build: family.Theorem(Statement{
		Binders: "∀M n:num.",
		Hypotheses: []string{
			"0 < M",
			"0 < n",
		},
		Conclusion: "4 * (M * (n + 1) ^ 4) ≤ (M + n + 2) ^ 6 ∧ " +
			"n ≤ (M + n + 2) ^ 6 ∧ " +
			"8 * (M * (M + n + 2) ^ 6) ≤ (M + n + 2) ^ 10 ∧ " +
			"4 * M + 2 * n + 2 < (M + n + 2) ^ 10 ∧ " +
			"(M * (n + 1) ^ 4 + 2) ^ 20 * ((M + n + 2) ^ 10) ^ 5 ≤ (M + n + 2) ^ 1000",
	}, func(a *Argument, M, n *Expr[Nat], positive Fact) {
		Q, qDef := a.LetAs[Nat]("Q", "M * (n + 1) ^ 4 + 2")
		P, pDef := a.LetAs[Nat]("P", "M + n + 2")
		sizes := a.Have(
			"M + 3, n + 1 and 4 are at most P",
			"M + 3 ≤ P ∧ n + 1 ≤ P ∧ 4 ≤ P",
			ByArith(positive, pDef))
		fourth := a.Have(
			"so (n + 1)⁴ is at most P⁴",
			"(n + 1) ^ 4 ≤ P ^ 4",
			By(sizes, nat_order.PowBaseMonotone.At(a.TermAs[Nat]("n + 1"), P, a.TermAs[Nat]("4"))))
		product := a.Have(
			"and (M + 3)(n + 1)⁴ is at most P⁵",
			"(M + 3) * (n + 1) ^ 4 ≤ P * P ^ 4",
			By(
				sizes,
				fourth,
				nat_order.LessEqMul2.At(
					a.TermAs[Nat]("M + 3"), P, a.TermAs[Nat]("(n + 1) ^ 4"), a.TermAs[Nat]("P ^ 4"))))
		room := a.Have(
			"so Q = M(n + 1)⁴ + 2 is at most P⁵",
			"Q ≤ P ^ 5",
			ByArith(product, qDef))
		codes := a.Have(
			"the dart codes fit below P⁶",
			"4 * (M * (n + 1) ^ 4) ≤ P ^ 6",
			ByArith(
				room,
				qDef,
				sizes,
				nat_order.LessEqMulMono.At(a.TermAs[Nat]("P ^ 5"), a.TermAs[Nat]("4"), P)))
		indices := a.Have(
			"so do the terminal indices",
			"n ≤ P ^ 6",
			ByArith(sizes, nat_order.LessEqSelfPow.At(P, a.TermAs[Nat]("6"))))
		nonzero := a.Have(
			"P is not 0",
			"P ≠ 0",
			ByArith(sizes))
		square := a.Have(
			"P² is at least 16",
			"16 ≤ P * P",
			ByArith(sizes, nat_order.LessEqMul2.At(a.TermAs[Nat]("4"), P, a.TermAs[Nat]("4"), P)))
		cube := a.Have(
			"so 8M is at most P³",
			"8 * M ≤ P ^ 3",
			ByArith(sizes, square, nat_order.LessEqMulMono.At(P, a.TermAs[Nat]("16"), a.TermAs[Nat]("P * P"))))
		fields := a.Have(
			"a dart field fits below P¹⁰",
			"8 * (M * P ^ 6) ≤ P ^ 10",
			ByArith(
				cube,
				sizes,
				nat_order.LessEqMulMono.At(a.TermAs[Nat]("P ^ 6"), a.TermAs[Nat]("8 * M"), a.TermAs[Nat]("P ^ 3")),
				nat_order.LessEqMulMono.At(a.TermAs[Nat]("P ^ 9"), a.TermAs[Nat]("1"), P)))
		totals := a.Have(
			"so does a total",
			"4 * M + 2 * n + 2 < P ^ 10",
			ByArith(
				sizes,
				a.Have(
					"a total is below 4P",
					"4 * M + 2 * n + 2 < 4 * P",
					ByArith(pDef)),
				nat_order.LessEqMulMono.At(P, a.TermAs[Nat]("4"), P),
				nat_order.LessEqMulMono.At(a.TermAs[Nat]("P ^ 2"), a.TermAs[Nat]("1"), a.TermAs[Nat]("P ^ 8")),
				a.Have(
					"P⁸ is positive",
					"1 ≤ P ^ 8",
					ByArith(a.Have(
						"P⁸ is not 0",
						"0 < P ^ 8",
						By(nonzero, nat_order.PowPositive.At(P, a.TermAs[Nat]("8"))))))))
		power := a.Have(
			"so Q²⁰ is at most P¹⁰⁰",
			"Q ^ 20 ≤ P ^ 100",
			ByArith(
				GroupPremises(room, nat_order.PowBaseMonotone.At(Q, a.TermAs[Nat]("P ^ 5"), a.TermAs[Nat]("20"))),
				nat_arith.PowPow.At(P, a.TermAs[Nat]("5"), a.TermAs[Nat]("20"))))
		ones := a.Have(
			"P⁸⁵⁰ is positive",
			"1 ≤ P ^ 850",
			ByArith(a.Have(
				"P⁸⁵⁰ is not 0",
				"0 < P ^ 850",
				By(nonzero, nat_order.PowPositive.At(P, a.TermAs[Nat]("850"))))))
		scaled := a.Have(
			"so Q²⁰·P⁵⁰ is at most P¹⁰⁰·P⁵⁰",
			"Q ^ 20 * P ^ 50 ≤ P ^ 100 * P ^ 50",
			ByArith(power))
		merged := a.Have(
			"which is P¹⁵⁰",
			"P ^ 100 * P ^ 50 = P ^ 150",
			ByArith(nat_arith.PowAdd.At(P, a.TermAs[Nat]("100"), a.TermAs[Nat]("50"))))
		raised := a.Have(
			"and P¹⁵⁰ is at most P¹⁰⁰⁰",
			"P ^ 150 ≤ P ^ 1000",
			ByArith(ones, nat_arith.PowAdd.At(P, a.TermAs[Nat]("150"), a.TermAs[Nat]("850"))))
		label := a.Have(
			"so a panel label fits below P¹⁰⁰⁰",
			"Q ^ 20 * (P ^ 10) ^ 5 ≤ P ^ 1000",
			ByArith(
				scaled,
				merged,
				raised,
				a.Have(
					"(P¹⁰)⁵ is P⁵⁰",
					"(P ^ 10) ^ 5 = P ^ 50",
					ByArith(nat_arith.PowPow.At(P, a.TermAs[Nat]("10"), a.TermAs[Nat]("5"))))))
		a.Show(
			"the five bounds",
			By(codes, indices, fields, totals, label))
	}),
})}
