package certified_separator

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
		Conclusion: "«L» < B ^ 5",
		Abbrev: Abbrev{
			{Name: "L", Text: "c + B * (ρ + B * (δ + B * (π + B * s)))"},
		},
	}, func(a *Argument, B, c, ρ, δ, π, s *Expr[Nat], bounds Fact) {
		digit := a.Have(
			"a digit below B over a number below K stays below B·K",
			"∀K x y:num. x < B ∧ y < K ⇒ x + B * y < B * K",
			Derive(func(b *Argument) {
				K := b.FixAs[Nat]("K")
				b.FixAs[Nat]("x")
				b.FixAs[Nat]("y")
				below := b.Assume()
				b.Show(
					"B·y + B is at most B·K",
					ByArith(below, nat_order.LessEqMulMono.At(B, b.TermAs[Nat]("y + 1"), K)))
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
		Conclusion: "rem(«L», B) = c ∧ " +
			"«root»(«L») = ρ ∧ " +
			"«depth»(«L») = δ ∧ " +
			"«port»(«L») = π ∧ " +
			"«total»(«L») = s",
		Abbrev: Abbrev{
			{Name: "L", Text: "c + B * (ρ + B * (δ + B * (π + B * s)))"},
			{Name: "root", Text: "λy:num. rem(div(y, B), B)"},
			{Name: "depth", Text: "λy:num. rem(div(div(y, B), B), B)"},
			{Name: "port", Text: "λy:num. rem(div(div(div(y, B), B), B), B)"},
			{Name: "total", Text: "λy:num. div(div(div(div(y, B), B), B), B)"},
		},
	}, func(a *Argument, B, c, ρ, δ, π, s *Expr[Nat], bounds Fact) {
		first := a.Have(
			"dividing the label by B leaves c over the label of the four upper fields",
			"div(«L», B) = ρ + B * (δ + B * (π + B * s)) ∧ rem(«L», B) = c",
			ByArith(
				bounds,
				nat_div_mod.DivModUniq.At(
					a.TermAs[Nat]("«L»"),
					B,
					a.TermAs[Nat]("ρ + B * (δ + B * (π + B * s))"),
					c)))
		second := a.Have(
			"dividing again leaves ρ",
			"div(div(«L», B), B) = δ + B * (π + B * s) ∧ rem(div(«L», B), B) = ρ",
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
			"div(div(div(«L», B), B), B) = π + B * s ∧ rem(div(div(«L», B), B), B) = δ",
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
			"div(div(div(div(«L», B), B), B), B) = s ∧ rem(div(div(div(«L», B), B), B), B) = π",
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
		Abbrev: Abbrev{
			{Name: "root", Text: "λy:num. rem(div(y, B), B)"},
			{Name: "depth", Text: "λy:num. rem(div(div(y, B), B), B)"},
			{Name: "port", Text: "λy:num. rem(div(div(div(y, B), B), B), B)"},
			{Name: "total", Text: "λy:num. div(div(div(div(y, B), B), B), B)"},
		},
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
				Binders: "∀B n x:num. ∀P Q Z P' Q' Z':(num → num).",
				Hypotheses: []string{
					"∀i:num. i < 4 ⇒ P'(i) = P(i) ∧ Q'(i) = Q(i) ∧ Z'(i) = Z(i)",
					"port_tree_test(B, n, x, P, Q, Z)",
				},
				Conclusion: "port_tree_test(B, n, x, P', Q', Z')",
				Abbrev: Abbrev{
					{Name: "root", Text: "λy:num. rem(div(y, B), B)"},
					{Name: "depth", Text: "λy:num. rem(div(div(y, B), B), B)"},
					{Name: "port", Text: "λy:num. rem(div(div(div(y, B), B), B), B)"},
					{Name: "total", Text: "λy:num. div(div(div(div(y, B), B), B), B)"},
					{
						Name: "child",
						Text: "λP Q Z:(num → num). λi:num. " +
							"    COND(Q(i) ≠ n ∧ «depth»(Z(i)) = «depth»(x) + 1 ∧ «port»(Z(i)) = P(i), «total»(Z(i)), 0)",
					},
				},
			}, func(
				a *Argument,
				B, n, x *Expr[Nat],
				P, Q, Z, PPrime, QPrime, ZPrime *Arrow[Nat, Nat],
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
							"Q'(i) ≠ n",
						},
						Conclusion: "«root»(Z'(i)) = «root»(x) ∧ " +
							"rem(Z'(i), B) = rem(x, B) ∧ " +
							"«depth»(x) ≤ «depth»(Z'(i)) + 1",
					},
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]()
						edge := b.Assume()
						b.Show(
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
							"Q'(«port»(x)) ≠ n ∧ " +
							"«depth»(Z'(«port»(x))) + 1 = «depth»(x) ∧ " +
							"(∀i:num. i < «port»(x) ∧ Q'(i) ≠ n ⇒ «depth»(Z'(i)) + 1 ≠ «depth»(x))",
					},
					Derive(func(b *Argument) {
						deep := b.Assume()
						b.Show(
							"every port before the parent port is one of the four",
							By(deep, agree, parts[4], nat_order.LessThanTrans))
					}))
				pointwise := a.Have(
					"each port contributes the same child total",
					"∀i:num. i < 4 ⇒ «child»(P', Q', Z', i) = «child»(P, Q, Z, i)",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]()
						below := b.Assume()
						b.Show(
							"the port's entries agree",
							By(below, agree.At(i)))
					}))
				children := a.Have(
					"so the children's totals agree",
					"sum({i:num | i < 4}, «child»(P', Q', Z')) = sum({i:num | i < 4}, «child»(P, Q, Z))",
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
						func(b *Argument, cut Fact) {
							b.Show(
								"carry the test across",
								By(cut, At(carry, B, n, x, cutP, cutQ, cutZ, P, Q, Z)))
						})
					a.Backward(
						"the cut functions agree with the plain ones at the four ports",
						func(b *Argument, plain Fact) {
							b.Show(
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
