package gate_program

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/relations/well_founded"
	"github.com/euc-ai/xugo/library/registry"
)

// DiagGatesUniqueTrace — a gate table whose gates read only earlier indices has exactly
// one output trace on given inputs: the gate equations are a recursion on the index,
// whose solution exists and is unique.
var DiagGatesUniqueTrace = diagGatesUniqueTraceThm{family.Add(registry.ProofEntry{
	Name:    "DiagGatesUniqueTrace",
	Key:     "prop_9ebdafc9508d4540",
	Reading: "For fixed inputs a gate table whose gates read earlier wires has a unique output trace.",
	Build: family.Theorem(Statement{
		Binders:    "∀m n:num. ∀l r:(num → num). ∀g:(num → bool → bool → bool). ∀x:(num → bool).",
		Hypotheses: []string{"∀i:num. m ≤ i ∧ i < m + n ⇒ l(i) < i ∧ r(i) < i"},
		Conclusion: "∃!y:(num → bool). diag_gates(m, n, l, r, g, x, y)",
		Abbrev: Abbrev{
			{Name: "Eval", Text: "λy:(num → bool). λi:num. " +
				"    COND(i < m, x(i), COND(i < m + n, g(i, y(l(i)), y(r(i))), ⊥))"},
		},
	}, func(a *Argument, m, n *Expr[Nat], l, r *Arrow[Nat, Nat],
		g *Expr[Fun3[Nat, Bool, Bool, Bool]], x *Arrow[Nat, Bool], predecessors Fact) {
		eval := a.TermAs[Fun2[Fun[Nat, Bool], Nat, Bool]]("«Eval»")
		less := a.TermAs[Fun2[Nat, Nat, Bool]]("λi:num. λj:num. i < j")
		admissible := a.Have(
			"the evaluation rule reads only smaller indices",
			"∀f h:(num → bool). ∀i:num. (∀j:num. j < i ⇒ f(j) = h(j)) ⇒ «Eval»(f, i) = «Eval»(h, i)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Bool]]("f")
				b.FixAs[Fun[Nat, Bool]]("h")
				i := b.FixAs[Nat]("i")
				agree := b.Assume()
				b.Cases(b.TermAs[Bool]("i < m"))
				b.When(
					"an input reads only its given value",
					func(c *Argument, input Fact) {
						c.Show(
							"both recursions read the same input",
							By(input))
					})
				b.Otherwise(
					"the index is past the inputs",
					func(c *Argument, past Fact) {
						c.Cases(c.TermAs[Bool]("i < m + n"))
						c.When(
							"a gate reads its two earlier values",
							func(d *Argument, inside Fact) {
								parents := d.Have(
									"both parents precede the gate",
									"l(i) < i ∧ r(i) < i",
									ByArith(past, inside, predecessors.At(i)))
								d.Show(
									"the earlier values agree",
									By(
										Normalized,
										past,
										inside,
										parents,
										agree.At(d.TermAs[Nat]("l(i)")),
										agree.At(d.TermAs[Nat]("r(i)"))))
							})
						c.Otherwise(
							"outside the gate range the value is false",
							func(d *Argument, outside Fact) {
								d.Show(
									"both values are false",
									By(past, outside))
							})
					})
			}))
		fixedPoints := a.Have(
			"the recursive rule gives the input, gate and outside values",
			"∀y:(num → bool). (∀i:num. y(i) = «Eval»(y, i)) ⇔ diag_gates(m, n, l, r, g, x, y)",
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Bool]]("y")
				b.Do(Unfold(DiagGatesDef))
				b.Iff()
				b.Forward(
					"the recursive equation has the three stated readings",
					func(c *Argument, eq Fact) {
						c.Show(
							"read each range",
							ByArith(eq))
					})
				b.Backward(
					"the three readings determine the recursive equation",
					func(c *Argument, ranges Fact) {
						cases := c.Conjuncts(
							ranges,
							"the input equations",
							"the gate equations",
							"the values outside the range")
						i := c.FixAs[Nat]("i")
						c.Cases(c.TermAs[Bool]("i < m"))
						c.When(
							"an input uses its given value",
							func(d *Argument, input Fact) {
								d.Show(
									"the input equation supplies the value",
									By(Normalized, input, cases[0].At(i)))
							})
						c.Otherwise(
							"the index is beyond the inputs",
							func(d *Argument, past Fact) {
								d.Cases(d.TermAs[Bool]("i < m + n"))
								d.When(
									"a gate uses its two parent values",
									func(e *Argument, inside Fact) {
										lower := e.Have(
											"the gate is at or beyond the first gate",
											"m ≤ i",
											ByArith(past))
										e.Show(
											"read the gate equation at this index",
											By(past, lower, inside, cases[1].At(i)))
									})
								d.Otherwise(
									"the index is outside the trace",
									func(e *Argument, outside Fact) {
										upper := e.Have(
											"the index is past the end of the gate range",
											"m + n ≤ i",
											ByArith(outside))
										e.Show(
											"this value is false",
											By(past, outside, upper, cases[2].At(i)))
									})
							})
					})
			}))
		y, equation := a.UnpackAs[Fun[Nat, Bool]](
			GroupPremises(admissible, well_founded.NatRecursion.At(eval)), "y")
		a.Show(
			"nat recursion yields the unique evaluation",
			Witness(y),
			Derive(func(b *Argument) {
				b.Do(SplitConj(
					Case(
						"the solution reads as a gate evaluation",
						By(equation, fixedPoints.At(y))),
					Case(
						"any other evaluation solves the same recursion",
						Derive(func(c *Argument) {
							z := c.FixAs[Fun[Nat, Bool]]("z")
							evaluates := c.Assume()
							zEquation := c.Have(
								"the other evaluation also satisfies the recursive equation",
								"∀i:num. z(i) = «Eval»(z, i)",
								By(evaluates, fixedPoints.At(z)))
							c.Show(
								"fixed points of the recursion coincide",
								By(
									well_founded.NatLess,
									admissible,
									equation,
									zEquation,
									well_founded.RecursionUnique.At(eval, less, y, z)))
						}))))
			}))
	}),
})}
