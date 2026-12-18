package diagonal_scale

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/dag"
	"github.com/euc-ai/xugo/library/proofs/relations/well_founded"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// DiagonalScale — a gate table whose gates read only earlier indices has an
// acyclic gate graph and exactly one output trace on given inputs, and each
// exponent a past 10^5000 has one scale for every large T: the walks of the gate
// graph increase the index, recursion on the index gives the trace, and cutting T
// into blocks of size 2(a + 1) bounds T^a below 2^T.
var DiagonalScale = diagonalScaleThm{family.Add(registry.ProofEntry{
	Name: "DiagonalScale",
	Key:  "prop_b4510ee7a3b4e737",
	Reading: "The diagonal construction has a common scale and well-founded finite " +
		"gate evaluation. For fixed inputs the gate table has a unique output trace.",
	Build: family.Sections(Statement{
		Binders: "∀m n:num. ∀l r:(num → num). ∀g:(num → bool → bool → bool). ∀x:(num → bool).",
		Hypotheses: []string{
			"∀i:num. m ≤ i ∧ i < m + n ⇒ l(i) < i ∧ r(i) < i",
		},
		Conclusion: "dag_on({i:num | i < m + n}, " +
			"    λi:num. λj:num. m ≤ j ∧ j < m + n ∧ (l(j) = i ∨ r(j) = i)) ∧ " +
			"(∃!y:(num → bool). diag_gates(m, n, l, r, g, x, y)) ∧ " +
			"(∀a:num. " +
			"    10 ^ 5000 ≤ a ⇒ ∃M:num. ∀T:num. M ≤ T ⇒ ∃k L N D:num. diagonal_scale_at(a, T, k, L, N, D))",
		Abbrev: Abbrev{
			{Name: "Edges", Text: "λi:num. λj:num. m ≤ j ∧ j < m + n ∧ (l(j) = i ∨ r(j) = i)"},
			{Name: "Eval", Text: "λy:(num → bool). λi:num. " +
				"    COND(i < m, x(i), COND(i < m + n, g(i, y(l(i)), y(r(i))), ⊥))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			growth := ctx.Lemma(Statement{
				Binders:    "∀a T:num.",
				Hypotheses: []string{"(2 * (a + 1)) ^ 2 ≤ T"},
				Conclusion: "a < T ∧ T ^ a < 2 ^ T",
			}, func(b *Argument, a, T *Expr[Nat], large Fact) {
				block, blockDef := b.LetAs[Nat]("B", "2 * (a + 1)")
				threshold := b.Have(
					"the scale contains a square of blocks",
					"B * B ≤ T",
					ByArith(blockDef, large, nat_arith.PowTwo.At(block)))
				nonzero := b.Have(
					"the block size is positive",
					"B ≠ 0",
					ByArith(blockDef))
				_, _, division := b.Unpack2As[Nat, Nat](
					GroupPremises(nonzero, nat_div_mod.DivModExist.At(T, block)), "q", "s")
				bound := b.Have(
					"T is below the end of its block",
					"T < (q + 1) * B",
					ByArith(division))
				next := b.TermAs[Nat]("q + 1")
				largeQuotient := b.Have(
					"at least B blocks have been completed",
					"B ≤ q",
					ByArith(threshold, bound, nat_order.LessThanMulCancel.At(block, block, next)))
				covers := b.Have(
					"the end of this block is at most the square of q plus one",
					"(q + 1) * B ≤ (q + 1) ^ 2",
					ByArith(largeQuotient, nat_arith.PowTwo.At(next), nat_order.LessEqMulMono.At(next, block, next)))
				squareBound := b.Have(
					"the square of the next block index covers T",
					"T ≤ (q + 1) ^ 2",
					ByArith(bound, covers))
				two := b.TermAs[Nat]("2")
				dyadic := b.TermAs[Nat]("2 ^ (q + 1)")
				squared := b.TermAs[Nat]("(2 ^ (q + 1)) ^ 2")
				binaryBound := b.Have(
					"the dyadic square also covers T",
					"T ≤ (2 ^ (q + 1)) ^ 2",
					ByArith(
						squareBound,
						nat_order.LessThanPowTwoSelf.At(next),
						nat_order.PowBaseMonotone.At(next, dyadic, two)))
				lifted := b.Have(
					"raise the dyadic bound to the power a",
					"T ^ a ≤ 2 ^ (((q + 1) * 2) * a)",
					By(
						binaryBound,
						nat_order.PowBaseMonotone.At(T, squared, a),
						nat_arith.PowPow.At(two, next, two),
						nat_arith.PowPow.At(two, b.TermAs[Nat]("(q + 1) * 2"), a)))
				degreeBudget := b.Have(
					"the q completed blocks cover q·B indices, which exceed the exponent 2(q + 1)a by 2(q − a) > 0",
					"((q + 1) * 2) * a < T",
					ByArith(blockDef, largeQuotient, division))
				strictBound := b.Have(
					"the remaining exponent gives a strict bound",
					"2 ^ (((q + 1) * 2) * a) < 2 ^ T",
					ByArith(degreeBudget, nat_order.LessThanPow.At(two, b.TermAs[Nat]("((q + 1) * 2) * a"), T)))
				b.Show(
					"the scale exceeds a and T to the power a lies below 2 to the power T",
					ByArith(blockDef, large, nat_order.LessEqSelfPow.At(block, two), lifted, strictBound))
			})
			gateGraph := ctx.Lemma(Statement{
				Binders:    "∀m n:num. ∀l r:(num → num).",
				Hypotheses: []string{"∀i:num. m ≤ i ∧ i < m + n ⇒ l(i) < i ∧ r(i) < i"},
				Conclusion: "dag_on({i:num | i < m + n}, «Edges»)",
			}, func(a *Argument, m, n *Expr[Nat], l, r *Arrow[Nat, Nat], predecessors Fact) {
				vertices := a.TermAs[Set[Nat]]("{i:num | i < m + n}")
				edges := a.TermAs[Fun2[Nat, Nat, Bool]]("«Edges»")
				less := a.TermAs[Fun2[Nat, Nat, Bool]]("λi:num. λj:num. i < j")
				increases := a.Have(
					"every edge goes to a strictly larger index",
					"∀i j:num. «Edges»(i, j) ⇒ i < j",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("i")
						j := b.FixAs[Nat]("j")
						edge := b.Assume()
						b.Show(
							"both possible parents precede the gate",
							By(Normalized, edge, predecessors.At(j)))
					}))
				within := a.Have(
					"both ends of each edge are below the vertex bound",
					"∀i j:num. «Edges»(i, j) ⇒ i < m + n ∧ j < m + n",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						j := b.FixAs[Nat]("j")
						edge := b.Assume()
						b.Show(
							"a predecessor of a bounded gate is bounded",
							ByArith(edge, increases.At(i, j)))
					}))
				closedOrder := a.Have(
					"strict order is closed under composition",
					"transitive_closure(λi:num. λj:num. i < j) = (λi:num. λj:num. i < j)",
					ByArith(closure.Closed.At(less), equivalence.TransitiveDef.At(less)))
				walkIncreases := a.Have(
					"every nonempty walk increases the index",
					"∀i j:num. transitive_closure(«Edges», i, j) ⇒ i < j",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						j := b.FixAs[Nat]("j")
						walk := b.Assume()
						orderWalk := b.Have(
							"the same walk lies in the strict order",
							"transitive_closure(λi:num. λj:num. i < j, i, j)",
							By(increases, walk, closure.Monotone.At(edges, less, i, j)))
						b.Show(
							"strict order is already transitive",
							By(Normalized, closedOrder, orderWalk))
					}))
				acyclic := a.Have(
					"a nonempty walk cannot return to its starting index",
					"∀i:num. ¬transitive_closure(«Edges», i, i)",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						b.Show(
							"a return would require i to be less than itself",
							ByArith(walkIncreases.At(i, i)))
					}))
				a.Show(
					"the finite gate graph is acyclic",
					BySets(
						within,
						acyclic,
						num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("m + n")),
						dag.DagOn.At(vertices, edges)))
			})
			gateEvaluation := ctx.Lemma(Statement{
				Binders:    "∀m n:num. ∀l r:(num → num). ∀g:(num → bool → bool → bool). ∀x:(num → bool).",
				Hypotheses: []string{"∀i:num. m ≤ i ∧ i < m + n ⇒ l(i) < i ∧ r(i) < i"},
				Conclusion: "∃!y:(num → bool). diag_gates(m, n, l, r, g, x, y)",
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
			})
			scale := ctx.Lemma(Statement{
				Binders:    "∀a:num.",
				Hypotheses: []string{"10 ^ 5000 ≤ a"},
				Conclusion: "∃M:num. ∀T:num. M ≤ T ⇒ ∃k L N D:num. diagonal_scale_at(a, T, k, L, N, D)",
			},
				func(b *Argument, a *Expr[Nat], minimum Fact) {
					b.Do(Witness(b.TermAs[Nat]("(2 * (a + 1)) ^ 2")))
					T := b.FixAs[Nat]("T")
					beyond := b.Assume()
					estimates := b.Have(
						"the threshold supplies the two strict inequalities",
						"a < T ∧ T ^ a < 2 ^ T",
						By(beyond, At(growth, a, T)))
					b.Show(
						"choose the four scales from the budget",
						Witness(b.TermAs[Nat]("diag_budget(T, 10 ^ 1000)")),
						Witness(b.TermAs[Nat]("diag_budget(T, 10 ^ 6)")),
						Witness(b.TermAs[Nat]("2 ^ diag_budget(T, 10 ^ 6)")),
						Witness(b.TermAs[Nat]("(2 ^ diag_budget(T, 10 ^ 6)) ^ 2")),
						Simp(Fwd(DiagonalScaleAtDef), Fwd(DiagBudgetDef)),
						ByArith(minimum, estimates))
				})
			return ctx.Theorem(headline, func(a *Argument, m, n *Expr[Nat], l, r *Arrow[Nat, Nat],
				g *Expr[Fun3[Nat, Bool, Bool, Bool]], x *Arrow[Nat, Bool], predecessors Fact) {
				a.Show(
					"combine the gate graph, unique evaluation and eventual scale",
					By(predecessors, At(gateGraph, m, n, l, r), At(gateEvaluation, m, n, l, r, g, x), scale))
			})
		}),
})}
