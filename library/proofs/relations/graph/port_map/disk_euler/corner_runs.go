package disk_euler

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/function_iterate"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// CornerRuns assigns each run one dart and gives every dart its least
// forward distance to the representative.
var CornerRuns = cornerRunsThm{family.Add(registry.ProofEntry{
	Name: "CornerRuns",
	Key:  "prop_dd8bf78ca52edbdc",
	Reading: "Rotation after pairing, halted at the boundary darts, picks one representative " +
		"dart for each corner run and gives every dart a height below four times the vertex count: " +
		"zero at the representative, and one more than the height of its successor elsewhere.",
	Build: family.Sections(Statement{
		Binders: "∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
		},
		Conclusion: "∃r:(prod(num, num) → prod(num, num)). ∃h:(prod(num, num) → num). " +
			"    (∀d e:prod(num, num). " +
			"        d ∈ port_darts(V) ∧ e ∈ port_darts(V) ⇒ " +
			"        (r(d) = r(e) ⇔ port_run(σ, port_boundary(n, b), d, e))) ∧ " +
			"    (∀d:prod(num, num). " +
			"        d ∈ port_darts(V) ⇒ " +
			"        r(d) ∈ port_darts(V) ∧ " +
			"        r(r(d)) = r(d) ∧ " +
			"        h(d) < 4 * card(V) ∧ " +
			"        (h(d) = 0 ⇔ r(d) = d) ∧ " +
			"        (r(d) ≠ d ⇒ d ∉ port_boundary(n, b) ∧ h(d) = 1 + h(port_rot(σ(d)))))",
		Abbrev: Abbrev{
			{Name: "port numbers", Text: "{i:num | i < 4}"},
			{Name: "allowed step", Text: "λ(σ:prod(num, num) → prod(num, num)) (C:set(prod(num, num))) (u:prod(num, num)) (v:prod(num, num)). " +
				"    snd(u) < 4 ∧ u ∉ C ∧ port_rot(σ(u)) = v ∨ (snd(v) < 4 ∧ v ∉ C ∧ port_rot(σ(v)) = u)"},
			{Name: "halted successor", Text: "λ(σ:prod(num, num) → prod(num, num)) (C:set(prod(num, num))) (z:prod(num, num)). " +
				"    COND(z ∈ C, z, port_rot(σ(z)))"},
			{Name: "run edge", Text: "«allowed step»(σ, port_boundary(n, b))"},
			{Name: "first hit", Text: "λ(T:prod(num, num) → prod(num, num)) (u:prod(num, num)) (z:prod(num, num)) (k:num). " +
				"    function_iterate(T, k, u) = z ∧ (∀m:num. m < k ⇒ function_iterate(T, m, u) ≠ z)"},
		},
	}, cornerRunSections),
})}

func cornerRunSections(ctx *Script, headline string) *GoalStackNode {
	dartSize := ctx.Lemma(Statement{
		Binders:    "∀V:set(num).",
		Hypotheses: []string{"finite(V)"},
		Conclusion: "finite(port_darts(V)) ∧ card(port_darts(V)) = 4 * card(V)",
	}, func(a *Argument, V *Expr[Set[Nat]], finite Fact) {
		ports := a.TermAs[Set[Nat]]("«port numbers»")
		four := a.TermAs[Nat]("4")
		portNumbersFinite := num_segment.FiniteBelowStrict.At(four)
		a.Do(Simp(Fwd(port_map.PortDartsDef)), SplitConj(
			Case(
				"the product of the two finite sets is finite",
				By(finite, portNumbersFinite, finite_set.FiniteProduct.At(V, ports))),
			Case(
				"each vertex supplies four darts",
				Derive(func(b *Argument) {
					product := b.Have(
						"the number of darts is the product of the two sizes",
						"card(set_cross(V, «port numbers»)) = card(V) * card(«port numbers»)",
						By(finite, portNumbersFinite, cardinality.CardProduct.At(V, ports)))
					b.Show(
						"substitute the segment size",
						ByArith(num_segment.CardBelowStrict.At(four), product))
				}))))
	})

	dartNext := ctx.Lemma(Statement{
		Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀d:prod(num, num).",
		Hypotheses: []string{"port_map_on(V, σ)", "d ∈ port_darts(V)"},
		Conclusion: "port_rot(σ(d)) ∈ port_darts(V)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		d *Expr[dart],
		portMap, inDarts Fact,
	) {
		paired := a.TermAs[dart]("σ(d)")
		rotated := a.TermAs[dart]("port_rot(σ(d))")
		components := a.Have(
			"the dart is a port below four at a vertex of V",
			"fst(d) ∈ V ∧ snd(d) < 4",
			By(inDarts, port_map.PortDartMember.At(V, d)))
		vertex := a.Have(
			"the pairing sends it to a dart, whose vertex belongs to V",
			"fst(σ(d)) ∈ V",
			By(
				Normalized,
				portMap,
				components,
				pairs.PairEta.At(d),
				port_map.PortMapDart.At(V, σ, a.TermAs[Nat]("fst(d)"), a.TermAs[Nat]("snd(d)"))))
		a.Show(
			"rotation keeps that vertex and a valid port number",
			By(vertex, port_map.PortRotVertex.At(paired), port_map.PortDartMember.At(V, rotated)))
	})

	backwardCarrier := ctx.Lemma(Statement{
		Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀d e:prod(num, num).",
		Hypotheses: []string{"port_map_on(V, σ)", "d ∈ port_darts(V)", "snd(e) < 4", "port_rot(σ(e)) = d"},
		Conclusion: "e ∈ port_darts(V)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		d, e *Expr[dart],
		portMap, target, portNumber, step Fact,
	) {
		outside := a.SupposeNot()
		paired := a.TermAs[dart]("σ(e)")
		fixed := a.Have(
			"the pairing would fix a point outside the dart set",
			"σ(e) = e",
			By(outside, portMap, port_map.PortMapOnDef.At(V, σ)))
		targetVertex := a.Have(
			"the target's vertex lies in V",
			"fst(d) ∈ V",
			By(target, port_map.PortDartMember.At(V, d)))
		sameVertex := a.Have(
			"rotation does not change the source's vertex",
			"fst(e) ∈ V",
			By(Normalized, targetVertex, step, fixed, port_map.PortRotVertex.At(paired)))
		a.Show(
			"the source has both a vertex in V and a valid port number",
			By(outside, sameVertex, portNumber, port_map.PortDartMember.At(V, e)))
	})

	haltCases := ctx.Lemma("∀σ:(prod(num, num) → prod(num, num)). "+
		"∀C:set(prod(num, num)). "+
		"∀d:prod(num, num). "+
		"    (d ∈ C ⇒ «halted successor»(σ, C, d) = d) ∧ "+
		"    (d ∉ C ⇒ «halted successor»(σ, C, d) = port_rot(σ(d)))",
		func(a *Argument, σ *Arrow[dart, dart], C *Expr[Set[dart]], d *Expr[dart]) {
			a.Show(
				"the successor halts on C and follows rotation after pairing elsewhere",
				CondRewrite(),
				Basic())
		})

	dartDynamics := ctx.Lemma(Statement{
		Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀C:set(prod(num, num)).",
		Hypotheses: []string{"port_map_on(V, σ)"},
		Conclusion: "∃T:(prod(num, num) → prod(num, num)). " +
			"    (∀d:prod(num, num). d ∈ C ⇒ T(d) = d) ∧ " +
			"    (∀d:prod(num, num). d ∉ C ⇒ T(d) = port_rot(σ(d))) ∧ " +
			"    (∀x:prod(num, num). x ∈ port_darts(V) ⇒ T(x) ∈ port_darts(V)) ∧ " +
			"    (∀x:prod(num, num). " +
			"        x ∈ port_darts(V) ⇒ " +
			"        reflexive_transitive_closure(«allowed step»(σ, C), x, T(x)) ∧ " +
			"        reflexive_transitive_closure(«allowed step»(σ, C), T(x), x)) ∧ " +
			"    (∀x y:prod(num, num). " +
			"        x ∈ port_darts(V) ∧ «allowed step»(σ, C, x, y) ⇒ " +
			"        y ∈ port_darts(V) ∧ (T(x) = y ∨ T(y) = x))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		portMap Fact,
	) {
		edge := a.TermAs[Fun2[dart, dart, Bool]]("«allowed step»(σ, C)")
		a.Take(a.TermAs[Fun[dart, dart]]("«halted successor»(σ, C)"))
		a.Do(SplitConjAll(
			Case(
				"a boundary dart is stationary",
				Derive(func(b *Argument) {
					d := b.FixAs[dart]()
					b.Show(
						"read the halted branch of the successor",
						By(At(haltCases, σ, C, d)))
				})),
			Case(
				"away from the boundary the successor turns after pairing",
				Derive(func(b *Argument) {
					d := b.FixAs[dart]()
					b.Show(
						"read the moving branch of the successor",
						By(At(haltCases, σ, C, d)))
				})),
			Case(
				"the successor preserves the dart set",
				Derive(func(b *Argument) {
					x := b.FixAs[dart]()
					inDarts := b.Assume()
					b.Show(
						"the stationary dart stays in place and the moving dart stays in the carrier",
						CondRewrite(),
						By(portMap, inDarts, At(dartNext, V, σ, x)))
				})),
			Case(
				"every successor step is a walk in either direction",
				Derive(func(b *Argument) {
					x := b.FixAs[dart]()
					inDarts := b.Assume()
					next := b.TermAs[dart]("«halted successor»(σ, C, x)")
					b.Cases(b.TermAs[Bool]("x ∈ C"))
					b.When(
						"at the boundary both walks are empty",
						func(c *Argument, boundary Fact) {
							fixed := c.Have(
								"the boundary dart is fixed",
								"«halted successor»(σ, C, x) = x",
								By(boundary, At(haltCases, σ, C, x)))
							c.Show(
								"use reflexivity in both directions",
								By(fixed, closure.ReflexiveTransitiveClosureDef.At(edge, x, x)))
						})
					b.Otherwise(
						"away from the boundary the allowed edge is symmetric",
						func(c *Argument, interior Fact) {
							moves := c.Have(
								"the successor follows the rotation",
								"«halted successor»(σ, C, x) = port_rot(σ(x))",
								By(interior, At(haltCases, σ, C, x)))
							portNumber := c.Have(
								"the source has a valid port number",
								"snd(x) < 4",
								By(inDarts, port_map.PortDartMember.At(V, x)))
							both := c.Have(
								"the allowed edge can be read in both directions",
								"«allowed step»(σ, C, x, «halted successor»(σ, C, x)) ∧ "+
									"«allowed step»(σ, C, «halted successor»(σ, C, x), x)",
								By(moves, interior, portNumber))
							c.Show(
								"each direction gives a one-step walk",
								By(
									both,
									closure.ReflexiveTransitiveClosureStep.At(edge, x, next),
									closure.ReflexiveTransitiveClosureStep.At(edge, next, x)))
						})
				})),
			Case(
				"both orientations of a generator stay on darts",
				Derive(func(b *Argument) {
					x, y := b.FixAs[dart](), b.FixAs[dart]()
					premises := b.Conjuncts(
						b.Assume(),
						"the starting point is a dart",
						"the endpoints form an allowed edge")
					b.Do(premises[1].SplitDisj(
						LeftHolds(
							"the edge goes from x to its successor",
							Given(func(c *Argument, forward Fact) {
								target := c.Have(
									"the forward successor remains in the dart set",
									"y ∈ port_darts(V)",
									By(Normalized, portMap, premises[0], forward, At(dartNext, V, σ, x)))
								c.Show(
									"the endpoint is the moving successor of x",
									By(target, forward, At(haltCases, σ, C, x)))
							})),
						RightHolds(
							"the edge is the successor step from y to x",
							Given(func(c *Argument, reverse Fact) {
								target := c.Have(
									"the reverse generator also remains in the dart set",
									"y ∈ port_darts(V)",
									By(portMap, premises[0], reverse, At(backwardCarrier, V, σ, x, y)))
								c.Show(
									"x is the moving successor of y",
									By(target, reverse, At(haltCases, σ, C, y)))
							})),
					))
				})),
		))
	})

	return ctx.Theorem(headline, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		n *Expr[Nat],
		b *Arrow[Nat, dart],
		portMap Fact,
	) {
		D := a.TermAs[Set[dart]]("port_darts(V)")
		C := a.TermAs[Set[dart]]("port_boundary(n, b)")
		E := a.TermAs[Fun2[dart, dart, Bool]]("«run edge»")
		verticesFinite := a.Have(
			"the port map has finitely many vertices",
			"finite(V)",
			By(portMap, port_map.PortMapOnDef.At(V, σ)))
		size := a.Have(
			"the dart set is finite with four darts per vertex",
			"finite(port_darts(V)) ∧ card(port_darts(V)) = 4 * card(V)",
			By(verticesFinite, At(dartSize, V)))
		dartCount := a.Conjuncts(
			size,
			"the darts form a finite set",
			"the dart count is four times the vertex count")
		_, dynamics := a.Unpack(GroupPremises(portMap, At(dartDynamics, V, σ, C)), "T")
		T := a.TermAs[Fun[dart, dart]]("T")
		steps := a.Conjuncts(
			dynamics,
			"the successor fixes boundary darts",
			"the successor moves interior darts by the port rotation",
			"the successor preserves the carrier",
			"a successor step gives a run in both directions",
			"every run generator is a successor step in one orientation and stays in the carrier")
		r, representative := a.UnpackAs[Fun[dart, dart]](
			GroupPremises(dartCount[0], steps[2], function_iterate.PeriodicRepresentative.At(D, T)), "r")
		rep := a.Conjuncts(
			representative,
			"every dart has a walk to its representative",
			"the representative is unchanged by a successor step")
		h, first := a.Unpack(GroupPremises(rep[0], function_iterate.FirstHitChoice.At(D, T, r)), "h")

		invariant := a.Have(
			"an allowed edge preserves the representative and stays in the carrier",
			"∀x y:prod(num, num). x ∈ port_darts(V) ∧ «run edge»(x, y) ⇒ y ∈ port_darts(V) ∧ r(x) = r(y)",
			Derive(func(c *Argument) {
				x, y := c.FixAs[dart](), c.FixAs[dart]()
				allowed := c.Assume()
				orientation := c.Have(
					"the edge is a step from one of its endpoints",
					"y ∈ port_darts(V) ∧ (T(x) = y ∨ T(y) = x)",
					By(allowed, steps[4].At(x, y)))
				c.Show(
					"both orientations preserve the representative",
					By(Normalized, orientation, rep[1].At(x), rep[1].At(y)))
			}))
		walks := a.Have(
			"a dart and its representative are connected by runs in both directions",
			Statement{
				Binders:    "∀d:prod(num, num).",
				Hypotheses: []string{"d ∈ port_darts(V)"},
				Conclusion: "reflexive_transitive_closure(«run edge», d, r(d)) ∧ " +
					"reflexive_transitive_closure(«run edge», r(d), d)",
			},
			Derive(func(c *Argument) {
				d := c.FixAs[dart]()
				inDarts := c.Assume()
				length := c.TermAs[Nat]("h(d)")
				hit := c.Have(
					"the first hit ends at the representative",
					"function_iterate(T, h(d), d) = r(d)",
					By(inDarts, first.At(d)))
				c.Show(
					"the iterate gives a run in each direction",
					By(steps[2], steps[3], inDarts, function_iterate.IterateWalks.At(D, T, E, d, length), hit))
			}))
		a.Take(r)
		a.Take(h)
		a.Do(SplitConj(
			Case(
				"two darts have the same representative exactly when they share a run",
				Derive(func(c *Argument) {
					d, e := c.FixAs[dart](), c.FixAs[dart]()
					inside := c.Conjuncts(
						c.Assume(),
						"d is a dart",
						"e is a dart")
					rd := c.TermAs[dart]("r(d)")
					c.Iff()
					c.Forward(
						"join the two walks at the common representative",
						func(f *Argument, common Fact) {
							joined := f.Have(
								"the common representative connects the two darts",
								"reflexive_transitive_closure(«run edge», d, e)",
								By(
									inside[0],
									inside[1],
									common,
									walks.At(d),
									walks.At(e),
									closure.ReflexiveTransitiveClosureTransitive.At(E, d, rd, e)))
							f.Show(
								"the connected darts share a run",
								By(joined, port_map.PortRunDef.At(σ, C, d, e)))
						})
					c.Backward(
						"propagate the representative through the run",
						func(f *Argument, sameRun Fact) {
							path := f.Have(
								"the run is a walk of allowed edges",
								"reflexive_transitive_closure(«run edge», d, e)",
								By(sameRun, port_map.PortRunDef.At(σ, C, d, e)))
							f.Show(
								"each allowed edge preserves the representative",
								By(invariant, inside[0], path, closure.ReflexiveTransitiveClosureInvariant.At(E, D, r, d, e)))
						})
				})),
			Case(
				"the representative and first-hit height satisfy the dart laws",
				Derive(func(c *Argument) {
					d := c.FixAs[dart]()
					inDarts := c.Assume()
					rd := c.TermAs[dart]("r(d)")
					length := c.TermAs[Nat]("h(d)")
					next := c.TermAs[dart]("T(d)")
					nextLength := c.TermAs[Nat]("h(T(d))")
					firstHit := c.Have(
						"the chosen height first reaches the representative",
						"«first hit»(T, d, r(d), h(d))",
						By(inDarts, first.At(d)))
					hit := c.Conjuncts(
						firstHit,
						"the chosen height reaches r",
						"a shorter length misses r")[0]
					c.Do(SplitConjAll(
						Case(
							"the representative is a dart",
							By(Normalized, steps[2], inDarts, function_iterate.IterateStaysIn.At(D, T, d, length), hit)),
						Case(
							"the representative represents itself",
							Derive(func(f *Argument) {
								path := f.Have(
									"the dart is in the same run as its representative",
									"reflexive_transitive_closure(«run edge», d, r(d))",
									By(inDarts, walks.At(d)))
								f.Show(
									"the run preserves the representative",
									By(invariant, inDarts, path, closure.ReflexiveTransitiveClosureInvariant.At(E, D, r, d, rd)))
							})),
						Case(
							"the first hit is shorter than the dart count",
							Derive(func(f *Argument) {
								bounded := f.Have(
									"least length rules out a repetition",
									"h(d) < card(port_darts(V))",
									By(
										dartCount[0],
										steps[2],
										inDarts,
										firstHit,
										function_iterate.FirstHitBound.At(D, T, d, rd, length)))
								f.Show(
									"each vertex contributes four darts",
									By(Normalized, bounded, dartCount[1]))
							})),
						Case(
							"height zero is equivalent to being the representative",
							By(firstHit, function_iterate.FirstHitZero.At(T, d, rd, length))),
						Case(
							"away from its representative, a dart is unmarked and has height one plus its successor's",
							Derive(func(f *Argument) {
								away := f.Assume()
								interior := f.Have(
									"a dart different from its representative cannot be on the boundary",
									"d ∉ port_boundary(n, b)",
									Derive(func(g *Argument) {
										boundary := g.SupposeNot()
										stationary := g.Have(
											"the boundary would halt the successor",
											"T(d) = d",
											By(boundary, steps[0].At(d)))
										g.Show(
											"all iterates of a stationary dart are that dart",
											By(Normalized, away, hit, stationary, nat_arith.FunctionIterateFixedPoint.At(T, d, length)))
									}))
								nextDart := f.Have(
									"the successor is still a dart",
									"T(d) ∈ port_darts(V)",
									By(inDarts, steps[2].At(d)))
								actualStep := f.Have(
									"the interior successor is rotation after pairing",
									"T(d) = port_rot(σ(d))",
									By(interior, steps[1].At(d)))
								nextHit := f.Have(
									"the successor has its own first hit of the same representative",
									"«first hit»(T, T(d), r(d), h(T(d)))",
									By(Normalized, nextDart, first.At(next), rep[1].At(d)))
								count := f.Have(
									"one step separates the two least heights",
									"h(d) = 1 + h(T(d))",
									By(away, firstHit, nextHit, function_iterate.FirstHitStep.At(T, d, rd, length, nextLength)))
								f.Show(
									"substitute the actual moving successor",
									By(Normalized, interior, actualStep, count))
							})),
					))
				})),
		))
	})
}
