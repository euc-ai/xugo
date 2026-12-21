package disk_euler

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/simple_graph"
	"github.com/euc-ai/xugo/library/registry"
)

// PortRunStep — a corner run continues from a dart off the boundary to the
// next port after its mate.
var PortRunStep = portRunStepThm{family.Add(registry.ProofEntry{
	Name: "PortRunStep",
	Key:  "prop_600d514e260150bb",
	Build: family.Theorem(Statement{
		Binders:    "∀σ:(prod(num, num) → prod(num, num)). ∀C:set(prod(num, num)). ∀d:prod(num, num).",
		Hypotheses: []string{"snd(d) < 4", "d ∉ C"},
		Conclusion: "port_run(σ, C, d, port_rot(σ(d)))",
		Abbrev: Abbrev{
			{Name: "run step", Text: "λu v:prod(num, num). " +
				"    snd(u) < 4 ∧ u ∉ C ∧ port_rot(σ(u)) = v ∨ snd(v) < 4 ∧ v ∉ C ∧ port_rot(σ(v)) = u"},
		},
	}, func(
		a *Argument,
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		d *Expr[dart],
		port, offBoundary Fact,
	) {
		steps := a.TermAs[Fun2[dart, dart, Bool]]("«run step»")
		step := a.Have(
			"one allowed step leads from d to the next port after its mate",
			"«run step»(d, port_rot(σ(d)))",
			By(port, offBoundary))
		path := a.Have(
			"so does a path of allowed steps",
			"transitive_closure(«run step», d, port_rot(σ(d)))",
			By(step, closure.TransitiveClosureRules.At(steps)))
		a.Show(
			"a path of allowed steps stays within one run",
			Unfold(port_map.PortRunDef),
			By(path, closure.ReflexiveTransitiveClosureDef.At(steps, d, a.TermAs[dart]("port_rot(σ(d))"))))
	}),
})}

// CornerPotentialConstant — on a connected port map, a potential constant on
// the corner runs whose rotation differences all vanish is constant: around
// each vertex it takes the value at port 0, and across each edge the run
// through the edge's dart identifies the two values.
var CornerPotentialConstant = cornerPotentialConstantThm{family.Add(registry.ProofEntry{
	Name: "CornerPotentialConstant",
	Key:  "prop_8d457e2e5011bc72",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀f:(prod(num, num) → real). " +
			"∀d e:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"C ⊆ port_open(V, σ)",
			"graph_connected(V, port_simple(σ))",
			"∀x y:prod(num, num). x ∈ port_darts(V) ∧ y ∈ port_darts(V) ∧ port_run(σ, C, x, y) ⇒ f(x) = f(y)",
			"∀x:prod(num, num). x ∈ port_darts(V) ⇒ f(port_rot(x)) = f(x)",
			"d ∈ port_darts(V)",
			"e ∈ port_darts(V)",
		},
		Conclusion: "f(d) = f(e)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		f *Arrow[dart, Real],
		mapped, openings, connected, runConstant, rotationInvariant Fact,
		d, e *Expr[dart],
		dIn, eIn Fact,
	) {
		atPortZero := a.Have(
			"at each vertex the potential is its value at port 0, rotation leaving it unchanged",
			"∀x:prod(num, num). x ∈ port_darts(V) ⇒ f(x) = f((fst(x), 0))",
			Derive(func(b *Argument) {
				x := b.FixAs[dart]("x")
				xIn := b.Assume()
				w := b.TermAs[Nat]("fst(x)")
				parts := b.Have(
					"x has its vertex in V and its port below 4",
					"fst(x) ∈ V ∧ snd(x) < 4",
					By(xIn, port_map.PortDartMember.At(V, x)))
				ports := b.Have(
					"ports 0, 1 and 2 at that vertex are darts",
					"(fst(x), 0) ∈ port_darts(V) ∧ (fst(x), 1) ∈ port_darts(V) ∧ (fst(x), 2) ∈ port_darts(V)",
					By(
						parts,
						port_map.PortDartAt.At(V, w, b.TermAs[Nat]("0")),
						port_map.PortDartAt.At(V, w, b.TermAs[Nat]("1")),
						port_map.PortDartAt.At(V, w, b.TermAs[Nat]("2"))))
				rotations := b.Have(
					"rotation carries port 0 to 1, 1 to 2 and 2 to 3 without changing the potential",
					"f((fst(x), 1)) = f((fst(x), 0)) ∧ "+
						"f((fst(x), 2)) = f((fst(x), 1)) ∧ "+
						"f((fst(x), 3)) = f((fst(x), 2))",
					By(
						ports,
						port_map.PortRotCycle.At(w),
						rotationInvariant.At(b.TermAs[dart]("(fst(x), 0)")),
						rotationInvariant.At(b.TermAs[dart]("(fst(x), 1)")),
						rotationInvariant.At(b.TermAs[dart]("(fst(x), 2)"))))
				port := b.Have(
					"the port of x is one of 0, 1, 2, 3",
					"snd(x) = 0 ∨ snd(x) = 1 ∨ snd(x) = 2 ∨ snd(x) = 3",
					ByArith(parts))
				b.Show(
					"x is the dart (fst(x), snd(x)), whichever port that is",
					By(Normalized, Broadcast, port, rotations, pairs.PairEta.At(x)))
			}))
		acrossEdge := a.Have(
			"adjacent vertices have equal values at port 0",
			"∀u v:num. u ∈ V ∧ port_simple(σ, u, v) ⇒ f((u, 0)) = f((v, 0))",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				v := b.FixAs[Nat]("v")
				edge := b.Conjuncts(
					b.Assume(),
					"u is a vertex",
					"u is adjacent to v")
				c, realizes := b.ObtainAs[dart](
					"the edge leaves u through a dart c paired with a dart at v",
					"∃c:prod(num, num). c ∈ port_darts(V) ∧ fst(c) = u ∧ fst(σ(c)) = v ∧ u ≠ v",
					By(edge[0], edge[1], port_map.PortSimpleDart.At(V, σ, u, v)))
				moved := b.Have(
					"σ moves c to another vertex",
					"σ(c) ≠ c",
					By(Normalized, realizes))
				offBoundary := b.Have(
					"so c is no boundary opening",
					"c ∉ C",
					BySets(realizes, moved, openings, port_map.PortOpenDef.At(V, σ)))
				mate := b.Have(
					"the mate of c is a dart",
					"σ(c) ∈ port_darts(V)",
					By(mapped, realizes, port_map.PortMapOnDef.At(V, σ)))
				next := b.Have(
					"and so is the next port after it",
					"port_rot(σ(c)) ∈ port_darts(V)",
					By(mate, port_map.PortRotDart.At(V, b.TermAs[dart]("σ(c)"))))
				run := b.Have(
					"the run continues from c to the next port after its mate",
					"port_run(σ, C, c, port_rot(σ(c)))",
					By(realizes, offBoundary, port_map.PortDartMember.At(V, c), PortRunStep.At(σ, C, c)))
				b.Show(
					"follow the potential from port 0 at u along the edge to port 0 at v",
					CalcEq(
						Leg(
							b.TermAs[Real]("f(c)"),
							"c is a dart at u",
							By(Normalized, realizes, atPortZero.At(c))),
						Leg(
							b.TermAs[Real]("f(port_rot(σ(c)))"),
							"c and the next port after its mate lie in one run",
							By(realizes, next, run, runConstant.At(c, b.TermAs[dart]("port_rot(σ(c))")))),
						Leg(
							b.TermAs[Real]("f(σ(c))"),
							"rotation leaves the potential unchanged",
							By(mate, rotationInvariant.At(b.TermAs[dart]("σ(c)")))),
						FinalLeg(
							"σ(c) is a dart at v",
							By(Normalized, realizes, mate, atPortZero.At(b.TermAs[dart]("σ(c)"))))))
			}))
		zeroPorts := a.TermAs[Set[Nat]]("λz:num. f((fst(d), 0)) = f((z, 0))")
		vertices := a.Have(
			"d and e have their vertices in V",
			"fst(d) ∈ V ∧ fst(e) ∈ V",
			By(dIn, eIn, port_map.PortDartMember.At(V, d), port_map.PortDartMember.At(V, e)))
		walk := a.Have(
			"a walk joins the vertex of d to that of e",
			"graph_reachable(V, port_simple(σ), fst(d), fst(e))",
			By(
				vertices,
				connected,
				simple_graph.ConnectedDef.At(V, a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)"))))
		sameAtZero := a.Have(
			"the value at port 0 is the same along the walk",
			"f((fst(d), 0)) = f((fst(e), 0))",
			By(
				walk,
				acrossEdge,
				simple_graph.ReachablePreserves.At(
					V,
					a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)"),
					zeroPorts,
					a.TermAs[Nat]("fst(d)"),
					a.TermAs[Nat]("fst(e)"))))
		a.Show(
			"so f(d) = f((fst(d), 0)) = f((fst(e), 0)) = f(e)",
			By(Normalized, dIn, eIn, sameAtZero, atPortZero.At(d), atPortZero.At(e)))
	}),
})}

// CornerPotential — for a connected patch with terminals and a potential f
// constant on the corner runs: the cyclic differences f(port_rot(d)) - f(d)
// form a flow, since the run through a dart continues at the next port after
// its mate, so the differences at a pair cancel, and around a vertex they
// telescope; they vanish exactly when f is constant; and the corner gradients
// and the flows have the free coordinates CornerGradientFreedom and
// PortFlowFreedom count.
var CornerPotential = cornerPotentialThm{family.Add(registry.ProofEntry{
	Name: "CornerPotential",
	Key:  "prop_bfea50fb425e9976",
	Reading: "For a connected patch with b > 0 terminals the cyclic differences " +
		"of run-constant corner potentials are flows. Their kernel consists of " +
		"constants and their image has dimension one less than the run count. Flow " +
		"dimension is the inner pair count plus b minus the vertex count.",
	Build: family.Sections(Statement{
		Binders: "∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀f:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_patch(V, σ, n, b)",
			"∀d e:prod(num, num). " +
				"    d ∈ port_darts(V) ∧ e ∈ port_darts(V) ∧ port_run(σ, port_boundary(n, b), d, e) ⇒ f(d) = f(e)",
		},
		Conclusion: "port_flow(V, σ, port_boundary(n, b), λd:prod(num, num). f(port_rot(d)) - f(d)) ∧ " +
			"((∀d:prod(num, num). d ∈ port_darts(V) ⇒ f(port_rot(d)) = f(d)) ⇔ " +
			"    ∃t:real. ∀d:prod(num, num). d ∈ port_darts(V) ⇒ f(d) = t) ∧ " +
			"port_degrees_of_freedom(V, corner_gradient(V, σ, n, b), card(port_runs(V, σ, n, b)) - 1) ∧ " +
			"port_degrees_of_freedom(V, " +
			"    port_flow(V, σ, port_boundary(n, b)), " +
			"    div(card(port_darts(V) ∖ port_open(V, σ)), 2) + n - card(V))",
	}, cornerPotentialSections),
})}

func cornerPotentialSections(ctx *Script, headline string) *GoalStackNode {
	fourPorts := ctx.Lemma("∀h:(num → real). Σ_{i<4} h(i) = h(0) + h(1) + h(2) + h(3)",
		func(a *Argument, h *Arrow[Nat, Real]) {
			below := a.Have(
				"a sum below suc(k) is the sum below k and the term at k",
				"Σ_{i<0} h(i) = &0 ∧ ∀k:num. Σ_{i<suc(k)} h(i) = Σ_{i<k} h(i) + h(k)",
				By(real_sum.BelowClauses.At(h)))
			peels := a.Have(
				"peel the terms at 3, 2, 1 and 0 off in turn",
				"Σ_{i<1} h(i) = Σ_{i<0} h(i) + h(0) ∧ "+
					"Σ_{i<2} h(i) = Σ_{i<1} h(i) + h(1) ∧ "+
					"Σ_{i<3} h(i) = Σ_{i<2} h(i) + h(2) ∧ "+
					"Σ_{i<4} h(i) = Σ_{i<3} h(i) + h(3)",
				By(below))
			a.Show(
				"down to the empty sum",
				ByArith(below, peels))
		})
	return ctx.Theorem(headline, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		n *Expr[Nat],
		b *Arrow[Nat, dart],
		f *Arrow[dart, Real],
		patch, runConstant Fact,
	) {
		parts := a.Conjuncts(
			a.Unfolded(patch, port_map.PortPatchDef),
			"σ is a port map on V",
			"its simple graph is connected",
			"there is a terminal",
			"the terminals are distinct",
			"the terminals are open darts")
		C := a.TermAs[Set[dart]]("port_boundary(n, b)")
		opposite := a.Have(
			"the differences at the two darts of a pair cancel",
			Statement{
				Binders: "∀d:prod(num, num).",
				Hypotheses: []string{
					"d ∈ port_darts(V)",
					"d ∉ port_boundary(n, b)",
				},
				Conclusion: "f(port_rot(d)) - f(d) = -(f(port_rot(σ(d))) - f(σ(d)))",
			},
			Derive(func(c *Argument) {
				d := c.FixAs[dart]("d")
				interior := c.Conjuncts(
					c.Assume(),
					"d is a dart",
					"d is no terminal")
				mate := c.Have(
					"σ sends d to a dart and back",
					"σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
					By(parts[0], interior[0], port_map.PortMapOnDef.At(V, σ)))
				mateInterior := c.Have(
					"σ fixes the terminals, so the mate of d is no terminal",
					"σ(d) ∉ port_boundary(n, b)",
					BySets(mate, interior[1], parts[4], port_map.PortOpenDef.At(V, σ)))
				ports := c.Have(
					"both have their ports below 4",
					"snd(d) < 4 ∧ snd(σ(d)) < 4",
					By(
						interior[0],
						mate,
						port_map.PortDartMember.At(V, d),
						port_map.PortDartMember.At(V, c.TermAs[dart]("σ(d)"))))
				runs := c.Have(
					"the run through d continues at the next port after "+
						"σ(d), and that through σ(d) at the next port after d",
					"port_run(σ, port_boundary(n, b), d, port_rot(σ(d))) ∧ "+
						"port_run(σ, port_boundary(n, b), σ(d), port_rot(d))",
					By(
						Normalized,
						ports,
						interior[1],
						mateInterior,
						mate,
						PortRunStep.At(σ, C, d),
						PortRunStep.At(σ, C, c.TermAs[dart]("σ(d)"))))
				rotated := c.Have(
					"the next ports are darts",
					"port_rot(d) ∈ port_darts(V) ∧ port_rot(σ(d)) ∈ port_darts(V)",
					By(
						interior[0],
						mate,
						port_map.PortRotDart.At(V, d),
						port_map.PortRotDart.At(V, c.TermAs[dart]("σ(d)"))))
				same := c.Have(
					"f is constant on runs, so each dart has the potential of the next port after its mate",
					"f(d) = f(port_rot(σ(d))) ∧ f(σ(d)) = f(port_rot(d))",
					By(
						interior[0],
						mate,
						rotated,
						runs,
						runConstant.At(d, c.TermAs[dart]("port_rot(σ(d))")),
						runConstant.At(c.TermAs[dart]("σ(d)"), c.TermAs[dart]("port_rot(d)"))))
				c.Show(
					"so the two differences are opposite",
					ByArith(same))
			}))
		telescope := a.Have(
			"around a vertex the four differences telescope to zero",
			"∀v:num. Σ_{i<4} (f(port_rot((v, i))) - f((v, i))) = &0",
			Derive(func(c *Argument) {
				v := c.FixAs[Nat]("v")
				c.Show(
					"rotation cycles the four ports of v",
					ByArith(
						Normalized,
						At(fourPorts, c.TermAs[Fun[Nat, Real]]("λi:num. f(port_rot((v, i))) - f((v, i))")),
						port_map.PortRotCycle.At(v)))
			}))
		flow := a.Have(
			"so the differences form a flow",
			"port_flow(V, σ, port_boundary(n, b), λd:prod(num, num). f(port_rot(d)) - f(d))",
			By(
				opposite,
				telescope,
				port_map.PortFlowDef.At(
					V, σ, C, a.TermAs[Fun[dart, Real]]("λd:prod(num, num). f(port_rot(d)) - f(d)"))))
		terminal := a.Have(
			"the first terminal b(0) is a dart",
			"b(0) ∈ port_darts(V)",
			BySets(parts[2], parts[4], port_map.PortBoundaryDef.At(n, b), port_map.PortOpenDef.At(V, σ)))
		constant := a.Have(
			"vanishing differences make f constant, equal to its value at the first terminal",
			"(∀d:prod(num, num). d ∈ port_darts(V) ⇒ f(port_rot(d)) = f(d)) ⇒ "+
				"∀d:prod(num, num). d ∈ port_darts(V) ⇒ f(d) = f(b(0))",
			Derive(func(c *Argument) {
				invariant := c.Assume()
				d := c.FixAs[dart]("d")
				dIn := c.Assume()
				c.Show(
					"a potential constant on runs with vanishing differences is constant",
					By(
						parts[0],
						parts[4],
						parts[1],
						runConstant,
						invariant,
						dIn,
						terminal,
						CornerPotentialConstant.At(V, σ, C, f, d, c.TermAs[dart]("b(0)"))))
			}))
		invariant := a.Have(
			"a constant potential has vanishing differences, rotation keeping darts darts",
			"(∃t:real. ∀d:prod(num, num). d ∈ port_darts(V) ⇒ f(d) = t) ⇒ "+
				"∀d:prod(num, num). d ∈ port_darts(V) ⇒ f(port_rot(d)) = f(d)",
			Derive(func(c *Argument) {
				_, value := c.UnpackAs[Real](c.Assume(), "t")
				d := c.FixAs[dart]("d")
				dIn := c.Assume()
				c.Show(
					"f takes the value t at d and at the next port",
					By(
						Normalized,
						dIn,
						value.At(d),
						value.At(c.TermAs[dart]("port_rot(d)")),
						port_map.PortRotDart.At(V, d)))
			}))
		a.Show(
			"the differences form a flow vanishing exactly at the "+
				"constants, and both spaces have the counted freedom",
			By(
				flow,
				constant,
				invariant,
				parts[0],
				parts[1],
				parts[2],
				parts[3],
				parts[4],
				CornerGradientFreedom.At(V, σ, n, b),
				PortFlowFreedom.At(V, σ, n, b)))
	})
}
