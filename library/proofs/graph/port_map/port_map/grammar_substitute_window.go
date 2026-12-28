package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/registry"
)

// PortConnectedAgree — a pairing that agrees with a connected port map off its openings keeps the
// map connected: an edge of the map leaves a vertex along a dart that is no opening, since an
// opening is fixed and would stay at its vertex, and on that dart the two pairings agree.
var PortConnectedAgree = portConnectedAgreeThm{family.Add(registry.ProofEntry{
	Name: "PortConnectedAgree",
	Key:  "prop_46f0fa08d0479cd4",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(num). ∀τ μ:(prod(num, num) → prod(num, num)). ∀C:set(prod(num, num)).",
		Hypotheses: []string{
			"graph_connected(U, port_simple(τ))",
			"C ⊆ port_open(U, τ)",
			"∀d:prod(num, num). d ∈ port_darts(U) ∧ d ∉ C ⇒ μ(d) = τ(d)",
		},
		Conclusion: "graph_connected(U, port_simple(μ))",
	}, func(
		a *Argument,
		U *Expr[Set[Nat]],
		τ, μ *Arrow[dart, dart],
		C *Expr[dartSet],
		connected, openings, agree Fact,
	) {
		edges := a.Have(
			"every edge of τ inside U is an edge of μ",
			"∀u v:num. u ∈ U ∧ v ∈ U ∧ port_simple(τ, u, v) ⇒ port_simple(μ, u, v)",
			Derive(func(a *Argument) {
				u, v := a.FixAs[Nat]("u"), a.FixAs[Nat]("v")
				edge := a.Assume()
				d, along := a.ObtainAs[dart](
					"the edge leaves u along a dart d of U that τ pairs with a dart at v",
					"∃d:prod(num, num). d ∈ port_darts(U) ∧ fst(d) = u ∧ fst(τ(d)) = v ∧ u ≠ v",
					By(edge, PortSimpleDart.At(U, τ, u, v)))
				closed := a.Have(
					"d is no opening, since τ fixes an opening and so keeps it at u",
					"d ∉ C",
					BySets(openings, along, PortOpenDef))
				a.Show(
					"there μ pairs d as τ does",
					By(closed, agree.At(d), edge, along, PortSimpleDart.At(U, μ, u, v)))
			}))
		a.Show(
			"so μ connects U as τ does",
			By(connected, edges, simple_graph.ConnectedSupergraph))
	}),
})}

// WindowCutLift — a connected window W of a port map lifts flows across its cut as a disk would:
// along some listing c of the k darts by which W leaves itself, W cut there lifts. Cut at the darts
// leaving it, W is a connected port map of the pairs of σ inside it (PortInternalMap,
// PortInternalConnected), in which those darts are openings; OpenRouting orders them and lifts
// every zero-sum list linearly, and the lifts of the two lists are the two flows.
var WindowCutLift = windowCutLiftThm{family.Add(registry.ProofEntry{
	Name: "WindowCutLift",
	Key:  "prop_608a7041894670d9",
	Build: family.Theorem(Statement{
		Binders: "∀V W:set(num). ∀σ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"W ⊆ V",
			"graph_connected(W, port_simple(σ))",
		},
		Conclusion: "∃k:num. ∃c:(num → prod(num, num)). " +
			"    port_boundary(k, c) = «cut» ∧ port_lifts(W, port_internal(W, σ), «cut», k, c)",
		Abbrev: Abbrev{
			{Name: "cut", Text: "{d:prod(num, num) | d ∈ port_darts(W) ∧ σ(d) ∉ port_darts(W)}"},
		},
	}, func(a *Argument, V, W *Expr[Set[Nat]], σ *Arrow[dart, dart], mapped, inside, connected Fact) {
		inner := a.TermAs[Fun[dart, dart]]("port_internal(W, σ)")
		size := a.TermAs[Nat]("card(«cut»)")
		window := a.Have(
			"cut at the darts leaving it, W is a connected port map in which those darts are openings",
			"port_map_on(W, port_internal(W, σ)) ∧ "+
				"graph_connected(W, port_simple(port_internal(W, σ))) ∧ "+
				"«cut» ⊆ port_open(W, port_internal(W, σ))",
			BySets(
				mapped,
				inside,
				connected,
				PortInternalMap.At(V, W, σ),
				PortInternalConnected.At(V, W, σ),
				PortInternalDef,
				PortOpenDef))
		c, _, routing := a.Obtain2As[Fun[Nat, dart], Fun[dart, Fun[Nat, Real]]](
			"OpenRouting lists the cut darts as c and lifts every zero-sum list along c linearly by L",
			"∃c:(num → prod(num, num)). ∃L:(prod(num, num) → num → real). "+
				"    port_boundary(card(«cut»), c) = «cut» ∧ "+
				"    (∀x y:(num → real). "+
				"        Σ_{i<card(«cut»)} x(i) = &0 ∧ Σ_{i<card(«cut»)} y(i) = &0 ⇒ "+
				"        port_flow(W, port_internal(W, σ), «cut», port_lift(card(«cut»), L, x)) ∧ "+
				"        (∀i:num. i < card(«cut») ⇒ port_lift(card(«cut»), L, x, c(i)) = x(i)) ∧ "+
				"        port_total(W, port_lift(card(«cut»), L, x), port_lift(card(«cut»), L, y)) = "+
				"        port_area(card(«cut»), x, y))",
			By(window, OpenRouting.At(W, inner, a.TermAs[dartSet]("«cut»"), size)))
		listed := a.Conjuncts(
			routing,
			"c lists the cut darts",
			"L lifts along c")
		lifted := a.Have(
			"W cut at «cut» lifts along c: the lifts of two zero-sum lists are the two flows",
			"port_lifts(W, port_internal(W, σ), «cut», card(«cut»), c)",
			Derive(func(a *Argument) {
				a.Do(Simp(Fwd(PortLiftsDef)))
				x, y := a.FixAs[Fun[Nat, Real]]("x"), a.FixAs[Fun[Nat, Real]]("y")
				zero := a.Assume()
				a.Take(a.TermAs[Fun[dart, Real]]("port_lift(card(«cut»), L, x)"))
				a.Take(a.TermAs[Fun[dart, Real]]("port_lift(card(«cut»), L, y)"))
				a.Show(
					"each lift is a flow with the listed values, and the two have the area of the lists",
					By(listed[1].At(x, y), listed[1].At(y, x), zero))
			}))
		a.Take(size)
		a.Take(c)
		a.Show(
			"so k = card(«cut») and the listing c serve",
			By(listed[0], lifted))
	}),
})}

// WindowSubstitution — substituting disks for windows of a disk patch leaves a disk patch with
// the same terminals. The windows are the vertices of V that q labels j, for j in J; none holds a
// terminal, and c(j) lists the darts by which window j leaves itself, in an order along which
// every pair of zero-sum lists lifts to two flows of the window, cut there, whose total is the
// area of the lists. The new map μ on V' keeps the other vertices and the wires among them,
// replaces window j by a disk τ(j) on the vertices of V' labelled j with boundary c'(j), and
// joins c'(j, i) where σ joins c(j, i): to the same kept dart, or to the new stub of the stub of
// another window. μ is connected: an edge of σ is shadowed by a walk of μ, through the new
// windows where it touches one. For the disk identity, flows x and y of μ restrict to each new
// window, whose disk identity gives its total as the area of their values at its stubs; those
// values sum to zero, so the old window lifts them, and the lifts pasted into x and y off the
// windows give flows of σ. The old disk identity at the pasted flows, split over the kept
// vertices and the windows, is the total of x and y.
var WindowSubstitution = windowSubstitutionThm{family.Add(registry.ProofEntry{
	Name: "WindowSubstitution",
	Key:  "prop_4287b62ee5e58c9b",
	Build: family.Sections(Statement{
		Binders: "∀V V':set(num). " +
			"∀σ μ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀q:(num → num). " +
			"∀J:set(num). " +
			"∀k:(num → num). " +
			"∀c c':(num → num → prod(num, num)). " +
			"∀τ:(num → prod(num, num) → prod(num, num)).",
		Hypotheses: []string{
			"port_patch(V, σ, n, b)",
			"port_disk(V, σ, n, b)",
			"∀i:num. i < n ⇒ q(fst(b(i))) ∉ J",
			"∀j:num. j ∈ J ⇒ port_boundary(k(j), c(j)) = «cut»(j)",
			"∀j:num. " +
				"    j ∈ J ⇒ port_lifts(«old window»(j), port_internal(«old window»(j), σ), «cut»(j), k(j), c(j))",
			"∀j:num. " +
				"    j ∈ J ⇒ " +
				"    port_patch(«new window»(j), τ(j), k(j), c'(j)) ∧ " +
				"    port_disk(«new window»(j), τ(j), k(j), c'(j))",
			"port_map_on(V', μ)",
			"∀v:num. q(v) ∉ J ⇒ (v ∈ V' ⇔ v ∈ V)",
			"∀d:prod(num, num). d ∈ port_darts(«kept») ∧ σ(d) ∈ port_darts(«kept») ⇒ μ(d) = σ(d)",
			"∀j:num. ∀d:prod(num, num). " +
				"    j ∈ J ∧ d ∈ port_darts(«new window»(j)) ∧ d ∉ port_boundary(k(j), c'(j)) ⇒ μ(d) = τ(j, d)",
			"∀j i:num. j ∈ J ∧ i < k(j) ∧ σ(c(j, i)) ∈ port_darts(«kept») ⇒ μ(c'(j, i)) = σ(c(j, i))",
			"∀j l i m:num. j ∈ J ∧ l ∈ J ∧ i < k(j) ∧ m < k(l) ∧ σ(c(j, i)) = c(l, m) ⇒ μ(c'(j, i)) = c'(l, m)",
		},
		Conclusion: "port_patch(V', μ, n, b) ∧ port_disk(V', μ, n, b)",
		Abbrev: Abbrev{
			{Name: "old window", Text: "λj:num. {v:num | v ∈ V ∧ q(v) = j}"},
			{Name: "new window", Text: "λj:num. {v:num | v ∈ V' ∧ q(v) = j}"},
			{Name: "kept", Text: "{v:num | v ∈ V ∧ q(v) ∉ J}"},
			{Name: "cut", Text: "λj:num. " +
				"    {d:prod(num, num) | d ∈ port_darts(«old window»(j)) ∧ σ(d) ∉ port_darts(«old window»(j))}"},
			{Name: "paste", Text: "λx:(prod(num, num) → real). " +
				"λF:(num → prod(num, num) → real). " +
				"λd:prod(num, num). " +
				"    COND(q(fst(d)) ∈ J, F(q(fst(d)), d), x(d))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		ofCut := stubOfCut(ctx)
		wiring := stubWiring(ctx, ofCut)
		shadow := edgeShadow(ctx, wiring, ofCut)
		connected := substitutedConnected(ctx, shadow)
		pasted := pastedFlow(ctx, wiring, ofCut)
		return ctx.Theorem(headline, func(
			a *Argument,
			V, Vp *Expr[Set[Nat]],
			σ, μ *Arrow[dart, dart],
			n *Expr[Nat],
			b *Arrow[Nat, dart],
			q *Arrow[Nat, Nat],
			J *Expr[Set[Nat]],
			k *Arrow[Nat, Nat],
			c, cp *Arrow2[Nat, Nat, dart],
			τ *Arrow2[Nat, dart, dart],
			patch, disk, terminalsKept, cuts, lifts, newDisks, newMapped, keptSame, keptWires, newWires,
			keptStubs, windowStubs Fact,
		) {
			old := a.Conjuncts(
				a.Unfolded(patch, PortPatchDef),
				"σ is a port map on V",
				"V is connected",
				"there is a terminal",
				"b lists distinct terminals",
				"the terminals are open darts of σ")
			oldMapped, oldConnected, hasTerminal, distinct, oldOpen := old[0], old[1], old[2], old[3], old[4]
			newWindows := a.Have(
				"each new window is a connected port map whose k(j) > 0 stubs are distinct open darts, and a disk",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j ∈ J"},
					Conclusion: "port_map_on(«new window»(j), τ(j)) ∧ " +
						"graph_connected(«new window»(j), port_simple(τ(j))) ∧ " +
						"0 < k(j) ∧ " +
						"injective_on({i:num | i < k(j)}, c'(j)) ∧ " +
						"port_boundary(k(j), c'(j)) ⊆ port_open(«new window»(j), τ(j)) ∧ " +
						"port_disk(«new window»(j), τ(j), k(j), c'(j))",
				},
				Derive(func(a *Argument) {
					j := a.FixAs[Nat]("j")
					inJ := a.Assume()
					given := a.Conjuncts(
						GroupPremises(inJ, newDisks.At(j)),
						"window j is a patch",
						"and a disk")
					isPatch, isDisk := given[0], given[1]
					a.Show(
						"a patch is a connected port map whose stubs are distinct open darts",
						By(a.Unfolded(isPatch, PortPatchDef), isDisk))
				}))
			newConnected := a.Have(
				"μ keeps each new window connected, agreeing with τ(j) off its stubs",
				"∀j:num. j ∈ J ⇒ 0 < k(j) ∧ graph_connected(«new window»(j), port_simple(μ))",
				Derive(func(a *Argument) {
					j := a.FixAs[Nat]("j")
					inJ := a.Assume()
					a.Show(
						"μ agrees with the connected τ(j) off the openings of window j, its new stubs",
						By(
							newWindows.At(j),
							newWires.At(j),
							inJ,
							At(
								PortConnectedAgree,
								a.TermAs[Set[Nat]]("«new window»(j)"),
								a.TermAs[Fun[dart, dart]]("τ(j)"),
								μ,
								a.TermAs[dartSet]("port_boundary(k(j), c'(j))"))))
				}))
			newStubs := a.Have(
				"each new stub is a dart of its window and of V', and no terminal",
				Statement{
					Binders:    "∀j i:num.",
					Hypotheses: []string{"j ∈ J ∧ i < k(j)"},
					Conclusion: "c'(j, i) ∈ port_darts(«new window»(j)) ∧ " +
						"c'(j, i) ∈ port_darts(V') ∧ " +
						"c'(j, i) ∉ port_boundary(n, b)",
				},
				Derive(func(a *Argument) {
					j, i := a.FixAs[Nat]("j"), a.FixAs[Nat]("i")
					at := a.Assume()
					inWindow := a.Have(
						"c'(j, i) is an open dart of window j",
						"c'(j, i) ∈ port_darts(«new window»(j))",
						BySets(
							newWindows.At(j),
							at,
							PortBoundaryMember.At(
								a.TermAs[Nat]("k(j)"),
								a.TermAs[Fun[Nat, dart]]("c'(j)"),
								cp.Apply(j, i)),
							PortOpenDef))
					a.Show(
						"its vertex is labelled j, in J, which no terminal's vertex is",
						BySets(terminalsKept, inWindow, at, PortBoundaryMember, PortDartMember))
				}))
			terminals := a.Have(
				"each terminal is a kept open dart of σ, and so stays open under μ",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < n"},
					Conclusion: "b(i) ∈ port_darts(«kept») ∧ σ(b(i)) = b(i) ∧ b(i) ∈ port_darts(V') ∧ μ(b(i)) = b(i)",
				},
				Derive(func(a *Argument) {
					i := a.FixAs[Nat]("i")
					below := a.Assume()
					kept := a.Have(
						"b(i) is an open dart of σ at a kept vertex",
						"b(i) ∈ port_darts(«kept») ∧ σ(b(i)) = b(i)",
						BySets(
							terminalsKept.At(i),
							below,
							oldOpen,
							PortBoundaryMember.At(n, b, b.Apply(i)),
							PortOpenDef,
							PortDartMember))
					a.Show(
						"its vertex stays in V', and μ pairs the kept wire as σ does",
						BySets(keptSame.At(a.TermAs[Nat]("fst(b(i))")), keptWires.At(b.Apply(i)), kept, PortDartMember))
				}))
			root := a.Have(
				"the vertex of the first terminal is kept",
				"fst(b(0)) ∈ «kept»",
				BySets(terminals.At(a.TermAs[Nat]("0")), hasTerminal, PortDartMember))
			linked := a.Have(
				"V' is connected",
				"graph_connected(V', port_simple(μ))",
				By(
					At(connected, V, Vp, σ, μ, q, J, k, c, cp, a.TermAs[Nat]("fst(b(0))")),
					oldMapped,
					oldConnected,
					newMapped,
					root,
					keptSame,
					cuts,
					newConnected,
					newStubs,
					keptWires,
					keptStubs,
					windowStubs))
			open := a.Have(
				"the terminals are open darts of μ",
				"port_boundary(n, b) ⊆ port_open(V', μ)",
				BySets(terminals, PortBoundaryMember, PortOpenDef))
			newPatch := a.Have(
				"V' with μ is a patch with the terminals of b",
				"port_patch(V', μ, n, b)",
				By(hasTerminal, linked, distinct, newMapped, open, PortPatchDef.At(Vp, μ, n, b)))
			identity := a.Have(
				"μ satisfies the disk identity along b",
				Statement{
					Binders: "∀x y:(prod(num, num) → real).",
					Hypotheses: []string{
						"port_flow(V', μ, port_boundary(n, b), x) ∧ port_flow(V', μ, port_boundary(n, b), y)",
					},
					Conclusion: "port_total(V', x, y) = port_area(n, λi:num. x(b(i)), λi:num. y(b(i)))",
				},
				Derive(func(a *Argument) {
					x, y := a.FixAs[Fun[dart, Real]]("x"), a.FixAs[Fun[dart, Real]]("y")
					flows := a.Conjuncts(
						a.Assume(),
						"x is a flow of μ",
						"y is a flow of μ")
					flowX, flowY := flows[0], flows[1]
					boundary := a.TermAs[dartSet]("port_boundary(n, b)")
					restricted := a.Have(
						"x and y restrict to flows of each new window",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j ∈ J"},
							Conclusion: "port_flow(«new window»(j), τ(j), port_boundary(k(j), c'(j)), x) ∧ " +
								"port_flow(«new window»(j), τ(j), port_boundary(k(j), c'(j)), y)",
						},
						Derive(func(a *Argument) {
							j := a.FixAs[Nat]("j")
							inJ := a.Assume()
							window := a.TermAs[Set[Nat]]("«new window»(j)")
							inner := a.TermAs[Fun[dart, dart]]("τ(j)")
							stubs := a.TermAs[dartSet]("port_boundary(k(j), c'(j))")
							agree := a.Have(
								"the window lies in V', and off its stubs a dart of it is no terminal and μ pairs it as τ(j)",
								"«new window»(j) ⊆ V' ∧ "+
									"(∀z:prod(num, num). "+
									"    z ∈ port_darts(«new window»(j)) ∧ z ∉ port_boundary(k(j), c'(j)) ⇒ "+
									"    z ∉ port_boundary(n, b) ∧ τ(j, z) = μ(z))",
								BySets(newWires.At(j), terminalsKept, inJ, PortBoundaryMember, PortDartMember))
							a.Show(
								"a flow restricts to a part on which the pairing agrees off its openings",
								By(
									agree,
									flowX,
									flowY,
									PortFlowRestrict.At(Vp, window, inner, μ, boundary, stubs, x),
									PortFlowRestrict.At(Vp, window, inner, μ, boundary, stubs, y)))
						}))
					lifted := a.Have(
						"each old window lifts the values of x and y at the new stubs, with the new window's total",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j ∈ J"},
							Conclusion: "∃f g:(prod(num, num) → real). " +
								"    port_flow(«old window»(j), port_internal(«old window»(j), σ), «cut»(j), f) ∧ " +
								"    port_flow(«old window»(j), port_internal(«old window»(j), σ), «cut»(j), g) ∧ " +
								"    (∀i:num. i < k(j) ⇒ f(c(j, i)) = x(c'(j, i)) ∧ g(c(j, i)) = y(c'(j, i))) ∧ " +
								"    port_total(«old window»(j), f, g) = port_total(«new window»(j), x, y)",
						},
						Derive(func(a *Argument) {
							j := a.FixAs[Nat]("j")
							inJ := a.Assume()
							window := a.TermAs[Set[Nat]]("«new window»(j)")
							inner := a.TermAs[Fun[dart, dart]]("τ(j)")
							size := a.TermAs[Nat]("k(j)")
							stubs := a.TermAs[Fun[Nat, dart]]("c'(j)")
							balanced := a.Have(
								"x and y sum to zero along the new stubs",
								"Σ_{i<k(j)} x(c'(j, i)) = &0 ∧ Σ_{i<k(j)} y(c'(j, i)) = &0",
								By(
									newWindows.At(j),
									restricted.At(j),
									inJ,
									PortFlowTerminalSum.At(window, inner, size, stubs, x),
									PortFlowTerminalSum.At(window, inner, size, stubs, y)))
							total := a.Have(
								"the new window's total is the area of their values at its stubs",
								"port_total(«new window»(j), x, y) = port_area(k(j), λi:num. x(c'(j, i)), λi:num. y(c'(j, i)))",
								By(newWindows.At(j), restricted.At(j), inJ, PortDiskDef.At(window, inner, size, stubs)))
							oldLifts := a.Simplified(GroupPremises(inJ, lifts.At(j)), Fwd(PortLiftsDef))
							a.Show(
								"the old window lifts those values with that area",
								By(
									oldLifts.At(
										a.TermAs[Fun[Nat, Real]]("λi:num. x(c'(j, i))"),
										a.TermAs[Fun[Nat, Real]]("λi:num. y(c'(j, i))")),
									total,
									balanced))
						}))
					F, G, chosen := a.Obtain2As[Fun[Nat, Fun[dart, Real]], Fun[Nat, Fun[dart, Real]]](
						"choose the lifts F(j) and G(j) for every window at once",
						"∃F G:(num → prod(num, num) → real). ∀j:num. "+
							"    j ∈ J ⇒ "+
							"    port_flow(«old window»(j), port_internal(«old window»(j), σ), «cut»(j), F(j)) ∧ "+
							"    port_flow(«old window»(j), port_internal(«old window»(j), σ), «cut»(j), G(j)) ∧ "+
							"    (∀i:num. i < k(j) ⇒ F(j, c(j, i)) = x(c'(j, i)) ∧ G(j, c(j, i)) = y(c'(j, i))) ∧ "+
							"    port_total(«old window»(j), F(j), G(j)) = port_total(«new window»(j), x, y)",
						By(lifted))
					parts := a.Conjuncts(
						a.Have(
							"the new stubs lie in V' off the terminals, and F and G lift x and y window by window",
							"(∀j i:num. j ∈ J ∧ i < k(j) ⇒ c'(j, i) ∈ port_darts(V') ∧ c'(j, i) ∉ port_boundary(n, b)) ∧ "+
								"(∀j:num. "+
								"    j ∈ J ⇒ "+
								"    port_flow(«old window»(j), port_internal(«old window»(j), σ), «cut»(j), F(j)) ∧ "+
								"    (∀i:num. i < k(j) ⇒ F(j, c(j, i)) = x(c'(j, i)))) ∧ "+
								"(∀j:num. "+
								"    j ∈ J ⇒ "+
								"    port_flow(«old window»(j), port_internal(«old window»(j), σ), «cut»(j), G(j)) ∧ "+
								"    (∀i:num. i < k(j) ⇒ G(j, c(j, i)) = y(c'(j, i))))",
							By(newStubs, chosen)),
						"the new stubs lie in V' off the terminals",
						"F lifts x",
						"G lifts y")
					stubsIn, liftsX, liftsY := parts[0], parts[1], parts[2]
					pastedX := a.Have(
						"pasting F into x gives a flow of σ",
						"port_flow(V, σ, port_boundary(n, b), «paste»(x, F))",
						By(
							At(pasted, V, Vp, σ, μ, n, b, q, J, k, c, cp, x, F),
							oldMapped,
							keptSame,
							cuts,
							stubsIn,
							keptWires,
							keptStubs,
							windowStubs,
							flowX,
							liftsX))
					pastedY := a.Have(
						"pasting G into y gives a flow of σ",
						"port_flow(V, σ, port_boundary(n, b), «paste»(y, G))",
						By(
							At(pasted, V, Vp, σ, μ, n, b, q, J, k, c, cp, y, G),
							oldMapped,
							keptSame,
							cuts,
							stubsIn,
							keptWires,
							keptStubs,
							windowStubs,
							flowY,
							liftsY))
					atTerminals := a.Have(
						"at the terminals, kept darts, the pasted flows are x and y",
						"∀i:num. i < n ⇒ «paste»(x, F, b(i)) = x(b(i)) ∧ «paste»(y, G, b(i)) = y(b(i))",
						By(terminalsKept))
					oldIdentity := a.Have(
						"the old disk identity at the pasted flows reads the values of x and y at the terminals",
						"port_total(V, «paste»(x, F), «paste»(y, G)) = port_area(n, λi:num. x(b(i)), λi:num. y(b(i)))",
						By(
							atTerminals,
							pastedX,
							pastedY,
							disk,
							PortDiskDef.At(V, σ, n, b),
							PortAreaCongruence.At(
								n,
								a.TermAs[Fun[Nat, Real]]("λi:num. «paste»(x, F, b(i))"),
								a.TermAs[Fun[Nat, Real]]("λi:num. «paste»(y, G, b(i))"),
								a.TermAs[Fun[Nat, Real]]("λi:num. x(b(i))"),
								a.TermAs[Fun[Nat, Real]]("λi:num. y(b(i))"))))
					pasteX := a.TermAs[Fun[dart, Real]]("«paste»(x, F)")
					pasteY := a.TermAs[Fun[dart, Real]]("«paste»(y, G)")
					windows := a.Have(
						"on each old window the pasted flows are the lifts, whose total is the new window's",
						Statement{
							Binders:    "∀j:num.",
							Hypotheses: []string{"j ∈ J"},
							Conclusion: "port_total(«old window»(j), «paste»(x, F), «paste»(y, G)) = " +
								"port_total(«new window»(j), x, y)",
						},
						Derive(func(a *Argument) {
							j := a.FixAs[Nat]("j")
							inJ := a.Assume()
							same := a.Have(
								"the darts of window j have their vertex labelled j, in J",
								"port_total(«old window»(j), «paste»(x, F), «paste»(y, G)) = "+
									"port_total(«old window»(j), F(j), G(j))",
								BySets(
									inJ,
									At(
										PortTotalCongruence,
										a.TermAs[Set[Nat]]("«old window»(j)"),
										pasteX,
										pasteY,
										a.TermAs[Fun[dart, Real]]("F(j)"),
										a.TermAs[Fun[dart, Real]]("G(j)")),
									PortDartMember))
							a.Show(
								"which the lifts were chosen to have",
								By(chosen.At(j), same, inJ))
						}))
					keptAgree := a.Have(
						"on the darts of kept vertices the pasted flows are x and y",
						"∀d:prod(num, num). d ∈ port_darts(«kept») ⇒ «paste»(x, F, d) = x(d) ∧ «paste»(y, G, d) = y(d)",
						BySets(PortDartMember))
					keptTotal := a.Have(
						"so they have the total of x and y on the kept vertices",
						"port_total(«kept», «paste»(x, F), «paste»(y, G)) = port_total(«kept», x, y)",
						By(keptAgree, At(PortTotalCongruence, a.TermAs[Set[Nat]]("«kept»"), pasteX, pasteY, x, y)))
					oldSplit := a.Have(
						"the old total splits over the kept vertices and the old windows",
						"port_total(V, «paste»(x, F), «paste»(y, G)) = "+
							"port_total(«kept», «paste»(x, F), «paste»(y, G)) + "+
							"Σ_{j∈J} port_total(«old window»(j), «paste»(x, F), «paste»(y, G))",
						By(oldMapped, PortMapOnDef, At(PortTotalParts, V, q, J, pasteX, pasteY)))
					newParts := a.Have(
						"the new total splits over the vertices of V' outside the windows and the new windows",
						"port_total(V', x, y) = "+
							"port_total({v:num | v ∈ V' ∧ q(v) ∉ J}, x, y) + Σ_{j∈J} port_total(«new window»(j), x, y)",
						By(newMapped, PortMapOnDef, At(PortTotalParts, Vp, q, J, x, y)))
					keptSet := a.Have(
						"the vertices of V' outside the windows are the kept vertices",
						"{v:num | v ∈ V' ∧ q(v) ∉ J} = «kept»",
						BySets(keptSame))
					newSplit := a.Have(
						"so the new total splits over the kept vertices and the new windows",
						"port_total(V', x, y) = port_total(«kept», x, y) + Σ_{j∈J} port_total(«new window»(j), x, y)",
						keptSet.Rw(),
						By(newParts))
					windowSums := a.Have(
						"the old windows contribute what the new windows do",
						"Σ_{j∈J} port_total(«old window»(j), «paste»(x, F), «paste»(y, G)) = "+
							"Σ_{j∈J} port_total(«new window»(j), x, y)",
						By(
							windows,
							real_sum.Congruence.At(
								J,
								a.TermAs[Fun[Nat, Real]]("λj:num. port_total(«old window»(j), «paste»(x, F), «paste»(y, G))"),
								a.TermAs[Fun[Nat, Real]]("λj:num. port_total(«new window»(j), x, y)"))))
					a.Show(
						"so the total of x and y on V' is the old total at the pasted flows, the area along b",
						ByArith(windowSums, newSplit, oldSplit, oldIdentity, keptTotal))
				}))
			a.Show(
				"so V' with μ is a disk patch with the terminals of b",
				By(newPatch, identity, PortDiskDef.At(Vp, μ, n, b)))
		})
	}),
})}

// stubOfCut: a dart of V at a window vertex whose mate sits at a vertex with another label is a
// stub of its window: it is one of the darts by which the window leaves itself, which c lists.
func stubOfCut(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀q:(num → num). " +
			"∀J:set(num). " +
			"∀k:(num → num). " +
			"∀c:(num → num → prod(num, num)). " +
			"∀e:prod(num, num).",
		Hypotheses: []string{
			"∀j:num. j ∈ J ⇒ port_boundary(k(j), c(j)) = «cut»(j)",
			"e ∈ port_darts(V)",
			"q(fst(e)) ∈ J",
			"q(fst(σ(e))) ≠ q(fst(e))",
		},
		Conclusion: "∃m:num. m < k(q(fst(e))) ∧ c(q(fst(e)), m) = e",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		q *Arrow[Nat, Nat],
		J *Expr[Set[Nat]],
		k *Arrow[Nat, Nat],
		c *Arrow2[Nat, Nat, dart],
		e *Expr[dart],
		cuts, isDart, inWindow, apart Fact,
	) {
		label := a.TermAs[Nat]("q(fst(e))")
		leaving := a.Have(
			"e is a dart of its window whose mate lies outside it",
			"e ∈ «cut»(q(fst(e)))",
			BySets(isDart, apart, PortDartMember))
		a.Show(
			"and c lists those darts",
			By(
				cuts.At(label),
				inWindow,
				leaving,
				PortBoundaryMember.At(k.Apply(label), a.TermAs[Fun[Nat, dart]]("c(q(fst(e)))"), e)))
	})
}

// stubWiring: μ joins the new stub c'(j, m) to the new name of the dart that σ joins c(j, m) to:
// σ(c(j, m)) itself where that dart is kept, and the new stub c'(l, i) where it is the stub
// c(l, i) of another window. The mate σ(c(j, m)) is a dart of V outside window j, so it is kept
// or lies in another window, which it leaves along the wire back to c(j, m).
func stubWiring(ctx *Script, ofCut *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V V':set(num). " +
			"∀σ μ:(prod(num, num) → prod(num, num)). " +
			"∀q:(num → num). " +
			"∀J:set(num). " +
			"∀k:(num → num). " +
			"∀c c':(num → num → prod(num, num)). " +
			"∀j m:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"∀j:num. j ∈ J ⇒ port_boundary(k(j), c(j)) = «cut»(j)",
			"∀j i:num. j ∈ J ∧ i < k(j) ∧ σ(c(j, i)) ∈ port_darts(«kept») ⇒ μ(c'(j, i)) = σ(c(j, i))",
			"∀j l i m:num. j ∈ J ∧ l ∈ J ∧ i < k(j) ∧ m < k(l) ∧ σ(c(j, i)) = c(l, m) ⇒ μ(c'(j, i)) = c'(l, m)",
			"j ∈ J",
			"m < k(j)",
		},
		Conclusion: "σ(c(j, m)) ∈ port_darts(«kept») ∧ μ(c'(j, m)) = σ(c(j, m)) ∨ " +
			"(∃l i:num. l ∈ J ∧ i < k(l) ∧ σ(c(j, m)) = c(l, i) ∧ μ(c'(j, m)) = c'(l, i))",
	}, func(
		a *Argument,
		V, Vp *Expr[Set[Nat]],
		σ, μ *Arrow[dart, dart],
		q *Arrow[Nat, Nat],
		J *Expr[Set[Nat]],
		k *Arrow[Nat, Nat],
		c, cp *Arrow2[Nat, Nat, dart],
		j, m *Expr[Nat],
		mapped, cuts, keptStubs, windowStubs, inJ, below Fact,
	) {
		stub := c.Apply(j, m)
		leaving := a.Have(
			"c(j, m) is a dart of window j whose mate lies outside it",
			"c(j, m) ∈ port_darts(«old window»(j)) ∧ σ(c(j, m)) ∉ port_darts(«old window»(j))",
			BySets(
				cuts.At(j),
				inJ,
				below,
				PortBoundaryMember.At(k.Apply(j), a.TermAs[Fun[Nat, dart]]("c(j)"), stub)))
		mate := a.Have(
			"its mate is a dart of V that σ pairs back with it",
			"σ(c(j, m)) ∈ port_darts(V) ∧ σ(σ(c(j, m))) = c(j, m)",
			BySets(mapped, leaving, PortMapOnDef, PortDartMember))
		labels := a.Have(
			"c(j, m) sits at a vertex labelled j, and its mate at a vertex with another label",
			"q(fst(c(j, m))) = j ∧ q(fst(σ(c(j, m)))) ≠ j",
			BySets(leaving, mate, PortDartMember))
		label := a.TermAs[Nat]("q(fst(σ(c(j, m))))")
		a.Cases(a.Term("q(fst(σ(c(j, m)))) ∈ J"))
		a.When(
			"the mate lies in a window, which it leaves along the wire back to window j",
			func(a *Argument, there Fact) {
				i, position := a.ObtainAs[Nat](
					"its own mate c(j, m) sits in window j, outside its window, so it is a stub of that window",
					"∃i:num. i < k(q(fst(σ(c(j, m))))) ∧ c(q(fst(σ(c(j, m)))), i) = σ(c(j, m))",
					By(At(ofCut, V, σ, q, J, k, c, σ.Apply(stub)), cuts, there, mate, labels))
				a.Show(
					"and μ joins the two new stubs",
					By(windowStubs.At(j, label, m, i), below, inJ, there, position))
			})
		a.Otherwise(
			"the mate is a kept dart, to which μ joins the new stub",
			func(a *Argument, kept Fact) {
				mateKept := a.Have(
					"the mate is a dart of a kept vertex",
					"σ(c(j, m)) ∈ port_darts(«kept»)",
					BySets(kept, mate, PortDartMember))
				a.Show(
					"as the wiring of μ says",
					By(keptStubs.At(j, m), below, inJ, mateKept))
			})
	})
}

// edgeShadow: a σ-edge from x to y carries the property P — a kept vertex is reached from r in
// V' by μ, and r reaches every vertex of the new window of a window vertex — from x to y. The edge
// leaves x along a dart d. Inside one window there is nothing to show; a kept wire is a wire of
// μ; and where d or its mate is a stub, μ joins the corresponding new stub across, so the walk to
// x continues to y, or into the new window of y, which μ connects.
func edgeShadow(ctx *Script, wiring, ofCut *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V V':set(num). " +
			"∀σ μ:(prod(num, num) → prod(num, num)). " +
			"∀q:(num → num). " +
			"∀J:set(num). " +
			"∀k:(num → num). " +
			"∀c c':(num → num → prod(num, num)). " +
			"∀r x y:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_map_on(V', μ)",
			"∀v:num. q(v) ∉ J ⇒ (v ∈ V' ⇔ v ∈ V)",
			"∀j:num. j ∈ J ⇒ port_boundary(k(j), c(j)) = «cut»(j)",
			"∀j i:num. j ∈ J ∧ i < k(j) ⇒ c'(j, i) ∈ port_darts(«new window»(j))",
			"∀j u w:num. " +
				"    j ∈ J ∧ u ∈ «new window»(j) ∧ w ∈ «new window»(j) ⇒ graph_reachable(V', port_simple(μ), u, w)",
			"∀d:prod(num, num). d ∈ port_darts(«kept») ∧ σ(d) ∈ port_darts(«kept») ⇒ μ(d) = σ(d)",
			"∀j i:num. j ∈ J ∧ i < k(j) ∧ σ(c(j, i)) ∈ port_darts(«kept») ⇒ μ(c'(j, i)) = σ(c(j, i))",
			"∀j l i m:num. j ∈ J ∧ l ∈ J ∧ i < k(j) ∧ m < k(l) ∧ σ(c(j, i)) = c(l, m) ⇒ μ(c'(j, i)) = c'(l, m)",
			"x ∈ V",
			"y ∈ V",
			"port_simple(σ, x, y)",
			"x ∈ «kept» ⇒ graph_reachable(V', port_simple(μ), r, x)",
			"x ∈ V ∧ q(x) ∈ J ⇒ ∀w:num. w ∈ «new window»(q(x)) ⇒ graph_reachable(V', port_simple(μ), r, w)",
		},
		Conclusion: "(y ∈ «kept» ⇒ graph_reachable(V', port_simple(μ), r, y)) ∧ " +
			"(y ∈ V ∧ q(y) ∈ J ⇒ ∀w:num. w ∈ «new window»(q(y)) ⇒ graph_reachable(V', port_simple(μ), r, w))",
	}, func(
		a *Argument,
		V, Vp *Expr[Set[Nat]],
		σ, μ *Arrow[dart, dart],
		q *Arrow[Nat, Nat],
		J *Expr[Set[Nat]],
		k *Arrow[Nat, Nat],
		c, cp *Arrow2[Nat, Nat, dart],
		r, x, y *Expr[Nat],
		mapped, newMapped, keptSame, cuts, newStubs, windowReach, keptWires, keptStubs, windowStubs, xIn, yIn,
		edge, xKept, xWindow Fact,
	) {
		walks := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(μ)")
		d, along := a.ObtainAs[dart](
			"the edge leaves x along a dart d that σ pairs with a dart at y",
			"∃d:prod(num, num). d ∈ port_darts(V) ∧ fst(d) = x ∧ fst(σ(d)) = y ∧ x ≠ y",
			By(xIn, edge, PortSimpleDart.At(V, σ, x, y)))
		mate := a.Have(
			"σ(d) is a dart of V that σ pairs back with d",
			"σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
			By(mapped, along, PortMapOnDef))
		a.Cases(a.Term("q(x) ∈ J"))
		a.When(
			"x lies in a window",
			func(a *Argument, xInJ Fact) {
				a.Cases(a.Term("q(y) = q(x)"))
				a.When(
					"y lies in the same window, whose new window r reaches already",
					func(a *Argument, same Fact) {
						a.Show(
							"as x has the property",
							BySets(same, xIn, xInJ, xWindow))
					})
				a.Otherwise(
					"y lies outside the window of x, so d is a stub of it",
					func(a *Argument, apart Fact) {
						label := a.TermAs[Nat]("q(x)")
						m, position := a.ObtainAs[Nat](
							"d leaves the window of x, so it is one of its stubs c(q(x), m)",
							"∃m:num. m < k(q(x)) ∧ c(q(x), m) = d",
							By(At(ofCut, V, σ, q, J, k, c, d), cuts, along, xInJ, apart))
						wire := a.Have(
							"μ joins the new stub c'(q(x), m) to the new name of σ(d)",
							"σ(d) ∈ port_darts(«kept») ∧ μ(c'(q(x), m)) = σ(d) ∨ "+
								"(∃l i:num. l ∈ J ∧ i < k(l) ∧ σ(d) = c(l, i) ∧ μ(c'(q(x), m)) = c'(l, i))",
							By(
								At(wiring, V, Vp, σ, μ, q, J, k, c, cp, label, m),
								mapped,
								cuts,
								keptStubs,
								windowStubs,
								xInJ,
								position))
						start := a.Have(
							"r reaches the vertex of the new stub, in the new window of x",
							"c'(q(x), m) ∈ port_darts(V') ∧ "+
								"fst(c'(q(x), m)) ∈ «new window»(q(x)) ∧ "+
								"graph_reachable(V', port_simple(μ), r, fst(c'(q(x), m)))",
							BySets(newStubs.At(label, m), xIn, xInJ, xWindow, position, PortDartMember))
						from := a.TermAs[Nat]("fst(c'(q(x), m))")
						a.Show(
							"the walk continues across the new wire",
							wire.SplitDisj(
								LeftHolds(
									"σ(d) is kept, and μ joins the new stub to it",
									Given(func(a *Argument, kept Fact) {
										present := a.Have(
											"y is a kept vertex of V'",
											"q(y) ∉ J ∧ y ∈ V'",
											BySets(keptSame.At(y), yIn, kept, along, PortDartMember))
										step := a.Have(
											"the new wire joins the stub's vertex to y",
											"graph_reachable(V', port_simple(μ), fst(c'(q(x), m)), y)",
											By(kept, start, present, along, At(PortMateReachable, Vp, μ, cp.Apply(label, m))))
										a.Show(
											"so r reaches y",
											BySets(start, present, step, simple_graph.ReachableTransitive.At(Vp, walks, r, from, y)))
									})),
								RightHolds(
									"σ(d) is the stub c(l, i) of the window of y, and μ joins the two new stubs",
									Given(func(a *Argument, other Fact) {
										l, i, there := a.Unpack2As[Nat, Nat](other, "l", "i")
										to := a.TermAs[Nat]("fst(c'(l, i))")
										yThere := a.Have(
											"y lies in window l",
											"q(y) = l",
											BySets(
												cuts.At(l),
												there,
												along,
												PortBoundaryMember.At(k.Apply(l), a.TermAs[Fun[Nat, dart]]("c(l)"), c.Apply(l, i)),
												PortDartMember))
										farStub := a.Have(
											"the far new stub sits at a vertex of the new window of l, inside V'",
											"fst(c'(l, i)) ∈ «new window»(l) ∧ fst(c'(l, i)) ∈ V'",
											BySets(newStubs.At(l, i), there, PortDartMember))
										step := a.Have(
											"the new wire joins the two stubs' vertices",
											"graph_reachable(V', port_simple(μ), fst(c'(q(x), m)), fst(c'(l, i)))",
											By(Normalized, start, there, farStub, At(PortMateReachable, Vp, μ, cp.Apply(label, m))))
										reached := a.Have(
											"so r reaches the far stub's vertex",
											"graph_reachable(V', port_simple(μ), r, fst(c'(l, i)))",
											By(start, step, simple_graph.ReachableTransitive.At(Vp, walks, r, from, to)))
										a.Show(
											"and through it the whole new window of y, which μ connects",
											BySets(windowReach, yThere, farStub, there, reached, simple_graph.ReachableTransitive))
									}))))
					})
			})
		a.Otherwise(
			"x is kept",
			func(a *Argument, xOut Fact) {
				reachX := a.Have(
					"r reaches x",
					"graph_reachable(V', port_simple(μ), r, x)",
					BySets(xOut, xIn, xKept))
				a.Cases(a.Term("q(y) ∈ J"))
				a.When(
					"y lies in a window, so σ(d) is a stub of it",
					func(a *Argument, yInJ Fact) {
						label := a.TermAs[Nat]("q(y)")
						m, position := a.ObtainAs[Nat](
							"σ(d) leaves the window of y for the kept d, so it is one of its stubs c(q(y), m)",
							"∃m:num. m < k(q(y)) ∧ c(q(y), m) = σ(d)",
							By(At(ofCut, V, σ, q, J, k, c, σ.Apply(d)), cuts, along, mate, yInJ, xOut))
						back := a.Have(
							"μ joins the new stub c'(q(y), m) to the kept dart d",
							"μ(c'(q(y), m)) = d",
							BySets(xOut, keptStubs.At(label, m), xIn, yInJ, position, mate, along, PortDartMember))
						newStub := a.Have(
							"so μ pairs d with the new stub, a dart of V' in the new window of y",
							"c'(q(y), m) ∈ port_darts(V') ∧ fst(c'(q(y), m)) ∈ «new window»(q(y)) ∧ μ(d) = c'(q(y), m)",
							BySets(newStubs.At(label, m), back, newMapped, yInJ, position, PortMapOnDef, PortDartMember))
						to := a.TermAs[Nat]("fst(c'(q(y), m))")
						present := a.Have(
							"d is a dart of V', x being kept, and the new stub sits at a vertex of V'",
							"d ∈ port_darts(V') ∧ fst(c'(q(y), m)) ∈ V'",
							BySets(xOut, keptSame.At(x), xIn, newStub, along, PortDartMember))
						step := a.Have(
							"the new wire joins x to the new stub's vertex",
							"graph_reachable(V', port_simple(μ), x, fst(c'(q(y), m)))",
							By(Normalized, newStub, present, along, At(PortMateReachable, Vp, μ, d)))
						reached := a.Have(
							"so r reaches the new stub's vertex",
							"graph_reachable(V', port_simple(μ), r, fst(c'(q(y), m)))",
							By(reachX, step, simple_graph.ReachableTransitive.At(Vp, walks, r, x, to)))
						a.Show(
							"and through it the whole new window of y, which μ connects",
							BySets(windowReach, yInJ, newStub, reached, simple_graph.ReachableTransitive))
					})
				a.Otherwise(
					"y is kept too, so d is a kept wire, which μ keeps",
					func(a *Argument, yOut Fact) {
						agrees := a.Have(
							"μ pairs d as σ does",
							"μ(d) = σ(d)",
							BySets(xOut, yOut, keptWires.At(d), mate, along, PortDartMember))
						present := a.Have(
							"x, y and d belong to V'",
							"x ∈ V' ∧ y ∈ V' ∧ d ∈ port_darts(V')",
							By(Normalized, xOut, yOut, keptSame.At(x), keptSame.At(y), xIn, yIn, along, PortDartMember))
						step := a.Have(
							"the kept wire joins x to y in μ",
							"graph_reachable(V', port_simple(μ), x, y)",
							By(agrees, present, along, At(PortMateReachable, Vp, μ, d)))
						a.Show(
							"so r reaches y",
							By(yOut, reachX, step, simple_graph.ReachableTransitive.At(Vp, walks, r, x, y)))
					})
			})
	})
}

// substitutedConnected: the substituted map is connected. μ connects each new window inside V';
// every edge of σ carries the property P of edgeShadow, which the kept root r has, so every
// vertex of V has it, as σ connects V; and a vertex of V' is kept, or lies in the new window of a
// window with a vertex, the end of its first stub.
func substitutedConnected(ctx *Script, shadow *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V V':set(num). " +
			"∀σ μ:(prod(num, num) → prod(num, num)). " +
			"∀q:(num → num). " +
			"∀J:set(num). " +
			"∀k:(num → num). " +
			"∀c c':(num → num → prod(num, num)). " +
			"∀r:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"graph_connected(V, port_simple(σ))",
			"port_map_on(V', μ)",
			"r ∈ «kept»",
			"∀v:num. q(v) ∉ J ⇒ (v ∈ V' ⇔ v ∈ V)",
			"∀j:num. j ∈ J ⇒ port_boundary(k(j), c(j)) = «cut»(j)",
			"∀j:num. j ∈ J ⇒ 0 < k(j) ∧ graph_connected(«new window»(j), port_simple(μ))",
			"∀j i:num. j ∈ J ∧ i < k(j) ⇒ c'(j, i) ∈ port_darts(«new window»(j))",
			"∀d:prod(num, num). d ∈ port_darts(«kept») ∧ σ(d) ∈ port_darts(«kept») ⇒ μ(d) = σ(d)",
			"∀j i:num. j ∈ J ∧ i < k(j) ∧ σ(c(j, i)) ∈ port_darts(«kept») ⇒ μ(c'(j, i)) = σ(c(j, i))",
			"∀j l i m:num. j ∈ J ∧ l ∈ J ∧ i < k(j) ∧ m < k(l) ∧ σ(c(j, i)) = c(l, m) ⇒ μ(c'(j, i)) = c'(l, m)",
		},
		Conclusion: "graph_connected(V', port_simple(μ))",
	}, func(
		a *Argument,
		V, Vp *Expr[Set[Nat]],
		σ, μ *Arrow[dart, dart],
		q *Arrow[Nat, Nat],
		J *Expr[Set[Nat]],
		k *Arrow[Nat, Nat],
		c, cp *Arrow2[Nat, Nat, dart],
		r *Expr[Nat],
		mapped, connected, newMapped, rKept, keptSame, cuts, newConnected, newStubs, keptWires, keptStubs,
		windowStubs Fact,
	) {
		walks := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(μ)")
		windowReach := a.Have(
			"μ connects each new window inside V'",
			Statement{
				Binders:    "∀j u w:num.",
				Hypotheses: []string{"j ∈ J", "u ∈ «new window»(j)", "w ∈ «new window»(j)"},
				Conclusion: "graph_reachable(V', port_simple(μ), u, w)",
			},
			Derive(func(a *Argument) {
				j, u, w := a.FixAs[Nat]("j"), a.FixAs[Nat]("u"), a.FixAs[Nat]("w")
				inside := a.Assume()
				window := a.TermAs[Set[Nat]]("«new window»(j)")
				local := a.Have(
					"u reaches w inside the new window",
					"graph_reachable(«new window»(j), port_simple(μ), u, w)",
					By(newConnected.At(j), inside, simple_graph.ConnectedDef.At(window, walks)))
				a.Show(
					"and a walk inside the window is a walk of V'",
					BySets(
						local,
						simple_graph.ReachableDef.At(window, walks, u, w),
						simple_graph.ReachableDef.At(Vp, walks, u, w),
						closure.ReflexiveTransitiveClosureMonotone.At(
							a.TermAs[Fun2[Nat, Nat, Bool]]("relation_on(«new window»(j), port_simple(μ))"),
							a.TermAs[Fun2[Nat, Nat, Bool]]("relation_on(V', port_simple(μ))"),
							u,
							w),
						equivalence.RelationOnDef))
			}))
		step := a.Have(
			"each edge of σ carries the property from its first end to its second",
			Statement{
				Binders: "∀x y:num.",
				Hypotheses: []string{
					"x ∈ V",
					"y ∈ V",
					"port_simple(σ, x, y)",
					"x ∈ «kept» ⇒ graph_reachable(V', port_simple(μ), r, x)",
					"x ∈ V ∧ q(x) ∈ J ⇒ ∀w:num. w ∈ «new window»(q(x)) ⇒ graph_reachable(V', port_simple(μ), r, w)",
				},
				Conclusion: "(y ∈ «kept» ⇒ graph_reachable(V', port_simple(μ), r, y)) ∧ " +
					"(y ∈ V ∧ q(y) ∈ J ⇒ ∀w:num. w ∈ «new window»(q(y)) ⇒ graph_reachable(V', port_simple(μ), r, w))",
			},
			Derive(func(a *Argument) {
				x, y := a.FixAs[Nat]("x"), a.FixAs[Nat]("y")
				given := a.Assume()
				a.Show(
					"the edge carries the property from x to y",
					By(
						At(shadow, V, Vp, σ, μ, q, J, k, c, cp, r, x, y),
						mapped,
						newMapped,
						keptSame,
						cuts,
						newStubs,
						windowReach,
						keptWires,
						keptStubs,
						windowStubs,
						given))
			}))
		property := a.TermAs[Fun[Nat, Bool]](
			"λz:num. " +
				"    (z ∈ «kept» ⇒ graph_reachable(V', port_simple(μ), r, z)) ∧ " +
				"    (z ∈ V ∧ q(z) ∈ J ⇒ " +
				"        ∀w:num. w ∈ «new window»(q(z)) ⇒ graph_reachable(V', port_simple(μ), r, w))")
		everyOld := a.Have(
			"every vertex of V has the property",
			Statement{
				Binders:    "∀z:num.",
				Hypotheses: []string{"z ∈ V"},
				Conclusion: "(z ∈ «kept» ⇒ graph_reachable(V', port_simple(μ), r, z)) ∧ " +
					"(z ∈ V ∧ q(z) ∈ J ⇒ ∀w:num. w ∈ «new window»(q(z)) ⇒ graph_reachable(V', port_simple(μ), r, w))",
			},
			Derive(func(a *Argument) {
				z := a.FixAs[Nat]("z")
				zIn := a.Assume()
				walk := a.Have(
					"σ joins r to z, r being a kept vertex of V",
					"r ∈ V ∧ q(r) ∉ J ∧ graph_reachable(V, port_simple(σ), r, z)",
					BySets(
						connected,
						rKept,
						zIn,
						simple_graph.ConnectedDef.At(V, a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)"))))
				atRoot := a.Have(
					"r has the property",
					"(r ∈ «kept» ⇒ graph_reachable(V', port_simple(μ), r, r)) ∧ "+
						"(r ∈ V ∧ q(r) ∈ J ⇒ ∀w:num. w ∈ «new window»(q(r)) ⇒ graph_reachable(V', port_simple(μ), r, w))",
					By(walk, simple_graph.ReachableReflexive.At(Vp, walks, r)))
				a.Show(
					"and the property travels along the walk",
					By(
						step,
						atRoot,
						walk,
						simple_graph.ReachablePreserves.At(
							V,
							a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)"),
							property,
							r,
							z)))
			}))
		everyNew := a.Have(
			"r reaches every vertex of V'",
			"∀u:num. u ∈ V' ⇒ graph_reachable(V', port_simple(μ), r, u)",
			Derive(func(a *Argument) {
				u := a.FixAs[Nat]("u")
				uIn := a.Assume()
				a.Cases(a.Term("q(u) ∈ J"))
				a.When(
					"u lies in a new window",
					func(a *Argument, uInJ Fact) {
						label := a.TermAs[Nat]("q(u)")
						first := a.TermAs[Nat]("fst(c(q(u), 0))")
						oldVertex := a.Have(
							"the old window of u has a vertex, the end of its first stub",
							"fst(c(q(u), 0)) ∈ V ∧ q(fst(c(q(u), 0))) = q(u)",
							BySets(
								cuts.At(label),
								newConnected.At(label),
								uInJ,
								PortBoundaryMember.At(
									k.Apply(label),
									a.TermAs[Fun[Nat, dart]]("c(q(u))"),
									a.TermAs[dart]("c(q(u), 0)")),
								PortDartMember))
						a.Show(
							"whose property gives u",
							BySets(everyOld.At(first), uIn, uInJ, oldVertex))
					})
				a.Otherwise(
					"u is kept",
					func(a *Argument, uOut Fact) {
						a.Show(
							"so it is a vertex of V with the property",
							BySets(uOut, keptSame.At(u), everyOld.At(u), uIn))
					})
			}))
		symmetric := a.Have(
			"μ's graph is symmetric, and r is a vertex of V'",
			"symmetric_on(V', port_simple(μ)) ∧ r ∈ V'",
			BySets(keptSame.At(r), newMapped, rKept, PortSimpleSymmetric.At(Vp, μ)))
		a.Show(
			"so μ connects V', every vertex being reached from r",
			By(everyNew, symmetric, At(simple_graph.ConnectedFromRoot, Vp, walks, r)))
	})
}

// pastedFlow: the lifts F(j), pasted into a flow x of μ off the windows, give a flow of σ. On a
// kept wire x is opposite, μ being σ there; on a wire inside a window F(j) is; and at a stub
// c(j, m) the pasted value F(j, c(j, m)) = x(c'(j, m)) is opposite to x at the mate of c'(j, m)
// under μ, which is the new name of σ(c(j, m)), where the pasted flow reads x or the lift of the
// other window. Each vertex balances, by x where it is kept and by F(j) in window j.
func pastedFlow(ctx *Script, wiring, ofCut *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V V':set(num). " +
			"∀σ μ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀q:(num → num). " +
			"∀J:set(num). " +
			"∀k:(num → num). " +
			"∀c c':(num → num → prod(num, num)). " +
			"∀x:(prod(num, num) → real). " +
			"∀F:(num → prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"∀v:num. q(v) ∉ J ⇒ (v ∈ V' ⇔ v ∈ V)",
			"∀j:num. j ∈ J ⇒ port_boundary(k(j), c(j)) = «cut»(j)",
			"∀j i:num. j ∈ J ∧ i < k(j) ⇒ c'(j, i) ∈ port_darts(V') ∧ c'(j, i) ∉ port_boundary(n, b)",
			"∀d:prod(num, num). d ∈ port_darts(«kept») ∧ σ(d) ∈ port_darts(«kept») ⇒ μ(d) = σ(d)",
			"∀j i:num. j ∈ J ∧ i < k(j) ∧ σ(c(j, i)) ∈ port_darts(«kept») ⇒ μ(c'(j, i)) = σ(c(j, i))",
			"∀j l i m:num. j ∈ J ∧ l ∈ J ∧ i < k(j) ∧ m < k(l) ∧ σ(c(j, i)) = c(l, m) ⇒ μ(c'(j, i)) = c'(l, m)",
			"port_flow(V', μ, port_boundary(n, b), x)",
			"∀j:num. " +
				"    j ∈ J ⇒ " +
				"    port_flow(«old window»(j), port_internal(«old window»(j), σ), «cut»(j), F(j)) ∧ " +
				"    (∀i:num. i < k(j) ⇒ F(j, c(j, i)) = x(c'(j, i)))",
		},
		Conclusion: "port_flow(V, σ, port_boundary(n, b), «paste»(x, F))",
	}, func(
		a *Argument,
		V, Vp *Expr[Set[Nat]],
		σ, μ *Arrow[dart, dart],
		n *Expr[Nat],
		b *Arrow[Nat, dart],
		q *Arrow[Nat, Nat],
		J *Expr[Set[Nat]],
		k *Arrow[Nat, Nat],
		c, cp *Arrow2[Nat, Nat, dart],
		x *Arrow[dart, Real],
		F *Arrow2[Nat, dart, Real],
		mapped, keptSame, cuts, newStubs, keptWires, keptStubs, windowStubs, flow, lifts Fact,
	) {
		boundary := a.TermAs[dartSet]("port_boundary(n, b)")
		opposes := a.Have(
			"x is opposite across every wire of μ off the terminals",
			"∀e:prod(num, num). e ∈ port_darts(V') ∧ e ∉ port_boundary(n, b) ⇒ x(e) = -x(μ(e))",
			By(flow, PortFlowDef))
		stubs := a.Have(
			"the pasted flow is opposite across the wire at every old stub",
			"∀j m:num. j ∈ J ∧ m < k(j) ⇒ «paste»(x, F, c(j, m)) = -«paste»(x, F, σ(c(j, m)))",
			Derive(func(a *Argument) {
				j, m := a.FixAs[Nat]("j"), a.FixAs[Nat]("m")
				at := a.Assume()
				newStub := cp.Apply(j, m)
				here := a.Have(
					"c(j, m) lies in window j, where the pasted flow is F(j), which reads x(c'(j, m)) there",
					"q(fst(c(j, m))) = j ∧ «paste»(x, F, c(j, m)) = x(c'(j, m))",
					BySets(
						cuts.At(j),
						lifts.At(j),
						at,
						PortBoundaryMember.At(k.Apply(j), a.TermAs[Fun[Nat, dart]]("c(j)"), c.Apply(j, m)),
						PortDartMember))
				wire := a.Have(
					"μ joins c'(j, m) to the new name of σ(c(j, m))",
					"σ(c(j, m)) ∈ port_darts(«kept») ∧ μ(c'(j, m)) = σ(c(j, m)) ∨ "+
						"(∃l i:num. l ∈ J ∧ i < k(l) ∧ σ(c(j, m)) = c(l, i) ∧ μ(c'(j, m)) = c'(l, i))",
					By(At(wiring, V, Vp, σ, μ, q, J, k, c, cp, j, m), mapped, cuts, keptStubs, windowStubs, at))
				a.Show(
					"x is opposite across that new wire",
					wire.SplitDisj(
						LeftHolds(
							"σ(c(j, m)) is kept, where the pasted flow is x",
							Given(func(a *Argument, kept Fact) {
								a.Show(
									"x is opposite across the wire from c'(j, m) to σ(c(j, m))",
									BySets(newStubs.At(j, m), opposes.At(newStub), here, at, kept, PortDartMember))
							})),
						RightHolds(
							"σ(c(j, m)) is the stub c(l, i), where the pasted flow reads x(c'(l, i))",
							Given(func(a *Argument, other Fact) {
								l, i, there := a.Unpack2As[Nat, Nat](other, "l", "i")
								far := a.Have(
									"c(l, i) lies in window l, where the lift F(l) reads x(c'(l, i))",
									"«paste»(x, F, c(l, i)) = x(c'(l, i))",
									BySets(
										cuts.At(l),
										lifts.At(l),
										there,
										PortBoundaryMember.At(k.Apply(l), a.TermAs[Fun[Nat, dart]]("c(l)"), c.Apply(l, i)),
										PortDartMember))
								a.Show(
									"x is opposite across the wire from c'(j, m) to c'(l, i)",
									By(newStubs.At(j, m), opposes.At(newStub), far, here, at, there))
							}))))
			}))
		opposite := a.Have(
			"the pasted flow is opposite across every wire of σ off the terminals",
			Statement{
				Binders:    "∀d:prod(num, num).",
				Hypotheses: []string{"d ∈ port_darts(V)", "d ∉ port_boundary(n, b)"},
				Conclusion: "«paste»(x, F, d) = -«paste»(x, F, σ(d))",
			},
			Derive(func(a *Argument) {
				d := a.FixAs[dart]("d")
				dIn := a.Assume()
				mate := a.Have(
					"σ(d) is a dart of V paired back with d, both at vertices of V",
					"σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d ∧ fst(d) ∈ V ∧ fst(σ(d)) ∈ V",
					By(mapped, dIn, PortMapOnDef, PortDartMember))
				a.Cases(a.Term("q(fst(d)) ∈ J"))
				a.When(
					"d lies in a window",
					func(a *Argument, dInJ Fact) {
						label := a.TermAs[Nat]("q(fst(d))")
						a.Cases(a.Term("q(fst(σ(d))) = q(fst(d))"))
						a.When(
							"σ(d) lies in the same window: an inner wire, where the lift is opposite",
							func(a *Argument, same Fact) {
								window := a.TermAs[Set[Nat]]("«old window»(q(fst(d)))")
								innerWire := a.Have(
									"d is a dart of its window off its stubs, where σ restricted to the window is σ",
									"d ∈ port_darts(«old window»(q(fst(d)))) ∧ "+
										"d ∉ «cut»(q(fst(d))) ∧ "+
										"port_internal(«old window»(q(fst(d))), σ, d) = σ(d)",
									BySets(same, dIn, mate, PortDartMember, PortInternalDef.At(window, σ, d)))
								a.Show(
									"F(q(fst(d))) is opposite across the inner wire",
									By(
										lifts.At(label),
										same,
										dInJ,
										innerWire,
										PortFlowDef.At(
											window,
											a.TermAs[Fun[dart, dart]]("port_internal(«old window»(q(fst(d))), σ)"),
											a.TermAs[dartSet]("«cut»(q(fst(d)))"),
											a.TermAs[Fun[dart, Real]]("F(q(fst(d)))"))))
							})
						a.Otherwise(
							"σ(d) lies outside the window, so d is a stub of it",
							func(a *Argument, apart Fact) {
								m, position := a.ObtainAs[Nat](
									"d leaves its window, so it is one of its stubs c(q(fst(d)), m)",
									"∃m:num. m < k(q(fst(d))) ∧ c(q(fst(d)), m) = d",
									By(At(ofCut, V, σ, q, J, k, c, d), cuts, dIn, dInJ, apart))
								a.Show(
									"where the pasted flow is opposite",
									By(stubs.At(label, m), dInJ, position))
							})
					})
				a.Otherwise(
					"d is kept",
					func(a *Argument, dOut Fact) {
						a.Cases(a.Term("q(fst(σ(d))) ∈ J"))
						a.When(
							"σ(d) lies in a window, so it is a stub of it",
							func(a *Argument, mateInJ Fact) {
								label := a.TermAs[Nat]("q(fst(σ(d)))")
								m, position := a.ObtainAs[Nat](
									"σ(d) leaves its window for the kept d, so it is one of its stubs c(q(fst(σ(d))), m)",
									"∃m:num. m < k(q(fst(σ(d)))) ∧ c(q(fst(σ(d))), m) = σ(d)",
									By(At(ofCut, V, σ, q, J, k, c, σ.Apply(d)), cuts, dIn, mate, mateInJ, dOut))
								a.Show(
									"where the pasted flow is opposite, read from the other end",
									ByArith(stubs.At(label, m), mateInJ, position, mate))
							})
						a.Otherwise(
							"σ(d) is kept too: a kept wire, where μ is σ and the pasted flow is x",
							func(a *Argument, mateOut Fact) {
								keptWire := a.Have(
									"d is a kept wire, and a dart of V'",
									"d ∈ port_darts(«kept») ∧ σ(d) ∈ port_darts(«kept») ∧ d ∈ port_darts(V')",
									BySets(dOut, mateOut, keptSame.At(a.TermAs[Nat]("fst(d)")), dIn, mate, PortDartMember))
								a.Show(
									"x is opposite across it",
									By(dOut, mateOut, opposes.At(d), keptWires.At(d), dIn, keptWire))
							})
					})
			}))
		ports := a.TermAs[Set[Nat]]("{i:num | i < 4}")
		balanced := a.Have(
			"the pasted flow balances at every vertex of V",
			"∀v:num. v ∈ V ⇒ Σ_{i<4} «paste»(x, F, (v, i)) = &0",
			Derive(func(a *Argument) {
				v := a.FixAs[Nat]("v")
				vIn := a.Assume()
				a.Cases(a.Term("q(v) ∈ J"))
				a.When(
					"v lies in a window, where the pasted flow is the lift",
					func(a *Argument, vInJ Fact) {
						label := a.TermAs[Nat]("q(v)")
						reads := a.Have(
							"at the ports of v the pasted flow is F(q(v))",
							"Σ_{i<4} «paste»(x, F, (v, i)) = Σ_{i<4} F(q(v), (v, i))",
							By(
								vInJ,
								real_sum.CongruenceEverywhere.At(
									ports,
									a.TermAs[Fun[Nat, Real]]("λi:num. «paste»(x, F, (v, i))"),
									a.TermAs[Fun[Nat, Real]]("λi:num. F(q(v), (v, i))")),
								pairs.Fst))
						inWindow := a.Have(
							"v is a vertex of its window",
							"v ∈ «old window»(q(v))",
							BySets(vIn))
						a.Show(
							"which balances at v",
							By(
								lifts.At(label),
								reads,
								inWindow,
								vInJ,
								PortFlowDef.At(
									a.TermAs[Set[Nat]]("«old window»(q(v))"),
									a.TermAs[Fun[dart, dart]]("port_internal(«old window»(q(v)), σ)"),
									a.TermAs[dartSet]("«cut»(q(v))"),
									a.TermAs[Fun[dart, Real]]("F(q(v))"))))
					})
				a.Otherwise(
					"v is kept, where the pasted flow is x",
					func(a *Argument, vOut Fact) {
						reads := a.Have(
							"at the ports of v the pasted flow is x",
							"Σ_{i<4} «paste»(x, F, (v, i)) = Σ_{i<4} x((v, i))",
							By(
								vOut,
								real_sum.CongruenceEverywhere.At(
									ports,
									a.TermAs[Fun[Nat, Real]]("λi:num. «paste»(x, F, (v, i))"),
									a.TermAs[Fun[Nat, Real]]("λi:num. x((v, i))")),
								pairs.Fst))
						a.Show(
							"which balances at v, a vertex of V'",
							By(vOut, keptSame.At(v), reads, vIn, flow, PortFlowDef.At(Vp, μ, boundary, x)))
					})
			}))
		a.Show(
			"so the pasted flow is a flow of σ with the terminals of b",
			By(balanced, opposite, PortFlowDef.At(V, σ, boundary, a.TermAs[Fun[dart, Real]]("«paste»(x, F)"))))
	})
}
