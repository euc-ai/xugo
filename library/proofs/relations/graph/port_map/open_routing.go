package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/relations/closure"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// OpenRouting — a connected port map lists any set of its openings in an
// order along which every zero-sum list of values lifts linearly to a flow
// taking those values at the openings, with the list's area as the flow's
// total: strong induction on the vertices gives a pairing of original pairs
// whose open darts form a disk — a larger patch is cut across a bridge, each
// side has a disk by induction, and the two disk orders, rotated to end at the
// bridge darts, are glued there with the area splitting by PortAreaConcat; the
// openings not selected are rotated last and closed one at a time, and the
// lift adds one routed flow for each elementary zero-sum list.
var OpenRouting = openRoutingThm{family.Add(registry.ProofEntry{
	Name: "OpenRouting",
	Key:  "prop_167fc201fdf11566",
	Reading: "For a connected patch with specified openings, some boundary order " +
		"admits a linear area-preserving lift of every zero-sum boundary assignment.",
	Build: family.Sections(Statement{
		Binders: "∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀n:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"graph_connected(V, port_simple(σ))",
			"C ⊆ port_open(V, σ)",
			"card(C) = n",
		},
		Conclusion: "∃b:(num → prod(num, num)). ∃a:(prod(num, num) → num → real). " +
			"    port_boundary(n, b) = C ∧ " +
			"    (∀x y:(num → real). " +
			"        sum({i:num | i < n}, x) = &0 ∧ sum({i:num | i < n}, y) = &0 ⇒ " +
			"        port_flow(V, σ, C, port_lift(n, a, x)) ∧ " +
			"        (∀i:num. i < n ⇒ port_lift(n, a, x, b(i)) = x(i)) ∧ " +
			"        port_total(V, port_lift(n, a, x), port_lift(n, a, y)) = port_area(n, x, y))",
		Abbrev: Abbrev{
			{Name: "shift x", Text: "λi:num. x(n + i)"},
			{Name: "shift y", Text: "λi:num. y(n + i)"},
			{Name: "original wedge", Text: "λi j:num. x(i) * y(j) - y(i) * x(j)"},
			{Name: "comparison wedge", Text: "λi j:num. p(i) * q(j) - q(i) * p(j)"},
			{Name: "RotateIndex", Text: "λn m i:num. COND(i < m, n + i, i - m)"},
			{Name: "RotateOrder", Text: "λi:num. COND(i < m, b(n + i), b(i - m))"},
			{Name: "ConcatenatedOrder", Text: "λi:num. COND(i < n, b(i), c(i - n))"},
			{Name: "Elementary", Text: "λn i j:num. " +
				"    COND(j = i, real_of_num(1), COND(j = n, -real_of_num(1), real_of_num(0)))"},
			{Name: "JoinPair", Text: "λA B:set(prod(num, num)). " +
				"λf g:(prod(num, num) → prod(num, num)). " +
				"λd e z:prod(num, num). " +
				"    COND(z = d, e, COND(z = e, d, COND(z ∈ A, f(z), COND(z ∈ B, g(z), z))))"},
			{Name: "Extends", Text: "λV:set(num). " +
				"λτ:(prod(num, num) → prod(num, num)). " +
				"λn:num. " +
				"λb:(num → prod(num, num)). " +
				"∀x:(num → real). " +
				"    sum({i:num | i < n}, x) = &0 ⇒ " +
				"    ∃f:(prod(num, num) → real). " +
				"        port_flow(V, τ, port_boundary(n, b), f) ∧ (∀i:num. i < n ⇒ f(b(i)) = x(i))"},
			{Name: "DiskOrder", Text: "λV:set(num). " +
				"λτ:(prod(num, num) → prod(num, num)). " +
				"λn:num. " +
				"λb:(num → prod(num, num)). " +
				"    injective_on({i:num | i < n}, b) ∧ " +
				"    port_boundary(n, b) = port_open(V, τ) ∧ " +
				"    port_disk(V, τ, n, b) ∧ " +
				"    «Extends»(V, τ, n, b)"},
			{Name: "Supported", Text: "λV:set(num). " +
				"λσ τ:(prod(num, num) → prod(num, num)). " +
				"∀d:prod(num, num). " +
				"    d ∈ port_darts(V) ⇒ τ(d) = d ∨ τ(d) = σ(d)"},
			{Name: "SupportedDisk", Text: "λV:set(num). " +
				"λσ:(prod(num, num) → prod(num, num)). " +
				"∃τ:(prod(num, num) → prod(num, num)). " +
				"∃n:num. " +
				"∃b:(num → prod(num, num)). " +
				"    port_map_on(V, τ) ∧ «Supported»(V, σ, τ) ∧ «DiskOrder»(V, τ, n, b)"},
		},
	}, openRoutingSections),
})}

// PortInternalSimple — restricting the pairing to a set U of vertices keeps
// every simple edge between two vertices of U: the port at u that σ pairs with
// a port at v has both darts over U, and the restriction keeps that pair.
var PortInternalSimple = portInternalSimpleThm{family.Add(registry.ProofEntry{
	Name: "PortInternalSimple",
	Key:  "prop_e8a1da55691fbdfc",
	Build: family.Theorem(Statement{
		Binders: "∀V U:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀u v:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)", "U ⊆ V", "u ∈ U", "v ∈ U", "port_simple(σ, u, v)",
		},
		Conclusion: "port_simple(port_internal(U, σ), u, v)",
	}, func(
		a *Argument,
		V, U *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		u, v *Expr[Nat],
		mapped, included, uSide, vSide, adjacent Fact,
	) {
		τ, restricts := a.LetAs[Fun[dart, dart]]("τ", "port_internal(U, σ)")
		link := a.Conjuncts(
			a.Unfolded(adjacent, PortSimpleDef),
			"the endpoints differ",
			"the original pairing reaches v from u")
		i, pointsTo := a.ObtainAs[Nat](
			"choose the port at u paired to a port at v",
			"∃i:num. i < 4 ∧ fst(σ((u, i))) = v",
			By(link[1], PortStepDef.At(σ, u, v)))
		e := a.TermAs[dart]("σ((u, i))")
		four := a.TermAs[Set[Nat]]("{j:num | j < 4}")
		inV := a.Have(
			"the origin of the edge is a dart of the carrier",
			"(u, i) ∈ port_darts(V)",
			BySets(uSide, included, pointsTo, PortDartsDef.At(V), set_product.InCross.At(V, four, u, i)))
		bounds := a.Have(
			"the opposite dart lies in the original carrier",
			"σ((u, i)) ∈ port_darts(V)",
			By(mapped, inV, PortMapOnDef.At(V, σ)))
		inU := a.Have(
			"the origin dart is over U",
			"(u, i) ∈ port_darts(U)",
			BySets(uSide, pointsTo, PortDartsDef.At(U), set_product.InCross.At(U, four, u, i)))
		opposite := a.Have(
			"the opposite dart is at a vertex of U",
			"σ((u, i)) ∈ port_darts(U)",
			BySets(
				bounds,
				pointsTo,
				vSide,
				PortDartsDef.At(V),
				PortDartsDef.At(U),
				set_product.InCrossProjections.At(V, four, e),
				set_product.InCrossProjections.At(U, four, e)))
		still := a.Have(
			"restriction does not change that port pair",
			"τ((u, i)) = σ((u, i))",
			By(Normalized, restricts, inU, opposite, PortInternalDef.At(U, σ, a.TermAs[dart]("(u, i)"))))
		step := a.Have(
			"the same port witnesses the adjacency after restriction",
			"port_step(τ, u, v)",
			By(pointsTo, still, PortStepDef.At(τ, u, v)))
		a.Show(
			"the retained edge still joins distinct vertices",
			By(link[0], step, PortSimpleDef.At(τ, u, v)))
	}),
})}

// PortInternalConnected — a set U of vertices that is connected in the simple
// graph of σ stays connected under the pairing restricted to U: every edge
// between two vertices of U is kept (PortInternalSimple), so every walk inside
// U is a walk of the restricted graph.
var PortInternalConnected = portInternalConnectedThm{family.Add(registry.ProofEntry{
	Name: "PortInternalConnected",
	Key:  "prop_a19bff718b016514",
	Build: family.Theorem(Statement{
		Binders:    "∀V U:set(num). ∀σ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{"port_map_on(V, σ)", "U ⊆ V", "graph_connected(U, port_simple(σ))"},
		Conclusion: "graph_connected(U, port_simple(port_internal(U, σ)))",
	}, func(
		a *Argument,
		V, U *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		mapped, included, connected Fact,
	) {
		_, restricts := a.LetAs[Fun[dart, dart]]("τ", "port_internal(U, σ)")
		prior := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")
		next := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(τ)")
		from := a.TermAs[Fun2[Nat, Nat, Bool]]("relation_on(U, port_simple(σ))")
		to := a.TermAs[Fun2[Nat, Nat, Bool]]("relation_on(U, port_simple(τ))")
		edges := a.Have(
			"restricting the pairing retains each original edge lying entirely in U",
			"∀u v:num. relation_on(U, port_simple(σ), u, v) ⇒ relation_on(U, port_simple(τ), u, v)",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				v := b.FixAs[Nat]("v")
				edge := b.Assume()
				b.Show(
					"an edge between two vertices of U is kept",
					By(
						Normalized,
						edge,
						mapped,
						included,
						restricts,
						At(PortInternalSimple, V, U, σ, u, v),
						equivalence.RelationOnDef.At(U, prior, u, v),
						equivalence.RelationOnDef.At(U, next, u, v)))
			}))
		all := a.Have(
			"every old walk in U is still a walk of the restricted pairing",
			"∀u v:num. u ∈ U ∧ v ∈ U ⇒ graph_reachable(U, port_simple(τ), u, v)",
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				v := b.FixAs[Nat]("v")
				vertices := b.Assume()
				walk := b.Have(
					"the two vertices are joined by a walk of the original relation on U",
					"reflexive_transitive_closure(relation_on(U, port_simple(σ)), u, v)",
					By(
						connected,
						vertices,
						simple_graph.ConnectedDef.At(U, prior),
						simple_graph.ReachableDef.At(U, prior, u, v)))
				b.Show(
					"the closure of the retained edges contains the original walk",
					By(
						edges,
						walk,
						closure.ReflexiveTransitiveClosureMonotone.At(from, to, u, v),
						simple_graph.ReachableDef.At(U, next, u, v)))
			}))
		a.Show(
			"the restricted patch is connected",
			By(all, simple_graph.ConnectedDef.At(U, next)))
	}),
})}

func openRoutingSections(ctx *Script, headline string) *GoalStackNode {
	area := routingAreaSections(ctx)
	empty := routingEmpty(ctx)
	split := routingConnectedSplit(ctx)
	bridge := routingBridgeDarts(ctx)
	dartPartition := routingDartPartition(ctx)
	joinInvolutions := routingJoinInvolutions(ctx)
	joinPairings := routingJoinPairings(ctx, dartPartition, joinInvolutions)
	partitionTotal := routingTotalPartition(ctx)
	localFlow := routingLocalFlow(ctx)
	glueFlows := routingGlueFlows(ctx, dartPartition, localFlow)
	transfer := routingTransferFlow(ctx)
	balanceBlocks := routingBalancedBlocks(ctx)
	glueDisk := routingGlueDisk(ctx, area, partitionTotal)
	dropBoundary := routingDropBoundary(ctx)
	concatenate := routingConcatenate(ctx)
	glueReady := routingGlueReady(
		ctx, dartPartition, dropBoundary, concatenate, glueFlows, glueDisk, balanceBlocks)
	rotateIndex := routingRotateIndex(ctx)
	rotateBijection := routingRotateBijection(ctx, rotateIndex)
	rotateBoundary := routingRotateBoundary(ctx, rotateIndex, rotateBijection)
	swapSum := routingSwapSum(ctx)
	swapArea := routingSwapArea(ctx, swapSum, area.balancedSplit, area.areaCongruence)
	rotateDisk := routingRotateDisk(ctx, swapArea)
	rotateExtension := routingRotateExtension(ctx, rotateIndex, swapSum)
	moveLast := routingMoveLast(ctx, rotateBoundary, rotateDisk, rotateExtension)
	singleton := routingSingleton(ctx)
	joinDisks := routingJoinDisks(ctx, dartPartition, joinPairings, moveLast, glueReady)
	supported := routingConnectedDisk(ctx, split, bridge, singleton, joinDisks)
	fixedOpening := routingFixedOpening(ctx)
	dropOpening := routingDropOpening(
		ctx, dropBoundary, fixedOpening, area.dropBalancingEntry)
	selectOpenings := routingSelectOpenings(ctx, moveLast, dropOpening)
	elementaryBalance := routingElementaryBalance(ctx)
	linearFlow := routingLinearFlow(ctx)
	linearExtension := routingLinearExtension(ctx, elementaryBalance, linearFlow)
	return routingConclusion(
		ctx, headline, empty, supported, selectOpenings, linearExtension, transfer, area.areaCongruence)
}

func routingConclusion(
	ctx *Script, headline string,
	emptyRouting, connectedDisk, selectOpenings, linearLift, originalFlow, areaCongruence *GoalStackNode,
) *GoalStackNode {
	return ctx.Theorem(headline, func(
		a *Argument,
		V *Expr[Set[Nat]], σ *Arrow[dart, dart], C *Expr[Set[dart]], n *Expr[Nat],
		portMap, connected, openings, count Fact,
	) {
		a.Cases(a.TermAs[Bool]("C = ∅"))
		a.When(
			"An empty opening set is routed by the zero lift",
			func(b *Argument, empty Fact) {
				b.Do(Derive(func(c *Argument) {
					zero := c.Have(
						"The empty set has no positions",
						"n = 0",
						By(count, empty, cardinality.CardClauses.Inst[dart]()))
					order, coefficients, routed := c.Obtain2As[Fun[Nat, dart], Fun2[dart, Nat, Real]](
						"Use the zero lift and the empty order",
						"∃order:(num → prod(num, num)). ∃coefficients:(prod(num, num) → num → real). "+
							"    port_boundary(0, order) = ∅ ∧ "+
							"    (∀x y:(num → real). "+
							"        port_flow(V, σ, ∅, port_lift(0, coefficients, x)) ∧ "+
							"        port_total(V, port_lift(0, coefficients, x), port_lift(0, coefficients, y)) = "+
							"        port_area(0, x, y))",
						By(At(emptyRouting, V, σ)))
					c.Take(order)
					c.Take(coefficients)
					c.Do(By(Normalized, routed, zero, empty, nat_order.LessThanZeroClause))
				}))
			})
		a.Otherwise(
			"Route the selected openings in the order of a disk",
			func(b *Argument, nonempty Fact) {
				vertices := b.Have(
					"A selected opening is a dart of the patch, so the patch has a vertex",
					"V ≠ ∅",
					BySets(
						nonempty,
						openings,
						PortOpenDef.At(V, σ),
						PortDartsDef.At(V),
						set_product.CrossEmptyIff.At(V, b.TermAs[Set[Nat]]("{i:num | i < 4}"))))
				τ, fullLength, fullOrder, disk := b.Obtain3As[Fun[dart, dart], Nat, Fun[Nat, dart]](
					"Choose an original-pair submap whose complete disk boundary extends every balanced assignment",
					"∃τ:(prod(num, num) → prod(num, num)). ∃L:num. ∃full:(num → prod(num, num)). "+
						"    port_map_on(V, τ) ∧ "+
						"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ τ(d) = d ∨ τ(d) = σ(d)) ∧ "+
						"    injective_on({i:num | i < L}, full) ∧ "+
						"    port_boundary(L, full) = port_open(V, τ) ∧ "+
						"    port_disk(V, τ, L, full) ∧ "+
						"    (∀x:(num → real). "+
						"        sum({i:num | i < L}, x) = &0 ⇒ "+
						"        ∃f:(prod(num, num) → real). "+
						"            port_flow(V, τ, port_boundary(L, full), f) ∧ (∀i:num. i < L ⇒ f(full(i)) = x(i)))",
					By(vertices, portMap, connected, At(connectedDisk, V, σ)))
				diskFacts := b.Conjuncts(
					disk,
					"the supported pairing is a port map",
					"it uses only original pairs",
					"the full order lists distinct darts",
					"it lists all fixed darts",
					"its area agrees with the patch",
					"every balanced assignment has an extension")
				kept := b.Have(
					"The supported pairing also fixes each originally selected opening",
					"C ⊆ port_open(V, τ)",
					Derive(func(c *Argument) {
						pointwise := c.Have(
							"Every selected dart lies at a fixed port of the subpairing",
							"∀d:prod(num, num). d ∈ C ⇒ d ∈ port_open(V, τ)",
							Derive(func(d *Argument) {
								z := d.FixAs[dart]("z")
								selected := d.Assume()
								originallyFixed := d.Have(
									"The original pairing fixes this dart",
									"z ∈ port_darts(V) ∧ σ(z) = z",
									BySets(selected, openings, PortOpenDef.At(V, σ)))
								preserved := d.Have(
									"The supported pairing keeps this fixed dart fixed",
									"τ(z) = z",
									By(Normalized, originallyFixed, diskFacts[1].At(z)))
								d.Show(
									"so it is an open dart of the supported pairing",
									BySets(originallyFixed, preserved, PortOpenDef.At(V, τ)))
							}))
						c.Do(BySets(pointwise))
					}))
				length, order, selected := b.Obtain2As[Nat, Fun[Nat, dart]](
					"Discard the unused fixed darts while preserving the area identity and extension property",
					"∃k:num. ∃order:(num → prod(num, num)). "+
						"    port_boundary(k, order) = C ∧ "+
						"    injective_on({i:num | i < k}, order) ∧ "+
						"    port_disk(V, τ, k, order) ∧ "+
						"    (∀x:(num → real). "+
						"        sum({i:num | i < k}, x) = &0 ⇒ "+
						"        ∃f:(prod(num, num) → real). "+
						"            port_flow(V, τ, port_boundary(k, order), f) ∧ (∀i:num. i < k ⇒ f(order(i)) = x(i)))",
					Derive(func(c *Argument) {
						contains := c.Have(
							"The full boundary contains every selected dart and consists of fixed darts",
							"C ⊆ port_boundary(L, full) ∧ port_boundary(L, full) ⊆ port_open(V, τ)",
							BySets(kept, diskFacts[3]))
						c.Do(By(contains, disk, At(selectOpenings, V, τ, C, fullLength, fullOrder)))
					}))
				selectedFacts := b.Conjuncts(
					selected,
					"the shortened order enumerates the specified subset",
					"the enumeration separates indices",
					"its area still agrees with the patch",
					"it extends every balanced assignment")
				positions := b.TermAs[Set[Nat]]("{i:num | i < k}")
				positionCount := b.Have(
					"The shortened list has k positions",
					"finite({i:num | i < k}) ∧ card({i:num | i < k}) = k",
					By(num_segment.HasSizeBelowStrict.At(length), cardinality.HasSizeDef.At(positions, length)))
				image := b.Have(
					"The opening set is the image of those positions",
					"C = image(order, {i:num | i < k})",
					By(selectedFacts[0], PortBoundaryDef.At(length, order)))
				finiteCount := b.Have(
					"The injective order counts the selected openings",
					"finite(C) ∧ card(C) = k",
					By(
						selectedFacts[1],
						positionCount,
						image,
						finite_set.FiniteImage.At(order, positions),
						cardinality.CardImageInj.At(order, positions)))
				nonzero := b.Have(
					"The prescribed length equals the shortened length and is positive",
					"n = k ∧ n ≠ 0",
					By(Normalized, finiteCount, count, nonempty, cardinality.CardEqZero.At(C)))
				last, lastDef := b.LetAs[Nat]("last", "n - 1")
				lengthEq := b.Have(
					"One more than the last position is the boundary length",
					"n = suc(last)",
					ByArith(nonzero, lastDef))
				routes := b.Have(
					"Every balanced assignment on the successor length extends along the selected order",
					Statement{
						Binders: "∀x:(num → real).",
						Hypotheses: []string{
							"sum({i:num | i < suc(last)}, x) = &0",
						},
						Conclusion: "∃f:(prod(num, num) → real). " +
							"    port_flow(V, τ, port_boundary(suc(last), order), f) ∧ " +
							"    (∀i:num. i < suc(last) ⇒ f(order(i)) = x(i))",
					},
					By(Normalized, selectedFacts[3], nonzero, lengthEq))
				coefficients, lifting := b.ObtainAs[Fun2[dart, Nat, Real]](
					"Select one linear combination of elementary routes for all balanced assignments",
					"∃coefficients:(prod(num, num) → num → real). ∀x:(num → real). "+
						"    sum({i:num | i < suc(last)}, x) = &0 ⇒ "+
						"    port_flow(V, τ, port_boundary(suc(last), order), port_lift(suc(last), coefficients, x)) ∧ "+
						"    (∀i:num. i < suc(last) ⇒ port_lift(suc(last), coefficients, x, order(i)) = x(i))",
					By(routes, At(linearLift, V, τ, last, order)))
				b.Take(order)
				b.Take(coefficients)
				b.Do(SplitConj(
					Case(
						"The order enumerates precisely the specified openings",
						By(Normalized, nonzero, selectedFacts[0])),
					Case(
						"The lift solves the original flow equations and preserves area",
						Derive(func(c *Argument) {
							x := c.FixAs[Fun[Nat, Real]]("x")
							y := c.FixAs[Fun[Nat, Real]]("y")
							balanced := c.Assume()
							xLift := c.TermAs[Fun[dart, Real]]("port_lift(n, coefficients, x)")
							xValues := c.TermAs[Fun[Nat, Real]]("λi:num. port_lift(n, coefficients, x, order(i))")
							yValues := c.TermAs[Fun[Nat, Real]]("λi:num. port_lift(n, coefficients, y, order(i))")
							xRouted := c.Have(
								"The first lift is a flow with the prescribed values",
								"port_flow(V, τ, port_boundary(n, order), port_lift(n, coefficients, x)) ∧ "+
									"(∀i:num. i < n ⇒ port_lift(n, coefficients, x, order(i)) = x(i))",
								By(Normalized, balanced, lengthEq, lifting.At(x)))
							yRouted := c.Have(
								"The second lift is a flow with the prescribed values",
								"port_flow(V, τ, port_boundary(n, order), port_lift(n, coefficients, y)) ∧ "+
									"(∀i:num. i < n ⇒ port_lift(n, coefficients, y, order(i)) = y(i))",
								By(Normalized, balanced, lengthEq, lifting.At(y)))
							area := c.Have(
								"The disk identity reads the area from the two interpolated boundary lists",
								"port_total(V, port_lift(n, coefficients, x), port_lift(n, coefficients, y)) = "+
									"port_area(n, "+
									"    λi:num. port_lift(n, coefficients, x, order(i)), "+
									"    λi:num. port_lift(n, coefficients, y, order(i)))",
								By(selectedFacts[2], nonzero, xRouted, yRouted, PortDiskDef.At(V, τ, n, order)))
							prescribed := c.Have(
								"The two lifted lists agree with the two given lists in range",
								Statement{
									Binders: "∀i:num.",
									Hypotheses: []string{
										"i < n",
									},
									Conclusion: "port_lift(n, coefficients, x, order(i)) = x(i) ∧ " +
										"port_lift(n, coefficients, y, order(i)) = y(i)",
								},
								By(xRouted, yRouted))
							c.Do(SplitConjAll(
								Case(
									"The first lift obeys the pairing of the original patch",
									Derive(func(d *Argument) {
										supportedFlow := d.Have(
											"Replacing the boundary image by the selected set gives a flow on the supported pairing",
											"port_flow(V, τ, C, port_lift(n, coefficients, x))",
											By(xRouted, selectedFacts[0], nonzero))
										d.Show(
											"The two pairings agree on every retained closed pair, "+
												"so the flow of the supported pairing is a flow of σ",
											By(
												portMap,
												diskFacts[0],
												openings,
												diskFacts[1],
												supportedFlow,
												At(originalFlow, V, σ, τ, C, xLift)))
									})),
								Case(
									"Every selected opening has its prescribed value",
									By(xRouted)),
								Case(
									"The boundary values give exactly the area of the prescribed pair of assignments",
									By(area, prescribed, At(areaCongruence, n, xValues, yValues, x, y))),
							))
						})),
				))
			})
	})
}

func routingEmpty(ctx *Script) *GoalStackNode {
	return ctx.Lemma(
		"∀V:set(num). "+
			"∀σ:(prod(num, num) → prod(num, num)). "+
			"∃b:(num → prod(num, num)). "+
			"∃a:(prod(num, num) → num → real). "+
			"    port_boundary(0, b) = ∅ ∧ "+
			"    (∀x y:(num → real). "+
			"        port_flow(V, σ, ∅, port_lift(0, a, x)) ∧ "+
			"        port_total(V, port_lift(0, a, x), port_lift(0, a, y)) = port_area(0, x, y))",
		func(a *Argument, V *Expr[Set[Nat]], σ *Arrow[dart, dart]) {
			order := a.TermAs[Fun[Nat, dart]]("λi:num. (0, 0)")
			coefficients := a.TermAs[Fun2[dart, Nat, Real]]("λd:prod(num, num). λi:num. real_of_num(0)")
			a.Take(order)
			a.Take(coefficients)
			a.Do(SplitConj(
				Case(
					"An order of length zero has empty image",
					Simp(
						Fwd(PortBoundaryDef),
						Fwd(num_segment.BelowStrictClauses),
						Fwd(set_image.ImageClauses.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[dart]()))),
					Basic()),
				Case(
					"The zero lift obeys the flow laws and has zero area",
					Derive(func(b *Argument) {
						b.FixAs[Fun[Nat, Real]]("x")
						b.FixAs[Fun[Nat, Real]]("y")
						b.Do(SplitConj(
							Case(
								"A lift of length zero is the zero flow",
								Simp(
									Fwd(PortFlowDef),
									Fwd(PortLiftDef),
									Fwd(real_sum.BelowClauses),
									Fwd(real_ring.NegZero),
									Fwd(real_sum.Zero.Inst[Nat]())),
								Basic()),
							Case(
								"Both sides of the area identity vanish",
								Simp(
									Fwd(PortTotalDef),
									Fwd(PortAreaDef),
									Fwd(PortLiftDef),
									Fwd(real_sum.BelowClauses),
									Fwd(real_ring.SubRefl),
									Fwd(real_sum.Zero.Inst[Nat]())),
								Basic()),
						))
					})),
			))
		})
}

func routingSingleton(ctx *Script) *GoalStackNode {
	return ctx.Lemma(
		"∀v:num. "+
			"    port_map_on({v}, λd:prod(num, num). d) ∧ "+
			"    injective_on({i:num | i < 4}, λi:num. (v, i)) ∧ "+
			"    port_boundary(4, λi:num. (v, i)) = port_open({v}, λd:prod(num, num). d) ∧ "+
			"    port_disk({v}, λd:prod(num, num). d, 4, λi:num. (v, i)) ∧ "+
			"    «Extends»({v}, λd:prod(num, num). d, 4, λi:num. (v, i))",
		func(a *Argument, v *Expr[Nat]) {
			full := a.Have(
				"The port-number order enumerates all darts at the singleton vertex",
				"port_boundary(4, λi:num. (v, i)) = port_darts({v})",
				Simp(Fwd(PortBoundaryDef), Fwd(PortDartsDef), Fwd(set_product.SetCrossDef)),
				BySets())
			a.Do(SplitConjAll(
				Case(
					"The identity pairing gives a map of the finite singleton",
					Simp(Fwd(PortMapOnDef)),
					By(finite_set.FiniteSing.At(v))),
				Case(
					"Different port numbers give different darts",
					Simp(Fwd(functions.InjectiveOnDef)),
					BySets(pairs.PairEq.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()))),
				Case(
					"Each dart is fixed and so appears in the open boundary",
					Simp(Fwd(PortOpenDef)),
					BySets(full)),
				Case(
					"The patch area is the area of its only vertex",
					Derive(func(c *Argument) {
						c.Do(Simp(Fwd(PortDiskDef)))
						c.FixAs[Fun[dart, Real]]("x")
						c.FixAs[Fun[dart, Real]]("y")
						c.Assume()
						c.Do(Simp(
							Fwd(PortTotalDef),
							Fwd(real_sum.Clauses),
							Fwd(finite_set.FiniteRules),
							Fwd(real_ring.AddRightId)), BySets())
					})),
				Case(
					"Every balanced list gives a flow by reading the port number",
					Derive(func(c *Argument) {
						c.FixAs[Fun[Nat, Real]]("x")
						balance := c.Assume()
						c.Take(c.TermAs[Fun[dart, Real]]("λd:prod(num, num). x(snd(d))"))
						c.Do(SplitConj(
							Case(
								"There are no closed pairs and the one vertex balances",
								Simp(Fwd(PortFlowDef), Fwd(pairs.Snd)),
								BySets(full, balance)),
							Case(
								"The second coordinate is the port number",
								Simp(Fwd(pairs.Snd)),
								Basic()),
						))
					})),
			))
		})
}

func routingConnectedSplit(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀V:set(num). ∀R:(num → num → bool).",
		Hypotheses: []string{"finite(V)", "simple_graph_on(V, R)", "graph_connected(V, R)", "1 < card(V)"},
		Conclusion: "∃U W:set(num). ∃u v:num. " +
			"    U ⊊ V ∧ " +
			"    W ⊊ V ∧ " +
			"    U ∪ W = V ∧ " +
			"    disjoint(U, W) ∧ " +
			"    u ∈ U ∧ " +
			"    v ∈ W ∧ " +
			"    R(u, v) ∧ " +
			"    graph_connected(U, R) ∧ " +
			"    graph_connected(W, R)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		R *Arrow2[Nat, Nat, Bool],
		finite, simple, connected, multiple Fact,
	) {
		T, forest := a.ObtainAs[Fun2[Nat, Nat, Bool]](
			"Choose a spanning forest preserving every walk in the original graph",
			"∃T:(num → num → bool). "+
				"    simple_graph_on(V, T) ∧ "+
				"    graph_edges(V, T) ⊆ graph_edges(V, R) ∧ "+
				"    (∀a b:num. a ∈ V ∧ b ∈ V ⇒ (graph_reachable(V, R, a, b) ⇔ graph_reachable(V, T, a, b))) ∧ "+
				"    (∀a b:num. a ∈ V ∧ b ∈ V ∧ T(a, b) ⇒ ¬graph_reachable(V, graph_delete_edge(T, {a, b}), a, b))",
			By(finite, simple, simple_graph.SpanningForest.At(V, R)))
		forestFacts := a.Conjuncts(
			forest,
			"the spanning forest is simple",
			"its edges are original edges",
			"it preserves reachability",
			"deleting an edge separates its endpoints")
		forestConnected := a.Have(
			"Reachability in the original graph makes the forest connected",
			"graph_connected(V, T)",
			By(
				forestFacts[2],
				connected,
				simple_graph.ConnectedDef.At(V, R),
				simple_graph.ConnectedDef.At(V, T)))
		u, v, edge := a.Obtain2As[Nat, Nat](
			"Select an edge of the connected forest",
			"∃u v:num. u ∈ V ∧ v ∈ V ∧ T(u, v)",
			Derive(func(b *Argument) {
				b.Cases(b.TermAs[Bool]("graph_edges(V, T) = ∅"))
				b.When(
					"An edgeless connected forest would have only one vertex",
					func(c *Argument, edgeless Fact) {
						nonempty := c.Have(
							"A carrier with more than one vertex is nonempty",
							"V ≠ ∅",
							By(multiple, cardinality.CardClauses.Inst[Nat](), nat_order.LessThanZeroClause))
						w, singleton := c.ObtainAs[Nat](
							"The only vertex would exhaust the carrier",
							"∃w:num. V = {w}",
							By(nonempty, edgeless, forestConnected, simple_graph.ConnectedEdgelessSingleton.At(V, T)))
						c.Show(
							"A singleton has cardinality one",
							ByArith(multiple, singleton, cardinality.CardSing.At(w)))
					})
				b.Otherwise(
					"An edge of the forest has two adjacent endpoints in the carrier",
					func(c *Argument, hasEdges Fact) {
						_, chosen := c.ObtainAs[Set[Nat]](
							"Choose a member of the nonempty edge set",
							"∃edge:set(num). edge ∈ graph_edges(V, T)",
							By(hasEdges, set_basic.MemberNotEmpty.At(c.TermAs[Set[Set[Nat]]]("graph_edges(V, T)"))))
						c.Do(BySets(c.Unfolded(chosen, simple_graph.EdgesDef)))
					})
			}))
		original := a.Have(
			"An edge of the spanning forest joins the same pair in the original graph",
			"∀x y:num. x ∈ V ∧ y ∈ V ∧ T(x, y) ⇒ R(x, y)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("x")
				b.FixAs[Nat]("y")
				adjacent := b.Assume()
				forestPair := b.Have(
					"The pair of endpoints belongs to the forest edge set",
					"{x, y} ∈ graph_edges(V, T)",
					Simp(Fwd(simple_graph.EdgesDef)),
					BySets(adjacent))
				originalPair := b.Have(
					"The original edge set contains the forest edge set",
					"{x, y} ∈ graph_edges(V, R)",
					BySets(forestPair, forestFacts[1]))
				ordered := b.Have(
					"The original edge joins the endpoints in one of their two orders",
					"R(x, y) ∨ R(y, x)",
					BySets(b.Unfolded(originalPair, simple_graph.EdgesDef)))
				b.Show(
					"Symmetry gives the original adjacency in the specified order",
					By(simple_graph.Symmetric.Read(simple), adjacent, ordered, equivalence.SymmetricOnDef.At(V, R)))
			}))
		pair := a.TermAs[Set[Nat]]("{u, v}")
		D, deleted := a.LetAs[Fun2[Nat, Nat, Bool]]("D", "graph_delete_edge(T, {u, v})")
		separated := a.Have(
			"Deleting the chosen edge keeps symmetry and separates its endpoints",
			"symmetric_on(V, D) ∧ ¬graph_reachable(V, D, u, v)",
			By(
				Normalized,
				simple_graph.Symmetric.Read(forestFacts[0]),
				forestFacts[3].At(u, v),
				deleted,
				edge,
				simple_graph.DeleteEdgeSymmetric.At(V, T, pair)))
		U, left := a.LetAs[Set[Nat]]("U", "graph_component(V, D, u)")
		W, right := a.LetAs[Set[Nat]]("W", "graph_component(V, D, v)")
		partition := a.Have(
			"The components on opposite sides of the bridge partition the carrier",
			"U ∪ W = V ∧ U ∩ W = ∅ ∧ u ∈ U ∧ v ∈ W",
			left.Rw(),
			right.Rw(),
			deleted.Rw(),
			By(forestConnected, separated, edge, simple_graph.BridgeComponents.At(V, T, u, v)))
		retained := a.Have(
			"Every surviving forest adjacency is an original adjacency",
			"∀i j:num. i ∈ V ∧ j ∈ V ∧ D(i, j) ⇒ R(i, j)",
			Derive(func(b *Argument) {
				i, j := b.FixAs[Nat]("i"), b.FixAs[Nat]("j")
				survives := b.Assume()
				b.Do(By(
					Normalized,
					original.At(i, j),
					deleted,
					survives,
					simple_graph.DeleteEdgeDef.At(T, pair, i, j)))
			}))
		originalComponents := a.Have(
			"Each side remains connected by original edges and the marked endpoints remain adjacent",
			"graph_connected(U, R) ∧ graph_connected(W, R) ∧ R(u, v)",
			left.Rw(),
			right.Rw(),
			By(
				retained,
				original.At(u, v),
				separated,
				edge,
				simple_graph.ComponentConnected.At(V, D, R, u),
				simple_graph.ComponentConnected.At(V, D, R, v)))
		a.Take(U)
		a.Take(W)
		a.Take(u)
		a.Take(v)
		a.Show(
			"The disjoint sides are proper because each contains a marked endpoint",
			BySets(partition, originalComponents))
	})
}

func routingBridgeDarts(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V U W:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀u v:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)", "U ⊆ V", "W ⊆ V", "disjoint(U, W)", "u ∈ U", "v ∈ W", "port_simple(σ, u, v)",
		},
		Conclusion: "∃d e:prod(num, num). d ∈ port_darts(U) ∧ e ∈ port_darts(W) ∧ σ(d) = e ∧ σ(e) = d",
	}, func(
		a *Argument, V, U, W *Expr[Set[Nat]], σ *Arrow[dart, dart], u, v *Expr[Nat],
		mapped, left, right, disjoint, uLeft, vRight, adjacent Fact,
	) {
		step := a.Have(
			"The projected crossing edge comes from a port step",
			"port_step(σ, u, v)",
			By(adjacent, PortSimpleDef.At(σ, u, v)))
		i, pointsTo := a.ObtainAs[Nat](
			"Choose the port that realizes the crossing edge",
			"∃i:num. i < 4 ∧ fst(σ((u, i))) = v",
			By(step, PortStepDef.At(σ, u, v)))
		d, origin := a.LetAs[dart]("d", "(u, i)")
		e, partner := a.LetAs[dart]("e", "σ(d)")
		four := a.TermAs[Set[Nat]]("{i:num | i < 4}")
		leftDart := a.Have(
			"The port at u is a dart of the left side",
			"d ∈ port_darts(U)",
			BySets(uLeft, origin, pointsTo, PortDartsDef.At(U), set_product.InCross.At(U, four, u, i)))
		inPatch := a.Have(
			"The origin dart belongs to the full patch",
			"d ∈ port_darts(V)",
			BySets(uLeft, left, origin, pointsTo, PortDartsDef.At(V), set_product.InCross.At(V, four, u, i)))
		paired := a.Have(
			"The opposite dart belongs to the patch and pairs back to the origin",
			"e ∈ port_darts(V) ∧ σ(e) = d",
			By(mapped, partner, inPatch, PortMapOnDef.At(V, σ)))
		rightDart := a.Have(
			"The opposite dart is a port at v and therefore belongs to the right side",
			"e ∈ port_darts(W)",
			BySets(
				paired,
				vRight,
				pointsTo,
				origin,
				partner,
				PortDartsDef.At(V),
				PortDartsDef.At(W),
				set_product.InCrossProjections.At(V, four, e),
				set_product.InCrossProjections.At(W, four, e)))
		a.Take(d)
		a.Take(e)
		a.Show(
			"The pair realizes the crossing edge by opposite darts on its two sides",
			By(leftDart, rightDart, partner, paired))
	})
}

func routingJoinInvolutions(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀A B:set(prod(num, num)). " +
			"∀f g:(prod(num, num) → prod(num, num)). " +
			"∀d e:prod(num, num). " +
			"∀μ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{
			"disjoint(A, B)",
			"d ∈ A",
			"e ∈ B",
			"f(d) = d",
			"g(e) = e",
			"∀z:prod(num, num). z ∈ A ⇒ f(z) ∈ A ∧ f(f(z)) = z",
			"∀z:prod(num, num). z ∈ B ⇒ g(z) ∈ B ∧ g(g(z)) = z",
			"μ = (λz:prod(num, num). «JoinPair»(A, B, f, g, d, e, z))",
		},
		Conclusion: "μ(d) = e ∧ " +
			"μ(e) = d ∧ " +
			"(∀z:prod(num, num). z ∈ A ∧ z ≠ d ⇒ μ(z) = f(z)) ∧ " +
			"(∀z:prod(num, num). z ∈ B ∧ z ≠ e ⇒ μ(z) = g(z)) ∧ " +
			"(∀z:prod(num, num). z ∉ A ∪ B ⇒ μ(z) = z) ∧ " +
			"(∀z:prod(num, num). z ∈ A ∪ B ⇒ μ(z) ∈ A ∪ B ∧ μ(μ(z)) = z)",
	}, func(
		a *Argument,
		A, B *Expr[Set[dart]],
		f, g *Arrow[dart, dart],
		d, e *Expr[dart],
		μ *Arrow[dart, dart],
		disjoint, dLeft, eRight, dFixed, eFixed, leftInvolution, rightInvolution, joined Fact,
	) {
		distinct := a.Have(
			"The marked darts lie on distinct sides",
			"d ≠ e",
			BySets(disjoint, dLeft, eRight))
		bridge := a.Have(
			"The marked darts pair to one another",
			"μ(d) = e ∧ μ(e) = d",
			By(joined, distinct))
		leftRule := a.Have(
			"The other darts on the left retain their old pairing",
			"∀z:prod(num, num). z ∈ A ∧ z ≠ d ⇒ μ(z) = f(z)",
			Derive(func(b *Argument) {
				b.FixAs[dart]("z")
				inside := b.Assume()
				other := b.Have(
					"A left dart cannot equal the right mark",
					"z ≠ e",
					BySets(disjoint, inside, eRight))
				b.Do(By(inside, other, joined))
			}))
		rightRule := a.Have(
			"The other darts on the right retain their old pairing",
			"∀z:prod(num, num). z ∈ B ∧ z ≠ e ⇒ μ(z) = g(z)",
			Derive(func(b *Argument) {
				b.FixAs[dart]("z")
				inside := b.Assume()
				other := b.Have(
					"A right dart is outside the left side and differs from its mark",
					"z ∉ A ∧ z ≠ d",
					BySets(disjoint, inside, dLeft))
				b.Do(By(inside, other, joined))
			}))
		laws := a.Have(
			"The named joining map has the two involution laws",
			"(∀z:prod(num, num). z ∉ A ∪ B ⇒ μ(z) = z) ∧ "+
				"(∀z:prod(num, num). z ∈ A ∪ B ⇒ μ(z) ∈ A ∪ B ∧ μ(μ(z)) = z)",
			SplitConj(
				Case(
					"Outside both sides the joining map fixes the dart",
					Derive(func(b *Argument) {
						b.FixAs[dart]("z")
						outside := b.Assume()
						conditions := b.Have(
							"An outside dart misses both side carriers and both marks",
							"z ∉ A ∧ z ∉ B ∧ z ≠ d ∧ z ≠ e",
							BySets(outside, dLeft, eRight))
						b.Do(By(conditions, joined))
					})),
				Case(
					"Inside the union a bridge pair or an original side pair reverses twice to the identity",
					Derive(func(b *Argument) {
						z := b.FixAs[dart]("z")
						belongs := b.Assume()
						b.Cases(b.TermAs[Bool]("z = d ∨ z = e"))
						b.When(
							"Each marked dart is paired across the bridge and back",
							func(c *Argument, marked Fact) {
								c.Do(BySets(marked, bridge, dLeft, eRight))
							})
						b.Otherwise(
							"An unmarked dart keeps the pair on its own side",
							func(c *Argument, unmarked Fact) {
								c.Cases(c.TermAs[Bool]("z ∈ A"))
								c.When(
									"A left pair stays in the left side and avoids its marked dart",
									func(a *Argument, left Fact) {
										fOfZ := a.TermAs[dart]("f(z)")
										stays := a.Have(
											"The original left partner also differs from the mark",
											"f(z) ∈ A ∧ f(z) ≠ d ∧ f(f(z)) = z",
											By(Normalized, unmarked, left, leftInvolution.At(z), dFixed))
										a.Do(BySets(unmarked, left, stays, leftRule.At(z), leftRule.At(fOfZ)))
									})
								c.Otherwise(
									"A right pair stays in the right side and avoids its marked dart",
									func(a *Argument, notLeft Fact) {
										right := a.Have(
											"This dart belongs to the right side",
											"z ∈ B",
											BySets(belongs, notLeft))
										gOfZ := a.TermAs[dart]("g(z)")
										stays := a.Have(
											"The original right partner also differs from the mark",
											"g(z) ∈ B ∧ g(z) ≠ e ∧ g(g(z)) = z",
											By(Normalized, unmarked, right, rightInvolution.At(z), eFixed))
										a.Do(BySets(unmarked, right, stays, rightRule.At(z), rightRule.At(gOfZ)))
									})
							})
					})),
			))
		a.Show(
			"So the joining map pairs the marks, keeps the other side pairs and is an involution",
			By(bridge, leftRule, rightRule, laws))
	})
}

func routingJoinPairings(
	ctx *Script,
	dartPartition, joinInvolutions *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V U W:set(num). ∀σ τ κ:(prod(num, num) → prod(num, num)). ∀d e:prod(num, num).",
		Hypotheses: []string{
			"finite(V)", "V = U ∪ W", "disjoint(U, W)", "port_map_on(U, τ)", "port_map_on(W, κ)",
			"d ∈ port_darts(U)", "e ∈ port_darts(W)", "τ(d) = d", "κ(e) = e", "σ(d) = e", "σ(e) = d",
			"∀z:prod(num, num). z ∈ port_darts(U) ⇒ τ(z) = z ∨ τ(z) = σ(z)",
			"∀z:prod(num, num). z ∈ port_darts(W) ⇒ κ(z) = z ∨ κ(z) = σ(z)",
		},
		Conclusion: "port_map_on(V, " +
			"    λz:prod(num, num). «JoinPair»(port_darts(U), port_darts(W), τ, κ, d, e, z)) ∧ " +
			"(∀z:prod(num, num). " +
			"    z ∈ port_darts(V) ⇒ " +
			"    «JoinPair»(port_darts(U), port_darts(W), τ, κ, d, e, z) = z ∨ " +
			"    «JoinPair»(port_darts(U), port_darts(W), τ, κ, d, e, z) = σ(z)) ∧ " +
			"«JoinPair»(port_darts(U), port_darts(W), τ, κ, d, e, d) = e ∧ " +
			"«JoinPair»(port_darts(U), port_darts(W), τ, κ, d, e, e) = d ∧ " +
			"(∀z:prod(num, num). " +
			"    z ∈ port_darts(U) ∧ z ≠ d ⇒ " +
			"    «JoinPair»(port_darts(U), port_darts(W), τ, κ, d, e, z) = τ(z)) ∧ " +
			"(∀z:prod(num, num). " +
			"    z ∈ port_darts(W) ∧ z ≠ e ⇒ «JoinPair»(port_darts(U), port_darts(W), τ, κ, d, e, z) = κ(z))",
	}, func(
		a *Argument,
		V, U, W *Expr[Set[Nat]],
		σ, τ, κ *Arrow[dart, dart],
		d, e *Expr[dart],
		finite, partition, disjoint, leftMap, rightMap, leftDart, rightDart, leftFixed, rightFixed, originalLeft, originalRight, leftSupport, rightSupport Fact,
	) {
		A := a.TermAs[Set[dart]]("port_darts(U)")
		B := a.TermAs[Set[dart]]("port_darts(W)")
		μ, joined := a.LetAs[Fun[dart, dart]](
			"μ", "λz:prod(num, num). «JoinPair»(port_darts(U), port_darts(W), τ, κ, d, e, z)")
		darts := a.Have(
			"The side dart sets are disjoint and together form the patch darts",
			"port_darts(V) = port_darts(U) ∪ port_darts(W) ∧ disjoint(port_darts(U), port_darts(W))",
			By(Normalized, partition, disjoint, At(dartPartition, U, W)))
		leftInv := a.Have(
			"The left pairing stays on the left and is an involution",
			"∀z:prod(num, num). z ∈ port_darts(U) ⇒ τ(z) ∈ port_darts(U) ∧ τ(τ(z)) = z",
			By(leftMap, PortMapOnDef.At(U, τ)))
		rightInv := a.Have(
			"The right pairing stays on the right and is an involution",
			"∀z:prod(num, num). z ∈ port_darts(W) ⇒ κ(z) ∈ port_darts(W) ∧ κ(κ(z)) = z",
			By(rightMap, PortMapOnDef.At(W, κ)))
		rules := a.Conjuncts(
			GroupPremises(
				darts,
				leftDart,
				rightDart,
				leftFixed,
				rightFixed,
				leftInv,
				rightInv,
				joined,
				At(joinInvolutions, A, B, τ, κ, d, e, μ)),
			"μ pairs d with e",
			"μ pairs e with d",
			"μ keeps every other left pair of τ",
			"μ keeps every other right pair of κ",
			"μ fixes the darts off both sides",
			"μ is an involution of the side darts")
		mapped := a.Have(
			"The joined involution on the side dart sets defines a port map on the full patch",
			"port_map_on(V, μ)",
			By(finite, darts, rules[4], rules[5], PortMapOnDef.At(V, μ)))
		supported := a.Have(
			"The result uses only original pairs or fixed darts",
			"∀z:prod(num, num). z ∈ port_darts(V) ⇒ μ(z) = z ∨ μ(z) = σ(z)",
			Derive(func(b *Argument) {
				z := b.FixAs[dart]("z")
				inside := b.Assume()
				b.Show(
					"the bridge pair is a pair of σ, and so is every side pair kept by τ or κ",
					BySets(
						inside,
						darts,
						rules[0],
						rules[1],
						originalLeft,
						originalRight,
						rules[2].At(z),
						rules[3].At(z),
						leftSupport.At(z),
						rightSupport.At(z)))
			}))
		a.Show(
			"The pairing and its pointwise rules are as claimed",
			By(mapped, supported, rules[0], rules[1], rules[2], rules[3]))
	})
}

func routingTotalPartition(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀V U W:set(num). ∀f g:(prod(num, num) → real).",
		Hypotheses: []string{"finite(V)", "V = U ∪ W", "disjoint(U, W)"},
		Conclusion: "port_total(V, f, g) = port_total(U, f, g) + port_total(W, f, g)",
	}, func(
		a *Argument,
		V, U, W *Expr[Set[Nat]],
		f, g *Arrow[dart, Real],
		finite, partition, disjoint Fact,
	) {
		sides := a.Have(
			"Both sides of a finite partition are finite",
			"finite(U) ∧ finite(W)",
			BySets(finite, partition, finite_set.FiniteSubset.At(U, V), finite_set.FiniteSubset.At(W, V)))
		areaAtVertex := a.TermAs[Fun[Nat, Real]](
			"λv:num. port_area(4, λi:num. f((v, i)), λi:num. g((v, i)))")
		a.Show(
			"Add the local areas over the disjoint partition",
			Simp(Fwd(PortTotalDef)),
			By(sides, partition, disjoint, real_sum.Union.At(U, W, areaAtVertex)))
	})
}

func routingDartPartition(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀U W:set(num).",
		Hypotheses: []string{"disjoint(U, W)"},
		Conclusion: "port_darts(U ∪ W) = port_darts(U) ∪ port_darts(W) ∧ " +
			"disjoint(port_darts(U), port_darts(W))",
	}, func(a *Argument, U, W *Expr[Set[Nat]], disjoint Fact) {
		four := a.TermAs[Set[Nat]]("{i:num | i < 4}")
		a.Show(
			"The two sets of darts inherit their union and disjointness from the vertex sets",
			Simp(Fwd(PortDartsDef)),
			SplitConj(
				Case(
					"Cartesian product with the four ports distributes over the vertex union",
					By(set_product.CrossUnionLeft.At(U, W, four))),
				Case(
					"A dart in both factors would have a vertex on both sides",
					BySets(
						disjoint,
						set_product.InCrossProjections.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat]()))),
			))
	})
}

func routingDropBoundary(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀b:(num → prod(num, num)).",
		Hypotheses: []string{"injective_on({i:num | i < suc(n)}, b)"},
		Conclusion: "b(n) ∈ port_boundary(suc(n), b) ∧ " +
			"port_boundary(n, b) = port_boundary(suc(n), b) ∖ {b(n)}",
	}, func(a *Argument, n *Expr[Nat], b *Arrow[Nat, dart], injective Fact) {
		next := a.TermAs[Nat]("suc(n)")
		indices := a.TermAs[Set[Nat]]("{i:num | i < suc(n)}")
		separates := a.Have(
			"Equal in-range darts have equal indices",
			"∀i j:num. i ∈ {k:num | k < suc(n)} ∧ j ∈ {k:num | k < suc(n)} ∧ b(i) = b(j) ⇒ i = j",
			By(injective, functions.InjectiveOnDef.At(indices, b)))
		lastRange := a.Have(
			"The final index lies in the longer range",
			"n < suc(n)",
			ByArith())

		a.Do(SplitConj(
			Case(
				"The last slot names a dart in the larger boundary",
				BySets(PortBoundaryDef.At(next, b), lastRange)),
			Case(
				"Removing the last dart leaves precisely the prefix",
				Derive(func(c *Argument) {
					c.Do(Simp(Fwd(set_basic.Extension.Inst[dart]())))
					c.FixAs[dart]("z")
					c.Iff()
					c.Forward(
						"A prefix dart occurs in the larger list at an index other than the last",
						func(d *Argument, before Fact) {
							i, place := d.ObtainAs[Nat](
								"Read the prefix index of the dart",
								"∃i:num. i < n ∧ z = b(i)",
								BySets(before, PortBoundaryDef.At(n, b)))
							still := d.Have(
								"This prefix index is also in the enlarged range",
								"i < suc(n)",
								ByArith(place))
							different := d.Have(
								"The prefix position is distinct from the final position",
								"i ≠ n",
								ByArith(place))
							notLast := d.Have(
								"Injectivity excludes the last dart from an earlier slot",
								"z ≠ b(n)",
								BySets(place, still, lastRange, different, separates.At(i, n)))
							d.Do(BySets(place, still, notLast, PortBoundaryDef.At(next, b)))
						})
					c.Backward(
						"Any dart left after deletion has an index in the prefix",
						func(d *Argument, remains Fact) {
							_, place := d.ObtainAs[Nat](
								"Read the dart's old index",
								"∃i:num. i < suc(n) ∧ z = b(i)",
								BySets(remains, PortBoundaryDef.At(next, b)))
							before := d.Have(
								"The old index cannot be the final position",
								"i < n",
								BySets(remains, place, nat_order.LessThanSucClause))
							d.Do(BySets(before, place, PortBoundaryDef.At(n, b)))
						})
				})),
		))
	})
}

func routingTransferFlow(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ τ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀f:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(V, σ)", "port_map_on(V, τ)", "C ⊆ port_open(V, σ)",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ τ(d) = d ∨ τ(d) = σ(d)", "port_flow(V, τ, C, f)",
		},
		Conclusion: "port_flow(V, σ, C, f)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ, τ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		f *Arrow[dart, Real],
		mapped, submap, openings, supported, flow Fact,
	) {
		flowLaws := a.Conjuncts(
			a.Unfolded(flow, PortFlowDef),
			"the supported pairs oppose",
			"each vertex balances")
		originalPair := a.Have(
			"Original partners remain on the patch and pair twice to the identity",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
			By(mapped, PortMapOnDef.At(V, σ)))
		supportedPair := a.Have(
			"The subpairing is also an involution on its darts",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ τ(τ(d)) = d",
			By(submap, PortMapOnDef.At(V, τ)))
		selectedFixed := a.Have(
			"Every selected dart is fixed by the original pairing",
			"∀d:prod(num, num). d ∈ C ⇒ σ(d) = d",
			BySets(openings, PortOpenDef.At(V, σ)))
		opposition := a.Have(
			"Every original pair outside the selected boundary has opposite values",
			"∀d:prod(num, num). d ∈ port_darts(V) ∧ d ∉ C ⇒ f(d) = -f(σ(d))",
			Derive(func(b *Argument) {
				d := b.FixAs[dart]("d")
				closed := b.Assume()
				b.Cases(b.TermAs[Bool]("τ(d) = σ(d)"))
				b.When(
					"An original pair retained in the subpairing already has opposite values",
					func(c *Argument, retained Fact) {
						c.Do(By(Normalized, closed, retained, flowLaws[0].At(d)))
					})
				b.Otherwise(
					"A discarded pair has zero at both ends",
					func(c *Argument, discarded Fact) {
						e, partner := c.LetAs[dart]("e", "σ(d)")
						fixed := c.Have(
							"The supported pairing fixes the first end of the discarded pair",
							"τ(d) = d",
							By(Normalized, closed, partner, discarded, supported.At(d)))
						zero := c.Have(
							"The first end is a closed fixed dart and has value zero",
							"f(d) = &0",
							ByArith(closed, fixed, flowLaws[0].At(d)))
						pair := c.Have(
							"The original opposite dart pairs back to the first",
							"e ∈ port_darts(V) ∧ σ(e) = d",
							By(Normalized, partner, closed, originalPair.At(d)))
						distinct := c.Have(
							"The two ends differ because this original pair was discarded",
							"e ≠ d",
							By(Normalized, partner, fixed, discarded))
						unselected := c.Have(
							"The opposite end cannot be a selected fixed dart",
							"e ∉ C",
							By(Normalized, pair, distinct, selectedFixed.At(e)))
						fixedPartner := c.Have(
							"The supported pairing cannot pair the opposite end to the first fixed end",
							"τ(e) = e",
							By(Normalized, pair, fixed, distinct, supported.At(e), supportedPair.At(e)))
						zeroPartner := c.Have(
							"The opposite end is also a closed fixed dart",
							"f(e) = &0",
							ByArith(pair, unselected, fixedPartner, flowLaws[0].At(e)))
						c.Do(ByArith(partner, zero, zeroPartner))
					})
			}))
		a.Show(
			"The original pairing obeys opposition with the same vertex balances",
			By(opposition, flowLaws[1], PortFlowDef.At(V, σ, C, f)))
	})
}

func routingLocalFlow(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀U:set(num). " +
			"∀σ μ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀d:prod(num, num). " +
			"∀x h:(prod(num, num) → real).",
		Hypotheses: []string{
			"port_map_on(U, σ)", "port_flow(U, σ, C, x)", "∀z:prod(num, num). z ∈ port_darts(U) ⇒ h(z) = x(z)",
			"∀z:prod(num, num). z ∈ port_darts(U) ∧ z ≠ d ⇒ μ(z) = σ(z)",
		},
		Conclusion: "(∀v:num. v ∈ U ⇒ Σ_{i<4} h((v, i)) = &0) ∧ " +
			"(∀z:prod(num, num). z ∈ port_darts(U) ∧ z ≠ d ∧ z ∉ C ⇒ h(z) = -h(μ(z)))",
	}, func(
		a *Argument,
		U *Expr[Set[Nat]],
		σ, μ *Arrow[dart, dart],
		C *Expr[Set[dart]],
		d *Expr[dart],
		x, h *Arrow[dart, Real],
		mapped, flow, agrees, unpaired Fact,
	) {
		flowLaws := a.Conjuncts(
			a.Unfolded(flow, PortFlowDef),
			"pairs oppose on this side",
			"each vertex balances on this side")
		four := a.TermAs[Set[Nat]]("{i:num | i < 4}")
		a.Do(SplitConj(
			Case(
				"Agreement on the four ports preserves each vertex balance equation",
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					vertex := b.Assume()
					summands := b.Have(
						"The two functions agree on all four ports of this vertex",
						"∀i:num. i ∈ {j:num | j < 4} ⇒ h((v, i)) = x((v, i))",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							rangeFact := c.Assume()
							port := c.TermAs[dart]("(v, i)")
							inside := c.Have(
								"The specified port is a dart of the side",
								"(v, i) ∈ port_darts(U)",
								BySets(vertex, rangeFact, PortDartsDef.At(U), set_product.InCross.At(U, four, v, i)))
							c.Do(By(inside, agrees.At(port)))
						}))
					b.Do(By(
						vertex,
						summands,
						flowLaws[1].At(v),
						real_sum.Congruence.At(
							four,
							b.TermAs[Fun[Nat, Real]]("λi:num. h((v, i))"),
							b.TermAs[Fun[Nat, Real]]("λi:num. x((v, i))"))))
				})),
			Case(
				"An unchanged closed pair retains the two opposite values",
				Derive(func(b *Argument) {
					z := b.FixAs[dart]("z")
					onSide := b.Assume()
					partner := b.TermAs[dart]("σ(z)")
					inside := b.Have(
						"The other end of this pair is also a dart of the side",
						"σ(z) ∈ port_darts(U)",
						By(onSide, mapped, PortMapOnDef.At(U, σ)))
					b.Do(By(onSide, inside, agrees.At(z), agrees.At(partner), unpaired.At(z), flowLaws[0].At(z)))
				})),
		))
	})
}

func routingGlueFlows(ctx *Script, dartPartition, localFlow *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀U W:set(num). " +
			"∀σ τ μ:(prod(num, num) → prod(num, num)). " +
			"∀C D:set(prod(num, num)). " +
			"∀d e:prod(num, num). " +
			"∀x y:(prod(num, num) → real).",
		Hypotheses: []string{
			"disjoint(U, W)",
			"d ∈ port_darts(U)",
			"e ∈ port_darts(W)",
			"port_map_on(U, σ)",
			"port_map_on(W, τ)",
			"port_flow(U, σ, C, x)",
			"port_flow(W, τ, D, y)",
			"μ(d) = e",
			"μ(e) = d",
			"∀z:prod(num, num). z ∈ port_darts(U) ∧ z ≠ d ⇒ μ(z) = σ(z)",
			"∀z:prod(num, num). z ∈ port_darts(W) ∧ z ≠ e ⇒ μ(z) = τ(z)",
			"x(d) = -y(e)",
		},
		Conclusion: "port_flow(U ∪ W, " +
			"    μ, " +
			"    C ∖ {d} ∪ (D ∖ {e}), " +
			"    λz:prod(num, num). COND(z ∈ port_darts(U), x(z), y(z)))",
	}, func(
		a *Argument, U, W *Expr[Set[Nat]], σ, τ, μ *Arrow[dart, dart], C, D *Expr[Set[dart]], d, e *Expr[dart],
		x, y *Arrow[dart, Real], disjoint, dLeft, eRight, leftMap, rightMap, leftFlow, rightFlow,
		forwardBridge, backwardBridge, leftRule, rightRule, bridgeValues Fact,
	) {
		V := a.TermAs[Set[Nat]]("U ∪ W")
		boundary := a.TermAs[Set[dart]]("C ∖ {d} ∪ (D ∖ {e})")
		h, joined := a.LetAs[Fun[dart, Real]](
			"h", "λz:prod(num, num). COND(z ∈ port_darts(U), x(z), y(z))")
		darts := a.Have(
			"The side dart carriers partition the joined patch darts",
			"port_darts(U ∪ W) = port_darts(U) ∪ port_darts(W) ∧ disjoint(port_darts(U), port_darts(W))",
			By(disjoint, At(dartPartition, U, W)))
		leftValues := a.Have(
			"The joined function reads the left flow on its own darts",
			"∀z:prod(num, num). z ∈ port_darts(U) ⇒ h(z) = x(z)",
			Derive(func(b *Argument) {
				b.FixAs[dart]("z")
				inside := b.Assume()
				b.Do(By(inside, joined))
			}))
		rightValues := a.Have(
			"The joined function reads the right flow on its own darts",
			"∀z:prod(num, num). z ∈ port_darts(W) ⇒ h(z) = y(z)",
			Derive(func(b *Argument) {
				b.FixAs[dart]("z")
				inside := b.Assume()
				notLeft := b.Have(
					"A right dart is outside the left carrier",
					"z ∉ port_darts(U)",
					BySets(inside, darts))
				b.Do(By(notLeft, joined))
			}))
		left := a.Have(
			"The left vertex balances and unmarked opposition equations persist",
			"(∀v:num. v ∈ U ⇒ Σ_{i<4} h((v, i)) = &0) ∧ "+
				"(∀z:prod(num, num). z ∈ port_darts(U) ∧ z ≠ d ∧ z ∉ C ⇒ h(z) = -h(μ(z)))",
			By(leftMap, leftFlow, leftValues, leftRule, At(localFlow, U, σ, μ, C, d, x, h)))
		right := a.Have(
			"The right vertex balances and unmarked opposition equations persist",
			"(∀v:num. v ∈ W ⇒ Σ_{i<4} h((v, i)) = &0) ∧ "+
				"(∀z:prod(num, num). z ∈ port_darts(W) ∧ z ≠ e ∧ z ∉ D ⇒ h(z) = -h(μ(z)))",
			By(rightMap, rightFlow, rightValues, rightRule, At(localFlow, W, τ, μ, D, e, y, h)))
		leftMark := a.Have(
			"The joined score at the left mark is its local flow value",
			"h(d) = x(d)",
			By(dLeft, leftValues.At(d)))
		rightMark := a.Have(
			"The joined score at the right mark is its local flow value",
			"h(e) = y(e)",
			By(eRight, rightValues.At(e)))
		across := a.Have(
			"The marked dart values oppose after joining them to form the bridge",
			"h(d) = -h(μ(d)) ∧ h(e) = -h(μ(e))",
			ByArith(leftMark, rightMark, forwardBridge, backwardBridge, bridgeValues))
		pairs := a.Have(
			"Every closed dart is governed by the bridge equation or its original side equation",
			"∀z:prod(num, num). z ∈ port_darts(U ∪ W) ∧ z ∉ C ∖ {d} ∪ (D ∖ {e}) ⇒ h(z) = -h(μ(z))",
			Derive(func(b *Argument) {
				b.FixAs[dart]("z")
				closed := b.Assume()
				b.Cases(b.TermAs[Bool]("z = d ∨ z = e"))
				b.When(
					"The bridge provides opposition for both marked darts",
					func(c *Argument, marked Fact) {
						c.Do(By(Normalized, marked, across))
					})
				b.Otherwise(
					"An unmarked closed dart is closed on its own side",
					func(c *Argument, unmarked Fact) {
						c.Do(BySets(closed, unmarked, darts, left, right))
					})
			}))
		balances := a.Have(
			"Each vertex of the union inherits the balance equation of its side",
			"∀v:num. v ∈ U ∪ W ⇒ Σ_{i<4} h((v, i)) = &0",
			BySets(left, right))
		a.Show(
			"The assembled values form a flow on the joined patch",
			By(pairs, balances, PortFlowDef.At(V, μ, boundary, h)))
	})
}

func routingGlueDisk(
	ctx *Script,
	areaLemmas routingAreaLemmas,
	totalPartition *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀U W:set(num). " +
			"∀σ τ μ:(prod(num, num) → prod(num, num)). " +
			"∀n m:num. " +
			"∀b c k:(num → prod(num, num)).",
		Hypotheses: []string{
			"finite(U ∪ W)", "disjoint(U, W)", "port_map_on(U, σ)", "port_map_on(W, τ)",
			"injective_on({i:num | i < suc(n)}, b)", "injective_on({i:num | i < suc(m)}, c)",
			"port_boundary(suc(n), b) ⊆ port_open(U, σ)", "port_boundary(suc(m), c) ⊆ port_open(W, τ)",
			"port_disk(U, σ, suc(n), b)", "port_disk(W, τ, suc(m), c)",
			"∀i:num. i < n ⇒ k(i) = b(i)", "∀i:num. i < m ⇒ k(n + i) = c(i)",
			"∀f:(prod(num, num) → real). " +
				"    port_flow(U ∪ W, μ, port_boundary(n + m, k), f) ⇒ " +
				"    port_flow(U, σ, port_boundary(suc(n), b), f) ∧ " +
				"    port_flow(W, τ, port_boundary(suc(m), c), f) ∧ " +
				"    f(b(n)) = -f(c(m))",
		},
		Conclusion: "port_disk(U ∪ W, μ, n + m, k)",
	}, func(
		a *Argument,
		U, W *Expr[Set[Nat]],
		σ, τ, μ *Arrow[dart, dart],
		n, m *Expr[Nat],
		b, c, k *Arrow[Nat, dart],
		finite, disjoint, leftMap, rightMap, leftDistinct, rightDistinct, leftOpen, rightOpen, leftDisk, rightDisk, head, tail, restrict Fact,
	) {
		V := a.TermAs[Set[Nat]]("U ∪ W")
		leftLength := a.TermAs[Nat]("suc(n)")
		rightLength := a.TermAs[Nat]("suc(m)")
		a.Show(
			"The area of the glued boundary is the sum of the side areas",
			Simp(Fwd(PortDiskDef)),
			Derive(func(a *Argument) {
				f := a.FixAs[Fun[dart, Real]]("f")
				g := a.FixAs[Fun[dart, Real]]("g")
				whole := a.Conjuncts(
					a.Assume(),
					"the first flow on the joined patch",
					"the second flow on the joined patch")
				leftRightF := a.Have(
					"The first flow restricts to both sides and opposes at the bridge",
					"port_flow(U, σ, port_boundary(suc(n), b), f) ∧ "+
						"port_flow(W, τ, port_boundary(suc(m), c), f) ∧ "+
						"f(b(n)) = -f(c(m))",
					By(whole[0], restrict.At(f)))
				leftRightG := a.Have(
					"The second flow restricts to both sides and opposes at the bridge",
					"port_flow(U, σ, port_boundary(suc(n), b), g) ∧ "+
						"port_flow(W, τ, port_boundary(suc(m), c), g) ∧ "+
						"g(b(n)) = -g(c(m))",
					By(whole[1], restrict.At(g)))
				leftBalanced := a.Have(
					"Both left lists are balanced",
					"Σ_{i<suc(n)} f(b(i)) = &0 ∧ Σ_{i<suc(n)} g(b(i)) = &0",
					By(
						leftMap,
						leftDistinct,
						leftOpen,
						leftRightF,
						leftRightG,
						PortFlowTerminalSum.At(U, σ, leftLength, b, f),
						PortFlowTerminalSum.At(U, σ, leftLength, b, g)))
				rightBalanced := a.Have(
					"Both right lists are balanced",
					"Σ_{i<suc(m)} f(c(i)) = &0 ∧ Σ_{i<suc(m)} g(c(i)) = &0",
					By(
						rightMap,
						rightDistinct,
						rightOpen,
						leftRightF,
						leftRightG,
						PortFlowTerminalSum.At(W, τ, rightLength, c, f),
						PortFlowTerminalSum.At(W, τ, rightLength, c, g)))
				left := a.Have(
					"The left disk reads its part of the patch area",
					"port_total(U, f, g) = port_area(suc(n), λi:num. f(b(i)), λi:num. g(b(i)))",
					By(leftDisk, leftRightF, leftRightG, PortDiskDef.At(U, σ, leftLength, b)))
				right := a.Have(
					"The right disk reads its part of the patch area",
					"port_total(W, f, g) = port_area(suc(m), λi:num. f(c(i)), λi:num. g(c(i)))",
					By(rightDisk, leftRightF, leftRightG, PortDiskDef.At(W, τ, rightLength, c)))
				alignment := a.Have(
					"The joined list reads the two side lists up to their bridge entries",
					"(∀i:num. i < n ⇒ f(k(i)) = f(b(i)) ∧ g(k(i)) = g(b(i))) ∧ "+
						"(∀i:num. i < m ⇒ f(k(n + i)) = f(c(i)) ∧ g(k(n + i)) = g(c(i)))",
					By(Normalized, head, tail))
				x := a.TermAs[Fun[Nat, Real]]("λi:num. f(k(i))")
				y := a.TermAs[Fun[Nat, Real]]("λi:num. g(k(i))")
				p := a.TermAs[Fun[Nat, Real]]("λi:num. f(b(i))")
				q := a.TermAs[Fun[Nat, Real]]("λi:num. g(b(i))")
				r := a.TermAs[Fun[Nat, Real]]("λi:num. f(c(i))")
				s := a.TermAs[Fun[Nat, Real]]("λi:num. g(c(i))")
				a.Do(By(
					finite,
					disjoint,
					left,
					right,
					alignment,
					leftBalanced,
					rightBalanced,
					leftRightF,
					leftRightG,
					At(totalPartition, V, U, W, f, g),
					At(areaLemmas.glueArea, n, m, x, y, p, q, r, s)))
			}))
	})
}

type routingAreaLemmas struct {
	dropBalancingEntry, balancedSplit, areaCongruence, glueArea *GoalStackNode
}

func routingAreaSections(ctx *Script) routingAreaLemmas {
	dropBalancingEntry := ctx.Lemma(Statement{
		Binders: "∀n:num. ∀x y:(num → real).",
		Hypotheses: []string{
			"sum({i:num | i < suc(n)}, x) = &0",
			"sum({i:num | i < suc(n)}, y) = &0",
		},
		Conclusion: "port_area(suc(n), x, y) = port_area(n, x, y)",
	}, func(a *Argument, n *Expr[Nat], x, y *Arrow[Nat, Real], balance Fact) {
		last := a.Have(
			"Each last entry is the negative of the sum before it",
			"x(n) = -sum({i:num | i < n}, x) ∧ y(n) = -sum({i:num | i < n}, y)",
			ByArith(balance, At(real_sum.BelowClauses, x), At(real_sum.BelowClauses, y)))
		a.Show(
			"So the last entry has zero skew product with the sums before it",
			ByArith(last, PortAreaSucc.At(n, x, y)))
	})
	balancedSplit := ctx.Lemma(Statement{
		Binders: "∀n m:num. ∀x y:(num → real).",
		Hypotheses: []string{
			"sum({i:num | i < n + m}, x) = &0",
			"sum({i:num | i < n + m}, y) = &0",
		},
		Conclusion: "port_area(n + m, x, y) = port_area(n, x, y) + port_area(m, «shift x», «shift y»)",
	}, func(a *Argument, n, m *Expr[Nat], x, y *Arrow[Nat, Real], balance Fact) {
		opposite := a.Have(
			"The sums of the two blocks are opposite",
			"sum({i:num | i < m}, «shift x») = -sum({i:num | i < n}, x) ∧ "+
				"sum({i:num | i < m}, «shift y») = -sum({i:num | i < n}, y)",
			ByArith(balance, real_sum.BelowSplit.At(n, m, x), real_sum.BelowSplit.At(n, m, y)))
		a.Show(
			"So the cross term, the determinant of the two block sums, vanishes",
			ByArith(opposite, PortAreaConcat.At(n, m, x, y)))
	})
	areaCongruence := ctx.Lemma(Statement{
		Binders:    "∀n:num. ∀x y p q:(num → real).",
		Hypotheses: []string{"∀i:num. i < n ⇒ x(i) = p(i) ∧ y(i) = q(i)"},
		Conclusion: "port_area(n, x, y) = port_area(n, p, q)",
	}, func(a *Argument, n *Expr[Nat], x, y, p, q *Arrow[Nat, Real], agree Fact) {
		rowsAgree := a.Have(
			"For an ending index inside the length, the two rows of skew products sum equally",
			Statement{
				Binders: "∀j:num.",
				Hypotheses: []string{
					"j ∈ {k:num | k < n}",
				},
				Conclusion: "sum({i:num | i < j}, λi:num. «original wedge»(i, j)) = " +
					"sum({i:num | i < j}, λi:num. «comparison wedge»(i, j))",
			},
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				end := b.Assume()
				termsAgree := b.Have(
					"Both endpoints of each skew product are inside the agreed range",
					"∀i:num. i ∈ {k:num | k < j} ⇒ «original wedge»(i, j) = «comparison wedge»(i, j)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						start := c.Assume()
						c.Do(BySets(agree.At(i), agree.At(j), start, end, nat_order.LessThanTrans))
					}))
				b.Do(By(
					termsAgree,
					real_sum.Congruence.At(
						b.TermAs[Set[Nat]]("{i:num | i < j}"),
						b.TermAs[Fun[Nat, Real]]("λi:num. «original wedge»(i, j)"),
						b.TermAs[Fun[Nat, Real]]("λi:num. «comparison wedge»(i, j)"))))
			}))
		a.Show(
			"Sum the equal rows over their ending indices",
			Unfold(PortAreaDef),
			By(
				rowsAgree,
				real_sum.Congruence.At(
					a.TermAs[Set[Nat]]("{j:num | j < n}"),
					a.TermAs[Fun[Nat, Real]]("λj:num. sum({i:num | i < j}, λi:num. «original wedge»(i, j))"),
					a.TermAs[Fun[Nat, Real]]("λj:num. sum({i:num | i < j}, λi:num. «comparison wedge»(i, j))"))))
	})
	glueArea := ctx.Lemma(Statement{
		Binders: "∀n m:num. ∀x y p q r s:(num → real).",
		Hypotheses: []string{
			"sum({i:num | i < suc(n)}, p) = &0",
			"sum({i:num | i < suc(n)}, q) = &0",
			"sum({i:num | i < suc(m)}, r) = &0",
			"sum({i:num | i < suc(m)}, s) = &0",
			"p(n) = -r(m)",
			"q(n) = -s(m)",
			"∀i:num. i < n ⇒ x(i) = p(i) ∧ y(i) = q(i)",
			"∀i:num. i < m ⇒ «shift x»(i) = r(i) ∧ «shift y»(i) = s(i)",
		},
		Conclusion: "sum({i:num | i < n + m}, x) = &0 ∧ " +
			"sum({i:num | i < n + m}, y) = &0 ∧ " +
			"port_area(n + m, x, y) = port_area(suc(n), p, q) + port_area(suc(m), r, s)",
	}, func(
		a *Argument,
		n, m *Expr[Nat], x, y, p, q, r, s *Arrow[Nat, Real],
		leftX, leftY, rightX, rightY, pairedX, pairedY, headValues, tailValues Fact,
	) {
		head := a.TermAs[Set[Nat]]("{i:num | i < n}")
		tail := a.TermAs[Set[Nat]]("{i:num | i < m}")
		shiftX := a.TermAs[Fun[Nat, Real]]("«shift x»")
		shiftY := a.TermAs[Fun[Nat, Real]]("«shift y»")
		blocks := a.Have(
			"Before the paired entries, each side sum agrees with its block of the joined list",
			"sum({i:num | i < n}, x) = sum({i:num | i < n}, p) ∧ "+
				"sum({i:num | i < n}, y) = sum({i:num | i < n}, q) ∧ "+
				"sum({i:num | i < m}, «shift x») = sum({i:num | i < m}, r) ∧ "+
				"sum({i:num | i < m}, «shift y») = sum({i:num | i < m}, s)",
			BySets(
				headValues,
				tailValues,
				real_sum.Congruence.At(head, x, p),
				real_sum.Congruence.At(head, y, q),
				real_sum.Congruence.At(tail, shiftX, r),
				real_sum.Congruence.At(tail, shiftY, s)))
		joinedBalance := a.Have(
			"The removed opposite entries cancel, so the joined list is balanced",
			"sum({i:num | i < n + m}, x) = &0 ∧ sum({i:num | i < n + m}, y) = &0",
			ByArith(
				pairedX,
				pairedY,
				rightX,
				rightY,
				leftX,
				leftY,
				blocks,
				At(real_sum.BelowClauses, p),
				At(real_sum.BelowClauses, q),
				At(real_sum.BelowClauses, r),
				At(real_sum.BelowClauses, s),
				real_sum.BelowSplit.At(n, m, x),
				real_sum.BelowSplit.At(n, m, y)))
		a.Show(
			"The joined area adds its two blocks, whose balanced final entries made no contribution",
			By(
				headValues,
				tailValues,
				rightX,
				rightY,
				leftX,
				leftY,
				joinedBalance,
				At(balancedSplit, n, m, x, y),
				At(areaCongruence, n, x, y, p, q),
				At(areaCongruence, m, shiftX, shiftY, r, s),
				At(dropBalancingEntry, n, p, q),
				At(dropBalancingEntry, m, r, s)))
	})
	return routingAreaLemmas{
		dropBalancingEntry,
		balancedSplit,
		areaCongruence,
		glueArea,
	}
}

func routingConcatenate(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀n m:num. ∀b c:(num → prod(num, num)).",
		Hypotheses: []string{
			"injective_on({i:num | i < n}, b)", "injective_on({i:num | i < m}, c)",
			"disjoint(port_boundary(n, b), port_boundary(m, c))",
		},
		Conclusion: "injective_on({i:num | i < n + m}, «ConcatenatedOrder») ∧ " +
			"port_boundary(n + m, «ConcatenatedOrder») = port_boundary(n, b) ∪ port_boundary(m, c) ∧ " +
			"(∀i:num. i < n ⇒ «ConcatenatedOrder»(i) = b(i)) ∧ " +
			"(∀i:num. i < m ⇒ «ConcatenatedOrder»(n + i) = c(i))",
	}, func(
		a *Argument,
		n, m *Expr[Nat],
		b, c *Arrow[Nat, dart],
		leftDistinct, rightDistinct, disjoint Fact,
	) {
		k, joined := a.LetAs[Fun[Nat, dart]]("k", "«ConcatenatedOrder»")
		whole := a.TermAs[Nat]("n + m")
		prefix := a.TermAs[Set[Nat]]("{i:num | i < n}")
		tail := a.TermAs[Set[Nat]]("{i:num | i < m}")
		first := a.Have(
			"The first segment uses the first order",
			"∀i:num. i < n ⇒ k(i) = b(i)",
			Derive(func(d *Argument) {
				d.FixAs[Nat]("i")
				at := d.Assume()
				d.Show(
					"an index below n reads b",
					By(at, joined))
			}))
		second := a.Have(
			"The second segment uses the second order after its offset",
			"∀i:num. i < m ⇒ k(n + i) = c(i)",
			Derive(func(d *Argument) {
				d.FixAs[Nat]("i")
				d.Assume()
				d.Show(
					"an index n + i is not below n and reads c at i",
					ByArith(joined))
			}))
		left := a.Have(
			"An index in the first segment names a dart of the first image",
			"∀i:num. i < n ⇒ k(i) ∈ port_boundary(n, b)",
			Derive(func(d *Argument) {
				i := d.FixAs[Nat]("i")
				left := d.Assume()
				d.Do(BySets(left, first.At(i), PortBoundaryDef.At(n, b)))
			}))
		right := a.Have(
			"An in-range index after the first segment names a dart of the second image",
			"∀i:num. i < n + m ∧ ¬(i < n) ⇒ i - n < m ∧ k(i) = c(i - n) ∧ k(i) ∈ port_boundary(m, c)",
			Derive(func(d *Argument) {
				d.FixAs[Nat]("i")
				inTail := d.Assume()
				bounds := d.Have(
					"Removing the offset gives an index of the second segment",
					"i - n < m ∧ k(i) = c(i - n)",
					ByArith(inTail, joined))
				d.Do(BySets(bounds, PortBoundaryDef.At(m, c)))
			}))
		injective := a.Have(
			"The two segments separate indices internally and have disjoint dart images",
			"injective_on({i:num | i < n + m}, k)",
			Simp(Fwd(functions.InjectiveOnDef)),
			Derive(func(d *Argument) {
				i := d.FixAs[Nat]("i")
				j := d.FixAs[Nat]("j")
				given := d.Assume()
				bounds := d.Have(
					"The two slots are in range and name the same dart",
					"i < n + m ∧ j < n + m ∧ k(i) = k(j)",
					BySets(given))
				d.Cases(d.TermAs[Bool]("i < n"))
				d.When(
					"When the common dart is in the first image both indices lie in the first segment",
					func(e *Argument, iLeft Fact) {
						jLeft := e.Have(
							"An index in the second segment would give a dart in both images",
							"j < n",
							BySets(bounds, iLeft, disjoint, left.At(i), right.At(j)))
						e.Do(BySets(
							bounds,
							iLeft,
							jLeft,
							first.At(i),
							first.At(j),
							leftDistinct,
							functions.InjectiveOnDef.At(prefix, b)))
					})
				d.Otherwise(
					"When the common dart is in the second image subtract both offsets",
					func(e *Argument, iRight Fact) {
						jRight := e.Have(
							"An index in the first segment would give a dart in both images",
							"¬(j < n)",
							BySets(bounds, iRight, disjoint, right.At(i), left.At(j)))
						rangePair := e.Have(
							"The two indices give equal darts in range for the second order",
							"i - n < m ∧ j - n < m ∧ c(i - n) = c(j - n)",
							By(Normalized, bounds, iRight, jRight, right.At(i), right.At(j)))
						equal := e.Have(
							"Injectivity of the second order makes the shortened indices equal",
							"i - n = j - n",
							BySets(rangePair, rightDistinct, functions.InjectiveOnDef.At(tail, c)))
						e.Do(ByArith(iRight, jRight, equal))
					})
			}))
		image := a.Have(
			"The joined enumeration takes the union of the two dart images",
			"port_boundary(n + m, k) = port_boundary(n, b) ∪ port_boundary(m, c)",
			Simp(Fwd(set_basic.Extension.Inst[dart]())),
			Derive(func(d *Argument) {
				d.FixAs[dart]("z")
				d.Iff()
				d.Forward(
					"An index in the joined order belongs to one of the segments",
					func(e *Argument, inJoin Fact) {
						i, place := e.ObtainAs[Nat](
							"Read the dart's slot in the joined order",
							"∃i:num. i < n + m ∧ z = k(i)",
							BySets(inJoin, PortBoundaryDef.At(whole, k)))
						e.Do(BySets(place, left.At(i), right.At(i)))
					})
				d.Backward(
					"A dart in either side image has a slot in the joined order",
					func(e *Argument, inEither Fact) {
						e.Cases(e.TermAs[Bool]("z ∈ port_boundary(n, b)"))
						e.When(
							"A dart from the first image keeps its original index",
							func(f *Argument, leftMem Fact) {
								i, place := f.ObtainAs[Nat](
									"Read the index of this dart in the first order",
									"∃i:num. i < n ∧ z = b(i)",
									BySets(leftMem, PortBoundaryDef.At(n, b)))
								bound := f.Have(
									"This index is in the joined range",
									"i < n + m",
									ByArith(place))
								f.Do(BySets(place, bound, first.At(i), PortBoundaryDef.At(whole, k)))
							})
						e.Otherwise(
							"A dart from the second image moves up by the first length",
							func(f *Argument, notLeft Fact) {
								rightMem := f.Have(
									"The dart belongs to the second image",
									"z ∈ port_boundary(m, c)",
									BySets(notLeft, inEither))
								i, place := f.ObtainAs[Nat](
									"Read the index of this dart in the second order",
									"∃i:num. i < m ∧ z = c(i)",
									BySets(rightMem, PortBoundaryDef.At(m, c)))
								bound := f.Have(
									"Adding the first length gives an index in the joined range",
									"n + i < n + m",
									ByArith(place))
								f.Do(BySets(place, bound, second.At(i), PortBoundaryDef.At(whole, k)))
							})
					})
			}))
		a.Do(SplitConjAll(
			Case(
				"The joined order is injective",
				By(injective, joined)),
			Case(
				"Its image is the union of the two images",
				By(image, joined)),
			Case(
				"The first segment reads the first order",
				By(joined, first)),
			Case(
				"The second segment subtracts its offset before reading the second order",
				By(Normalized, joined, second)),
		))
	})
}

func routingGlueReady(
	ctx *Script,
	dartPartition, dropBoundary, concatenate, glueFlows, glueDisk, completeBlocks *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀U W:set(num). " +
			"∀τ κ μ:(prod(num, num) → prod(num, num)). " +
			"∀n m:num. " +
			"∀b c:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(U ∪ W, μ)", "port_map_on(U, τ)", "port_map_on(W, κ)", "disjoint(U, W)",
			"«DiskOrder»(U, τ, suc(n), b)", "«DiskOrder»(W, κ, suc(m), c)", "μ(b(n)) = c(m)", "μ(c(m)) = b(n)",
			"∀z:prod(num, num). z ∈ port_darts(U) ∧ z ≠ b(n) ⇒ μ(z) = τ(z)",
			"∀z:prod(num, num). z ∈ port_darts(W) ∧ z ≠ c(m) ⇒ μ(z) = κ(z)",
		},
		Conclusion: "∃k:(num → prod(num, num)). «DiskOrder»(U ∪ W, μ, n + m, k)",
	}, func(
		a *Argument,
		U, W *Expr[Set[Nat]],
		τ, κ, μ *Arrow[dart, dart],
		n, m *Expr[Nat],
		b, c *Arrow[Nat, dart],
		mapped, leftMap, rightMap, disjoint, leftReady, rightReady, forwardBridge, backwardBridge, leftRule, rightRule Fact,
	) {
		V := a.TermAs[Set[Nat]]("U ∪ W")
		nextN := a.TermAs[Nat]("suc(n)")
		nextM := a.TermAs[Nat]("suc(m)")
		d := a.TermAs[dart]("b(n)")
		e := a.TermAs[dart]("c(m)")
		C := a.TermAs[Set[dart]]("port_boundary(suc(n), b)")
		D := a.TermAs[Set[dart]]("port_boundary(suc(m), c)")
		left := a.Conjuncts(
			leftReady,
			"distinct left positions",
			"the left boundary consists of every fixed dart",
			"the disk law on the left",
			"left extension")
		right := a.Conjuncts(
			rightReady,
			"distinct right positions",
			"the right boundary consists of every fixed dart",
			"the disk law on the right",
			"right extension")
		dartSets := a.Have(
			"The disjoint sides partition all joined darts",
			"port_darts(U ∪ W) = port_darts(U) ∪ port_darts(W) ∧ disjoint(port_darts(U), port_darts(W))",
			By(disjoint, At(dartPartition, U, W)))
		finite := a.Have(
			"The joined patch has finitely many vertices",
			"finite(U ∪ W)",
			By(mapped, PortMapOnDef.At(V, μ)))
		shortLeft := a.Have(
			"The left prefix omits its final bridge dart",
			"b(n) ∈ port_boundary(suc(n), b) ∧ port_boundary(n, b) = port_boundary(suc(n), b) ∖ {b(n)}",
			By(left[0], At(dropBoundary, n, b)))
		shortRight := a.Have(
			"The right prefix omits its final bridge dart",
			"c(m) ∈ port_boundary(suc(m), c) ∧ port_boundary(m, c) = port_boundary(suc(m), c) ∖ {c(m)}",
			By(right[0], At(dropBoundary, m, c)))
		leftDarts := a.Have(
			"Each original left opening is a dart of that side",
			"port_boundary(suc(n), b) ⊆ port_darts(U)",
			BySets(left[1], PortOpenDef.At(U, τ)))
		rightDarts := a.Have(
			"Each original right opening is a dart of that side",
			"port_boundary(suc(m), c) ⊆ port_darts(W)",
			BySets(right[1], PortOpenDef.At(W, κ)))
		marks := a.Have(
			"The two bridge darts occur on their respective disjoint sides",
			"b(n) ∈ port_darts(U) ∧ c(m) ∈ port_darts(W) ∧ b(n) ≠ c(m)",
			BySets(shortLeft, shortRight, leftDarts, rightDarts, dartSets))
		separate := a.Have(
			"The two prefixes list disjoint sets of darts",
			"disjoint(port_boundary(n, b), port_boundary(m, c))",
			BySets(shortLeft, shortRight, leftDarts, rightDarts, dartSets))
		leftPrefix := a.TermAs[Set[Nat]]("{i:num | i < n}")
		rightPrefix := a.TermAs[Set[Nat]]("{i:num | i < m}")
		leftIndices := a.TermAs[Set[Nat]]("{i:num | i < suc(n)}")
		rightIndices := a.TermAs[Set[Nat]]("{i:num | i < suc(m)}")
		prefixDistinct := a.Have(
			"Restrict injectivity to the two shorter lists",
			"injective_on({i:num | i < n}, b) ∧ injective_on({i:num | i < m}, c)",
			BySets(
				left[0],
				right[0],
				nat_order.LessThanSucClause,
				functions.InjectiveOnSubset.At(b, leftPrefix, leftIndices),
				functions.InjectiveOnSubset.At(c, rightPrefix, rightIndices)))
		k, joined := a.LetAs[Fun[Nat, dart]]("k", "«ConcatenatedOrder»")
		boundary := a.TermAs[Set[dart]]("port_boundary(n + m, k)")
		order := a.Have(
			"Concatenate the distinct prefixes and keep their position rules",
			"injective_on({i:num | i < n + m}, k) ∧ "+
				"port_boundary(n + m, k) = port_boundary(n, b) ∪ port_boundary(m, c) ∧ "+
				"(∀i:num. i < n ⇒ k(i) = b(i)) ∧ "+
				"(∀i:num. i < m ⇒ k(n + i) = c(i))",
			By(prefixDistinct, separate, joined, At(concatenate, n, m, b, c)))
		orderFacts := a.Conjuncts(
			order,
			"the joined order separates positions",
			"its image is the union of both prefixes",
			"left positions are unchanged",
			"right positions are shifted")
		trimmed := a.Have(
			"The joined boundary is the old union with both bridge darts deleted",
			"port_boundary(n + m, k) = port_boundary(suc(n), b) ∖ {b(n)} ∪ (port_boundary(suc(m), c) ∖ {c(m)})",
			By(orderFacts[1], shortLeft, shortRight))
		open := a.Have(
			"The joined boundary consists of exactly the fixed darts of the joined pairing",
			"port_boundary(n + m, k) = port_open(U ∪ W, μ)",
			Simp(Fwd(set_basic.Extension.Inst[dart]())),
			Derive(func(a *Argument) {
				z := a.FixAs[dart]("z")
				fromOrder := a.Have(
					"The order contains each unmarked dart that is open on its side",
					"z ∈ port_boundary(n + m, k) ⇔ "+
						"(z ∈ port_darts(U) ∧ τ(z) = z ∧ z ≠ b(n)) ∨ (z ∈ port_darts(W) ∧ κ(z) = z ∧ z ≠ c(m))",
					trimmed.Rw(),
					left[1].Rw(),
					right[1].Rw(),
					Simp(Fwd(PortOpenDef)),
					BySets())
				fromPairing := a.Have(
					"A fixed joined dart lies on either side and is fixed by the joined pairing",
					"z ∈ port_open(U ∪ W, μ) ⇔ (z ∈ port_darts(U) ∨ z ∈ port_darts(W)) ∧ μ(z) = z",
					BySets(dartSets, PortOpenDef.At(V, μ)))
				a.Cases(a.TermAs[Bool]("z = b(n) ∨ z = c(m)"))
				a.When(
					"Neither bridge dart is fixed after joining",
					func(a *Argument, bridge Fact) {
						a.Do(BySets(bridge, marks, dartSets, fromOrder, fromPairing, forwardBridge, backwardBridge))
					})
				a.Otherwise(
					"Every other dart retains its fixed status from its own side",
					func(a *Argument, other Fact) {
						a.Do(BySets(other, fromOrder, fromPairing, leftRule.At(z), rightRule.At(z)))
					})
			}))
		leftRestrict := a.Have(
			"A joined flow restricts to the left with its bridge dart open",
			Statement{
				Binders: "∀f:(prod(num, num) → real).",
				Hypotheses: []string{
					"port_flow(U ∪ W, μ, port_boundary(n + m, k), f)",
				},
				Conclusion: "port_flow(U, τ, port_boundary(suc(n), b), f)",
			},
			Derive(func(a *Argument) {
				f := a.FixAs[Fun[dart, Real]]("f")
				whole := a.Assume()
				included := a.Have(
					"The left vertices belong to the joined carrier",
					"U ⊆ U ∪ W",
					BySets())
				compat := a.Have(
					"A closed left dart is closed in the joined boundary and its pair does not change",
					Statement{
						Binders: "∀z:prod(num, num).",
						Hypotheses: []string{
							"z ∈ port_darts(U)",
							"z ∉ port_boundary(suc(n), b)",
						},
						Conclusion: "z ∉ port_boundary(n + m, k) ∧ τ(z) = μ(z)",
					},
					Derive(func(a *Argument) {
						z := a.FixAs[dart]("z")
						closed := a.Assume()
						a.Do(BySets(closed, marks, shortLeft, dartSets, trimmed, rightDarts, leftRule.At(z)))
					}))
				a.Do(By(included, compat, whole, PortFlowRestrict.At(V, U, τ, μ, boundary, C, f)))
			}))
		rightRestrict := a.Have(
			"A joined flow restricts to the right with its bridge dart open",
			Statement{
				Binders: "∀f:(prod(num, num) → real).",
				Hypotheses: []string{
					"port_flow(U ∪ W, μ, port_boundary(n + m, k), f)",
				},
				Conclusion: "port_flow(W, κ, port_boundary(suc(m), c), f)",
			},
			Derive(func(a *Argument) {
				f := a.FixAs[Fun[dart, Real]]("f")
				whole := a.Assume()
				included := a.Have(
					"The right vertices belong to the joined carrier",
					"W ⊆ U ∪ W",
					BySets())
				compat := a.Have(
					"A closed right dart is closed in the joined boundary and its pair does not change",
					Statement{
						Binders: "∀z:prod(num, num).",
						Hypotheses: []string{
							"z ∈ port_darts(W)",
							"z ∉ port_boundary(suc(m), c)",
						},
						Conclusion: "z ∉ port_boundary(n + m, k) ∧ κ(z) = μ(z)",
					},
					Derive(func(a *Argument) {
						z := a.FixAs[dart]("z")
						closed := a.Assume()
						a.Do(BySets(closed, marks, shortRight, dartSets, trimmed, leftDarts, rightRule.At(z)))
					}))
				a.Do(By(included, compat, whole, PortFlowRestrict.At(V, W, κ, μ, boundary, D, f)))
			}))
		restrictions := a.Have(
			"Every joined flow restricts to both disks with opposite bridge values",
			Statement{
				Binders: "∀f:(prod(num, num) → real).",
				Hypotheses: []string{
					"port_flow(U ∪ W, μ, port_boundary(n + m, k), f)",
				},
				Conclusion: "port_flow(U, τ, port_boundary(suc(n), b), f) ∧ " +
					"port_flow(W, κ, port_boundary(suc(m), c), f) ∧ " +
					"f(b(n)) = -f(c(m))",
			},
			Derive(func(a *Argument) {
				f := a.FixAs[Fun[dart, Real]]("f")
				whole := a.Assume()
				internal := a.Have(
					"The left mark is a closed dart of the joined patch",
					"b(n) ∈ port_darts(U ∪ W) ∧ b(n) ∉ port_boundary(n + m, k)",
					BySets(dartSets, marks, trimmed, rightDarts))
				a.Do(By(
					whole,
					internal,
					forwardBridge,
					leftRestrict.At(f),
					rightRestrict.At(f),
					PortFlowDef.At(V, μ, boundary, f)))
			}))
		wasOpen := a.Have(
			"Each side boundary is contained in the openings of its own pairing",
			"port_boundary(suc(n), b) ⊆ port_open(U, τ) ∧ port_boundary(suc(m), c) ⊆ port_open(W, κ)",
			BySets(left[1], right[1]))
		disk := a.Have(
			"The two disk identities glue along the bridge to give the joined disk law",
			"port_disk(U ∪ W, μ, n + m, k)",
			By(
				finite,
				disjoint,
				leftMap,
				rightMap,
				left[0],
				right[0],
				wasOpen,
				left[2],
				right[2],
				orderFacts[2],
				orderFacts[3],
				restrictions,
				At(glueDisk, U, W, τ, κ, μ, n, m, b, c, k)))
		extends := a.Have(
			"Every balanced input for the joined boundary extends to a flow",
			"«Extends»(U ∪ W, μ, n + m, k)",
			Derive(func(a *Argument) {
				x := a.FixAs[Fun[Nat, Real]]("x")
				balance := a.Assume()
				p, q, blocks := a.Obtain2As[Fun[Nat, Real], Fun[Nat, Real]](
					"Complete both blocks with their balancing bridge values",
					"∃p q:(num → real). "+
						"    sum({i:num | i < suc(n)}, p) = &0 ∧ "+
						"    sum({i:num | i < suc(m)}, q) = &0 ∧ "+
						"    p(n) = -q(m) ∧ "+
						"    (∀i:num. i < n ⇒ p(i) = x(i)) ∧ "+
						"    (∀i:num. i < m ⇒ q(i) = x(n + i))",
					By(balance, At(completeBlocks, n, m, x)))
				inputs := a.Conjuncts(
					blocks,
					"balanced left completion",
					"balanced right completion",
					"opposite bridge values",
					"left input values",
					"right input values")
				f, fFlow := a.ObtainAs[Fun[dart, Real]](
					"Route the completed left input",
					"∃f:(prod(num, num) → real). "+
						"    port_flow(U, τ, port_boundary(suc(n), b), f) ∧ (∀i:num. i < suc(n) ⇒ f(b(i)) = p(i))",
					By(inputs[0], left[3].At(p)))
				g, gFlow := a.ObtainAs[Fun[dart, Real]](
					"Route the completed right input",
					"∃g:(prod(num, num) → real). "+
						"    port_flow(W, κ, port_boundary(suc(m), c), g) ∧ (∀i:num. i < suc(m) ⇒ g(c(i)) = q(i))",
					By(inputs[1], right[3].At(q)))
				fParts := a.Conjuncts(
					fFlow,
					"flow on the left",
					"interpolation at the left openings")
				gParts := a.Conjuncts(
					gFlow,
					"flow on the right",
					"interpolation at the right openings")
				bridge := a.Have(
					"The local flows take opposite values on the bridge",
					"f(b(n)) = -g(c(m))",
					By(Normalized, inputs[2], fParts[1].At(n), gParts[1].At(m), nat_order.LessThanSucClause))
				h, assembly := a.LetAs[Fun[dart, Real]](
					"h", "λz:prod(num, num). COND(z ∈ port_darts(U), f(z), g(z))")
				joinedFlow := a.Have(
					"The paired bridge allows the two flows to glue",
					"port_flow(U ∪ W, μ, port_boundary(n + m, k), h)",
					By(
						assembly,
						marks,
						leftMap,
						rightMap,
						fParts[0],
						gParts[0],
						disjoint,
						forwardBridge,
						backwardBridge,
						leftRule,
						rightRule,
						trimmed,
						bridge,
						At(glueFlows, U, W, τ, κ, μ, C, D, d, e, f, g)))
				leftValues := a.Have(
					"The assembled function reads the prescribed first block",
					"∀i:num. i < n ⇒ h(b(i)) = x(i)",
					Derive(func(a *Argument) {
						i := a.FixAs[Nat]("i")
						earlier := a.Assume()
						inRange := a.Have(
							"The left prefix position lies in the longer left list",
							"i < suc(n)",
							ByArith(earlier))
						onLeft := a.Have(
							"The left boundary position names a left dart",
							"b(i) ∈ port_darts(U)",
							BySets(inRange, leftDarts, PortBoundaryDef.At(nextN, b)))
						a.Do(By(earlier, inRange, onLeft, assembly, fParts[1].At(i), inputs[3].At(i)))
					}))
				rightValues := a.Have(
					"The assembled function reads the prescribed second block",
					"∀i:num. i < m ⇒ h(c(i)) = x(n + i)",
					Derive(func(a *Argument) {
						i := a.FixAs[Nat]("i")
						earlier := a.Assume()
						inRange := a.Have(
							"The right prefix position lies in the longer right list",
							"i < suc(m)",
							ByArith(earlier))
						offLeft := a.Have(
							"The right boundary position is outside the left dart carrier",
							"c(i) ∉ port_darts(U)",
							BySets(inRange, rightDarts, dartSets, PortBoundaryDef.At(nextM, c)))
						a.Do(By(Normalized, earlier, inRange, offLeft, assembly, gParts[1].At(i), inputs[4].At(i)))
					}))
				a.Take(h)
				a.Do(SplitConj(
					Case(
						"The two side flows form the joined flow",
						By(joinedFlow)),
					Case(
						"The joined index reads its appropriate block",
						Derive(func(a *Argument) {
							i := a.FixAs[Nat]("i")
							inRange := a.Assume()
							a.Cases(a.TermAs[Bool]("i < n"))
							a.When(
								"A first-block index reads the left flow",
								func(a *Argument, before Fact) {
									a.Do(By(Normalized, before, leftValues.At(i), orderFacts[2].At(i)))
								})
							a.Otherwise(
								"A second-block index reads the right flow at its shifted position",
								func(a *Argument, after Fact) {
									j := a.TermAs[Nat]("i - n")
									location := a.Have(
										"Subtracting the first length locates the index in the second block",
										"i - n < m ∧ n + (i - n) = i",
										ByArith(inRange, after))
									a.Do(By(Normalized, location, rightValues.At(j), orderFacts[3].At(j)))
								})
						})),
				))
			}))
		a.Take(k)
		a.Show(
			"The concatenation is a disk order of all fixed darts and extends every balanced input",
			By(orderFacts[0], open, disk, extends))
	})
}

func routingRotateIndex(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀n m i:num.",
		Hypotheses: []string{"i < m + n"},
		Conclusion: "«RotateIndex»(n, m, i) < n + m ∧ «RotateIndex»(m, n, «RotateIndex»(n, m, i)) = i",
	}, func(a *Argument, n, m, i *Expr[Nat], inRange Fact) {
		a.Cases(a.TermAs[Bool]("i < m"))
		a.When(
			"An index in the first rotated block moves up by the prefix length",
			func(b *Argument, first Fact) {
				step := b.Have(
					"The forward rotation reads the tail block",
					"«RotateIndex»(n, m, i) = n + i",
					By(first))
				inverse := b.Have(
					"The reverse rotation subtracts the offset from the tail block",
					"«RotateIndex»(m, n, n + i) = i",
					ByArith())
				b.Show(
					"The original index is in range and the reverse rotation recovers it",
					ByArith(first, step, inverse))
			})
		a.Otherwise(
			"An index in the second rotated block moves down by the tail length",
			func(b *Argument, second Fact) {
				step := b.Have(
					"The forward rotation reads the prefix block",
					"«RotateIndex»(n, m, i) = i - m",
					By(second))
				bound := b.Have(
					"Subtracting the tail length gives a prefix index",
					"i - m < n",
					ByArith(second, inRange))
				inverse := b.Have(
					"The reverse rotation restores the tail offset",
					"«RotateIndex»(m, n, i - m) = i",
					ByArith(second, bound))
				b.Show(
					"The original index is in range and the reverse rotation recovers it",
					ByArith(step, bound, inverse))
			})
	})
}

func routingRotateBijection(ctx *Script, rotateIndex *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(
		"∀n m:num. "+
			"    injective_on({i:num | i < m + n}, λi:num. «RotateIndex»(n, m, i)) ∧ "+
			"    image(λi:num. «RotateIndex»(n, m, i), {i:num | i < m + n}) = {i:num | i < n + m}",
		func(a *Argument, n, m *Expr[Nat]) {
			a.Do(SplitConj(
				Case(
					"Reversing the rotation recovers both original indices",
					Derive(func(b *Argument) {
						b.Do(Unfold(functions.InjectiveOnDef))
						x := b.FixAs[Nat]("x")
						y := b.FixAs[Nat]("y")
						same := b.Assume()
						b.Do(BySets(same, At(rotateIndex, n, m, x), At(rotateIndex, n, m, y)))
					})),
				Case(
					"Forward and reverse rotation fill exactly the original range",
					Derive(func(b *Argument) {
						b.Do(Simp(Fwd(set_basic.Extension.Inst[Nat]())))
						x := b.FixAs[Nat]("x")
						b.Iff()
						b.Forward(
							"An image point comes from an index in the rotated range",
							func(c *Argument, membership Fact) {
								i, occurs := c.ObtainAs[Nat](
									"Read the preimage index from the image membership",
									"∃i:num. i < m + n ∧ x = «RotateIndex»(n, m, i)",
									BySets(membership))
								c.Do(BySets(occurs, At(rotateIndex, n, m, i)))
							})
						b.Backward(
							"The reverse rotation gives a preimage for each original index",
							func(c *Argument, inRange Fact) {
								preimage := c.Have(
									"The reverse rotation lies in range and rotates forward to this index",
									"∃i:num. i < m + n ∧ x = «RotateIndex»(n, m, i)",
									Derive(func(d *Argument) {
										d.Take(d.TermAs[Nat]("«RotateIndex»(m, n, x)"))
										d.Do(BySets(inRange, At(rotateIndex, m, n, x)))
									}))
								c.Do(BySets(preimage))
							})
					})),
			))
		})
}

func routingRotateBoundary(
	ctx *Script,
	rotateIndex, rotateBijection *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀n m:num. ∀b:(num → prod(num, num)).",
		Hypotheses: []string{"injective_on({i:num | i < n + m}, b)"},
		Conclusion: "injective_on({i:num | i < m + n}, «RotateOrder») ∧ " +
			"port_boundary(m + n, «RotateOrder») = port_boundary(n + m, b) ∧ " +
			"(∀i:num. i < m ⇒ «RotateOrder»(i) = b(n + i)) ∧ " +
			"(∀i:num. i < n ⇒ «RotateOrder»(m + i) = b(i))",
	}, func(a *Argument, n, m *Expr[Nat], b *Arrow[Nat, dart], distinct Fact) {
		source := a.TermAs[Set[Nat]]("{i:num | i < m + n}")
		target := a.TermAs[Set[Nat]]("{i:num | i < n + m}")
		rotate := a.TermAs[Fun[Nat, Nat]]("λi:num. «RotateIndex»(n, m, i)")
		composition := a.Have(
			"The rotated enumeration composes the old enumeration with index rotation",
			"«RotateOrder» = b ∘ (λi:num. «RotateIndex»(n, m, i))",
			Simp(Fwd(functions.ComposeApply)),
			Funext(),
			Derive(func(c *Argument) {
				c.FixAs[Nat]("i")
				c.Cases(c.TermAs[Bool]("i < m"))
				c.When(
					"The first block reads the old tail",
					func(d *Argument, inTail Fact) { d.Do(By(inTail)) })
				c.Otherwise(
					"The second block reads the old prefix",
					func(d *Argument, afterTail Fact) { d.Do(By(afterTail)) })
			}))
		facts := a.Conjuncts(
			At(rotateBijection, n, m),
			"the index rotation separates positions",
			"its image is the original index set")
		inRange := a.Have(
			"Every rotated index is carried to an original index",
			"∀i:num. i ∈ {j:num | j < m + n} ⇒ «RotateIndex»(n, m, i) ∈ {j:num | j < n + m}",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				membership := c.Assume()
				c.Do(BySets(membership, At(rotateIndex, n, m, i)))
			}))
		a.Do(SplitConjAll(
			Case(
				"The composite separates positions",
				By(
					composition,
					distinct,
					facts[0],
					inRange,
					functions.InjectiveOnCompose.At(b, rotate, source, target))),
			Case(
				"The same darts occur because the index rotation is onto",
				Simp(
					Fwd(PortBoundaryDef),
					Fwd(composition),
					Fwd(set_image.ImageCompose.Inst(
						TypeBinder.BindA[Nat](), TypeBinder.BindB[Nat](), TypeBinder.BindC[dart]())),
					Fwd(facts[1])),
				Basic()),
			Case(
				"The first block is the old tail",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("i")
					rangeFact := c.Assume()
					c.Do(By(rangeFact))
				})),
			Case(
				"The second block is the old prefix",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("i")
					c.Assume()
					c.Do(ByArith())
				})),
		))
	})
}

func routingSwapSum(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀n m:num. ∀f g:(num → real).",
		Hypotheses: []string{
			"∀i:num. i ∈ {j:num | j < m} ⇒ g(i) = f(n + i)",
			"∀i:num. i ∈ {j:num | j < n} ⇒ g(m + i) = f(i)",
		},
		Conclusion: "sum({i:num | i < m + n}, g) = sum({i:num | i < n + m}, f)",
	}, func(a *Argument, n, m *Expr[Nat], f, g *Arrow[Nat, Real], tail, head Fact) {
		belowN := a.TermAs[Set[Nat]]("{i:num | i < n}")
		belowM := a.TermAs[Set[Nat]]("{i:num | i < m}")
		oldTail := a.TermAs[Fun[Nat, Real]]("λi:num. f(n + i)")
		newTail := a.TermAs[Fun[Nat, Real]]("λi:num. g(m + i)")
		first := a.Have(
			"The first block of the new list has the old tail sum",
			"sum({i:num | i < m}, g) = Σ_{i<m} f(n + i)",
			By(tail, real_sum.Congruence.At(belowM, g, oldTail)))
		second := a.Have(
			"The second block of the new list has the old prefix sum",
			"(Σ_{i<n} g(m + i)) = sum({i:num | i < n}, f)",
			By(head, real_sum.Congruence.At(belowN, newTail, f)))
		a.Show(
			"Moving the two blocks exchanges the two summands",
			By(
				first,
				second,
				real_sum.BelowSplit.At(m, n, g),
				real_sum.BelowSplit.At(n, m, f),
				real_construction.AddSym))
	})
}

func routingSwapArea(
	ctx *Script,
	swapSum, balancedSplit, congruence *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀n m:num. ∀x y p q:(num → real).",
		Hypotheses: []string{
			"sum({i:num | i < n + m}, x) = &0", "sum({i:num | i < n + m}, y) = &0",
			"∀i:num. i < m ⇒ p(i) = x(n + i) ∧ q(i) = y(n + i)",
			"∀i:num. i < n ⇒ p(m + i) = x(i) ∧ q(m + i) = y(i)",
		},
		Conclusion: "sum({i:num | i < m + n}, p) = &0 ∧ " +
			"sum({i:num | i < m + n}, q) = &0 ∧ " +
			"port_area(m + n, p, q) = port_area(n + m, x, y)",
	}, func(
		a *Argument,
		n, m *Expr[Nat],
		x, y, p, q *Arrow[Nat, Real],
		balancedX, balancedY, tail, head Fact,
	) {
		pValues := a.Have(
			"The exchanged x-blocks agree over their respective index sets",
			"(∀i:num. i ∈ {j:num | j < m} ⇒ p(i) = x(n + i)) ∧ (∀i:num. i ∈ {j:num | j < n} ⇒ p(m + i) = x(i))",
			BySets(tail, head))
		qValues := a.Have(
			"The exchanged y-blocks agree over their respective index sets",
			"(∀i:num. i ∈ {j:num | j < m} ⇒ q(i) = y(n + i)) ∧ (∀i:num. i ∈ {j:num | j < n} ⇒ q(m + i) = y(i))",
			BySets(tail, head))
		balancedP := a.Have(
			"Exchanging the x-blocks preserves their zero total",
			"sum({i:num | i < m + n}, p) = &0",
			By(pValues, balancedX, At(swapSum, n, m, x, p)))
		balancedQ := a.Have(
			"Exchanging the y-blocks preserves their zero total",
			"sum({i:num | i < m + n}, q) = &0",
			By(qValues, balancedY, At(swapSum, n, m, y, q)))
		xTail := a.TermAs[Fun[Nat, Real]]("λi:num. x(n + i)")
		yTail := a.TermAs[Fun[Nat, Real]]("λi:num. y(n + i)")
		pTail := a.TermAs[Fun[Nat, Real]]("λi:num. p(m + i)")
		qTail := a.TermAs[Fun[Nat, Real]]("λi:num. q(m + i)")
		areaPrefix := a.Have(
			"The area of the original prefix equals the new final block's area",
			"port_area(n, λi:num. p(m + i), λi:num. q(m + i)) = port_area(n, x, y)",
			By(head, At(congruence, n, pTail, qTail, x, y)))
		areaTail := a.Have(
			"The area of the original tail equals the new first block's area",
			"port_area(m, p, q) = port_area(m, λi:num. x(n + i), λi:num. y(n + i))",
			By(tail, At(congruence, m, p, q, xTail, yTail)))
		a.Do(SplitConjAll(
			Case(
				"The first rotated list remains balanced",
				By(balancedP)),
			Case(
				"The second rotated list remains balanced",
				By(balancedQ)),
			Case(
				"Balanced block areas add in either order",
				By(
					balancedX,
					balancedY,
					balancedP,
					balancedQ,
					areaPrefix,
					areaTail,
					At(balancedSplit, n, m, x, y),
					At(balancedSplit, m, n, p, q),
					real_construction.AddSym)),
		))
	})
}

func routingRotateDisk(ctx *Script, swapArea *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n m:num. " +
			"∀b k:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)", "injective_on({i:num | i < n + m}, b)",
			"port_boundary(n + m, b) ⊆ port_open(V, σ)", "port_boundary(m + n, k) = port_boundary(n + m, b)",
			"∀i:num. i < m ⇒ k(i) = b(n + i)", "∀i:num. i < n ⇒ k(m + i) = b(i)", "port_disk(V, σ, n + m, b)",
		},
		Conclusion: "port_disk(V, σ, m + n, k)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		n, m *Expr[Nat],
		b, k *Arrow[Nat, dart],
		mapped, injective, openings, sameBoundary, tail, head, disk Fact,
	) {
		before := a.TermAs[Nat]("n + m")
		after := a.TermAs[Nat]("m + n")
		identity := a.Have(
			"Every pair of flows obeys the disk law in the rotated order",
			Statement{
				Binders: "∀f g:(prod(num, num) → real).",
				Hypotheses: []string{
					"port_flow(V, σ, port_boundary(m + n, k), f)",
					"port_flow(V, σ, port_boundary(m + n, k), g)",
				},
				Conclusion: "port_total(V, f, g) = port_area(m + n, λi:num. f(k(i)), λi:num. g(k(i)))",
			},
			Derive(func(c *Argument) {
				f := c.FixAs[Fun[dart, Real]]("f")
				g := c.FixAs[Fun[dart, Real]]("g")
				current := c.Assume()
				old := c.Have(
					"The same flows obey the equations on the same boundary set",
					"port_flow(V, σ, port_boundary(n + m, b), f) ∧ port_flow(V, σ, port_boundary(n + m, b), g)",
					By(Normalized, current, sameBoundary))
				x := c.TermAs[Fun[Nat, Real]]("λi:num. f(b(i))")
				y := c.TermAs[Fun[Nat, Real]]("λi:num. g(b(i))")
				p := c.TermAs[Fun[Nat, Real]]("λi:num. f(k(i))")
				q := c.TermAs[Fun[Nat, Real]]("λi:num. g(k(i))")
				balance := c.Have(
					"The two lists in their original order are balanced",
					"Σ_{i<n + m} f(b(i)) = &0 ∧ Σ_{i<n + m} g(b(i)) = &0",
					By(
						mapped,
						injective,
						openings,
						old,
						PortFlowTerminalSum.At(V, σ, before, b, f),
						PortFlowTerminalSum.At(V, σ, before, b, g)))
				blocks := c.Have(
					"The new lists have the same two blocks in exchanged order",
					"(∀i:num. i < m ⇒ f(k(i)) = f(b(n + i)) ∧ g(k(i)) = g(b(n + i))) ∧ "+
						"(∀i:num. i < n ⇒ f(k(m + i)) = f(b(i)) ∧ g(k(m + i)) = g(b(i)))",
					By(Normalized, tail, head))
				original := c.Have(
					"The original boundary reads the patch area",
					"port_total(V, f, g) = port_area(n + m, λi:num. f(b(i)), λi:num. g(b(i)))",
					By(old, disk, PortDiskDef.At(V, σ, before, b)))
				c.Do(By(original, balance, blocks, At(swapArea, n, m, x, y, p, q)))
			}))
		a.Show(
			"The disk law is unchanged by the rotation",
			By(identity, PortDiskDef.At(V, σ, after, k)))
	})
}

func routingRotateExtension(ctx *Script, rotateIndex, swapSum *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n m:num. " +
			"∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_boundary(m + n, «RotateOrder») = port_boundary(n + m, b)", "«Extends»(V, σ, n + m, b)",
		},
		Conclusion: "«Extends»(V, σ, m + n, «RotateOrder»)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		n, m *Expr[Nat],
		b *Arrow[Nat, dart],
		same, original Fact,
	) {
		x := a.FixAs[Fun[Nat, Real]]("x")
		balance := a.Assume()
		y, reindex := a.LetAs[Fun[Nat, Real]]("y", "λi:num. x(«RotateIndex»(m, n, i))")
		positions := a.Have(
			"Reading the new list in the old order exchanges the blocks in reverse",
			"(∀i:num. i ∈ {j:num | j < n} ⇒ y(i) = x(m + i)) ∧ (∀i:num. i ∈ {j:num | j < m} ⇒ y(n + i) = x(i))",
			SplitConj(
				Case(
					"The old first block is the new tail",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						member := c.Assume()
						guard := c.Have(
							"The first block precedes its endpoint",
							"i < n",
							BySets(member))
						c.Do(By(reindex, guard))
					})),
				Case(
					"The old tail is the new first block",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						c.Assume()
						c.Do(ByArith(reindex))
					})),
			))
		balanced := a.Have(
			"Reading the assignment in the old order preserves its zero total",
			"sum({i:num | i < n + m}, y) = &0",
			By(positions, balance, At(swapSum, m, n, x, y)))
		f, routed := a.ObtainAs[Fun[dart, Real]](
			"Route the same assignment in the original boundary order",
			"∃f:(prod(num, num) → real). "+
				"    port_flow(V, σ, port_boundary(n + m, b), f) ∧ (∀i:num. i < n + m ⇒ f(b(i)) = y(i))",
			By(balanced, original.At(y)))
		values := a.Conjuncts(
			routed,
			"the original boundary flow",
			"the values in the original order")
		a.Take(f)
		a.Do(SplitConj(
			Case(
				"The flow is valid for the same boundary set",
				By(same, values[0])),
			Case(
				"Rotating back recovers every requested input value",
				Derive(func(c *Argument) {
					i := c.FixAs[Nat]("i")
					inRange := c.Assume()
					index := c.TermAs[Nat]("«RotateIndex»(n, m, i)")
					inverse := c.Have(
						"The original index is in range and reverses back to the rotated index",
						"«RotateIndex»(n, m, i) < n + m ∧ «RotateIndex»(m, n, «RotateIndex»(n, m, i)) = i",
						By(inRange, At(rotateIndex, n, m, i)))
					order := c.Have(
						"The rotated slot names the dart of that original index",
						"«RotateOrder»(i) = b(«RotateIndex»(n, m, i))",
						Derive(func(d *Argument) {
							d.Cases(d.TermAs[Bool]("i < m"))
							d.When(
								"The first block reads the old tail",
								func(e *Argument, guard Fact) { e.Do(By(guard)) })
							d.Otherwise(
								"The second block reads the old prefix",
								func(e *Argument, guard Fact) { e.Do(By(guard)) })
						}))
					c.Do(By(inverse, order, reindex, values[1].At(index)))
				})),
		))
	})
}

func routingMoveLast(
	ctx *Script,
	rotateBoundary, rotateDisk, rotateExtension *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀L:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)", "injective_on({i:num | i < L}, b)", "port_boundary(L, b) ⊆ port_open(V, σ)",
			"d ∈ port_boundary(L, b)", "port_disk(V, σ, L, b)", "«Extends»(V, σ, L, b)",
		},
		Conclusion: "∃n:num. ∃k:(num → prod(num, num)). " +
			"    L = n + 1 ∧ " +
			"    k(n) = d ∧ " +
			"    injective_on({i:num | i < n + 1}, k) ∧ " +
			"    port_boundary(n + 1, k) = port_boundary(L, b) ∧ " +
			"    port_disk(V, σ, n + 1, k) ∧ " +
			"    «Extends»(V, σ, n + 1, k)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		L *Expr[Nat],
		b *Arrow[Nat, dart],
		d *Expr[dart],
		mapped, injective, opens, marked, disk, extends Fact,
	) {
		_, located := a.ObtainAs[Nat](
			"Locate the marked dart in the old order",
			"∃j:num. j < L ∧ b(j) = d",
			BySets(marked, PortBoundaryDef.At(L, b)))
		p, cut := a.LetAs[Nat]("p", "j + 1")
		q, remainder := a.LetAs[Nat]("q", "L - p")
		k, rotated := a.LetAs[Fun[Nat, dart]]("k", "λi:num. COND(i < q, b(p + i), b(i - q))")
		lengths := a.Have(
			"The cut is immediately after the marked dart, and both orders have the old length",
			"p + q = L ∧ q + p = L ∧ q + j + 1 = L ∧ j < p",
			ByArith(located, cut, remainder))
		rotates := a.Have(
			"Swapping the two blocks gives the same list of darts without repetitions",
			"injective_on({i:num | i < q + p}, k) ∧ "+
				"port_boundary(q + p, k) = port_boundary(p + q, b) ∧ "+
				"(∀i:num. i < q ⇒ k(i) = b(p + i)) ∧ "+
				"(∀i:num. i < p ⇒ k(q + i) = b(i))",
			By(Normalized, rotated, lengths, injective, At(rotateBoundary, p, q, b)))
		rotation := a.Conjuncts(
			rotates,
			"the rotated indices are distinct",
			"the opening set is unchanged",
			"the first block is the old tail",
			"the second block is the old prefix")
		stillDisk := a.Have(
			"Rotation preserves the disk identity",
			"port_disk(V, σ, q + p, k)",
			By(
				Normalized,
				mapped,
				injective,
				opens,
				lengths,
				disk,
				rotation[1],
				rotation[2],
				rotation[3],
				At(rotateDisk, V, σ, p, q, b, k)))
		stillExtends := a.Have(
			"Rotation preserves extension of every balanced assignment",
			"«Extends»(V, σ, q + p, k)",
			By(Normalized, extends, rotated, lengths, rotation[1], At(rotateExtension, V, σ, p, q, b)))
		a.Take(a.TermAs[Nat]("q + j"))
		a.Take(k)
		a.Do(SplitConjAll(
			Case(
				"There are still L positions",
				By(lengths)),
			Case(
				"The marked dart now ends the second block",
				ByArith(rotated, located)),
			Case(
				"The rotated order remains injective",
				By(lengths, rotation[0])),
			Case(
				"The rotated order enumerates the original opening set",
				By(Normalized, lengths, rotation[1])),
			Case(
				"The new boundary has the disk identity",
				By(Normalized, lengths, stillDisk)),
			Case(
				"The new boundary extends every balanced input",
				By(Normalized, lengths, stillExtends)),
		))
	})
}

// routingJoinDisks: two supported disks joined across a bridge give a
// supported disk — each disk order is rotated to end at its bridge dart, the
// two pairings are joined at the bridge, and the orders are glued there.
func routingJoinDisks(
	ctx *Script,
	dartPartition, joinPairings, moveLast, glueReady *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀S U W:set(num). ∀ρ:(prod(num, num) → prod(num, num)). ∀d e:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(S, ρ)",
			"S = U ∪ W",
			"disjoint(U, W)",
			"d ∈ port_darts(U)",
			"e ∈ port_darts(W)",
			"ρ(d) = e",
			"ρ(e) = d",
			"«SupportedDisk»(U, port_internal(U, ρ))",
			"«SupportedDisk»(W, port_internal(W, ρ))",
		},
		Conclusion: "«SupportedDisk»(S, ρ)",
	}, func(
		a *Argument,
		S, U, W *Expr[Set[Nat]],
		ρ *Arrow[dart, dart],
		d, e *Expr[dart],
		mapped, partition, disjoint, dLeft, eRight, forward, backward, leftSupported, rightSupported Fact,
	) {
		τ, n, b, left := a.Unpack3As[Fun[dart, dart], Nat, Fun[Nat, dart]](leftSupported, "τ", "n", "b")
		κ, m, c, right := a.Unpack3As[Fun[dart, dart], Nat, Fun[Nat, dart]](rightSupported, "κ", "m", "c")
		leftDisk := a.Conjuncts(
			left,
			"τ is a port map on U",
			"τ keeps the internal pairs of ρ on U or fixes their darts",
			"b lists distinct darts",
			"b lists exactly the open darts of τ",
			"the area of U with τ is read along b",
			"every balanced list along b extends to a flow of τ")
		rightDisk := a.Conjuncts(
			right,
			"κ is a port map on W",
			"κ keeps the internal pairs of ρ on W or fixes their darts",
			"c lists distinct darts",
			"c lists exactly the open darts of κ",
			"the area of W with κ is read along c",
			"every balanced list along c extends to a flow of κ")
		finite := a.Have(
			"The patch has finitely many vertices",
			"finite(S)",
			By(mapped, PortMapOnDef.At(S, ρ)))
		darts := a.Have(
			"The side dart sets are disjoint",
			"disjoint(port_darts(U), port_darts(W))",
			By(disjoint, At(dartPartition, U, W)))
		leftFixed := a.Have(
			"The bridge pair is no internal pair of U, so τ fixes its left dart",
			"τ(d) = d",
			BySets(darts, dLeft, eRight, forward, leftDisk[1], PortInternalDef.At(U, ρ, d)))
		rightFixed := a.Have(
			"The bridge pair is no internal pair of W, so κ fixes its right dart",
			"κ(e) = e",
			BySets(darts, dLeft, eRight, backward, rightDisk[1], PortInternalDef.At(W, ρ, e)))
		leftSupport := a.Have(
			"τ keeps pairs of ρ or fixes their darts",
			"«Supported»(U, ρ, τ)",
			Derive(func(a *Argument) {
				z := a.FixAs[dart]("z")
				side := a.Assume()
				a.Show(
					"an internal pair of U is a pair of ρ",
					By(side, leftDisk[1], PortInternalDef.At(U, ρ, z)))
			}))
		rightSupport := a.Have(
			"κ keeps pairs of ρ or fixes their darts",
			"«Supported»(W, ρ, κ)",
			Derive(func(a *Argument) {
				z := a.FixAs[dart]("z")
				side := a.Assume()
				a.Show(
					"an internal pair of W is a pair of ρ",
					By(side, rightDisk[1], PortInternalDef.At(W, ρ, z)))
			}))
		leftOpenings := a.Have(
			"b lists open darts of τ, among them the fixed left bridge dart",
			"port_boundary(n, b) ⊆ port_open(U, τ) ∧ d ∈ port_boundary(n, b)",
			BySets(dLeft, leftFixed, leftDisk[3], PortOpenDef.At(U, τ)))
		rightOpenings := a.Have(
			"c lists open darts of κ, among them the fixed right bridge dart",
			"port_boundary(m, c) ⊆ port_open(W, κ) ∧ e ∈ port_boundary(m, c)",
			BySets(eRight, rightFixed, rightDisk[3], PortOpenDef.At(W, κ)))
		l, bLast, leftLast := a.Obtain2As[Nat, Fun[Nat, dart]](
			"Rotate the left order so that the bridge dart comes last",
			"∃l:num. ∃b':(num → prod(num, num)). "+
				"    n = l + 1 ∧ "+
				"    b'(l) = d ∧ "+
				"    injective_on({i:num | i < l + 1}, b') ∧ "+
				"    port_boundary(l + 1, b') = port_boundary(n, b) ∧ "+
				"    port_disk(U, τ, l + 1, b') ∧ "+
				"    «Extends»(U, τ, l + 1, b')",
			By(leftDisk[0], leftDisk[2], leftOpenings, leftDisk[4], leftDisk[5], At(moveLast, U, τ, n, b, d)))
		r, cLast, rightLast := a.Obtain2As[Nat, Fun[Nat, dart]](
			"Rotate the right order so that the bridge dart comes last",
			"∃r:num. ∃c':(num → prod(num, num)). "+
				"    m = r + 1 ∧ "+
				"    c'(r) = e ∧ "+
				"    injective_on({i:num | i < r + 1}, c') ∧ "+
				"    port_boundary(r + 1, c') = port_boundary(m, c) ∧ "+
				"    port_disk(W, κ, r + 1, c') ∧ "+
				"    «Extends»(W, κ, r + 1, c')",
			By(
				rightDisk[0],
				rightDisk[2],
				rightOpenings,
				rightDisk[4],
				rightDisk[5],
				At(moveLast, W, κ, m, c, e)))
		leftReady := a.Have(
			"The rotated left order is a disk order of τ",
			"«DiskOrder»(U, τ, suc(l), b')",
			By(Normalized, leftDisk[3], leftLast, nat_arith.Add1.At(l)))
		rightReady := a.Have(
			"The rotated right order is a disk order of κ",
			"«DiskOrder»(W, κ, suc(r), c')",
			By(Normalized, rightDisk[3], rightLast, nat_arith.Add1.At(r)))
		μ, joined := a.LetAs[Fun[dart, dart]](
			"μ", "λz:prod(num, num). «JoinPair»(port_darts(U), port_darts(W), τ, κ, d, e, z)")
		pairing := a.Have(
			"Joining the bridge darts gives a supported port map that keeps the side pairs elsewhere",
			"port_map_on(S, μ) ∧ "+
				"«Supported»(S, ρ, μ) ∧ "+
				"μ(d) = e ∧ "+
				"μ(e) = d ∧ "+
				"(∀z:prod(num, num). z ∈ port_darts(U) ∧ z ≠ d ⇒ μ(z) = τ(z)) ∧ "+
				"(∀z:prod(num, num). z ∈ port_darts(W) ∧ z ≠ e ⇒ μ(z) = κ(z))",
			joined.Rw(),
			By(
				finite,
				partition,
				disjoint,
				leftDisk[0],
				rightDisk[0],
				dLeft,
				eRight,
				leftFixed,
				rightFixed,
				forward,
				backward,
				leftSupport,
				rightSupport,
				At(joinPairings, S, U, W, ρ, τ, κ, d, e)))
		order, glued := a.ObtainAs[Fun[Nat, dart]](
			"Glue the two disk orders along the bridge",
			"∃k:(num → prod(num, num)). «DiskOrder»(U ∪ W, μ, l + r, k)",
			By(
				pairing,
				partition,
				leftDisk[0],
				rightDisk[0],
				disjoint,
				leftReady,
				rightReady,
				leftLast,
				rightLast,
				At(glueReady, U, W, τ, κ, μ, l, r, bLast, cLast)))
		a.Take(μ)
		a.Take(a.TermAs[Nat]("l + r"))
		a.Take(order)
		a.Show(
			"The glued order is a disk order of a supported pairing of S",
			By(Normalized, partition, pairing, glued))
	})
}

func routingConnectedDisk(
	ctx *Script,
	splitGraph, bridgeDarts, singleton, joinDisks *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{"V ≠ ∅", "port_map_on(V, σ)", "graph_connected(V, port_simple(σ))"},
		Conclusion: "«SupportedDisk»(V, σ)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		nonempty, mapped, connected Fact,
	) {
		count := a.TermAs[Nat]("card(V)")
		predicate := a.TermAs[Set[Nat]]("λsize:num. ∀S:set(num). ∀ρ:(prod(num, num) → prod(num, num)). " +
			"    S ≠ ∅ ∧ port_map_on(S, ρ) ∧ graph_connected(S, port_simple(ρ)) ∧ card(S) = size ⇒ " +
			"    «SupportedDisk»(S, ρ)")
		atSize := a.Have(
			"Every connected patch of this size has a supported disk pairing",
			Statement{
				Binders: "∀S:set(num). ∀ρ:(prod(num, num) → prod(num, num)).",
				Hypotheses: []string{
					"S ≠ ∅",
					"port_map_on(S, ρ)",
					"graph_connected(S, port_simple(ρ))",
					"card(S) = card(V)",
				},
				Conclusion: "«SupportedDisk»(S, ρ)",
			},
			ByInduction(nat_order.StrongInduction.At(predicate, count),
				Case(
					"A singleton is a disk and a larger patch splits across a bridge",
					Derive(func(b *Argument) {
						b.FixAs[Nat]("size")
						smaller := b.Assume()
						S := b.FixAs[Set[Nat]]("S")
						ρ := b.FixAs[Fun[dart, dart]]("ρ")
						given := b.Conjuncts(
							b.Assume(),
							"the patch is nonempty",
							"its pairing is a port map",
							"its projection is connected",
							"it has the current size")
						finite := b.Have(
							"The vertex set of a port map is finite",
							"finite(S)",
							By(given[1], PortMapOnDef.At(S, ρ)))
						b.Cases(b.TermAs[Bool]("1 < size"))
						b.Otherwise(
							"One vertex is a disk in its four-port order",
							func(c *Argument, small Fact) {
								sizeBound := c.Have(
									"The nonempty patch has at most one vertex",
									"card(S) ≤ 1",
									ByArith(given[3], small))
								v, included := c.ObtainAs[Nat](
									"Enclose this carrier in a singleton",
									"∃v:num. S ⊆ {v}",
									By(finite, sizeBound, cardinality.AtMostOneIffInSingleton.At(S)))
								isSingleton := c.Have(
									"A nonempty subset of a singleton equals it",
									"S = {v}",
									BySets(given[0], included))
								c.Take(c.TermAs[Fun[dart, dart]]("λd:prod(num, num). d"))
								c.Take(c.TermAs[Nat]("4"))
								c.Take(c.TermAs[Fun[Nat, dart]]("λi:num. (v, i)"))
								c.Show(
									"The identity pairing and the four ports of v form a disk",
									By(isSingleton, At(singleton, v)))
							})
						b.When(
							"Cut a larger patch across a bridge and join the disks induction gives its two sides",
							func(c *Argument, large Fact) {
								project := c.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(ρ)")
								simple := c.Have(
									"The port projection is a simple graph",
									"simple_graph_on(S, port_simple(ρ))",
									By(given[1], PortProjection.At(S, ρ)))
								larger := c.Have(
									"The patch has more than one vertex",
									"1 < card(S)",
									ByArith(given[3], large))
								U, W, u, v, cut := c.Obtain4As[Set[Nat], Set[Nat], Nat, Nat](
									"Split across an original edge between two proper connected sides",
									"∃U W:set(num). ∃u v:num. "+
										"    U ⊊ S ∧ "+
										"    W ⊊ S ∧ "+
										"    U ∪ W = S ∧ "+
										"    disjoint(U, W) ∧ "+
										"    u ∈ U ∧ "+
										"    v ∈ W ∧ "+
										"    port_simple(ρ, u, v) ∧ "+
										"    graph_connected(U, port_simple(ρ)) ∧ "+
										"    graph_connected(W, port_simple(ρ))",
									By(finite, simple, given[2], larger, At(splitGraph, S, project)))
								partition := c.Have(
									"The two sides cover the patch and are disjoint subsets",
									"U ⊆ S ∧ W ⊆ S ∧ S = U ∪ W ∧ disjoint(U, W)",
									BySets(cut))
								d, e, bridge := c.Obtain2As[dart, dart](
									"Realize the crossing edge by a pair of original darts",
									"∃d e:prod(num, num). d ∈ port_darts(U) ∧ e ∈ port_darts(W) ∧ ρ(d) = e ∧ ρ(e) = d",
									By(given[1], partition, cut, At(bridgeDarts, S, U, W, ρ, u, v)))
								leftSize := c.Have(
									"The left side is nonempty and strictly smaller",
									"U ≠ ∅ ∧ card(U) < size",
									BySets(cut, finite, given[3], cardinality.CardPsubset.At(U, S)))
								rightSize := c.Have(
									"The right side is nonempty and strictly smaller",
									"W ≠ ∅ ∧ card(W) < size",
									BySets(cut, finite, given[3], cardinality.CardPsubset.At(W, S)))
								leftPatch := c.Have(
									"The internal pairs of the left side make it a connected patch",
									"port_map_on(U, port_internal(U, ρ)) ∧ graph_connected(U, port_simple(port_internal(U, ρ)))",
									By(given[1], partition, cut, PortInternalMap.At(S, U, ρ), At(PortInternalConnected, S, U, ρ)))
								rightPatch := c.Have(
									"The internal pairs of the right side make it a connected patch",
									"port_map_on(W, port_internal(W, ρ)) ∧ graph_connected(W, port_simple(port_internal(W, ρ)))",
									By(given[1], partition, cut, PortInternalMap.At(S, W, ρ), At(PortInternalConnected, S, W, ρ)))
								internalU := c.TermAs[Fun[dart, dart]]("port_internal(U, ρ)")
								internalW := c.TermAs[Fun[dart, dart]]("port_internal(W, ρ)")
								leftDisk := c.Have(
									"Induction gives the left side a supported disk",
									"«SupportedDisk»(U, port_internal(U, ρ))",
									By(leftSize, leftPatch, smaller.At(c.TermAs[Nat]("card(U)"), U, internalU)))
								rightDisk := c.Have(
									"Induction gives the right side a supported disk",
									"«SupportedDisk»(W, port_internal(W, ρ))",
									By(rightSize, rightPatch, smaller.At(c.TermAs[Nat]("card(W)"), W, internalW)))
								c.Show(
									"The two disks joined across the bridge give a supported disk of the patch",
									By(given[1], partition, bridge, leftDisk, rightDisk, At(joinDisks, S, U, W, ρ, d, e)))
							})
					}))))
		a.Show(
			"Read the induction at the patch itself",
			By(nonempty, mapped, connected, atSize.At(V, σ)))
	})
}

func routingSelectOpenings(ctx *Script, moveLast, dropLast *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀τ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, τ)", "C ⊆ port_boundary(n, b)", "port_boundary(n, b) ⊆ port_open(V, τ)",
			"injective_on({i:num | i < n}, b)", "port_disk(V, τ, n, b)", "«Extends»(V, τ, n, b)",
		},
		Conclusion: "∃k:num. ∃c:(num → prod(num, num)). " +
			"    port_boundary(k, c) = C ∧ " +
			"    injective_on({i:num | i < k}, c) ∧ " +
			"    port_disk(V, τ, k, c) ∧ " +
			"    «Extends»(V, τ, k, c)",
	}, func(
		a *Argument, V *Expr[Set[Nat]], τ *Arrow[dart, dart], C *Expr[Set[dart]],
		n *Expr[Nat], b *Arrow[Nat, dart], mapped, includes, fixed, injective, disk, extends Fact,
	) {
		byLength := a.TermAs[Set[Nat]]("λL:num. ∀order:(num → prod(num, num)). " +
			"    port_map_on(V, τ) ∧ " +
			"    C ⊆ port_boundary(L, order) ∧ " +
			"    port_boundary(L, order) ⊆ port_open(V, τ) ∧ " +
			"    injective_on({i:num | i < L}, order) ∧ " +
			"    port_disk(V, τ, L, order) ∧ " +
			"    «Extends»(V, τ, L, order) ⇒ " +
			"    ∃k:num. ∃c:(num → prod(num, num)). " +
			"        port_boundary(k, c) = C ∧ " +
			"        injective_on({i:num | i < k}, c) ∧ " +
			"        port_disk(V, τ, k, c) ∧ " +
			"        «Extends»(V, τ, k, c)")
		selectAtLength := a.Have(
			"At the length of the supplied order, keep only the prescribed "+
				"openings in an order that still routes and preserves area",
			Statement{
				Binders: "∀order:(num → prod(num, num)).",
				Hypotheses: []string{
					"port_map_on(V, τ)",
					"C ⊆ port_boundary(n, order)",
					"port_boundary(n, order) ⊆ port_open(V, τ)",
					"injective_on({i:num | i < n}, order)",
					"port_disk(V, τ, n, order)",
					"«Extends»(V, τ, n, order)",
				},
				Conclusion: "∃k:num. ∃c:(num → prod(num, num)). " +
					"    port_boundary(k, c) = C ∧ " +
					"    injective_on({i:num | i < k}, c) ∧ " +
					"    port_disk(V, τ, k, c) ∧ " +
					"    «Extends»(V, τ, k, c)",
			},
			ByInduction(nat_order.StrongInduction.At(byLength, n),
				Case(
					"Each unused opening can be moved last and closed before applying the shorter case",
					Derive(func(c *Argument) {
						length := c.FixAs[Nat]("L")
						shorter := c.Assume()
						order := c.FixAs[Fun[Nat, dart]]("order")
						ready := c.Conjuncts(
							c.Assume(),
							"the pairing is a port map",
							"the order contains the selected openings",
							"the order uses only fixed darts",
							"its indices are distinct",
							"its area gives the patch area",
							"it extends each balanced input")
						c.Cases(c.TermAs[Bool]("C = port_boundary(L, order)"))
						c.When(
							"When all openings are selected the existing order is the witness",
							func(d *Argument, equal Fact) {
								d.Take(length)
								d.Take(order)
								d.Do(By(equal, ready[3], ready[4], ready[5]))
							})
						c.Otherwise(
							"Close any unused opening and continue with the shortened order",
							func(d *Argument, strict Fact) {
								unused, unselected := d.ObtainAs[dart](
									"Choose an opening outside the selected set",
									"∃unused:prod(num, num). unused ∈ port_boundary(L, order) ∧ unused ∉ C",
									BySets(strict, ready[1]))
								opening := d.Conjuncts(
									unselected,
									"it occurs in the current order",
									"the selected set omits it")
								last, rotated, still := d.Obtain2As[Nat, Fun[Nat, dart]](
									"Rotate the unused opening to the final slot",
									"∃last:num. ∃rotated:(num → prod(num, num)). "+
										"    L = last + 1 ∧ "+
										"    rotated(last) = unused ∧ "+
										"    injective_on({i:num | i < last + 1}, rotated) ∧ "+
										"    port_boundary(last + 1, rotated) = port_boundary(L, order) ∧ "+
										"    port_disk(V, τ, last + 1, rotated) ∧ "+
										"    «Extends»(V, τ, last + 1, rotated)",
									By(
										ready[0],
										ready[3],
										ready[2],
										opening[0],
										ready[4],
										ready[5],
										At(moveLast, V, τ, length, order, unused)))
								complete := d.TermAs[Set[dart]]("port_boundary(suc(last), rotated)")
								rotatedFacts := d.Have(
									"The rotation has the same complete boundary, fixed darts and disk properties",
									"port_boundary(suc(last), rotated) = port_boundary(L, order) ∧ "+
										"port_boundary(suc(last), rotated) ⊆ port_open(V, τ) ∧ "+
										"injective_on({i:num | i < suc(last)}, rotated) ∧ "+
										"port_disk(V, τ, suc(last), rotated) ∧ "+
										"«Extends»(V, τ, suc(last), rotated)",
									By(Normalized, still, ready[2], nat_arith.Add1.At(last)))
								short := d.Have(
									"Deleting the last slot leaves a shorter disk and extension order",
									"port_boundary(last, rotated) = port_boundary(suc(last), rotated) ∖ {rotated(last)} ∧ "+
										"injective_on({i:num | i < last}, rotated) ∧ "+
										"port_disk(V, τ, last, rotated) ∧ "+
										"«Extends»(V, τ, last, rotated)",
									By(ready[0], rotatedFacts, At(dropLast, V, τ, complete, last, rotated)))
								removed := d.Have(
									"The shortened order removes just the unused dart from the old boundary",
									"port_boundary(last, rotated) = port_boundary(L, order) ∖ {unused}",
									By(short, rotatedFacts, still))
								kept := d.Have(
									"All selected openings remain and every remaining dart is fixed",
									"C ⊆ port_boundary(last, rotated) ∧ port_boundary(last, rotated) ⊆ port_open(V, τ)",
									BySets(removed, opening[1], ready[1], ready[2]))
								less := d.Have(
									"The shortened length is strictly smaller",
									"last < L",
									ByArith(still))
								d.Do(By(shorter.At(last, rotated), less, kept, ready[0], short))
							})
					}))))
		a.Show(
			"Apply selection at the length of the supplied order",
			By(selectAtLength.At(b), mapped, includes, fixed, injective, disk, extends))
	})
}

func routingDropOpening(
	ctx *Script,
	dropBoundary, fixedOpening, dropArea *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀τ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, τ)", "C = port_boundary(suc(n), b)", "C ⊆ port_open(V, τ)",
			"injective_on({i:num | i < suc(n)}, b)", "port_disk(V, τ, suc(n), b)", "«Extends»(V, τ, suc(n), b)",
		},
		Conclusion: "port_boundary(n, b) = C ∖ {b(n)} ∧ " +
			"injective_on({i:num | i < n}, b) ∧ " +
			"port_disk(V, τ, n, b) ∧ " +
			"«Extends»(V, τ, n, b)",
	}, func(
		a *Argument, V *Expr[Set[Nat]], τ *Arrow[dart, dart], C *Expr[Set[dart]],
		n *Expr[Nat], b *Arrow[Nat, dart], mapped, complete, openings, injective, disk, extends Fact,
	) {
		next := a.TermAs[Nat]("suc(n)")
		last := a.TermAs[dart]("b(n)")
		prefix := a.TermAs[Set[Nat]]("{i:num | i < n}")
		indices := a.TermAs[Set[Nat]]("{i:num | i < suc(n)}")
		deleteLast := a.Have(
			"Deleting the final slot removes exactly its dart from the boundary",
			"b(n) ∈ C ∧ port_boundary(n, b) = C ∖ {b(n)}",
			By(complete, injective, At(dropBoundary, n, b)))
		removed := a.Conjuncts(
			deleteLast,
			"the final dart belongs to the larger boundary",
			"the smaller boundary deletes that dart")
		fixed := a.Have(
			"The removed dart belongs to the patch and is fixed by its pairing",
			"b(n) ∈ port_darts(V) ∧ τ(b(n)) = b(n)",
			BySets(removed[0], openings, PortOpenDef.At(V, τ)))
		shortIndices := a.Have(
			"The short index range is included in the original one",
			"{i:num | i < n} ⊆ {i:num | i < suc(n)}",
			BySets(nat_order.LessThanSucClause))
		a.Do(SplitConjAll(
			Case(
				"The new boundary omits the last dart",
				By(removed[1])),
			Case(
				"The original injectivity restricts to the shorter range",
				By(shortIndices, injective, functions.InjectiveOnSubset.At(b, prefix, indices))),
			Case(
				"Suppressing the last fixed dart leaves the disk identity",
				Derive(func(c *Argument) {
					identity := c.Have(
						"Flows on the shorter boundary obey its area identity",
						Statement{
							Binders: "∀x y:(prod(num, num) → real).",
							Hypotheses: []string{
								"port_flow(V, τ, port_boundary(n, b), x)",
								"port_flow(V, τ, port_boundary(n, b), y)",
							},
							Conclusion: "port_total(V, x, y) = port_area(n, λi:num. x(b(i)), λi:num. y(b(i)))",
						},
						Derive(func(d *Argument) {
							x := d.FixAs[Fun[dart, Real]]("x")
							y := d.FixAs[Fun[dart, Real]]("y")
							smallFlows := d.Conjuncts(
								d.Assume(),
								"the first shorter-boundary flow",
								"the second shorter-boundary flow")
							xs := d.TermAs[Fun[Nat, Real]]("λi:num. x(b(i))")
							ys := d.TermAs[Fun[Nat, Real]]("λi:num. y(b(i))")
							oldX := d.Have(
								"The first flow also belongs to the original boundary",
								"port_flow(V, τ, port_boundary(suc(n), b), x)",
								By(Normalized, complete, removed[1], fixed, smallFlows[0], At(fixedOpening, V, τ, C, last, x)))
							oldY := d.Have(
								"The second flow also belongs to the original boundary",
								"port_flow(V, τ, port_boundary(suc(n), b), y)",
								By(Normalized, complete, removed[1], fixed, smallFlows[1], At(fixedOpening, V, τ, C, last, y)))
							balances := d.Have(
								"Both original boundary lists are balanced",
								"Σ_{i<suc(n)} x(b(i)) = &0 ∧ Σ_{i<suc(n)} y(b(i)) = &0",
								By(
									mapped,
									complete,
									openings,
									injective,
									oldX,
									oldY,
									PortFlowTerminalSum.At(V, τ, next, b, x),
									PortFlowTerminalSum.At(V, τ, next, b, y)))
							originalArea := d.Have(
								"The original disk reads the area from the longer boundary lists",
								"port_total(V, x, y) = port_area(suc(n), λi:num. x(b(i)), λi:num. y(b(i)))",
								By(oldX, oldY, disk, PortDiskDef.At(V, τ, next, b)))
							d.Do(By(originalArea, balances, At(dropArea, n, xs, ys)))
						}))
					c.Do(By(identity, PortDiskDef.At(V, τ, n, b)))
				})),
			Case(
				"Extending through a final zero routes each shorter balanced assignment",
				Derive(func(c *Argument) {
					x := c.FixAs[Fun[Nat, Real]]("x")
					balance := c.Assume()
					padded, padding := c.LetAs[Fun[Nat, Real]]("padded", "λi:num. COND(i < n, x(i), real_of_num(0))")
					finalZero := c.Have(
						"The added final value is zero",
						"padded(n) = &0",
						ByArith(padding))
					prefixValues := c.Have(
						"Padding preserves all shorter values",
						"∀i:num. i < n ⇒ padded(i) = x(i)",
						Derive(func(d *Argument) {
							d.FixAs[Nat]("i")
							at := d.Assume()
							d.Do(By(at, padding))
						}))
					prefixAgreement := c.Have(
						"The two summands agree on the shorter range",
						"∀i:num. i ∈ {j:num | j < n} ⇒ padded(i) = x(i)",
						BySets(prefixValues))
					stillBalanced := c.Have(
						"The padded list stays balanced",
						"sum({i:num | i < suc(n)}, padded) = &0",
						ByArith(
							prefixAgreement,
							balance,
							finalZero,
							real_sum.Congruence.At(prefix, padded, x),
							real_sum.BelowClauses.At(padded)))
					f, lifted := c.ObtainAs[Fun[dart, Real]](
						"Extend the padded assignment on the original disk",
						"∃f:(prod(num, num) → real). "+
							"    port_flow(V, τ, port_boundary(suc(n), b), f) ∧ (∀i:num. i < suc(n) ⇒ f(b(i)) = padded(i))",
						By(stillBalanced, extends.At(padded)))
					labels := c.Conjuncts(
						lifted,
						"a flow for the original boundary",
						"its values follow the padded list")
					closed := c.Have(
						"The flow is zero on the omitted fixed dart",
						"f(b(n)) = &0",
						By(Normalized, finalZero, labels[1].At(n), nat_order.LessThanSucClause))
					c.Take(f)
					c.Do(SplitConj(
						Case(
							"Zero at the omitted dart is precisely the shorter-boundary flow condition",
							By(Normalized, fixed, closed, complete, removed[1], labels[0], At(fixedOpening, V, τ, C, last, f))),
						Case(
							"The shorter boundary reads the unchanged prefix",
							Derive(func(d *Argument) {
								i := d.FixAs[Nat]("i")
								inRange := d.Assume()
								d.Do(By(Normalized, inRange, labels[1].At(i), prefixValues.At(i), nat_order.LessThanSucClause))
							})),
					))
				})),
		))
	})
}

func routingFixedOpening(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀τ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀d:prod(num, num). " +
			"∀f:(prod(num, num) → real).",
		Hypotheses: []string{"d ∈ port_darts(V)", "τ(d) = d"},
		Conclusion: "port_flow(V, τ, C ∖ {d}, f) ⇔ port_flow(V, τ, C, f) ∧ f(d) = &0",
	}, func(
		a *Argument, V *Expr[Set[Nat]], τ *Arrow[dart, dart], C *Expr[Set[dart]],
		d *Expr[dart], f *Arrow[dart, Real], onPatch, fixed Fact,
	) {
		smaller := a.TermAs[Set[dart]]("C ∖ {d}")
		fullLaw := PortFlowDef.At(V, τ, C, f)
		smallerLaw := PortFlowDef.At(V, τ, smaller, f)
		a.Iff()
		a.Forward(
			"Closing the fixed dart forces its value to vanish",
			func(b *Argument, closed Fact) {
				laws := b.Unfolded(closed, PortFlowDef)
				parts := b.Conjuncts(
					laws,
					"closed pairs oppose",
					"each vertex balances")
				stillFlow := b.Have(
					"Enlarging the boundary only relaxes the opposition equations",
					"port_flow(V, τ, C, f)",
					BySets(fullLaw, parts[0], parts[1]))
				absent := b.Have(
					"The removed dart is outside the smaller boundary",
					"d ∉ C ∖ {d}",
					BySets())
				selfOpposed := b.Have(
					"The flow at the removed dart opposes itself",
					"f(d) = -f(d)",
					By(onPatch, absent, fixed, parts[0].At(d)))
				b.Show(
					"The old flow holds with zero at the removed dart",
					ByArith(stillFlow, selfOpposed))
			})
		a.Backward(
			"A zero fixed dart can be removed from the boundary",
			func(b *Argument, large Fact) {
				parts := b.Conjuncts(
					large,
					"the larger boundary carries the flow",
					"the removed value is zero")
				laws := b.Conjuncts(
					b.Unfolded(parts[0], PortFlowDef),
					"old closed pairs oppose",
					"each vertex balances")
				opposition := b.Have(
					"Every dart closed in the smaller boundary obeys opposition",
					"∀z:prod(num, num). z ∈ port_darts(V) ∧ z ∉ C ∖ {d} ⇒ f(z) = -f(τ(z))",
					Derive(func(c *Argument) {
						z := c.FixAs[dart]("z")
						inside := c.Assume()
						c.Cases(c.TermAs[Bool]("z = d"))
						c.When(
							"The newly closed dart is fixed and has value zero",
							func(e *Argument, same Fact) {
								e.Do(By(same, fixed, parts[1], real_ring.NegZero))
							})
						c.Otherwise(
							"Any other closed dart was closed before the removal",
							func(e *Argument, distinct Fact) {
								guard := e.Have(
									"This dart lies outside the former boundary",
									"z ∈ port_darts(V) ∧ z ∉ C",
									BySets(inside, distinct))
								e.Do(By(guard, laws[0].At(z)))
							})
					}))
				b.Show(
					"The original vertex sums and the new opposition laws give the shortened flow",
					By(smallerLaw, opposition, laws[1]))
			})
	})
}

func routingElementaryBalance(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀n i:num.",
		Hypotheses: []string{"i < n"},
		Conclusion: "Σ_{j<suc(n)} COND(j = i, real_of_num(1), COND(j = n, -real_of_num(1), real_of_num(0))) = " +
			"&0",
	}, func(a *Argument, n, i *Expr[Nat], earlier Fact) {
		column, columnDef := a.LetAs[Fun[Nat, Real]](
			"column", "λj:num. COND(j = i, real_of_num(1), COND(j = n, -real_of_num(1), real_of_num(0)))")
		prefix := a.TermAs[Set[Nat]]("{j:num | j < n}")
		unit := a.TermAs[Fun[Nat, Real]]("λj:num. COND(j = i, real_of_num(1), real_of_num(0))")
		one := a.TermAs[Real]("real_of_num(1)")
		final := a.Have(
			"The final position carries the opposite unit",
			"column(n) = -&1",
			ByArith(columnDef, earlier))
		position := a.Have(
			"The positive unit lies in the prefix",
			"i ∈ {j:num | j < n}",
			BySets(earlier))
		values := a.Have(
			"In the prefix the column is supported at the selected position",
			"∀j:num. j ∈ {j:num | j < n} ⇒ column(j) = COND(j = i, real_of_num(1), real_of_num(0))",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("j")
				membership := b.Assume()
				guard := b.Have(
					"The prefix position precedes the final position",
					"j < n",
					BySets(membership))
				b.Do(ByArith(columnDef, guard))
			}))
		positive := a.Have(
			"The prefix contributes its single positive unit",
			"sum({j:num | j < n}, column) = &1",
			By(
				values,
				position,
				real_sum.Congruence.At(prefix, column, unit),
				real_sum.Delta.At(one, prefix, i)))
		a.Show(
			"The final negative unit cancels the prefix sum",
			ByArith(positive, final, real_sum.BelowClauses.At(column)))
	})
}

func routingLinearFlow(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀τ:(prod(num, num) → prod(num, num)). " +
			"∀C:set(prod(num, num)). " +
			"∀n:num. " +
			"∀w:(prod(num, num) → num → real). " +
			"∀x:(num → real).",
		Hypotheses: []string{"∀i:num. i < n ⇒ port_flow(V, τ, C, λd:prod(num, num). w(d, i))"},
		Conclusion: "port_flow(V, τ, C, port_lift(n, w, x))",
	}, func(
		a *Argument, V *Expr[Set[Nat]], τ *Arrow[dart, dart], C *Expr[Set[dart]],
		n *Expr[Nat], w *Arrow2[dart, Nat, Real], x *Arrow[Nat, Real], columns Fact,
	) {
		indices := a.TermAs[Set[Nat]]("{i:num | i < n}")
		four := a.TermAs[Set[Nat]]("{i:num | i < 4}")
		lift := a.TermAs[Fun[dart, Real]]("port_lift(n, w, x)")
		pairValues := a.Have(
			"Each column has opposite values at every closed pair",
			"∀i:num. i < n ⇒ ∀d:prod(num, num). d ∈ port_darts(V) ∧ d ∉ C ⇒ w(d, i) = -w(τ(d), i)",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				at := b.Assume()
				column := b.TermAs[Fun[dart, Real]]("λd:prod(num, num). w(d, i)")
				b.Do(By(at, columns.At(i), PortFlowDef.At(V, τ, C, column)))
			}))
		vertexValues := a.Have(
			"Each column satisfies the vertex balance equations",
			"∀i:num. i < n ⇒ ∀v:num. v ∈ V ⇒ Σ_{j<4} w((v, j), i) = &0",
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				at := b.Assume()
				column := b.TermAs[Fun[dart, Real]]("λd:prod(num, num). w(d, i)")
				b.Do(By(at, columns.At(i), PortFlowDef.At(V, τ, C, column)))
			}))
		opposition := a.Have(
			"Addition and scalar multiplication preserve opposition",
			"∀d:prod(num, num). d ∈ port_darts(V) ∧ d ∉ C ⇒ port_lift(n, w, x, d) = -port_lift(n, w, x, τ(d))",
			Derive(func(b *Argument) {
				d := b.FixAs[dart]("d")
				closed := b.Assume()
				atDart := b.TermAs[Fun[Nat, Real]]("λi:num. w(d, i) * x(i)")
				atPartner := b.TermAs[Fun[Nat, Real]]("λi:num. w(τ(d), i) * x(i)")
				negated := b.TermAs[Fun[Nat, Real]]("λi:num. -(w(τ(d), i) * x(i))")
				partner := b.TermAs[dart]("τ(d)")
				summands := b.Have(
					"The two scaled values oppose in every column",
					"∀i:num. i ∈ {j:num | j < n} ⇒ w(d, i) * x(i) = -(w(τ(d), i) * x(i))",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						membership := c.Assume()
						inRange := c.Have(
							"This column is in range",
							"i < n",
							BySets(membership))
						c.Do(By(
							inRange,
							closed,
							pairValues.At(i, d),
							real_ring.MulLeftNeg.At(c.TermAs[Real]("w(τ(d), i)"), c.TermAs[Real]("x(i)"))))
					}))
				b.Show(
					"Summing the scaled values gives the opposition law for the lift",
					By(
						summands,
						real_sum.Congruence.At(indices, atDart, negated),
						real_sum.Neg.At(atPartner, indices),
						PortLiftDef.At(n, w, x, d),
						PortLiftDef.At(n, w, x, partner)))
			}))
		balances := a.Have(
			"The lift balances at each vertex by interchanging finite sums",
			"∀v:num. v ∈ V ⇒ Σ_{j<4} port_lift(n, w, x, (v, j)) = &0",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]("v")
				vertex := b.Assume()
				scaled := b.TermAs[Fun2[Nat, Nat, Real]]("λj i:num. w((v, j), i) * x(i)")
				columnTotals := b.TermAs[Fun[Nat, Real]]("λi:num. Σ_{j<4} w((v, j), i) * x(i)")
				zero := b.Have(
					"Each scaled column makes zero contribution to the balance",
					"∀i:num. i ∈ {k:num | k < n} ⇒ Σ_{j<4} w((v, j), i) * x(i) = &0",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						membership := c.Assume()
						inRange := c.Have(
							"This column is in range",
							"i < n",
							BySets(membership))
						c.Do(By(
							vertex,
							inRange,
							vertexValues.At(i, v),
							real_ring.MulLeftZero,
							real_sum.ScalarRight.At(
								c.TermAs[Real]("x(i)"), c.TermAs[Fun[Nat, Real]]("λj:num. w((v, j), i)"), four)))
					}))
				b.Show(
					"The column totals add to zero after interchanging the two finite sums",
					Simp(Fwd(PortLiftDef)),
					By(
						zero,
						num_segment.FiniteBelowStrict.At(n),
						num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("4")),
						real_sum.Swap.At(four, indices, scaled),
						real_sum.EqZero.At(indices, columnTotals)))
			}))
		a.Show(
			"The two linear laws characterize a port flow",
			By(opposition, balances, PortFlowDef.At(V, τ, C, lift)))
	})
}

func routingLinearExtension(
	ctx *Script,
	elementaryBalance, linearFlow *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V:set(num). ∀τ:(prod(num, num) → prod(num, num)). ∀n:num. ∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"∀x:(num → real). " +
				"    sum({i:num | i < suc(n)}, x) = &0 ⇒ " +
				"    ∃f:(prod(num, num) → real). " +
				"        port_flow(V, τ, port_boundary(suc(n), b), f) ∧ (∀i:num. i < suc(n) ⇒ f(b(i)) = x(i))",
		},
		Conclusion: "∃a:(prod(num, num) → num → real). ∀x:(num → real). " +
			"    sum({i:num | i < suc(n)}, x) = &0 ⇒ " +
			"    port_flow(V, τ, port_boundary(suc(n), b), port_lift(suc(n), a, x)) ∧ " +
			"    (∀i:num. i < suc(n) ⇒ port_lift(suc(n), a, x, b(i)) = x(i))",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		τ *Arrow[dart, dart],
		n *Expr[Nat],
		b *Arrow[Nat, dart],
		extends Fact,
	) {
		interior := a.TermAs[Set[Nat]]("{i:num | i < n}")
		successor := a.TermAs[Nat]("suc(n)")
		boundary := a.TermAs[Set[dart]]("port_boundary(suc(n), b)")
		elementary := a.Have(
			"Every earlier position has a routed unit balanced at the final position",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i ∈ {k:num | k < n}",
				},
				Conclusion: "∃f:(prod(num, num) → real). " +
					"    port_flow(V, τ, port_boundary(suc(n), b), f) ∧ " +
					"    (∀j:num. j < suc(n) ⇒ f(b(j)) = «Elementary»(n, i, j))",
			},
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				membership := c.Assume()
				rangeFact := c.Have(
					"The selected positive unit is before the last position",
					"i < n",
					BySets(membership))
				basis := c.TermAs[Fun[Nat, Real]]("λj:num. «Elementary»(n, i, j)")
				balance := c.Have(
					"The positive and negative unit contributions cancel",
					"sum({j:num | j < suc(n)}, λj:num. «Elementary»(n, i, j)) = &0",
					By(rangeFact, At(elementaryBalance, n, i)))
				c.Do(By(balance, extends.At(basis)))
			}))
		choosing := a.TermAs[Fun2[Nat, Fun[dart, Real], Bool]](
			"λi:num. λf:(prod(num, num) → real). " +
				"    port_flow(V, τ, port_boundary(suc(n), b), f) ∧ " +
				"    (∀j:num. j < suc(n) ⇒ f(b(j)) = «Elementary»(n, i, j))")
		_, chosen := a.ObtainAs[Fun2[Nat, dart, Real]](
			"Choose all the elementary routes together",
			"∃routes:(num → prod(num, num) → real). ∀i:num. "+
				"    i ∈ {k:num | k < n} ⇒ "+
				"    port_flow(V, τ, port_boundary(suc(n), b), routes(i)) ∧ "+
				"    (∀j:num. j < suc(n) ⇒ routes(i, b(j)) = «Elementary»(n, i, j))",
			By(elementary, functions.ChooseOn.At(choosing, interior)))
		coefficients, definition := a.LetAs[Fun2[dart, Nat, Real]]("coefficients",
			"λd:prod(num, num). λi:num. COND(i < n, routes(i, d), real_of_num(0))")
		lastZero := a.Have(
			"The final coefficient column is zero",
			"∀d:prod(num, num). coefficients(d, n) = &0",
			Derive(func(c *Argument) {
				c.FixAs[dart]("d")
				c.Show(
					"the column at n is not below n",
					ByArith(definition))
			}))
		zeroFlow := a.Have(
			"The zero column obeys both flow laws",
			"port_flow(V, τ, port_boundary(suc(n), b), λd:prod(num, num). real_of_num(0))",
			By(
				real_ring.NegZero,
				PortFlowDef.At(
					V, τ, boundary, a.TermAs[Fun[dart, Real]]("λd:prod(num, num). real_of_num(0)")),
				real_sum.Zero.At(a.TermAs[Set[Nat]]("{i:num | i < 4}"))))
		columns := a.Have(
			"Each coefficient column is a flow with the selected boundary",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i < suc(n)",
				},
				Conclusion: "port_flow(V, τ, port_boundary(suc(n), b), λd:prod(num, num). coefficients(d, i))",
			},
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				c.Assume()
				c.Cases(c.TermAs[Bool]("i < n"))
				c.When(
					"An earlier column is its chosen elementary route",
					func(d *Argument, earlier Fact) {
						membership := d.Have(
							"The earlier index belongs to the prefix",
							"i ∈ {j:num | j < n}",
							BySets(earlier))
						agrees := d.Have(
							"At an earlier index the coefficient column is the chosen function",
							"(λp:prod(num, num). coefficients(p, i)) = routes(i)",
							Funext(),
							Derive(func(e *Argument) {
								e.FixAs[dart]("p")
								e.Show(
									"below n the column reads the chosen route",
									By(earlier, definition))
							}))
						d.Do(By(Normalized, agrees, membership, chosen.At(i)))
					})
				c.Otherwise(
					"The final column is the zero flow",
					func(d *Argument, last Fact) {
						agrees := d.Have(
							"The remaining coefficient column is identically zero",
							"(λp:prod(num, num). coefficients(p, i)) = (λp:prod(num, num). real_of_num(0))",
							Funext(),
							Derive(func(e *Argument) {
								e.FixAs[dart]("p")
								e.Show(
									"at n and beyond the column is zero",
									By(last, definition))
							}))
						d.Do(By(Normalized, agrees, zeroFlow))
					})
			}))
		a.Take(coefficients)
		x := a.FixAs[Fun[Nat, Real]]("x")
		balanced := a.Assume()
		a.Do(SplitConj(
			Case(
				"The finite combination of the coefficient columns is a flow",
				By(columns, At(linearFlow, V, τ, boundary, successor, coefficients, x))),
			Case(
				"The coefficients interpolate each boundary position",
				Derive(func(c *Argument) {
					k := c.FixAs[Nat]("k")
					inRange := c.Assume()
					dart := c.TermAs[dart]("b(k)")
					values := c.TermAs[Fun[Nat, Real]]("λi:num. coefficients(b(k), i) * x(i)")
					withoutLast := c.Have(
						"The final coefficient contributes nothing to interpolation",
						"sum({i:num | i < suc(n)}, λi:num. coefficients(b(k), i) * x(i)) = "+
							"sum({i:num | i < n}, λi:num. coefficients(b(k), i) * x(i))",
						ByArith(lastZero.At(dart), real_sum.BelowClauses.At(values), real_ring.MulLeftZero))
					restriction := c.Have(
						"At an earlier column its boundary values are the elementary vector",
						"∀i:num. i ∈ {j:num | j < n} ⇒ coefficients(b(k), i) = «Elementary»(n, i, k)",
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							membership := d.Assume()
							earlier := d.Have(
								"The column lies in the prefix",
								"i < n",
								BySets(membership))
							overBoundary := d.Have(
								"The chosen column has the elementary values at all boundary positions",
								"∀j:num. j < suc(n) ⇒ routes(i, b(j)) = «Elementary»(n, i, j)",
								By(membership, chosen.At(i)))
							d.Do(By(definition, earlier, inRange, overBoundary.At(k)))
						}))
					c.Cases(c.TermAs[Bool]("k < n"))
					c.When(
						"At an earlier position only the diagonal coefficient contributes",
						func(d *Argument, earlier Fact) {
							membership := d.Have(
								"The position occurs in the prefix sum",
								"k ∈ {i:num | i < n}",
								BySets(earlier))
							delta := d.TermAs[Fun[Nat, Real]]("λi:num. COND(i = k, x(k), real_of_num(0))")
							valuesAgree := d.Have(
								"The scaled coefficient is zero off its diagonal and equals the input on it",
								"∀i:num. i ∈ {j:num | j < n} ⇒ coefficients(b(k), i) * x(i) = COND(i = k, x(k), real_of_num(0))",
								Derive(func(e *Argument) {
									i := e.FixAs[Nat]("i")
									inPrefix := e.Assume()
									value := e.Have(
										"The coefficient has the elementary boundary value",
										"coefficients(b(k), i) = «Elementary»(n, i, k)",
										By(inPrefix, restriction.At(i)))
									e.Cases(e.TermAs[Bool]("i = k"))
									e.When(
										"The diagonal contributes the input itself",
										func(f *Argument, diagonal Fact) {
											f.Do(ByArith(earlier, diagonal, value, real_construction.MulLeftId))
										})
									e.Otherwise(
										"Every other earlier column contributes zero here",
										func(f *Argument, offDiagonal Fact) {
											f.Do(ByArith(earlier, offDiagonal, value, real_ring.MulLeftZero))
										})
								}))
							d.Show(
								"The single diagonal summand gives the desired value",
								By(
									withoutLast,
									membership,
									valuesAgree,
									PortLiftDef.At(successor, coefficients, x, dart),
									real_sum.Congruence.At(interior, values, delta),
									real_sum.Delta.At(d.TermAs[Real]("x(k)"), interior, k)))
						})
					c.Otherwise(
						"At the final position the sum is the negative prefix total",
						func(d *Argument, notEarlier Fact) {
							final := d.Have(
								"A position in range outside the prefix is the final position",
								"k = n",
								ByArith(inRange, notEarlier))
							negated := d.TermAs[Fun[Nat, Real]]("λi:num. -x(i)")
							valuesAgree := d.Have(
								"Every earlier column carries its negative unit at the final position",
								"∀i:num. i ∈ {j:num | j < n} ⇒ coefficients(b(k), i) * x(i) = -x(i)",
								Derive(func(e *Argument) {
									i := e.FixAs[Nat]("i")
									inPrefix := e.Assume()
									earlier := e.Have(
										"The column index differs from the last position",
										"i < n",
										BySets(inPrefix))
									value := e.Have(
										"The elementary vector has negative unit at the final position",
										"coefficients(b(k), i) = -&1",
										ByArith(inPrefix, earlier, final, restriction.At(i)))
									e.Do(By(value, real_ring.MulLeftNeg, real_construction.MulLeftId))
								}))
							negativeSum := d.Have(
								"The final port sees the negative prefix sum",
								"sum({i:num | i < n}, λi:num. coefficients(b(k), i) * x(i)) = -sum({i:num | i < n}, x)",
								By(valuesAgree, real_sum.Congruence.At(interior, values, negated), real_sum.Neg.At(x, interior)))
							d.Show(
								"Since the input balances, its final value is the negative prefix total",
								ByArith(
									withoutLast,
									final,
									negativeSum,
									balanced,
									PortLiftDef.At(successor, coefficients, x, dart),
									real_sum.BelowClauses.At(x)))
						})
				})),
		))
	})
}

func routingBalancedBlocks(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀n m:num. ∀x:(num → real).",
		Hypotheses: []string{"sum({i:num | i < n + m}, x) = &0"},
		Conclusion: "∃p q:(num → real). " +
			"    sum({i:num | i < suc(n)}, p) = &0 ∧ " +
			"    sum({i:num | i < suc(m)}, q) = &0 ∧ " +
			"    p(n) = -q(m) ∧ " +
			"    (∀i:num. i < n ⇒ p(i) = x(i)) ∧ " +
			"    (∀i:num. i < m ⇒ q(i) = x(n + i))",
	}, func(a *Argument, n, m *Expr[Nat], x *Arrow[Nat, Real], balanced Fact) {
		_, leftSum := a.LetAs[Real]("A", "sum({i:num | i < n}, x)")
		_, rightSum := a.LetAs[Real]("B", "Σ_{i<m} x(n + i)")
		p, left := a.LetAs[Fun[Nat, Real]]("p", "λi:num. COND(i < n, x(i), -A)")
		q, right := a.LetAs[Fun[Nat, Real]]("q", "λi:num. COND(i < m, x(n + i), -B)")
		leftPrefix := a.TermAs[Set[Nat]]("{i:num | i < n}")
		rightPrefix := a.TermAs[Set[Nat]]("{i:num | i < m}")
		xTail := a.TermAs[Fun[Nat, Real]]("λi:num. x(n + i)")
		blockBalance := a.Have(
			"The two block sums are opposite because the whole list balances",
			"A + B = &0",
			By(balanced, leftSum, rightSum, real_sum.BelowSplit.At(n, m, x)))
		leftValues := a.Have(
			"The left side retains the given prefix",
			"∀i:num. i < n ⇒ p(i) = x(i)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				at := b.Assume()
				b.Show(
					"below n the completion reads x",
					By(left, at))
			}))
		rightValues := a.Have(
			"The right side retains the given tail",
			"∀i:num. i < m ⇒ q(i) = x(n + i)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				at := b.Assume()
				b.Show(
					"below m the completion reads x shifted by n",
					By(right, at))
			}))
		leftClose := a.Have(
			"The last entry on the left balances its own block",
			"p(n) = -A",
			ByArith(left))
		rightClose := a.Have(
			"The last entry on the right balances its own block",
			"q(m) = -B",
			ByArith(right))
		leftAgreement := a.Have(
			"The left summand agrees with the prefix summand on its index set",
			"∀i:num. i ∈ {j:num | j < n} ⇒ p(i) = x(i)",
			BySets(leftValues))
		rightAgreement := a.Have(
			"The right summand agrees with the shifted summand on its index set",
			"∀i:num. i ∈ {j:num | j < m} ⇒ q(i) = x(n + i)",
			BySets(rightValues))
		a.Take(p)
		a.Take(q)
		a.Do(SplitConjAll(
			Case(
				"The completed left list is balanced",
				ByArith(
					leftAgreement,
					leftSum,
					leftClose,
					real_sum.Congruence.At(leftPrefix, p, x),
					real_sum.BelowClauses.At(p))),
			Case(
				"The completed right list is balanced",
				ByArith(
					rightAgreement,
					rightSum,
					rightClose,
					real_sum.Congruence.At(rightPrefix, q, xTail),
					real_sum.BelowClauses.At(q))),
			Case(
				"The two bridge values oppose",
				ByArith(blockBalance, leftClose, rightClose)),
			Case(
				"The left entries are the prescribed first block",
				By(leftValues)),
			Case(
				"The right entries are the prescribed second block",
				By(rightValues)),
		))
	})
}
