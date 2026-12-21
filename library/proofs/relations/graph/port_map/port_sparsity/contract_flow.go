package port_sparsity

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/registry"
)

// RowFlowLift — the rows of selected connected clusters of a port map lift
// linearly to closed flows of the whole map with the same area: each selected
// label u has a row r(u) listing its neighbours, and a linear lift L with
// matrix H over the arcs sends every row flow to a closed flow of the map
// whose total with the lift of another row flow is the sum of the rows'
// areas. One crossing dart is chosen for each arc, the reverse arc taking its
// mate. Cut at its crossings, each selected cluster is a connected patch whose
// chosen darts are openings; OpenRouting orders them and lifts every balanced
// list of values along that order, and the row of the cluster reads the head
// labels of the openings in that order. The cluster lifts of a row flow paste
// into L: inside a cluster the pairs cancel by the cluster's flow law, across
// a cut the chosen pair carries opposite row values and every other crossing
// dart carries zero, and the total splits over the clusters.
var RowFlowLift = rowFlowLiftThm{family.Add(registry.ProofEntry{
	Name: "RowFlowLift",
	Key:  "prop_e82dc79bfee10eb4",
	Build: family.Sections(Statement{
		Binders: "∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀S:set(num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_clusters(V, σ, p)",
			"S ⊆ image(p, V)",
		},
		Conclusion: "∃r:(num → num → num). " +
			"∃L:((prod(num, num) → real) → prod(num, num) → real). " +
			"∃H:(prod(num, num) → prod(num, num) → real). " +
			"    (∀u:num. u ∈ S ⇒ image(r(u), {i:num | i < «degree»(u)}) = port_neighbours(«arcs», u)) ∧ " +
			"    (∀x:(prod(num, num) → real). ∀d:prod(num, num). " +
			"        L(x, d) = sum(«arcs», λe:prod(num, num). H(d, e) * x(e))) ∧ " +
			"    (∀x:(prod(num, num) → real). port_row_flow(S, «arcs», x) ⇒ port_flow(V, σ, ∅, L(x))) ∧ " +
			"    (∀x y:(prod(num, num) → real). " +
			"        port_row_flow(S, «arcs», x) ∧ port_row_flow(S, «arcs», y) ⇒ " +
			"        port_total(V, L(x), L(y)) = " +
			"        sum(S, λu:num. port_area(«degree»(u), λi:num. x((u, r(u, i))), λi:num. y((u, r(u, i))))))",
		Abbrev: Abbrev{
			{Name: "arcs", Text: "port_arcs(V, σ, p, S)"},
			{Name: "tail label", Text: "λp:(num → num). λd:prod(num, num). p(fst(d))"},
			{Name: "head label", Text: "λp:(num → num). " +
				"λσ:(prod(num, num) → prod(num, num)). " +
				"λd:prod(num, num). " +
				"    p(fst(σ(d)))"},
			{Name: "degree", Text: "λu:num. card(port_neighbours(«arcs», u))"},
			{Name: "cluster", Text: "λu:num. {v:num | v ∈ V ∧ p(v) = u}"},
			{Name: "chosen darts", Text: "λh:(prod(num, num) → prod(num, num)). ∀u v:num. " +
				"    (u, v) ∈ «arcs» ⇒ " +
				"    u ∈ S ∧ " +
				"    v ∈ S ∧ " +
				"    u ≠ v ∧ " +
				"    (v, u) ∈ «arcs» ∧ " +
				"    h((u, v)) ∈ port_darts(V) ∧ " +
				"    «tail label»(p, h((u, v))) = u ∧ " +
				"    «head label»(p, σ, h((u, v))) = v ∧ " +
				"    h((v, u)) = σ(h((u, v)))"},
			{Name: "openings", Text: "λh:(prod(num, num) → prod(num, num)). λu:num. " +
				"    image(λv:num. h((u, v)), port_neighbours(«arcs», u))"},
			{Name: "routing", Text: "λh:(prod(num, num) → prod(num, num)). " +
				"λu:num. " +
				"λb:(num → prod(num, num)). " +
				"λa:(prod(num, num) → num → real). " +
				"    port_boundary(«degree»(u), b) = «openings»(h, u) ∧ " +
				"    (∀x y:(num → real). " +
				"        sum({i:num | i < «degree»(u)}, x) = &0 ∧ sum({i:num | i < «degree»(u)}, y) = &0 ⇒ " +
				"        port_flow(«cluster»(u), " +
				"            port_internal(«cluster»(u), σ), " +
				"            «openings»(h, u), " +
				"            port_lift(«degree»(u), a, x)) ∧ " +
				"        (∀i:num. i < «degree»(u) ⇒ port_lift(«degree»(u), a, x, b(i)) = x(i)) ∧ " +
				"        port_total(«cluster»(u), port_lift(«degree»(u), a, x), port_lift(«degree»(u), a, y)) = " +
				"        port_area(«degree»(u), x, y))"},
			{Name: "paste", Text: "λf:(num → prod(num, num) → real). λd:prod(num, num). " +
				"    COND(«tail label»(p, d) ∈ S, f(«tail label»(p, d), d), &0)"},
		},
	}, rowFlowLiftProof),
})}

// ContractFlow — the rows of the arcs between selected connected clusters of
// a port map limited by k area tests inherit k area tests: RowFlowLift lifts
// every row flow linearly to a closed flow of the map with the same area, and
// the map's tests, pulled back through the matrix of the lift by transposing
// the finite sums, are the inherited tests.
var ContractFlow = contractFlowThm{family.Add(registry.ProofEntry{
	Name: "ContractFlow",
	Key:  "prop_a9146c2812c61ebb",
	Reading: "For a closed graph with k area tests, the simple adjacency " +
		"lists of any selected connected clusters inherit at most k tests.",
	Build: family.Theorem(Statement{
		Binders: "∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"∀S:set(num). " +
			"∀k:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_clusters(V, σ, p)",
			"S ⊆ image(p, V)",
			"port_limited(V, σ, k)",
		},
		Conclusion: "∃r:(num → num → num). port_rows(S, port_arcs(V, σ, p, S), k, r)",
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		p *Arrow[Nat, Nat],
		S *Expr[Set[Nat]],
		k *Expr[Nat],
		mapped, clusters, selected, limited Fact,
	) {
		A := a.TermAs[dartSet]("port_arcs(V, σ, p, S)")
		finiteV := a.Have(
			"the vertex set of a port map is finite",
			"finite(V)",
			By(mapped, port_map.PortMapOnDef.At(V, σ)))
		finiteS := a.Have(
			"the selected labels lie in a finite image",
			"finite(S)",
			By(finiteV, selected, At(port_map.FiniteSubsetOfImage, V, p, S)))
		finiteA := a.Have(
			"the arcs among the finitely many labels are finitely many",
			"finite(port_arcs(V, σ, p, S))",
			By(finiteS, At(port_map.PortArcsFinite, V, σ, p, S)))
		r, _, H, lift := a.Unpack3As[Fun2[Nat, Nat, Nat], flowLift, dartMatrix](
			GroupPremises(mapped, clusters, selected, At(RowFlowLift, V, σ, p, S)), "r", "L", "H")
		parts := a.Conjuncts(
			lift,
			"each row enumerates its neighbours",
			"the lift is linear, with matrix H",
			"the lift gives closed original flows",
			"the lift preserves the total area")
		_, tests := a.UnpackAs[Fun[Nat, dartValues]](a.Unfolded(limited, port_map.PortLimitedDef), "c")
		a.Take(r)
		a.Show(
			"the rows inherit the original number of tests",
			Unfold(port_map.PortRowsDef),
			SplitConj(
				Case(
					"the chosen orders list the simple neighbours",
					By(parts[0])),
				Case(
					"pull the original tests back through the lift",
					Derive(func(b *Argument) {
						b.Take(b.TermAs[Fun[Nat, dartValues]](
							"λi:num. λe:prod(num, num). sum(port_darts(V), λd:prod(num, num). c(i, d) * H(d, e))"))
						x, y := b.FixAs[dartValues]("x"), b.FixAs[dartValues]("y")
						testing := b.Conjuncts(
							b.Assume(),
							"the first row flow is balanced",
							"the second row flow is balanced",
							"the pulled-back tests vanish")
						Lx, Ly := b.TermAs[dartValues]("L(x)"), b.TermAs[dartValues]("L(y)")
						original := b.Have(
							"the original tests vanish on the lifted first row flow",
							"∀i:num. i < k ⇒ sum(port_darts(V), λd:prod(num, num). c(i, d) * L(x, d)) = &0",
							Derive(func(q *Argument) {
								i := q.FixAs[Nat]("i")
								inRange := q.Assume()
								q.Show(
									"transpose the sum defining the pulled-back test",
									Simp(Fwd(parts[1])),
									By(
										inRange,
										finiteA,
										finiteV,
										port_map.PortDartsFinite.At(V),
										testing[2].At(i),
										At(
											port_map.RealSumTranspose,
											q.TermAs[dartSet]("port_darts(V)"),
											A,
											q.TermAs[dartValues]("λd:prod(num, num). c(i, d)"),
											H,
											x)))
							}))
						zero := b.Have(
							"the original tests force the lifted flows to have zero total area",
							"port_total(V, L(x), L(y)) = &0",
							By(testing[0], testing[1], original, parts[2].At(x), parts[2].At(y), tests.At(Lx, Ly)))
						b.Show(
							"the preserved row area is also zero",
							By(testing[0], testing[1], zero, parts[3].At(x, y)))
					})),
			))
	}),
})}

// flowLift is a map from flows to flows, localMatrix a routing matrix of one
// cluster, coefficients of a dart at the positions of its row, and
// clusterFlows a flow on each cluster, by label.
type (
	flowLift     = Fun[dartValues, dartValues]
	localMatrix  = Fun2[dart, Nat, Real]
	clusterFlows = Fun2[Nat, dart, Real]
)

func rowFlowLiftProof(ctx *Script, headline string) *GoalStackNode {
	zeroArea := zeroWedgeArea(ctx)
	chooseDarts := chooseCrossingDarts(ctx)
	routes := clusterRouting(ctx)
	listing := openingRow(ctx)
	reindex := rowMatrix(ctx)
	opening := chosenOpening(ctx)
	cutValue := cutDartValue(ctx, opening)
	vertex := pastedVertex(ctx)
	pasteFlow := pastedFlow(ctx, opening, vertex)
	pasteArea := pastedArea(ctx, zeroArea, vertex)
	return ctx.Theorem(headline, func(
		arg *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		p *Arrow[Nat, Nat],
		S *Expr[Set[Nat]],
		mapped, clusters, selected Fact,
	) {
		arcs := arg.TermAs[dartSet]("«arcs»")
		finiteV := arg.Have(
			"the vertex set of a port map is finite",
			"finite(V)",
			By(mapped, port_map.PortMapOnDef.At(V, σ)))
		pairing := arg.Have(
			"σ sends each dart to a dart and back",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
			By(mapped, port_map.PortMapOnDef.At(V, σ)))
		finiteS := arg.Have(
			"the selected labels lie in a finite image",
			"finite(S)",
			By(finiteV, selected, At(port_map.FiniteSubsetOfImage, V, p, S)))
		finiteA := arg.Have(
			"the arcs among finitely many labels are finitely many",
			"finite(«arcs»)",
			By(finiteS, At(port_map.PortArcsFinite, V, σ, p, S)))
		h, chosen := arg.UnpackAs[Fun[dart, dart]](GroupPremises(pairing, At(chooseDarts, V, σ, p, S)), "h")
		_, _, routing := arg.Obtain2As[Fun2[Nat, Nat, dart], Fun[Nat, localMatrix]](
			"route the openings of every selected cluster",
			"∃b:(num → num → prod(num, num)). ∃a:(num → prod(num, num) → num → real). ∀u:num. "+
				"    u ∈ S ⇒ «routing»(h, u, b(u), a(u))",
			By(mapped, clusters, selected, finiteA, chosen, At(routes, V, σ, p, S, h)))
		r, rowDef := arg.LetAs[Fun2[Nat, Nat, Nat]]("r", "λu i:num. «head label»(p, σ, b(u, i))")
		rows := arg.Have(
			"the row of a selected label reads the head labels "+
				"along its order: each neighbour once, at its chosen dart",
			Statement{
				Binders:    "∀u:num.",
				Hypotheses: []string{"u ∈ S"},
				Conclusion: "image(r(u), {i:num | i < «degree»(u)}) = port_neighbours(«arcs», u) ∧ " +
					"injective_on({i:num | i < «degree»(u)}, r(u)) ∧ " +
					"(∀i:num. i < «degree»(u) ⇒ b(u, i) = h((u, r(u, i))))",
			},
			Derive(func(c *Argument) {
				u := c.FixAs[Nat]("u")
				inS := c.Assume()
				c.Show(
					"list the openings of the cluster in their order",
					By(
						rowDef,
						chosen,
						inS,
						routing.At(u),
						At(listing, V, σ, p, S, h, u, c.TermAs[Fun[Nat, dart]]("b(u)"))))
			}))
		_, rowValues := arg.LetAs[Fun2[Nat, dartValues, Fun[Nat, Real]]](
			"seq", "λu:num. λx:(prod(num, num) → real). λi:num. x((u, r(u, i)))")
		_, localLift := arg.LetAs[Fun2[Nat, dartValues, dartValues]](
			"F", "λu:num. λx:(prod(num, num) → real). port_lift(«degree»(u), a(u), seq(u, x))")
		balanced := arg.Have(
			"a row flow sums to zero along each row",
			Statement{
				Binders:    "∀u:num. ∀x:(prod(num, num) → real).",
				Hypotheses: []string{"u ∈ S", "port_row_flow(S, «arcs», x)"},
				Conclusion: "sum({i:num | i < «degree»(u)}, seq(u, x)) = &0",
			},
			Derive(func(c *Argument) {
				u := c.FixAs[Nat]("u")
				x := c.FixAs[dartValues]("x")
				valid := c.Assume()
				positions := c.TermAs[Set[Nat]]("{i:num | i < «degree»(u)}")
				row := c.TermAs[Fun[Nat, Nat]]("r(u)")
				values := c.TermAs[Fun[Nat, Real]]("λv:num. x((u, v))")
				balance := c.Have(
					"the flow balances the neighbours of u",
					"sum(port_neighbours(«arcs», u), λv:num. x((u, v))) = &0",
					By(valid, port_map.PortRowFlowDef.At(S, arcs, x)))
				reindexed := c.Have(
					"sum the same values in the row's order",
					"sum({i:num | i < «degree»(u)}, seq(u, x)) = "+
						"sum(image(r(u), {i:num | i < «degree»(u)}), λv:num. x((u, v)))",
					By(
						valid,
						rows.At(u),
						rowValues,
						real_sum.Image.At(positions, row, values),
						functions.ComposeApply.At(values, row)))
				c.Show(
					"the row's sum is the balanced neighbour sum",
					By(valid, rows.At(u), balance, reindexed))
			}))
		lifts := arg.Have(
			"the cluster lift of a row flow is a flow cut at the openings "+
				"that takes the row's values along the order and has the row's area",
			Statement{
				Binders:    "∀u:num. ∀x y:(prod(num, num) → real).",
				Hypotheses: []string{"u ∈ S", "port_row_flow(S, «arcs», x)", "port_row_flow(S, «arcs», y)"},
				Conclusion: "port_flow(«cluster»(u), " +
					"    port_internal(«cluster»(u), σ), " +
					"    «openings»(h, u), " +
					"    F(u, x)) ∧ " +
					"(∀i:num. i < «degree»(u) ⇒ F(u, x, b(u, i)) = seq(u, x, i)) ∧ " +
					"port_total(«cluster»(u), F(u, x), F(u, y)) = port_area(«degree»(u), seq(u, x), seq(u, y))",
			},
			Derive(func(c *Argument) {
				u := c.FixAs[Nat]("u")
				x, y := c.FixAs[dartValues]("x"), c.FixAs[dartValues]("y")
				valid := c.Assume()
				c.Show(
					"route both rows through the cluster",
					localLift.Rw(),
					By(valid, balanced.At(u, x), balanced.At(u, y), routing.At(u)))
			}))
		atOpenings := arg.Have(
			"the cluster lift of a row flow takes the value of each arc out of u at the arc's chosen dart",
			Statement{
				Binders:    "∀u:num. ∀x:(prod(num, num) → real).",
				Hypotheses: []string{"u ∈ S", "port_row_flow(S, «arcs», x)"},
				Conclusion: "∀v:num. v ∈ port_neighbours(«arcs», u) ⇒ F(u, x, h((u, v))) = x((u, v))",
			},
			Derive(func(c *Argument) {
				u := c.FixAs[Nat]("u")
				x := c.FixAs[dartValues]("x")
				valid := c.Assume()
				c.FixAs[Nat]("v")
				neighbour := c.Assume()
				listed := c.Have(
					"the row lists the neighbour",
					"v ∈ image(r(u), {i:num | i < «degree»(u)})",
					By(valid, neighbour, rows.At(u)))
				_, position := c.ObtainAs[Nat](
					"take its position in the row",
					"∃i:num. i < «degree»(u) ∧ r(u, i) = v",
					BySets(listed))
				c.Show(
					"the lift takes the row's value at that position's dart",
					By(valid, position, rows.At(u), lifts.At(u, x, x), rowValues))
			}))
		L, pastedLift := arg.LetAs[flowLift]("L", "λx:(prod(num, num) → real). «paste»(λu:num. F(u, x))")
		_, position := arg.LetAs[Fun2[Nat, Nat, Nat]](
			"J", "λu v:num. inverse_on({i:num | i < «degree»(u)}, r(u), v)")
		H, matrixDef := arg.LetAs[dartMatrix](
			"H",
			"λd e:prod(num, num). "+
				"    COND(«tail label»(p, d) ∈ S ∧ fst(e) = «tail label»(p, d), "+
				"        a(«tail label»(p, d), d, J(«tail label»(p, d), snd(e))), "+
				"        &0)")
		arg.Take(r)
		arg.Take(L)
		arg.Take(H)
		matrix := arg.Have(
			"the lift has one coefficient for each dart and arc",
			"∀x:(prod(num, num) → real). ∀d:prod(num, num). "+
				"    L(x, d) = sum(«arcs», λe:prod(num, num). H(d, e) * x(e))",
			Derive(func(c *Argument) {
				x := c.FixAs[dartValues]("x")
				d := c.FixAs[dart]("d")
				w, source := c.LetAs[Nat]("w", "«tail label»(p, d)")
				c.Cases(c.TermAs[Bool]("w ∈ S"))
				c.When(
					"a dart of a selected cluster is lifted along that cluster's row",
					func(q *Argument, inS Fact) {
						lifted := q.Have(
							"the lift at d is the cluster's",
							"L(x, d) = port_lift(«degree»(w), a(w), λi:num. x((w, r(w, i))), d)",
							By(inS, source, pastedLift, localLift, rowValues))
						reindexed := q.Have(
							"read the cluster's lift as a sum over the arcs out of w",
							"port_lift(«degree»(w), a(w), λi:num. x((w, r(w, i))), d) = "+
								"sum(«arcs», "+
								"    λe:prod(num, num). "+
								"        COND(fst(e) = w, a(w, d, inverse_on({i:num | i < «degree»(w)}, r(w), snd(e))), &0) * "+
								"        x(e))",
							By(
								inS,
								rows.At(w),
								At(
									reindex,
									arcs,
									w,
									q.TermAs[Nat]("«degree»(w)"),
									q.TermAs[Fun[Nat, Nat]]("r(w)"),
									q.TermAs[localMatrix]("a(w)"),
									x,
									d)))
						coefficients := q.Have(
							"the matrix holds that row's coefficients",
							"(λe:prod(num, num). H(d, e) * x(e)) = "+
								"(λe:prod(num, num). "+
								"    COND(fst(e) = w, a(w, d, inverse_on({i:num | i < «degree»(w)}, r(w), snd(e))), &0) * x(e))",
							Derive(func(t *Argument) {
								t.Do(Funext())
								t.FixAs[dart]("e")
								t.Show(
									"the coefficient of e at d",
									matrixDef.Rw(),
									source.RwRev(),
									By(Normalized, position, inS))
							}))
						q.Show(
							"the lift at d is d's row of the matrix applied to x",
							By(lifted, reindexed, coefficients))
					})
				c.Otherwise(
					"a dart outside the selected clusters has no coefficients",
					func(q *Argument, outside Fact) {
						zeros := q.Have(
							"every coefficient of d is zero",
							"(λe:prod(num, num). H(d, e) * x(e)) = (λe:prod(num, num). real_of_num(0))",
							Derive(func(t *Argument) {
								t.Do(Funext())
								t.FixAs[dart]("e")
								t.Show(
									"the coefficient of e at d is zero",
									matrixDef.Rw(),
									source.RwRev(),
									By(outside, real_ring.MulLeftZero.At(t.TermAs[Real]("x(e)"))))
							}))
						q.Show(
							"both sides are zero",
							By(outside, source, pastedLift, zeros, real_sum.Zero.At(arcs)))
					})
			}))
		closed := arg.Have(
			"the lift of a row flow is a closed flow of the map",
			"∀x:(prod(num, num) → real). port_row_flow(S, «arcs», x) ⇒ port_flow(V, σ, ∅, L(x))",
			Derive(func(c *Argument) {
				x := c.FixAs[dartValues]("x")
				flow := c.Assume()
				local := c.Have(
					"each selected cluster carries its lift as a flow cut at its openings",
					Statement{
						Binders:    "∀u:num.",
						Hypotheses: []string{"u ∈ S"},
						Conclusion: "port_flow(«cluster»(u), port_internal(«cluster»(u), σ), «openings»(h, u), F(u, x))",
					},
					Derive(func(q *Argument) {
						u := q.FixAs[Nat]("u")
						inS := q.Assume()
						q.Show(
							"take the row flow as both rows",
							By(flow, inS, lifts.At(u, x, x)))
					}))
				crossing := c.Have(
					"a crossing dart carries its arc's value when it is the arc's chosen dart, and zero otherwise",
					Statement{
						Binders:    "∀d:prod(num, num).",
						Hypotheses: []string{"d ∈ port_darts(V)", "«tail label»(p, d) ≠ «head label»(p, σ, d)"},
						Conclusion: "L(x, d) = " +
							"COND((«tail label»(p, d), «head label»(p, σ, d)) ∈ «arcs» ∧ " +
							"    d = h((«tail label»(p, d), «head label»(p, σ, d))), " +
							"    x((«tail label»(p, d), «head label»(p, σ, d))), " +
							"    &0)",
					},
					Derive(func(q *Argument) {
						d := q.FixAs[dart]("d")
						crosses := q.Assume()
						w, source := q.LetAs[Nat]("w", "«tail label»(p, d)")
						z, target := q.LetAs[Nat]("z", "«head label»(p, σ, d)")
						q.Cases(q.TermAs[Bool]("w ∈ S"))
						q.When(
							"a dart of a selected cluster carries the cut value of that cluster's lift",
							func(t *Argument, inS Fact) {
								value := t.Have(
									"the cluster's lift at d is its cut value",
									"F(w, x, d) = COND((w, z) ∈ «arcs» ∧ d = h((w, z)), x((w, z)), &0)",
									By(
										chosen,
										inS,
										flow,
										crosses,
										source,
										target,
										local.At(w),
										atOpenings.At(w, x),
										At(
											cutValue,
											V,
											σ,
											p,
											S,
											h,
											w,
											t.TermAs[dartValues]("F(w, x)"),
											x,
											d)))
								t.Show(
									"the lift at d is the cluster's",
									By(inS, source, pastedLift, value))
							})
						q.Otherwise(
							"a dart of an unselected cluster carries zero, and no arc leaves that cluster",
							func(t *Argument, outside Fact) {
								t.Show(
									"both sides are zero",
									By(outside, source, target, pastedLift, chosen.At(w, z)))
							})
					}))
				cancels := c.Have(
					"the lift has opposite values on every crossing pair",
					Statement{
						Binders:    "∀d:prod(num, num).",
						Hypotheses: []string{"d ∈ port_darts(V)", "«tail label»(p, d) ≠ «head label»(p, σ, d)"},
						Conclusion: "L(x, d) = -L(x, σ(d))",
					},
					Derive(func(q *Argument) {
						d := q.FixAs[dart]("d")
						crosses := q.Assume()
						w, source := q.LetAs[Nat]("w", "«tail label»(p, d)")
						z, target := q.LetAs[Nat]("z", "«head label»(p, σ, d)")
						reverse := q.Have(
							"the mate is a dart whose mate is d",
							"σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
							By(crosses, pairing.At(d)))
						first := q.Have(
							"the value at d",
							"L(x, d) = COND((w, z) ∈ «arcs» ∧ d = h((w, z)), x((w, z)), &0)",
							By(crosses, source, target, crossing.At(d)))
						second := q.Have(
							"the value at its mate",
							"L(x, σ(d)) = COND((z, w) ∈ «arcs» ∧ σ(d) = h((z, w)), x((z, w)), &0)",
							By(reverse, crosses, source, target, crossing.At(q.TermAs[dart]("σ(d)"))))
						both := q.Have(
							"a crossing dart is chosen exactly when its mate is",
							"((w, z) ∈ «arcs» ∧ d = h((w, z))) ⇔ ((z, w) ∈ «arcs» ∧ σ(d) = h((z, w)))",
							By(reverse, chosen.At(w, z), chosen.At(z, w)))
						q.Cases(q.TermAs[Bool]("(w, z) ∈ «arcs» ∧ d = h((w, z))"))
						q.When(
							"the row flow has opposite values on a chosen pair",
							func(t *Argument, picked Fact) {
								t.Show(
									"the arc and its reverse carry opposite values",
									By(picked, first, second, both, flow, port_map.PortRowFlowDef.At(S, arcs, x)))
							})
						q.Otherwise(
							"an unchosen pair carries zeros",
							func(t *Argument, unpicked Fact) {
								t.Show(
									"zero is its own negative",
									By(unpicked, first, second, both, real_ring.NegZero))
							})
					}))
				c.Show(
					"the lift pastes cluster flows that cancel across the cuts",
					By(
						pairing,
						chosen,
						local,
						cancels,
						pastedLift,
						At(pasteFlow, V, σ, p, S, h, c.TermAs[clusterFlows]("λu:num. F(u, x)"))))
			}))
		area := arg.Have(
			"the total of two lifted row flows is the sum of the rows' areas",
			Statement{
				Binders:    "∀x y:(prod(num, num) → real).",
				Hypotheses: []string{"port_row_flow(S, «arcs», x)", "port_row_flow(S, «arcs», y)"},
				Conclusion: "port_total(V, L(x), L(y)) = " +
					"sum(S, λu:num. port_area(«degree»(u), seq(u, x), seq(u, y)))",
			},
			Derive(func(c *Argument) {
				x, y := c.FixAs[dartValues]("x"), c.FixAs[dartValues]("y")
				flows := c.Assume()
				totals := c.Have(
					"the total of the pasted lifts is the sum of the cluster totals",
					"port_total(V, L(x), L(y)) = sum(S, λu:num. port_total(«cluster»(u), F(u, x), F(u, y)))",
					By(
						finiteV,
						selected,
						pastedLift,
						At(
							pasteArea,
							V,
							p,
							S,
							c.TermAs[clusterFlows]("λu:num. F(u, x)"),
							c.TermAs[clusterFlows]("λu:num. F(u, y)"))))
				each := c.Have(
					"each cluster total is the area of its row",
					Statement{
						Binders:    "∀u:num.",
						Hypotheses: []string{"u ∈ S"},
						Conclusion: "port_total(«cluster»(u), F(u, x), F(u, y)) = " +
							"port_area(«degree»(u), seq(u, x), seq(u, y))",
					},
					Derive(func(q *Argument) {
						u := q.FixAs[Nat]("u")
						inS := q.Assume()
						q.Show(
							"the cluster's routing keeps the area",
							By(inS, flows, lifts.At(u, x, y)))
					}))
				c.Show(
					"add the row areas",
					By(
						totals,
						each,
						real_sum.Congruence.At(
							S,
							c.TermAs[Fun[Nat, Real]]("λu:num. port_total(«cluster»(u), F(u, x), F(u, y))"),
							c.TermAs[Fun[Nat, Real]]("λu:num. port_area(«degree»(u), seq(u, x), seq(u, y))"))))
			}))
		arg.Show(
			"the lift has the row listings, the matrix, the closed flows and the areas",
			By(rows, matrix, closed, area, rowValues))
	})
}

// zeroWedgeArea: the area of two zero lists of four values is zero.
func zeroWedgeArea(ctx *Script) *GoalStackNode {
	return ctx.Lemma("port_area(4, λi:num. real_of_num(0), λi:num. real_of_num(0)) = &0",
		func(c *Argument) {
			c.Show(
				"every wedge of zero coordinates vanishes",
				Simp(Fwd(port_map.PortAreaDef), Fwd(real_ring.SubRefl), Fwd(real_sum.Zero)),
				Basic())
		})
}

// chooseCrossingDarts: every arc has a dart crossing from its tail cluster to
// its head cluster, and the choice can be made so that the reverse arc takes
// the mate of the dart chosen for the arc.
func chooseCrossingDarts(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀S:set(num).",
		Hypotheses: []string{"∀d:prod(num, num). d ∈ port_darts(V) ⇒ σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d"},
		Conclusion: "∃h:(prod(num, num) → prod(num, num)). «chosen darts»(h)",
	}, func(
		c *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		p *Arrow[Nat, Nat],
		S *Expr[Set[Nat]],
		pairing Fact,
	) {
		arc := At(port_map.PortArcMember, V, σ, p, S)
		_, picks := c.ObtainAs[Fun[dart, dart]](
			"choose a dart witnessing each arc",
			"∃g:(prod(num, num) → prod(num, num)). ∀e:prod(num, num). "+
				"    e ∈ «arcs» ⇒ "+
				"    g(e) ∈ port_darts(V) ∧ «tail label»(p, g(e)) = fst(e) ∧ «head label»(p, σ, g(e)) = snd(e)",
			By(
				arc,
				functions.ChooseOn.At(c.TermAs[Fun2[dart, dart, Bool]](
					"λe d:prod(num, num). "+
						"    d ∈ port_darts(V) ∧ «tail label»(p, d) = fst(e) ∧ «head label»(p, σ, d) = snd(e)"),
					c.TermAs[dartSet]("«arcs»"))))
		h, chooses := c.LetAs[Fun[dart, dart]](
			"h", "λe:prod(num, num). COND(fst(e) < snd(e), g(e), σ(g((snd(e), fst(e)))))")
		oriented := c.Have(
			"orient the choice by the order of the labels",
			"∀u v:num. h((u, v)) = COND(u < v, g((u, v)), σ(g((v, u))))",
			Derive(func(q *Argument) {
				q.FixAs[Nat]("u")
				q.FixAs[Nat]("v")
				q.Show(
					"read the oriented choice at the pair",
					chooses.Rw(),
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					Basic())
			}))
		c.Take(h)
		u, v := c.FixAs[Nat]("u"), c.FixAs[Nat]("v")
		directed := c.Assume()
		uv, vu := c.TermAs[dart]("(u, v)"), c.TermAs[dart]("(v, u)")
		fstUV, sndUV := pairs.Fst.At(u, v), pairs.Snd.At(u, v)
		fstVU, sndVU := pairs.Fst.At(v, u), pairs.Snd.At(v, u)
		endpoints := c.Have(
			"the source and target are distinct selected labels",
			"u ∈ S ∧ v ∈ S ∧ u ≠ v",
			By(directed, arc.At(uv), fstUV, sndUV))
		forward := c.Have(
			"the dart chosen for the arc realizes its endpoints",
			"g((u, v)) ∈ port_darts(V) ∧ «tail label»(p, g((u, v))) = u ∧ «head label»(p, σ, g((u, v))) = v",
			By(directed, picks.At(uv), fstUV, sndUV))
		reverseDart := c.Have(
			"pairing reverses the two endpoints",
			"∃d:prod(num, num). d ∈ port_darts(V) ∧ «tail label»(p, d) = v ∧ «head label»(p, σ, d) = u",
			Witness(c.TermAs[dart]("σ(g((u, v)))")),
			By(Normalized, forward, pairing.At(c.TermAs[dart]("g((u, v))"))))
		reverse := c.Have(
			"the reverse arc is an arc",
			"(v, u) ∈ «arcs»",
			By(endpoints, reverseDart, arc.At(vu), fstVU, sndVU))
		c.Cases(c.TermAs[Bool]("u < v"))
		c.When(
			"the increasing arc takes the chosen dart",
			func(q *Argument, increasing Fact) {
				notReversed := q.Have(
					"the reverse order is decreasing",
					"¬(v < u)",
					By(increasing, nat_order.LessThanAsym.At(u, v)))
				q.Show(
					"the decreasing arc takes its mate",
					By(
						Normalized,
						endpoints,
						forward,
						reverse,
						increasing,
						notReversed,
						oriented.At(u, v),
						oriented.At(v, u)))
			})
		c.Otherwise(
			"the decreasing arc takes the mate of the dart chosen for the reverse arc",
			func(q *Argument, decreasing Fact) {
				increasing := q.Have(
					"the reverse labels are increasing",
					"v < u",
					By(decreasing, endpoints, nat_order.LessThanTrichotomy.At(u, v)))
				opposite := q.Have(
					"the dart chosen for the reverse arc realizes its endpoints",
					"g((v, u)) ∈ port_darts(V) ∧ «tail label»(p, g((v, u))) = v ∧ «head label»(p, σ, g((v, u))) = u",
					By(reverse, picks.At(vu), fstVU, sndVU))
				q.Show(
					"the mate restores the ordered endpoints",
					By(
						Normalized,
						endpoints,
						reverse,
						opposite,
						decreasing,
						increasing,
						pairing.At(q.TermAs[dart]("g((v, u))")),
						oriented.At(u, v),
						oriented.At(v, u)))
			})
	})
}

// clusterRouting: a selected cluster, its pairing cut at the cluster, is a
// connected port map whose chosen darts out of the cluster are openings, one
// for each neighbour, so OpenRouting orders them and lifts along the order.
func clusterRouting(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"∀S:set(num). " +
			"∀h:(prod(num, num) → prod(num, num)). " +
			"∀u:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_clusters(V, σ, p)",
			"S ⊆ image(p, V)",
			"finite(«arcs»)",
			"«chosen darts»(h)",
			"u ∈ S",
		},
		Conclusion: "∃b:(num → prod(num, num)). ∃a:(prod(num, num) → num → real). «routing»(h, u, b, a)",
	}, func(
		c *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		p *Arrow[Nat, Nat],
		S *Expr[Set[Nat]],
		h *Arrow[dart, dart],
		u *Expr[Nat],
		mapped, clusters, selected, finite, chosen, inS Fact,
	) {
		arcs := c.TermAs[dartSet]("«arcs»")
		U, cluster := c.LetAs[Set[Nat]]("U", "«cluster»(u)")
		N, neighbours := c.LetAs[Set[Nat]]("N", "port_neighbours(«arcs», u)")
		C, openings := c.LetAs[dartSet]("C", "image(λv:num. h((u, v)), N)")
		τ := c.TermAs[Fun[dart, dart]]("port_internal(U, σ)")
		inside := c.Have(
			"the cluster lies in the vertex set",
			"U ⊆ V",
			cluster.Rw(),
			SetTacMembership())
		connected := c.Have(
			"the cluster is connected before its pairing is cut",
			"graph_connected(U, port_simple(σ))",
			cluster.Rw(),
			By(
				selected,
				inS,
				clusters,
				set_basic.SubsetDef.At(S, c.TermAs[Set[Nat]]("image(p, V)")),
				port_map.PortClustersDef.At(V, σ, p)))
		patch := c.Have(
			"the cut cluster is a connected port map",
			"port_map_on(U, port_internal(U, σ)) ∧ graph_connected(U, port_simple(port_internal(U, σ)))",
			By(
				mapped,
				inside,
				connected,
				port_map.PortInternalMap.At(V, U, σ),
				At(port_map.PortInternalConnected, V, U, σ)))
		opens := c.Have(
			"a chosen dart out of the cluster is fixed by the cut, so an opening",
			"C ⊆ port_open(U, port_internal(U, σ))",
			openings.Rw(),
			Simp(Fwd(set_image.ImageSubsetIff)),
			Derive(func(q *Argument) {
				v := q.FixAs[Nat]("v")
				neighbour := q.Assume()
				arc := q.Have(
					"the neighbour gives an arc out of u",
					"(u, v) ∈ «arcs»",
					BySets(neighbours, neighbour, port_map.PortNeighboursDef.At(arcs, u)))
				d := q.TermAs[dart]("h((u, v))")
				crossing := q.Have(
					"the chosen dart lies over the cluster and its mate does not",
					"h((u, v)) ∈ port_darts(U) ∧ σ(h((u, v))) ∉ port_darts(U)",
					cluster.Rw(),
					BySets(
						arc,
						chosen.At(u, v),
						port_map.PortDartMember.At(V, d),
						port_map.PortDartMember.At(q.TermAs[Set[Nat]]("«cluster»(u)"), d),
						port_map.PortDartMember.At(q.TermAs[Set[Nat]]("«cluster»(u)"), q.TermAs[dart]("σ(h((u, v)))"))))
				fixed := q.Have(
					"the cut fixes the chosen dart",
					"port_internal(U, σ, h((u, v))) = h((u, v))",
					By(crossing, port_map.PortInternalDef.At(U, σ, d)))
				q.Show(
					"the chosen dart is an opening of the cut cluster",
					BySets(crossing, fixed, port_map.PortOpenDef.At(U, τ)))
			}))
		injective := c.Have(
			"the head labels tell the chosen darts apart",
			"injective_on(N, λv:num. h((u, v)))",
			Unfold(functions.InjectiveOnDef),
			Derive(func(q *Argument) {
				v, t := q.FixAs[Nat]("v"), q.FixAs[Nat]("t")
				equal := q.Assume()
				q.Show(
					"equal darts have equal head labels",
					BySets(equal, neighbours, port_map.PortNeighboursDef.At(arcs, u), chosen.At(u, v), chosen.At(u, t)))
			}))
		count := c.Have(
			"there is one opening for each neighbour",
			"card(C) = card(N)",
			openings.Rw(),
			By(
				finite,
				neighbours,
				At(port_map.PortNeighboursFinite, arcs, u),
				injective,
				cardinality.CardImageInj.At(c.TermAs[Fun[Nat, dart]]("λv:num. h((u, v))"), N)))
		c.Show(
			"OpenRouting orders the openings of the patch",
			By(patch, opens, count, port_map.OpenRouting.At(U, τ, C, c.TermAs[Nat]("card(N)"))))
	})
}

// openingRow: reading the head labels of the openings of a cluster along an
// order of them lists the neighbours of its label once each, the dart at each
// position being the chosen dart of that position's arc.
func openingRow(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"∀S:set(num). " +
			"∀h:(prod(num, num) → prod(num, num)). " +
			"∀u:num. " +
			"∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"«chosen darts»(h)",
			"port_boundary(«degree»(u), b) = «openings»(h, u)",
		},
		Conclusion: "image(λi:num. «head label»(p, σ, b(i)), {i:num | i < «degree»(u)}) = " +
			"port_neighbours(«arcs», u) ∧ " +
			"injective_on({i:num | i < «degree»(u)}, λi:num. «head label»(p, σ, b(i))) ∧ " +
			"(∀i:num. i < «degree»(u) ⇒ b(i) = h((u, «head label»(p, σ, b(i)))))",
	}, func(
		c *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		p *Arrow[Nat, Nat],
		S *Expr[Set[Nat]],
		h *Arrow[dart, dart],
		u *Expr[Nat],
		b *Arrow[Nat, dart],
		chosen, ordered Fact,
	) {
		arcs := c.TermAs[dartSet]("«arcs»")
		N, neighbours := c.LetAs[Set[Nat]]("N", "port_neighbours(«arcs», u)")
		I, positions := c.LetAs[Set[Nat]]("I", "{i:num | i < card(N)}")
		r, row := c.LetAs[Fun[Nat, Nat]]("r", "λi:num. «head label»(p, σ, b(i))")
		label := c.TermAs[Fun[dart, Nat]]("«head label»(p, σ)")
		listed := c.Have(
			"the order lists exactly the chosen darts out of u",
			"image(b, I) = image(λv:num. h((u, v)), N)",
			By(ordered, positions, port_map.PortBoundaryDef.At(c.TermAs[Nat]("card(N)"), b)))
		heads := c.Have(
			"the chosen dart of each neighbour has that neighbour as head label",
			"∀v:num. v ∈ N ⇒ «head label»(p, σ, h((u, v))) = v",
			Derive(func(q *Argument) {
				v := q.FixAs[Nat]("v")
				neighbour := q.Assume()
				q.Show(
					"read the head of the chosen dart",
					BySets(neighbour, neighbours, port_map.PortNeighboursDef.At(arcs, u), chosen.At(u, v)))
			}))
		composed := c.Have(
			"the row reads the head label of each opening in order",
			"r = «head label»(p, σ) ∘ b",
			row.Rw(),
			Simp(Fwd(functions.ComposeApply)),
			Basic())
		labelled := c.Have(
			"the head labels of the chosen darts out of u are its neighbours",
			"image(«head label»(p, σ), image(λv:num. h((u, v)), N)) = N",
			Simp(Rev(set_image.ImageCompose), Fwd(functions.ComposeApply)),
			By(
				heads,
				set_image.ImageCongruence.At(
					c.TermAs[Fun[Nat, Nat]]("λv:num. «head label»(p, σ, h((u, v)))"),
					c.TermAs[Fun[Nat, Nat]]("λv:num. v"),
					N),
				set_image.ImageIdentity.At(N)))
		enumerated := c.Have(
			"the row lists the neighbours",
			"image(r, I) = N",
			By(Normalized, listed, composed, labelled, set_image.ImageCompose.At(label, b, I)))
		injective := c.Have(
			"as many positions as neighbours repeat none",
			"injective_on(I, r)",
			By(enumerated, positions, At(port_map.ListingInjective, N, r)))
		matching := c.Have(
			"each position holds the chosen dart of its neighbour",
			"∀i:num. i < card(N) ⇒ b(i) = h((u, r(i)))",
			Derive(func(q *Argument) {
				i := q.FixAs[Nat]("i")
				below := q.Assume()
				opening := q.Have(
					"the dart at this position is a chosen dart out of u",
					"b(i) ∈ image(λv:num. h((u, v)), N)",
					BySets(below, listed, positions, set_image.FunInImage.At(b, I, i)))
				v, picked := q.ObtainAs[Nat](
					"a neighbour chose this dart",
					"∃v:num. v ∈ N ∧ b(i) = h((u, v))",
					BySets(opening))
				q.Show(
					"the head label of that dart is the neighbour",
					row.Rw(),
					By(Normalized, picked, heads.At(v)))
			}))
		c.Show(
			"the row lists the neighbours once each, each at its chosen dart",
			By(enumerated, injective, matching, row))
	})
}

// rowMatrix: a row r listing the neighbours of w once each turns the lift of
// the row's values into a sum over the arcs, an arc out of w weighted by the
// coefficient at its position in the row and every other arc by zero.
func rowMatrix(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀A:set(prod(num, num)). " +
			"∀w n:num. " +
			"∀r:(num → num). " +
			"∀c:(prod(num, num) → num → real). " +
			"∀x:(prod(num, num) → real). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"image(r, {i:num | i < n}) = port_neighbours(A, w)",
			"injective_on({i:num | i < n}, r)",
		},
		Conclusion: "port_lift(n, c, λi:num. x((w, r(i))), d) = " +
			"sum(A, " +
			"    λe:prod(num, num). COND(fst(e) = w, c(d, inverse_on({i:num | i < n}, r, snd(e))), &0) * x(e))",
	}, func(
		q *Argument,
		A *Expr[dartSet],
		w, n *Expr[Nat],
		r *Arrow[Nat, Nat],
		c *Arrow2[dart, Nat, Real],
		x *Arrow[dart, Real],
		d *Expr[dart],
		onto, injective Fact,
	) {
		I, positions := q.LetAs[Set[Nat]]("I", "{i:num | i < n}")
		m, pairsAt := q.LetAs[Fun[Nat, dart]]("m", "λi:num. (w, r(i))")
		E, arcsAt := q.LetAs[dartSet]("E", "image(m, I)")
		G, summand := q.LetAs[dartValues](
			"G", "λe:prod(num, num). COND(fst(e) = w, c(d, inverse_on(I, r, snd(e))), &0) * x(e)")
		fibre := q.Have(
			"the row positions reach exactly the arcs out of w",
			"E = {e:prod(num, num) | e ∈ A ∧ fst(e) = w}",
			Simp(Fwd(set_basic.Extension)),
			Derive(func(t *Argument) {
				e := t.FixAs[dart]("e")
				t.Iff()
				t.Forward(
					"every row position is an arc out of w",
					func(s *Argument, inImage Fact) {
						i, atIndex := s.ObtainAs[Nat](
							"write the arc at one position",
							"∃i:num. i ∈ I ∧ e = m(i)",
							BySets(inImage, arcsAt))
						s.Show(
							"its head is a neighbour of w",
							BySets(
								atIndex,
								onto,
								pairsAt,
								port_map.PortNeighboursDef.At(A, w),
								set_image.FunInImage.At(r, I, i),
								pairs.Fst.At(w, s.TermAs[Nat]("r(i)"))))
					})
				t.Backward(
					"every arc out of w is visited by the row",
					func(s *Argument, outgoing Fact) {
						pair := s.Have(
							"the head of the arc is a neighbour of w",
							"(w, snd(e)) ∈ A",
							BySets(outgoing, pairs.PairEta.At(e)))
						listed := s.Have(
							"the head occurs in the row",
							"snd(e) ∈ image(r, I)",
							BySets(pair, onto, port_map.PortNeighboursDef.At(A, w)))
						i, atIndex := s.ObtainAs[Nat](
							"choose the position of the head",
							"∃i:num. i ∈ I ∧ snd(e) = r(i)",
							BySets(listed))
						equal := s.Have(
							"that position gives the arc",
							"e = m(i)",
							BySets(outgoing, pairsAt, atIndex, pairs.PairEta.At(e)))
						s.Show(
							"the arc is in the image",
							By(Normalized, equal, atIndex, arcsAt, set_image.FunInImage.At(m, I, i)))
					})
			}))
		supported := q.Have(
			"summands off the row vanish",
			"∀e:prod(num, num). e ∈ A ∧ e ∉ E ⇒ G(e) = &0",
			Derive(func(t *Argument) {
				t.FixAs[dart]("e")
				excluded := t.Assume()
				different := t.Have(
					"an arc off the row leaves another label",
					"fst(e) ≠ w",
					BySets(excluded, fibre))
				t.Show(
					"its coefficient is zero",
					summand.Rw(),
					By(different, real_ring.MulLeftZero.At(t.TermAs[Real]("x(e)"))))
			}))
		restricted := q.Have(
			"only arcs out of w contribute",
			"sum(E, G) = sum(A, G)",
			BySets(fibre, supported, real_sum.Superset.At(E, A, G)))
		onePosition := q.Have(
			"distinct positions give distinct arcs",
			"injective_on(I, m)",
			pairsAt.Rw(),
			Unfold(functions.InjectiveOnDef),
			Derive(func(t *Argument) {
				t.FixAs[Nat]("i")
				t.FixAs[Nat]("j")
				equal := t.Assume()
				t.Show(
					"equal arcs out of w have equal heads",
					By(equal, injective, pairs.PairEq.At(w, t.TermAs[Nat]("r(i)"), w, t.TermAs[Nat]("r(j)"))))
			}))
		indexed := q.Have(
			"reindex the arcs out of w by their row positions",
			"sum(E, G) = sum(I, G ∘ m)",
			By(Normalized, arcsAt, onePosition, real_sum.Image.At(I, m, G)))
		summands := q.Have(
			"the summand at a row position is the coefficient there times the row's value",
			"∀i:num. i ∈ I ⇒ G(m(i)) = c(d, i) * x((w, r(i)))",
			Derive(func(t *Argument) {
				i := t.FixAs[Nat]("i")
				inRow := t.Assume()
				index := t.Have(
					"the inverse of the row recovers the position",
					"inverse_on(I, r, r(i)) = i",
					By(inRow, injective, functions.InverseOnLeft.At(I, r, i)))
				t.Show(
					"read the summand at the position",
					summand.Rw(),
					pairsAt.Rw(),
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					By(Normalized, index))
			}))
		formula := q.Have(
			"the reindexed sum is the lift of the row's values",
			"sum(I, G ∘ m) = port_lift(n, c, λi:num. x((w, r(i))), d)",
			Simp(Fwd(functions.ComposeApply)),
			Unfold(port_map.PortLiftDef),
			By(
				positions,
				summands,
				real_sum.Congruence.At(
					I,
					q.TermAs[Fun[Nat, Real]]("λi:num. G(m(i))"),
					q.TermAs[Fun[Nat, Real]]("λi:num. c(d, i) * x((w, r(i)))"))))
		q.Show(
			"the lift is the sum over the arcs out of w",
			By(Normalized, restricted, indexed, formula, pairsAt))
	})
}

// chosenOpening: an opening of a cluster is the chosen dart of the arc from
// the cluster's label to the dart's head label.
func chosenOpening(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"∀S:set(num). " +
			"∀h:(prod(num, num) → prod(num, num)). " +
			"∀u:num. " +
			"∀d:prod(num, num).",
		Hypotheses: []string{"«chosen darts»(h)", "d ∈ «openings»(h, u)"},
		Conclusion: "(u, «head label»(p, σ, d)) ∈ «arcs» ∧ d = h((u, «head label»(p, σ, d)))",
	}, func(
		c *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		p *Arrow[Nat, Nat],
		S *Expr[Set[Nat]],
		h *Arrow[dart, dart],
		u *Expr[Nat],
		d *Expr[dart],
		chosen, opening Fact,
	) {
		v, picked := c.ObtainAs[Nat](
			"some neighbour of u chose the dart",
			"∃v:num. v ∈ port_neighbours(«arcs», u) ∧ d = h((u, v))",
			BySets(opening))
		arc := c.Have(
			"the neighbour gives an arc out of u",
			"(u, v) ∈ «arcs»",
			BySets(picked, port_map.PortNeighboursDef.At(c.TermAs[dartSet]("«arcs»"), u)))
		c.Show(
			"the head label of the chosen dart is that neighbour",
			By(picked, arc, chosen.At(u, v)))
	})
}

// cutDartValue: a flow on a cluster cut at its openings, taking the value of
// each arc out of the cluster at the arc's chosen dart, carries at a crossing
// dart its arc's value when the dart is the chosen one and zero otherwise:
// the cut fixes an unchosen crossing dart, which the flow law then makes its
// own negative.
func cutDartValue(ctx *Script, opening *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"∀S:set(num). " +
			"∀h:(prod(num, num) → prod(num, num)). " +
			"∀u:num. " +
			"∀f x:(prod(num, num) → real). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"«chosen darts»(h)",
			"port_flow(«cluster»(u), port_internal(«cluster»(u), σ), «openings»(h, u), f)",
			"∀v:num. v ∈ port_neighbours(«arcs», u) ⇒ f(h((u, v))) = x((u, v))",
			"d ∈ port_darts(V)",
			"«tail label»(p, d) = u",
			"«head label»(p, σ, d) ≠ u",
		},
		Conclusion: "f(d) = " +
			"COND((u, «head label»(p, σ, d)) ∈ «arcs» ∧ d = h((u, «head label»(p, σ, d))), " +
			"    x((u, «head label»(p, σ, d))), " +
			"    &0)",
	}, func(
		c *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		p *Arrow[Nat, Nat],
		S *Expr[Set[Nat]],
		h *Arrow[dart, dart],
		u *Expr[Nat],
		f, x *Arrow[dart, Real],
		d *Expr[dart],
		chosen, flow, values, isDart, tail, head Fact,
	) {
		arcs := c.TermAs[dartSet]("«arcs»")
		z, target := c.LetAs[Nat]("z", "«head label»(p, σ, d)")
		U, cluster := c.LetAs[Set[Nat]]("U", "«cluster»(u)")
		c.Cases(c.TermAs[Bool]("(u, z) ∈ «arcs» ∧ d = h((u, z))"))
		c.When(
			"the chosen dart of an arc carries the arc's value",
			func(q *Argument, picked Fact) {
				neighbour := q.Have(
					"the head label is a neighbour of u",
					"z ∈ port_neighbours(«arcs», u)",
					BySets(picked, port_map.PortNeighboursDef.At(arcs, u)))
				q.Show(
					"read the value at the chosen dart",
					By(picked, neighbour, values.At(z)))
			})
		c.Otherwise(
			"an unchosen crossing dart is fixed by the cut and carries zero",
			func(q *Argument, unpicked Fact) {
				cut := q.Have(
					"the dart lies over the cluster and its mate does not",
					"d ∈ port_darts(U) ∧ σ(d) ∉ port_darts(U)",
					cluster.Rw(),
					BySets(
						isDart,
						tail,
						head,
						target,
						port_map.PortDartMember.At(V, d),
						port_map.PortDartMember.At(q.TermAs[Set[Nat]]("«cluster»(u)"), d),
						port_map.PortDartMember.At(q.TermAs[Set[Nat]]("«cluster»(u)"), q.TermAs[dart]("σ(d)"))))
				closed := q.Have(
					"an unchosen dart is no opening",
					"d ∉ «openings»(h, u)",
					By(chosen, unpicked, target, At(opening, V, σ, p, S, h, u, d)))
				fixed := q.Have(
					"the cut fixes the dart",
					"port_internal(U, σ, d) = d",
					By(cut, port_map.PortInternalDef.At(U, σ, d)))
				opposite := q.Have(
					"the flow law makes the value its own negative",
					"f(d) = -f(d)",
					By(
						flow,
						cut,
						closed,
						fixed,
						port_map.PortFlowDef.At(
							U,
							q.TermAs[Fun[dart, dart]]("port_internal(U, σ)"),
							q.TermAs[dartSet]("«openings»(h, u)"),
							f)))
				zero := q.Have(
					"so the value is zero",
					"f(d) = &0",
					ByArith(opposite))
				q.Show(
					"the unchosen case reads zero",
					By(unpicked, zero))
			})
	})
}

// pastedVertex: at the ports of a vertex the pasted flow is the flow of the
// vertex's cluster when its label is selected, and zero otherwise.
func pastedVertex(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀p:(num → num). ∀S:set(num). ∀f:(num → prod(num, num) → real). ∀v w:num.",
		Hypotheses: []string{"w = p(v)"},
		Conclusion: "(w ∈ S ⇒ (λi:num. «paste»(f, (v, i))) = (λi:num. f(w, (v, i)))) ∧ " +
			"(w ∉ S ⇒ (λi:num. «paste»(f, (v, i))) = (λi:num. real_of_num(0)))",
	}, func(
		c *Argument,
		p *Arrow[Nat, Nat],
		S *Expr[Set[Nat]],
		f *Arrow2[Nat, dart, Real],
		v, w *Expr[Nat],
		label Fact,
	) {
		c.Show(
			"read the pasted flow port by port",
			SplitConj(
				Case(
					"at a selected label it is the cluster's flow",
					Derive(func(q *Argument) {
						selected := q.Assume()
						q.Do(Funext())
						q.FixAs[Nat]("i")
						q.Show(
							"the port's vertex has the selected label",
							Simp(Fwd(pairs.Fst)),
							By(Normalized, selected, label))
					})),
				Case(
					"at an unselected label it is zero",
					Derive(func(q *Argument) {
						outside := q.Assume()
						q.Do(Funext())
						q.FixAs[Nat]("i")
						q.Show(
							"the port's vertex has an unselected label",
							Simp(Fwd(pairs.Fst)),
							By(Normalized, outside, label))
					}))))
	})
}

// pastedFlow: flows on the selected clusters, each cut at the cluster's chosen
// darts, paste into a closed flow of the map when the pasted values are
// opposite on every crossing pair: an internal pair stays a pair of its cut
// cluster, as an opening crosses, and each vertex balances in its cluster.
func pastedFlow(ctx *Script, opening, vertex *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"∀S:set(num). " +
			"∀h:(prod(num, num) → prod(num, num)). " +
			"∀f:(num → prod(num, num) → real).",
		Hypotheses: []string{
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
			"«chosen darts»(h)",
			"∀u:num. u ∈ S ⇒ port_flow(«cluster»(u), port_internal(«cluster»(u), σ), «openings»(h, u), f(u))",
			"∀d:prod(num, num). " +
				"    d ∈ port_darts(V) ∧ «tail label»(p, d) ≠ «head label»(p, σ, d) ⇒ " +
				"    «paste»(f, d) = -«paste»(f, σ(d))",
		},
		Conclusion: "port_flow(V, σ, ∅, «paste»(f))",
	}, func(
		c *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[dart, dart],
		p *Arrow[Nat, Nat],
		S *Expr[Set[Nat]],
		h *Arrow[dart, dart],
		f *Arrow2[Nat, dart, Real],
		pairing, chosen, flows, crossing Fact,
	) {
		laws := c.Have(
			"each cluster flow cancels across the pairs of the cut cluster and balances at its vertices",
			Statement{
				Binders:    "∀u:num.",
				Hypotheses: []string{"u ∈ S"},
				Conclusion: "(∀d:prod(num, num). " +
					"    d ∈ port_darts(«cluster»(u)) ∧ d ∉ «openings»(h, u) ⇒ " +
					"    f(u, d) = -f(u, port_internal(«cluster»(u), σ, d))) ∧ " +
					"(∀v:num. v ∈ «cluster»(u) ⇒ sum({i:num | i < 4}, λi:num. f(u, (v, i))) = &0)",
			},
			Derive(func(q *Argument) {
				u := q.FixAs[Nat]("u")
				inS := q.Assume()
				q.Show(
					"read the flow law of the cluster",
					By(
						inS,
						flows.At(u),
						port_map.PortFlowDef.At(
							q.TermAs[Set[Nat]]("«cluster»(u)"),
							q.TermAs[Fun[dart, dart]]("port_internal(«cluster»(u), σ)"),
							q.TermAs[dartSet]("«openings»(h, u)"),
							q.TermAs[dartValues]("f(u)"))))
			}))
		inCluster := c.Have(
			"a dart of the map lies over exactly its own cluster",
			"∀u:num. ∀d:prod(num, num). d ∈ port_darts(V) ⇒ (d ∈ port_darts(«cluster»(u)) ⇔ p(fst(d)) = u)",
			Derive(func(q *Argument) {
				q.FixAs[Nat]("u")
				d := q.FixAs[dart]("d")
				isDart := q.Assume()
				q.Show(
					"the port bounds are those of the map",
					BySets(
						isDart,
						port_map.PortDartMember.At(V, d),
						port_map.PortDartMember.At(q.TermAs[Set[Nat]]("«cluster»(u)"), d)))
			}))
		antisymmetric := c.Have(
			"the pasted values cancel on every pair of the map",
			"∀d:prod(num, num). d ∈ port_darts(V) ∧ d ∉ ∅ ⇒ «paste»(f, d) = -«paste»(f, σ(d))",
			Derive(func(q *Argument) {
				d := q.FixAs[dart]("d")
				isDart := q.Assume()
				w, source := q.LetAs[Nat]("w", "«tail label»(p, d)")
				z, target := q.LetAs[Nat]("z", "«head label»(p, σ, d)")
				mate := q.TermAs[dart]("σ(d)")
				reverse := q.Have(
					"the mate is a dart whose mate is d",
					"σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
					By(isDart, pairing.At(d)))
				q.Cases(q.TermAs[Bool]("w = z"))
				q.When(
					"an internal pair stays a pair of its cluster",
					func(t *Argument, same Fact) {
						t.Cases(t.TermAs[Bool]("w ∈ S"))
						t.When(
							"the cluster's flow cancels across the pair",
							func(s *Argument, selected Fact) {
								cluster := s.TermAs[Set[Nat]]("«cluster»(w)")
								internal := s.Have(
									"both darts lie over the cluster",
									"d ∈ port_darts(«cluster»(w)) ∧ σ(d) ∈ port_darts(«cluster»(w))",
									By(isDart, reverse, source, target, same, inCluster.At(w, d), inCluster.At(w, mate)))
								unmarked := s.Have(
									"an internal dart is no opening, every opening crossing",
									"d ∉ «openings»(h, w)",
									By(chosen, same, target, At(opening, V, σ, p, S, h, w, d), chosen.At(w, z)))
								preserved := s.Have(
									"the cut keeps the pair",
									"port_internal(«cluster»(w), σ, d) = σ(d)",
									By(internal, port_map.PortInternalDef.At(cluster, σ, d)))
								cancel := s.Have(
									"the cluster's flow has opposite values on the pair",
									"f(w, d) = -f(w, σ(d))",
									By(selected, internal, unmarked, preserved, laws.At(w)))
								s.Show(
									"both pasted values read the cluster's flow",
									By(selected, same, cancel))
							})
						t.Otherwise(
							"both darts lie outside the selected clusters",
							func(s *Argument, outside Fact) {
								s.Show(
									"both pasted values are zero",
									By(outside, same, real_ring.NegZero))
							})
					})
				q.Otherwise(
					"a crossing pair cancels by hypothesis",
					func(t *Argument, different Fact) {
						t.Show(
							"read the hypothesis at the crossing dart",
							By(Normalized, isDart, different, source, target, crossing.At(d)))
					})
			}))
		balanced := c.Have(
			"every vertex of the map has zero net pasted flow",
			"∀v:num. v ∈ V ⇒ sum({i:num | i < 4}, λi:num. «paste»(f, (v, i))) = &0",
			Derive(func(q *Argument) {
				v := q.FixAs[Nat]("v")
				onMap := q.Assume()
				w, label := q.LetAs[Nat]("w", "p(v)")
				reads := At(vertex, p, S, f, v, w)
				q.Cases(q.TermAs[Bool]("w ∈ S"))
				q.When(
					"a vertex of a selected cluster reads that cluster's balanced flow",
					func(t *Argument, selected Fact) {
						inside := t.Have(
							"the vertex lies in its own cluster",
							"v ∈ «cluster»(w)",
							BySets(onMap, label))
						t.Show(
							"the cluster's flow balances at the vertex",
							By(inside, selected, label, laws.At(w), reads))
					})
				q.Otherwise(
					"a vertex of an unselected cluster carries zeros",
					func(t *Argument, outside Fact) {
						t.Show(
							"a sum of zeros is zero",
							By(outside, label, reads, real_sum.Zero.At(t.TermAs[Set[Nat]]("{i:num | i < 4}"))))
					})
			}))
		c.Show(
			"the pasted flow satisfies both laws of a closed flow",
			By(
				antisymmetric,
				balanced,
				port_map.PortFlowDef.At(V, σ, c.TermAs[dartSet]("∅"), c.TermAs[dartValues]("«paste»(f)"))))
	})
}

// pastedArea: the total of two pasted flows is the sum, over the selected
// labels, of the totals of the two cluster flows: the vertices group by their
// clusters, and an unselected cluster pastes zero.
func pastedArea(ctx *Script, zeroArea, vertex *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀V:set(num). ∀p:(num → num). ∀S:set(num). ∀x y:(num → prod(num, num) → real).",
		Hypotheses: []string{"finite(V)", "S ⊆ image(p, V)"},
		Conclusion: "port_total(V, «paste»(x), «paste»(y)) = " +
			"sum(S, λu:num. port_total(«cluster»(u), x(u), y(u)))",
	}, func(
		c *Argument,
		V *Expr[Set[Nat]],
		p *Arrow[Nat, Nat],
		S *Expr[Set[Nat]],
		x, y *Arrow2[Nat, dart, Real],
		finite, selected Fact,
	) {
		K, labels := c.LetAs[Set[Nat]]("K", "image(p, V)")
		g, vertexAreas := c.LetAs[Fun[Nat, Real]](
			"g", "λv:num. port_area(4, λi:num. «paste»(x, (v, i)), λi:num. «paste»(y, (v, i)))")
		T, clusterAreas := c.LetAs[Fun[Nat, Real]]("T", "λu:num. sum(«cluster»(u), g)")
		original := c.Have(
			"the total sums the vertex areas",
			"port_total(V, «paste»(x), «paste»(y)) = sum(V, g)",
			By(
				vertexAreas,
				port_map.PortTotalDef.At(
					V, c.TermAs[dartValues]("«paste»(x)"), c.TermAs[dartValues]("«paste»(y)"))))
		partition := c.Have(
			"each vertex contributes to its own cluster",
			"sum(V, g) = sum(K, T)",
			clusterAreas.Rw(),
			labels.Rw(),
			By(finite, real_sum.Fibres.At(V, p, g)))
		zero := c.Have(
			"unselected clusters have zero area",
			"∀u:num. u ∈ K ∧ u ∉ S ⇒ T(u) = &0",
			Derive(func(q *Argument) {
				u := q.FixAs[Nat]("u")
				outside := q.Assume()
				atVertex := q.Have(
					"every vertex of the cluster has zero area",
					"∀v:num. v ∈ «cluster»(u) ⇒ g(v) = &0",
					Derive(func(t *Argument) {
						v := t.FixAs[Nat]("v")
						inside := t.Assume()
						label := t.Have(
							"the vertex has the cluster's label",
							"u = p(v)",
							BySets(inside))
						t.Show(
							"its pasted flows are zero, and so is its area",
							vertexAreas.Rw(),
							By(outside, label, At(vertex, p, S, x, v, u), At(vertex, p, S, y, v, u), zeroArea))
					}))
				q.Show(
					"the cluster sum is zero",
					clusterAreas.Rw(),
					By(atVertex, real_sum.EqZero.At(q.TermAs[Set[Nat]]("«cluster»(u)"), g)))
			}))
		agree := c.Have(
			"on a selected cluster the pasted area is the total of the cluster's flows",
			"∀u:num. u ∈ S ⇒ T(u) = port_total(«cluster»(u), x(u), y(u))",
			Derive(func(q *Argument) {
				u := q.FixAs[Nat]("u")
				inS := q.Assume()
				cluster := q.TermAs[Set[Nat]]("«cluster»(u)")
				perVertex := q.Have(
					"the pasted and the cluster's flows agree at every vertex of the cluster",
					"∀v:num. v ∈ «cluster»(u) ⇒ g(v) = port_area(4, λi:num. x(u, (v, i)), λi:num. y(u, (v, i)))",
					Derive(func(t *Argument) {
						v := t.FixAs[Nat]("v")
						inside := t.Assume()
						label := t.Have(
							"the vertex has the cluster's label",
							"u = p(v)",
							BySets(inside))
						t.Show(
							"substitute the cluster's flows in the vertex area",
							vertexAreas.Rw(),
							By(inS, label, At(vertex, p, S, x, v, u), At(vertex, p, S, y, v, u)))
					}))
				q.Show(
					"the cluster sum is the cluster's total",
					clusterAreas.Rw(),
					By(
						perVertex,
						port_map.PortTotalDef.At(cluster, q.TermAs[dartValues]("x(u)"), q.TermAs[dartValues]("y(u)")),
						real_sum.Congruence.At(
							cluster,
							g,
							q.TermAs[Fun[Nat, Real]]("λv:num. port_area(4, λi:num. x(u, (v, i)), λi:num. y(u, (v, i)))"))))
			}))
		restricted := c.Have(
			"the unselected clusters drop out",
			"sum(K, T) = sum(S, T)",
			By(labels, selected, zero, real_sum.Superset.At(S, K, T)))
		clusters := c.Have(
			"the selected cluster areas are the cluster totals",
			"sum(S, T) = sum(S, λu:num. port_total(«cluster»(u), x(u), y(u)))",
			By(
				agree,
				real_sum.Congruence.At(
					S, T, c.TermAs[Fun[Nat, Real]]("λu:num. port_total(«cluster»(u), x(u), y(u))"))))
		c.Show(
			"collect the vertices by their clusters",
			By(original, partition, restricted, clusters))
	})
}
