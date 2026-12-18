package port_map

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// PortProjection removes stationary steps while preserving reachability.
// The involution supplies the reverse of each remaining edge.
var PortProjection = portProjectionThm{family.Add(registry.ProofEntry{
	Name: "PortProjection",
	Key:  "prop_aa8e86c92b27c4c9",
	Reading: "Projecting a four-port involution to its loopless " +
		"simple graph preserves reachability and connected components.",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
		},
		Conclusion: "simple_graph_on(V, port_simple(σ)) ∧ " +
			"graph_components(V, port_step(σ)) = graph_components(V, port_simple(σ)) ∧ " +
			"(∀u v:num. " +
			"    u ∈ V ∧ v ∈ V ⇒ " +
			"    (graph_reachable(V, port_step(σ), u, v) ⇔ graph_reachable(V, port_simple(σ), u, v)))",
		Abbrev: Abbrev{{Name: "PairedDart", Text: "σ((u, i))"}},
	}, func(a *Argument, V *Expr[Set[Nat]], σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]], portMap Fact) {
		steps := a.TermAs[Fun2[Nat, Nat, Bool]]("port_step(σ)")
		projected := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")
		reverse := a.Have(
			"the paired dart reverses each projected edge",
			"∀u v:num. u ∈ V ∧ v ∈ V ∧ port_simple(σ, u, v) ⇒ port_simple(σ, v, u)",
			Derive(func(b *Argument) {
				u, v := b.FixAs[Nat](), b.FixAs[Nat]()
				edge := b.Assume()
				projection := PortSimpleDef.At(σ, u, v)
				distinct := b.Have(
					"the endpoints of the projected edge are distinct",
					"u ≠ v",
					By(edge, projection))
				step := b.Have(
					"the projected edge comes from a port step",
					"port_step(σ, u, v)",
					By(edge, projection))
				i, witness := b.ObtainAs[Nat](
					"take a port at u that is paired with a port at v",
					"∃i:num. i < 4 ∧ fst(σ((u, i))) = v",
					By(step, PortStepDef.At(σ, u, v)))
				paired := b.TermAs[Prod[Nat, Nat]]("«PairedDart»")
				j := b.TermAs[Nat]("snd(«PairedDart»)")
				involution := b.Have(
					"the paired port is a port below four and maps back to the witnessing port",
					"snd(«PairedDart») < 4 ∧ σ(«PairedDart») = (u, i)",
					By(portMap, witness, edge, PortMapDart.At(V, σ, u, i)))
				atTarget := b.Have(
					"the paired dart is at v with that port number",
					"(v, snd(«PairedDart»)) = «PairedDart»",
					By(Normalized, witness, pairs.PairEta.At(paired)))
				returns := b.Have(
					"the paired port returns to u",
					"fst(σ((v, snd(«PairedDart»)))) = u",
					By(Normalized, atTarget, involution, pairs.Fst.At(u, i)))
				back := b.Have(
					"the paired port witnesses the reverse step",
					"port_step(σ, v, u)",
					Simp(Fwd(PortStepDef)),
					Witness(j),
					By(involution, returns))
				b.Show(
					"the reverse step projects to an edge between the same distinct endpoints",
					By(distinct, back, PortSimpleDef.At(σ, v, u)))
			}))
		symmetric := a.Have(
			"projected adjacency is symmetric on the vertices",
			"symmetric_on(V, port_simple(σ))",
			By(reverse, equivalence.SymmetricOnDef.At(V, projected)))
		loopless := a.Have(
			"a projected edge joins distinct vertices",
			"∀v:num. v ∈ V ⇒ ¬port_simple(σ, v, v)",
			Derive(func(b *Argument) {
				v := b.FixAs[Nat]()
				b.Assume()
				b.Show(
					"the projection excludes a step from v to itself",
					By(PortSimpleDef.At(σ, v, v)))
			}))
		simple := a.Have(
			"symmetry and absence of loops give a simple graph",
			"simple_graph_on(V, port_simple(σ))",
			Unfold(simple_graph.SimpleGraphOn),
			By(symmetric, loopless))

		lift := a.Have(
			"a projected edge lifts to a port step",
			"∀u v:num. u ∈ V ∧ v ∈ V ∧ port_simple(σ, u, v) ⇒ graph_reachable(V, port_step(σ), u, v)",
			Derive(func(b *Argument) {
				u, v := b.FixAs[Nat](), b.FixAs[Nat]()
				edge := b.Assume()
				step := b.Have(
					"every projected edge is a port step",
					"port_step(σ, u, v)",
					By(edge, PortSimpleDef.At(σ, u, v)))
				b.Show(
					"the port step is a walk of length one",
					By(edge, step, simple_graph.AdjacentReachable.At(V, steps, u, v)))
			}))
		project := a.Have(
			"each port step projects to a walk",
			"∀u v:num. u ∈ V ∧ v ∈ V ∧ port_step(σ, u, v) ⇒ graph_reachable(V, port_simple(σ), u, v)",
			Derive(func(b *Argument) {
				u, v := b.FixAs[Nat](), b.FixAs[Nat]()
				step := b.Assume()
				b.Cases(b.TermAs[Bool]("u = v"))
				b.When(
					"a stationary step is replaced by the empty walk",
					func(c *Argument, same Fact) {
						c.Show(
							"the empty walk has the required endpoints",
							Simp(Fwd(same)),
							By(simple_graph.ReachableReflexive.At(V, projected, v)))
					})
				b.Otherwise(
					"a step between distinct vertices projects to an edge",
					func(c *Argument, distinct Fact) {
						edge := c.Have(
							"the original step survives the projection",
							"port_simple(σ, u, v)",
							By(distinct, step, PortSimpleDef.At(σ, u, v)))
						c.Show(
							"the projected edge gives a walk of length one",
							By(step, edge, simple_graph.AdjacentReachable.At(V, projected, u, v)))
					})
			}))
		sameWalks := a.Have(
			"walks in the two relations reach the same endpoints",
			"∀u v:num. graph_reachable(V, port_step(σ), u, v) ⇔ graph_reachable(V, port_simple(σ), u, v)",
			Derive(func(b *Argument) {
				u, v := b.FixAs[Nat](), b.FixAs[Nat]()
				b.Iff()
				b.Forward(
					"project each step of the port walk",
					func(c *Argument, walk Fact) {
						c.Show(
							"the projected walk reaches v",
							By(project, walk, simple_graph.ReachableLift.At(V, steps, projected, u, v)))
					})
				b.Backward(
					"lift each edge of the projected walk",
					func(c *Argument, walk Fact) {
						c.Show(
							"the lifted port walk reaches v",
							By(lift, walk, simple_graph.ReachableLift.At(V, projected, steps, u, v)))
					})
			}))
		sameRelation := a.Have(
			"pointwise equivalence identifies the reachability relations",
			"graph_reachable(V, port_step(σ)) = graph_reachable(V, port_simple(σ))",
			Funext(),
			By(sameWalks))
		sameComponents := a.Have(
			"the same reachability relation gives the same component quotient",
			"graph_components(V, port_step(σ)) = graph_components(V, port_simple(σ))",
			Simp(Fwd(simple_graph.ComponentsDef), Fwd(sameRelation)),
			Basic())
		a.Show(
			"projection yields a simple graph with the same components and reachability",
			By(simple, sameComponents, sameWalks))
	}),
})}

// ClusterProjection counts the oriented edges between selected labels and
// bounds the number of labels of a connected map by its crossing darts.
var ClusterProjection = clusterProjectionThm{family.Add(registry.ProofEntry{
	Name: "ClusterProjection",
	Key:  "prop_27548b8b891d3e35",
	Reading: "The quotient on a selected set of cluster labels has twice as many directed " +
		"arcs as simple edges and at most as many arcs as crossing darts. For a connected port " +
		"map the number of cluster labels is at most the number of crossing darts plus one.",
	Build: family.Sections(Statement{
		Binders: "∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀S:set(num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_clusters(V, σ, p)",
			"S ⊆ image(p, V)",
		},
		Conclusion: "card(port_arcs(V, σ, p, S)) = " +
			"2 * card(graph_edges(S, λi:num. λj:num. (i, j) ∈ port_arcs(V, σ, p, S))) ∧ " +
			"card(port_arcs(V, σ, p, S)) ≤ port_cross(V, σ, p) ∧ " +
			"(graph_connected(V, port_simple(σ)) ⇒ card(image(p, V)) ≤ port_cross(V, σ, p) + 1)",
		Abbrev: Abbrev{
			{Name: "Crosses", Text: "λd:prod(num, num). p(fst(d)) ≠ p(fst(σ(d)))"},
			{Name: "CrossingDarts", Text: "{d:prod(num, num) | d ∈ port_darts(V) ∧ «Crosses»(d)}"},
			{Name: "DartLabels", Text: "λd:prod(num, num). (p(fst(d)), p(fst(σ(d))))"},
			{Name: "Arcs", Text: "λQ:set(num). port_arcs(V, σ, p, Q)"},
			{Name: "Adjacency", Text: "λQ:set(num). λi j:num. (i, j) ∈ «Arcs»(Q)"},
			{Name: "Outgoing", Text: "λi:num. {d:prod(num, num) | d ∈ «Arcs»(S) ∧ fst(d) = i}"},
			{Name: "QuotientWalk", Text: "graph_reachable(image(p, V), «Adjacency»(image(p, V)))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		arcEndpoints := ctx.Lemma(
			"∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀S:set(num). ∀i j:num. "+
				"    (i, j) ∈ «Arcs»(S) ⇔ "+
				"    i ∈ S ∧ "+
				"    j ∈ S ∧ "+
				"    i ≠ j ∧ "+
				"    (∃d:prod(num, num). d ∈ port_darts(V) ∧ p(fst(d)) = i ∧ p(fst(σ(d))) = j)",
			func(
				a *Argument,
				V *Expr[Set[Nat]],
				σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
				p *Arrow[Nat, Nat],
				S *Expr[Set[Nat]],
				i, j *Expr[Nat],
			) {
				arc := a.Have(
					"an arc records a dart whose label pair lies in the product off the diagonal",
					"(i, j) ∈ «Arcs»(S) ⇔ "+
						"(i, j) ∈ set_cross(S, S) ∧ "+
						"fst((i, j)) ≠ snd((i, j)) ∧ "+
						"(∃d:prod(num, num). d ∈ port_darts(V) ∧ (i, j) = «DartLabels»(d))",
					Unfold(PortArcsDef),
					SetTacMembership())
				coordinates := a.Simplified(
					arc,
					Fwd(set_product.InCross),
					Fwd(pairs.Fst),
					Fwd(pairs.Snd),
					Fwd(pairs.PairEq))
				a.Show(
					"the two coordinates give the source and target labels",
					By(coordinates))
			})

		boundedByDarts := ctx.Lemma(Statement{
			Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀S:set(num).",
			Hypotheses: []string{"port_map_on(V, σ)"},
			Conclusion: "card(«Arcs»(S)) ≤ port_cross(V, σ, p)",
		}, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			S *Expr[Set[Nat]],
			portMap Fact,
		) {
			darts := a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)")
			arcs := a.TermAs[Set[Prod[Nat, Nat]]]("«Arcs»(S)")
			crossing := a.TermAs[Set[Prod[Nat, Nat]]]("«CrossingDarts»")
			labelPair := a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«DartLabels»")
			crossingImage := a.TermAs[Set[Prod[Nat, Nat]]]("image(«DartLabels», «CrossingDarts»)")
			finiteDarts := a.Have(
				"each vertex has four possible ports",
				"finite(port_darts(V))",
				Unfold(PortDartsDef),
				By(
					portMap,
					PortMapOnDef.At(V, σ),
					finite_set.FiniteProduct.At(V, a.TermAs[Set[Nat]]("{i:num | i < 4}")),
					num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("4"))))
			finiteCrossing := a.Have(
				"the crossing darts form a finite restriction of the dart set",
				"finite(«CrossingDarts»)",
				By(finiteDarts, finite_set.FiniteRestrict.At(darts, a.TermAs[Set[Prod[Nat, Nat]]]("«Crosses»"))))
			subset := a.Have(
				"each selected arc is the label pair of a crossing dart",
				"«Arcs»(S) ⊆ image(«DartLabels», «CrossingDarts»)",
				BySets(PortArcsDef.At(V, σ, p, S), pairs.Fst, pairs.Snd))
			imageBound := a.Have(
				"keeping only selected labels can only decrease the number of arcs",
				"card(«Arcs»(S)) ≤ card(image(«DartLabels», «CrossingDarts»))",
				By(
					finiteCrossing,
					subset,
					finite_set.FiniteImage.At(labelPair, crossing),
					cardinality.CardSubset.At(arcs, crossingImage)))
			a.Show(
				"forgetting the individual darts cannot increase their count",
				Unfold(PortCrossDef),
				ByArith(finiteCrossing, imageBound, cardinality.CardImageLe.At(labelPair, crossing)))
		})

		quotientSimple := ctx.Lemma(Statement{
			Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀S:set(num).",
			Hypotheses: []string{"port_map_on(V, σ)"},
			Conclusion: "simple_graph_on(S, «Adjacency»(S))",
		}, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			S *Expr[Set[Nat]],
			portMap Fact,
		) {
			pairing := a.Conjuncts(
				a.Unfolded(portMap, PortMapOnDef),
				"the vertices are finite",
				"pairs outside the dart set are fixed",
				"pairing is an involution on darts")[2]
			symmetric := a.Have(
				"the paired dart supplies the reverse arc",
				"symmetric_on(S, «Adjacency»(S))",
				Unfold(equivalence.SymmetricOnDef),
				Derive(func(b *Argument) {
					x, y := b.FixAs[Nat]("x"), b.FixAs[Nat]("y")
					edge := b.Assume()
					reading := At(arcEndpoints, V, σ, p, S, x, y)
					distinct := b.Have(
						"the labels differ",
						"x ≠ y",
						By(edge, reading))
					d, labels := b.ObtainAs[Prod[Nat, Nat]](
						"choose the dart giving this arc",
						"∃d:prod(num, num). d ∈ port_darts(V) ∧ p(fst(d)) = x ∧ p(fst(σ(d))) = y",
						By(edge, reading))
					reverse := b.Have(
						"pairing the dart reverses its labels",
						"∃e:prod(num, num). e ∈ port_darts(V) ∧ p(fst(e)) = y ∧ p(fst(σ(e))) = x",
						Witness(b.TermAs[Prod[Nat, Nat]]("σ(d)")),
						By(Normalized, pairing.At(d), labels))
					b.Show(
						"the reverse dart has the same two selected labels",
						By(reverse, distinct, edge, At(arcEndpoints, V, σ, p, S, y, x)))
				}))
			loopless := a.Have(
				"an arc never joins a label to itself",
				"∀v:num. v ∈ S ⇒ (v, v) ∉ «Arcs»(S)",
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					b.Assume()
					b.Show(
						"the two endpoint labels of any arc differ",
						By(At(arcEndpoints, V, σ, p, S, v, v)))
				}))
			a.Show(
				"the quotient adjacency is symmetric and loopless",
				Unfold(simple_graph.SimpleGraphOn),
				By(symmetric, loopless))
		})

		countArcs := ctx.Lemma(Statement{
			Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀S:set(num).",
			Hypotheses: []string{"port_map_on(V, σ)", "finite(S)"},
			Conclusion: "card(«Arcs»(S)) = 2 * card(graph_edges(S, «Adjacency»(S)))",
		}, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			S *Expr[Set[Nat]],
			portMap, finiteS Fact,
		) {
			arcs := a.TermAs[Set[Prod[Nat, Nat]]]("«Arcs»(S)")
			adjacency := a.TermAs[Fun2[Nat, Nat, Bool]]("«Adjacency»(S)")
			product := a.TermAs[Set[Prod[Nat, Nat]]]("set_cross(S, S)")
			inProduct := a.Have(
				"both endpoints of every arc lie in the selected labels",
				"«Arcs»(S) ⊆ set_cross(S, S)",
				BySets(PortArcsDef.At(V, σ, p, S)))
			finiteArcs := a.Have(
				"the arcs lie in a finite product",
				"finite(«Arcs»(S))",
				By(
					finiteS,
					inProduct,
					finite_set.FiniteProduct.At(S, S),
					finite_set.FiniteSubset.At(arcs, product)))
			sourceLabels := a.Have(
				"every arc has a unique source label",
				"∀d:prod(num, num). d ∈ «Arcs»(S) ⇒ ∃!i:num. i ∈ S ∧ fst(d) = i",
				Derive(func(b *Argument) {
					d := b.FixAs[Prod[Nat, Nat]]("d")
					arc := b.Assume()
					b.Show(
						"the first coordinate is that label",
						BySets(inProduct, arc, set_product.InCrossProjections.At(S, S, d)))
				}))
			fibreSizes := a.Have(
				"the outgoing arcs at each label are counted by its degree",
				"∀i:num. i ∈ S ⇒ has_size(«Outgoing»(i), graph_degree(S, «Adjacency»(S), i))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Assume()
					neighbours := b.TermAs[Set[Nat]]("graph_neighbours(S, «Adjacency»(S), i)")
					outgoing := b.TermAs[Set[Prod[Nat, Nat]]]("«Outgoing»(i)")
					degree := b.TermAs[Nat]("graph_degree(S, «Adjacency»(S), i)")
					neighbourDef := simple_graph.NeighboursDef.At(S, adjacency, i)
					inside := b.Have(
						"the neighbours are selected labels",
						"graph_neighbours(S, «Adjacency»(S), i) ⊆ S",
						BySets(neighbourDef))
					sized := b.Have(
						"the number of neighbours is the degree",
						"has_size(graph_neighbours(S, «Adjacency»(S), i), graph_degree(S, «Adjacency»(S), i))",
						Unfold(simple_graph.DegreeDef),
						By(
							finiteS,
							inside,
							finite_set.FiniteSubset.At(neighbours, S),
							cardinality.FiniteHasSize.At(neighbours)))
					toArc := b.Have(
						"prefixing the source turns a neighbour into an outgoing arc",
						"∀j:num. j ∈ graph_neighbours(S, «Adjacency»(S), i) ⇒ (i, j) ∈ «Outgoing»(i) ∧ snd((i, j)) = j",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]("j")
							neighbour := c.Assume()
							c.Show(
								"the second coordinate returns the neighbour",
								BySets(neighbour, neighbourDef, pairs.Fst.At(i, j), pairs.Snd.At(i, j)))
						}))
					toNeighbour := b.Have(
						"taking the second coordinate recovers the neighbour of an outgoing arc",
						Statement{
							Binders:    "∀d:prod(num, num).",
							Hypotheses: []string{"d ∈ «Outgoing»(i)"},
							Conclusion: "snd(d) ∈ graph_neighbours(S, «Adjacency»(S), i) ∧ (i, snd(d)) = d",
						},
						Derive(func(c *Argument) {
							d := c.FixAs[Prod[Nat, Nat]]("d")
							arc := c.Assume()
							c.Show(
								"the source and neighbour reconstruct the arc",
								BySets(
									arc,
									inProduct,
									neighbourDef,
									pairs.PairEta.At(d),
									set_product.InCrossProjections.At(S, S, d)))
						}))
					b.Show(
						"the correspondence preserves the size of the neighbourhood",
						By(
							sized,
							toArc,
							toNeighbour,
							cardinality.MutualInversesHasSize.At(
								neighbours, outgoing, b.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λj:num. (i, j)"),
								b.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). snd(d)"), degree)))
				}))
			degreeSum := a.Have(
				"grouping the arcs by source counts them by the degree sum",
				"card(«Arcs»(S)) = Σ_{i∈S} graph_degree(S, «Adjacency»(S), i)",
				By(
					finiteArcs,
					sourceLabels,
					fibreSizes,
					nat_sum.CardByFibres.At(arcs, S,
						a.TermAs[Fun2[Prod[Nat, Nat], Nat, Bool]]("λd:prod(num, num). λi:num. fst(d) = i"),
						a.TermAs[Fun[Nat, Nat]]("λi:num. graph_degree(S, «Adjacency»(S), i)"))))
			a.Show(
				"the handshake identity counts each quotient edge twice",
				By(
					portMap,
					finiteS,
					degreeSum,
					At(quotientSimple, V, σ, p, S),
					simple_graph.Handshake.At(S, adjacency)))
		})

		quotientConnected := ctx.Lemma(Statement{
			Binders:    "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num).",
			Hypotheses: []string{"graph_connected(V, port_simple(σ))"},
			Conclusion: "graph_connected(image(p, V), «Adjacency»(image(p, V)))",
		}, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			connected Fact,
		) {
			labels := a.TermAs[Set[Nat]]("image(p, V)")
			adjacency := a.TermAs[Fun2[Nat, Nat, Bool]]("«Adjacency»(image(p, V))")
			original := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")
			projects := a.Have(
				"one source edge projects to a walk in the quotient",
				"∀u v:num. u ∈ V ∧ v ∈ V ∧ port_simple(σ, u, v) ⇒ «QuotientWalk»(p(u), p(v))",
				Derive(func(b *Argument) {
					u, v := b.FixAs[Nat]("u"), b.FixAs[Nat]("v")
					edge := b.Assume()
					pu, pv := b.TermAs[Nat]("p(u)"), b.TermAs[Nat]("p(v)")
					b.Cases(b.TermAs[Bool]("p(u) = p(v)"))
					b.When(
						"equal labels give the empty walk",
						func(c *Argument, same Fact) {
							c.Show(
								"the empty walk has the required endpoints",
								By(same, simple_graph.ReachableReflexive.At(labels, adjacency, pv)))
						})
					b.Otherwise(
						"distinct labels give a quotient edge",
						func(c *Argument, distinct Fact) {
							i, port := c.ObtainAs[Nat](
								"take a port witnessing the original edge",
								"∃i:num. i < 4 ∧ fst(σ((u, i))) = v",
								By(edge, PortSimpleDef.At(σ, u, v), PortStepDef.At(σ, u, v)))
							dart := c.Have(
								"the port gives a dart between these labels",
								"∃d:prod(num, num). d ∈ port_darts(V) ∧ p(fst(d)) = p(u) ∧ p(fst(σ(d))) = p(v)",
								Witness(c.TermAs[Prod[Nat, Nat]]("(u, i)")),
								By(
									edge,
									port,
									PortDartsDef.At(V),
									set_product.InCross.At(V, c.TermAs[Set[Nat]]("{k:num | k < 4}"), u, i),
									pairs.Fst.At(u, i)))
							inImage := c.Have(
								"both labels are in the image of the source vertices",
								"p(u) ∈ image(p, V) ∧ p(v) ∈ image(p, V)",
								By(edge, set_image.FunInImage.At(p, V, u), set_image.FunInImage.At(p, V, v)))
							arc := c.Have(
								"the crossing dart gives an arc in the full quotient",
								"(p(u), p(v)) ∈ «Arcs»(image(p, V))",
								By(distinct, inImage, dart, At(arcEndpoints, V, σ, p, labels, pu, pv)))
							c.Show(
								"the quotient edge gives a walk of length one",
								By(inImage, arc, simple_graph.AdjacentReachable.At(labels, adjacency, pu, pv)))
						})
				}))
			projectedWalks := a.Have(
				"the labels of any two source vertices are reachable in the quotient",
				"∀u v:num. u ∈ V ∧ v ∈ V ⇒ «QuotientWalk»(p(u), p(v))",
				Derive(func(b *Argument) {
					u, v := b.FixAs[Nat]("u"), b.FixAs[Nat]("v")
					vertices := b.Assume()
					pu := b.TermAs[Nat]("p(u)")
					extends := b.Have(
						"a source edge extends a quotient walk from the starting label",
						Statement{
							Binders: "∀x y:num.",
							Hypotheses: []string{
								"x ∈ V ∧ y ∈ V ∧ port_simple(σ, x, y)",
								"«QuotientWalk»(p(u), p(x))",
							},
							Conclusion: "«QuotientWalk»(p(u), p(y))",
						},
						Derive(func(c *Argument) {
							x, y := c.FixAs[Nat]("x"), c.FixAs[Nat]("y")
							step := c.Assume()
							c.Show(
								"concatenate at the label of the intermediate vertex",
								By(
									step,
									projects.At(x, y),
									simple_graph.ReachableTransitive.At(labels, adjacency, pu,
										c.TermAs[Nat]("p(x)"), c.TermAs[Nat]("p(y)"))))
						}))
					b.Show(
						"reachability induction carries the walk to the final label",
						By(
							extends,
							vertices,
							connected,
							simple_graph.ConnectedDef.At(V, original),
							simple_graph.ReachableReflexive.At(labels, adjacency, pu),
							simple_graph.ReachablePreserves.At(V, original,
								b.TermAs[Set[Nat]]("λx:num. «QuotientWalk»(p(u), p(x))"), u, v)))
				}))
			a.Show(
				"every quotient label comes from an original vertex",
				Unfold(simple_graph.ConnectedDef),
				By(
					projectedWalks,
					set_image.ForallInImagePair.At(p,
						a.TermAs[Fun2[Nat, Nat, Bool]]("«QuotientWalk»"), V)))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			S *Expr[Set[Nat]],
			portMap, _, selected Fact,
		) {
			labels := a.TermAs[Set[Nat]]("image(p, V)")
			adjacency := a.TermAs[Fun2[Nat, Nat, Bool]]("«Adjacency»(image(p, V))")
			finiteLabels := a.Have(
				"the label set is an image of the finite vertex set",
				"finite(image(p, V))",
				By(portMap, PortMapOnDef.At(V, σ), finite_set.FiniteImage.At(p, V)))
			finiteS := a.Have(
				"the selected labels form a finite subset of that image",
				"finite(S)",
				By(finiteLabels, selected, finite_set.FiniteSubset.At(S, labels)))
			connectedBound := a.Have(
				"in a connected map the crossing darts bound the number of labels minus one",
				"graph_connected(V, port_simple(σ)) ⇒ card(image(p, V)) ≤ port_cross(V, σ, p) + 1",
				Derive(func(b *Argument) {
					connected := b.Assume()
					vertexBound := b.Have(
						"the full quotient is connected and has enough edges to span its labels",
						"card(image(p, V)) ≤ card(graph_edges(image(p, V), «Adjacency»(image(p, V)))) + 1",
						By(
							portMap,
							finiteLabels,
							connected,
							At(quotientSimple, V, σ, p, labels),
							At(quotientConnected, V, σ, p),
							simple_graph.ConnectedEdgeCount.At(labels, adjacency)))
					count := b.Have(
						"every edge in the full quotient gives two directed arcs",
						"card(«Arcs»(image(p, V))) = 2 * card(graph_edges(image(p, V), «Adjacency»(image(p, V))))",
						By(portMap, finiteLabels, At(countArcs, V, σ, p, labels)))
					b.Show(
						"the number of quotient edges is bounded by the number of crossing darts",
						ByArith(portMap, vertexBound, count, At(boundedByDarts, V, σ, p, labels)))
				}))
			a.Show(
				"the selected quotient counts and the full label bound",
				By(portMap, finiteS, connectedBound, At(countArcs, V, σ, p, S), At(boundedByDarts, V, σ, p, S)))
		})
	}),
})}
