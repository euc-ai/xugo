package port_surgery

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/graph/simple_graph"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/registry"
)

// PortPendantDisk — a disk patch with a pendant vertex hung at each terminal is a disk patch whose
// terminals are the ports 0 of the pendants. The vertices of V lie below N; the pendant N + i takes
// the terminal b(i) at its port 1, its port 0 is terminal i and its ports 2 and 3 stay open. The
// hung map τ agrees with σ off the terminals (PortHangInside, PortHangStub, PortHangPendant), so it
// is a port map; it keeps the edges of σ and joins each pendant to the vertex of its terminal, so
// it is connected; and a flow of τ restricts to a flow of the disk, while at a pendant it carries
// the value of the new terminal across to the old one (SumBelowFour) and adds no area (PairArea),
// so the total of two flows is their area along the old terminals, which is their area along the
// new.
var PortPendantDisk = portPendantDiskThm{family.Add(registry.ProofEntry{
	Name: "PortPendantDisk",
	Key:  "prop_49b66d91ac9bfbd6",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀s N:num. " +
			"∀b:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_patch(V, σ, s, b)",
			"port_disk(V, σ, s, b)",
			"∀v:num. v ∈ V ⇒ v < N",
		},
		Conclusion: "port_patch(V ∪ «pendants», port_hang(σ, s, N, b), s, λi:num. (N + i, 0)) ∧ " +
			"port_disk(V ∪ «pendants», port_hang(σ, s, N, b), s, λi:num. (N + i, 0))",
		Abbrev: Abbrev{
			{Name: "pendants", Text: "{u:num | N ≤ u ∧ u < N + s}"},
			// Read by the proof alone.
			{Name: "new terminals", Text: "port_boundary(s, λi:num. (N + i, 0))"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		s, N *Expr[Nat],
		b *Arrow[Nat, Prod[Nat, Nat]],
		patch, disk, below Fact,
	) {
		hung := a.TermAs[Set[Nat]]("V ∪ «pendants»")
		pendants := a.TermAs[Set[Nat]]("«pendants»")
		newTerminals := a.TermAs[Set[Prod[Nat, Nat]]]("«new terminals»")
		oldTerminals := a.TermAs[Set[Prod[Nat, Nat]]]("port_boundary(s, b)")
		base := a.Conjuncts(
			a.Unfolded(patch, port_map.PortPatchDef),
			"σ is a port map on V",
			"V is connected",
			"there is a terminal",
			"the terminals are distinct",
			"and open")
		τ, τDef := a.LetAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("τ", "port_hang(σ, s, N, b)")
		simple := a.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(τ)")
		terminalDarts := a.Have(
			"a terminal of V is an open dart at a vertex below N",
			"∀i:num. i < s ⇒ b(i) ∈ port_darts(V) ∧ σ(b(i)) = b(i) ∧ fst(b(i)) < N",
			Derive(func(q *Argument) {
				i := q.FixAs[Nat]("i")
				inRange := q.Assume()
				q.Show(
					"an open dart is a dart fixed by σ, at a vertex of V",
					By(
						inRange,
						base[4],
						below.At(q.TermAs[Nat]("fst(b(i))")),
						At(port_map.PortBoundaryOpenStub, V, σ, s, i, b)))
			}))
		stubsBelow := a.Have(
			"so the terminals lie below N",
			"∀j:num. j < s ⇒ fst(b(j)) < N",
			By(terminalDarts))
		offTerminals := a.Have(
			"off the terminals τ is σ",
			"∀d:prod(num, num). d ∈ port_darts(V) ∧ d ∉ port_boundary(s, b) ⇒ τ(d) = σ(d)",
			Derive(func(q *Argument) {
				d := q.FixAs[Prod[Nat, Nat]]("d")
				given := q.Assume()
				q.Show(
					"d lies at a vertex below N and is no terminal",
					ByArith(
						below.At(q.TermAs[Nat]("fst(d)")),
						given,
						port_map.PortDartMember.At(V, d),
						τDef,
						At(PortHangInside, σ, s, N, b, d)))
			}))
		atTerminals := a.Have(
			"τ joins the terminal b(i) to port 1 of the pendant N + i",
			"∀i:num. i < s ⇒ τ(b(i)) = (N + i, 1) ∧ τ((N + i, 1)) = b(i)",
			Derive(func(q *Argument) {
				i := q.FixAs[Nat]("i")
				inRange := q.Assume()
				q.Show(
					"the terminals are distinct and lie below N",
					By(inRange, base[3], stubsBelow, τDef, At(PortHangStub, σ, s, N, b, i)))
			}))
		otherPorts := a.Have(
			"τ fixes the ports of a pendant other than port 1",
			"∀i p:num. i < s ∧ p ≠ 1 ⇒ τ((N + i, p)) = (N + i, p)",
			Derive(func(q *Argument) {
				i := q.FixAs[Nat]("i")
				p := q.FixAs[Nat]("p")
				given := q.Assume()
				q.Show(
					"the terminals lying below N",
					By(Normalized, given, stubsBelow, τDef, At(PortHangPendant, σ, s, N, b, i, p)))
			}))
		darts := a.Have(
			"the darts of the hung map are those of V and the ports of the pendants",
			"∀d:prod(num, num). "+
				"    d ∈ port_darts(V ∪ «pendants») ⇔ "+
				"    d ∈ port_darts(V) ∨ (N ≤ fst(d) ∧ fst(d) < N + s ∧ snd(d) < 4)",
			a.ForEach(func(d *Expr[Prod[Nat, Nat]]) Action {
				return BySets(port_map.PortDartsUnion.At(V, pendants), port_map.PortDartMember.At(pendants, d))
			}))
		finite := a.Have(
			"the hung map has finitely many vertices",
			"finite(V ∪ «pendants»)",
			BySets(
				base[0],
				port_map.PortMapOnDef.At(V, σ),
				finite_set.FiniteUnion.At(V, pendants),
				num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("N + s")),
				finite_set.FiniteSubset.At(pendants, a.TermAs[Set[Nat]]("{x:num | x < N + s}"))))
		portMap := a.Have(
			"τ is a port map on the hung vertices",
			"port_map_on(V ∪ «pendants», τ)",
			Derive(func(stage *Argument) {
				fixedOff := stage.Have(
					"τ fixes every pair that is no dart of the hung map",
					"∀d:prod(num, num). d ∉ port_darts(V ∪ «pendants») ⇒ τ(d) = d",
					Derive(func(q *Argument) {
						d := q.FixAs[Prod[Nat, Nat]]("d")
						outside := q.Assume()
						off := q.Have(
							"d is no dart of V and no terminal",
							"d ∉ port_darts(V) ∧ d ∉ port_boundary(s, b)",
							BySets(outside, darts.At(d), base[4], port_map.PortOpenDef.At(V, σ)))
						unpaired := q.Have(
							"so d is no port 1 of a pendant, and σ fixes it",
							"¬(N ≤ fst(d) ∧ fst(d) < N + s ∧ snd(d) = 1) ∧ σ(d) = d",
							ByArith(outside, darts.At(d), base[0], off, port_map.PortMapOnDef.At(V, σ)))
						q.Show(
							"so τ, which falls through to σ there or keeps d, fixes d",
							By(τDef, At(PortHangDef, σ, s, N, b, d), off, unpaired))
					}))
				pendantPairs := stage.Have(
					"τ pairs the ports of a pendant within the hung map",
					Statement{
						Binders: "∀i p:num.",
						Hypotheses: []string{
							"i < s",
							"p < 4",
						},
						Conclusion: "τ((N + i, p)) ∈ port_darts(V ∪ «pendants») ∧ τ(τ((N + i, p))) = (N + i, p)",
					},
					Derive(func(q *Argument) {
						i := q.FixAs[Nat]("i")
						p := q.FixAs[Nat]("p")
						given := q.Assume()
						q.Cases(q.TermAs[Bool]("p = 1"))
						q.When(
							"port 1 goes to the terminal b(i) and back",
							func(r *Argument, one Fact) {
								r.Show(
									"b(i) is a dart of V",
									By(atTerminals.At(i), terminalDarts.At(i), darts.At(b.Apply(i)), one, given))
							})
						q.Otherwise(
							"another port is fixed",
							func(r *Argument, other Fact) {
								r.Show(
									"and is a dart of the hung map",
									ByArith(
										other,
										otherPorts.At(i, p),
										darts.At(r.TermAs[Prod[Nat, Nat]]("(N + i, p)")),
										given,
										pairs.Fst.At(r.TermAs[Nat]("N + i"), p),
										pairs.Snd.At(r.TermAs[Nat]("N + i"), p)))
							})
					}))
				innerPairs := stage.Have(
					"τ pairs the darts of V within the hung map",
					"∀d:prod(num, num). d ∈ port_darts(V) ⇒ τ(d) ∈ port_darts(V ∪ «pendants») ∧ τ(τ(d)) = d",
					Derive(func(q *Argument) {
						d := q.FixAs[Prod[Nat, Nat]]("d")
						dart := q.Assume()
						q.Cases(q.TermAs[Bool]("d ∈ port_boundary(s, b)"))
						q.When(
							"a terminal goes to its pendant and back",
							func(r *Argument, terminal Fact) {
								i, at := r.ObtainAs[Nat](
									"d is the terminal b(i)",
									"∃i:num. i < s ∧ d = b(i)",
									BySets(terminal, port_map.PortBoundaryDef.At(s, b)))
								r.Show(
									"through port 1 of the pendant N + i",
									ByArith(
										atTerminals.At(i),
										darts.At(r.TermAs[Prod[Nat, Nat]]("(N + i, 1)")),
										at,
										pairs.Fst.At(r.TermAs[Nat]("N + i"), r.TermAs[Nat]("1")),
										pairs.Snd.At(r.TermAs[Nat]("N + i"), r.TermAs[Nat]("1"))))
							})
						q.Otherwise(
							"another dart is paired as σ pairs it",
							func(r *Argument, inner Fact) {
								mate := r.Have(
									"its mate is a dart of V and no terminal, as the terminals are fixed",
									"σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d ∧ σ(d) ∉ port_boundary(s, b)",
									BySets(
										inner,
										base[0],
										dart,
										base[4],
										port_map.PortMapOnDef.At(V, σ),
										port_map.PortOpenDef.At(V, σ)))
								r.Show(
									"so τ is σ at d and at its mate",
									By(
										inner,
										darts.At(σ.Apply(d)),
										offTerminals.At(d),
										offTerminals.At(r.TermAs[Prod[Nat, Nat]]("σ(d)")),
										dart,
										mate))
							})
					}))
				allPairs := stage.Have(
					"τ pairs the darts of the hung map",
					Statement{
						Binders: "∀d:prod(num, num).",
						Hypotheses: []string{
							"d ∈ port_darts(V ∪ «pendants»)",
						},
						Conclusion: "τ(d) ∈ port_darts(V ∪ «pendants») ∧ τ(τ(d)) = d",
					},
					Derive(func(q *Argument) {
						d := q.FixAs[Prod[Nat, Nat]]("d")
						dart := q.Assume()
						q.Cases(q.TermAs[Bool]("d ∈ port_darts(V)"))
						q.When(
							"a dart of V",
							func(r *Argument, inV Fact) {
								r.Show(
									"as τ pairs the darts of V",
									By(innerPairs.At(d), inV))
							})
						q.Otherwise(
							"a port of a pendant",
							func(r *Argument, notV Fact) {
								coordinates := r.Have(
									"d is the port snd(d) of the pendant N + (fst(d) − N)",
									"fst(d) - N < s ∧ snd(d) < 4 ∧ d = (N + (fst(d) - N), snd(d))",
									ByArith(notV, darts.At(d), dart, pairs.PairEta.At(d)))
								r.Show(
									"as τ pairs the ports of a pendant",
									By(pendantPairs.At(r.TermAs[Nat]("fst(d) - N"), r.TermAs[Nat]("snd(d)")), coordinates))
							})
					}))
				stage.Show(
					"finitely many vertices, the pairs off the darts fixed and the darts paired",
					By(finite, fixedOff, allPairs, port_map.PortMapOnDef.At(hung, τ)))
			}))
		connected := a.Have(
			"the hung map is connected",
			"graph_connected(V ∪ «pendants», port_simple(τ))",
			Derive(func(stage *Argument) {
				edgesKept := stage.Have(
					"τ keeps the edges of σ",
					"∀x y:num. x ∈ V ∧ y ∈ V ∧ port_simple(σ, x, y) ⇒ port_simple(τ, x, y)",
					Derive(func(q *Argument) {
						x := q.FixAs[Nat]("x")
						y := q.FixAs[Nat]("y")
						edge := q.Assume()
						p, port := q.ObtainAs[Nat](
							"a port p of x leads to y ≠ x",
							"∃p:num. p < 4 ∧ fst(σ((x, p))) = y ∧ x ≠ y",
							By(edge, port_map.PortSimpleDef.At(σ, x, y), port_map.PortStepDef.At(σ, x, y)))
						inner := q.Have(
							"(x, p) is a dart of V and no terminal, a terminal being fixed",
							"(x, p) ∈ port_darts(V) ∧ (x, p) ∉ port_boundary(s, b)",
							BySets(
								base[4],
								port,
								edge,
								port_map.PortOpenDef.At(V, σ),
								port_map.PortDartAt.At(V, x, p),
								pairs.Fst.At(x, p)))
						q.Show(
							"so τ is σ there",
							By(
								offTerminals.At(q.TermAs[Prod[Nat, Nat]]("(x, p)")),
								inner,
								port,
								port_map.PortSimpleDef.At(τ, x, y),
								port_map.PortStepDef.At(τ, x, y)))
					}))
				within := stage.Have(
					"two vertices of V stay joined in the hung map",
					"∀u v:num. u ∈ V ∧ v ∈ V ⇒ graph_reachable(V ∪ «pendants», port_simple(τ), u, v)",
					Derive(func(q *Argument) {
						u := q.FixAs[Nat]("u")
						v := q.FixAs[Nat]("v")
						given := q.Assume()
						step := q.Have(
							"an edge of σ extends a walk from u",
							Statement{
								Binders: "∀x y:num.",
								Hypotheses: []string{
									"x ∈ V",
									"y ∈ V",
									"port_simple(σ, x, y)",
									"graph_reachable(V ∪ «pendants», port_simple(τ), u, x)",
								},
								Conclusion: "graph_reachable(V ∪ «pendants», port_simple(τ), u, y)",
							},
							Derive(func(r *Argument) {
								x := r.FixAs[Nat]("x")
								y := r.FixAs[Nat]("y")
								walk := r.Assume()
								r.Show(
									"by the kept edge",
									BySets(
										edgesKept.At(x, y),
										walk,
										simple_graph.AdjacentReachable.At(hung, simple, x, y),
										simple_graph.ReachableTransitive.At(hung, simple, u, x, y)))
							}))
						q.Show(
							"walk from u to v along σ",
							By(
								step,
								base[1],
								given,
								simple_graph.ReachablePreserves.At(
									V,
									q.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)"),
									q.TermAs[Set[Nat]]("λw:num. graph_reachable(V ∪ «pendants», port_simple(τ), u, w)"),
									u,
									v),
								simple_graph.ConnectedDef.At(V, q.TermAs[Fun2[Nat, Nat, Bool]]("port_simple(σ)")),
								simple_graph.ReachableReflexive.At(hung, simple, u)))
					}))
				hangs := stage.Have(
					"each pendant and the vertex of its terminal reach each other across the wire between them",
					Statement{
						Binders: "∀i:num.",
						Hypotheses: []string{
							"i < s",
						},
						Conclusion: "fst(b(i)) ∈ V ∧ " +
							"graph_reachable(V ∪ «pendants», port_simple(τ), N + i, fst(b(i))) ∧ " +
							"graph_reachable(V ∪ «pendants», port_simple(τ), fst(b(i)), N + i)",
					},
					Derive(func(q *Argument) {
						i := q.FixAs[Nat]("i")
						inRange := q.Assume()
						port := q.TermAs[Prod[Nat, Nat]]("(N + i, 1)")
						ends := q.Have(
							"port 1 of N + i and the terminal b(i) are darts of the hung map, at a pendant and a vertex of V",
							"(N + i, 1) ∈ port_darts(V ∪ «pendants») ∧ "+
								"b(i) ∈ port_darts(V ∪ «pendants») ∧ "+
								"fst(b(i)) ∈ V ∧ "+
								"N + i ∈ «pendants»",
							ByArith(
								inRange,
								terminalDarts.At(i),
								darts.At(port),
								darts.At(b.Apply(i)),
								port_map.PortDartMember.At(V, b.Apply(i)),
								pairs.Fst.At(q.TermAs[Nat]("N + i"), q.TermAs[Nat]("1")),
								pairs.Snd.At(q.TermAs[Nat]("N + i"), q.TermAs[Nat]("1"))))
						q.Show(
							"τ pairs the two, so each vertex reaches the vertex of the other's mate",
							BySets(
								ends,
								atTerminals.At(i),
								inRange,
								port_map.PortMateReachable.At(hung, τ, port),
								port_map.PortMateReachable.At(hung, τ, b.Apply(i)),
								pairs.Fst.At(q.TermAs[Nat]("N + i"), q.TermAs[Nat]("1"))))
					}))
				root := stage.TermAs[Nat]("fst(b(0))")
				throughRoot := stage.Have(
					"every vertex of the hung map is joined to the vertex of the first terminal, both ways",
					Statement{
						Binders: "∀w:num.",
						Hypotheses: []string{
							"w ∈ V ∪ «pendants»",
						},
						Conclusion: "graph_reachable(V ∪ «pendants», port_simple(τ), fst(b(0)), w) ∧ " +
							"graph_reachable(V ∪ «pendants», port_simple(τ), w, fst(b(0)))",
					},
					Derive(func(q *Argument) {
						w := q.FixAs[Nat]("w")
						vertex := q.Assume()
						q.Cases(q.TermAs[Bool]("w ∈ V"))
						q.When(
							"a vertex of V",
							func(r *Argument, inV Fact) {
								r.Show(
									"within V",
									By(within.At(root, w), within.At(w, root), hangs.At(r.TermAs[Nat]("0")), base[2], inV))
							})
						q.Otherwise(
							"a pendant",
							func(r *Argument, notV Fact) {
								bounds := r.Have(
									"w is a pendant",
									"N ≤ w ∧ w < N + s",
									BySets(notV, vertex))
								foot := r.TermAs[Nat]("fst(b(w - N))")
								edge := r.Have(
									"w and the vertex of its terminal reach each other",
									"fst(b(w - N)) ∈ V ∧ "+
										"graph_reachable(V ∪ «pendants», port_simple(τ), w, fst(b(w - N))) ∧ "+
										"graph_reachable(V ∪ «pendants», port_simple(τ), fst(b(w - N)), w)",
									ByArith(hangs.At(r.TermAs[Nat]("w - N")), bounds))
								r.Show(
									"through the vertex of its terminal",
									BySets(
										within.At(root, foot),
										within.At(foot, root),
										hangs.At(r.TermAs[Nat]("0")),
										base[2],
										edge,
										simple_graph.ReachableTransitive.At(hung, simple, root, foot, w),
										simple_graph.ReachableTransitive.At(hung, simple, w, foot, root)))
							})
					}))
				stage.Do(Simp(Fwd(simple_graph.ConnectedDef)))
				u := stage.FixAs[Nat]("u")
				v := stage.FixAs[Nat]("v")
				both := stage.Assume()
				stage.Show(
					"through the vertex of the first terminal",
					By(
						throughRoot.At(u),
						throughRoot.At(v),
						both,
						simple_graph.ReachableTransitive.At(hung, simple, u, root, v)))
			}))
		newDisk := a.Have(
			"the hung map is a disk along the new terminals",
			"port_disk(V ∪ «pendants», τ, s, λi:num. (N + i, 0))",
			Derive(func(stage *Argument) {
				newTerminalPorts := stage.Have(
					"a new terminal is port 0 of a pendant",
					"∀d:prod(num, num). d ∈ «new terminals» ⇒ N ≤ fst(d) ∧ snd(d) = 0",
					Derive(func(q *Argument) {
						q.FixAs[Prod[Nat, Nat]]("d")
						terminal := q.Assume()
						_, at := q.ObtainAs[Nat](
							"d is (N + i, 0)",
							"∃i:num. i < s ∧ d = (N + i, 0)",
							BySets(
								terminal,
								port_map.PortBoundaryDef.At(s, q.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (N + i, 0)"))))
						q.Show(
							"read off its coordinates",
							ByArith(
								at,
								pairs.Fst.At(q.TermAs[Nat]("N + i"), q.TermAs[Nat]("0")),
								pairs.Snd.At(q.TermAs[Nat]("N + i"), q.TermAs[Nat]("0"))))
					}))
				pendantValues := stage.Have(
					"a flow carries the value of a new terminal across its pendant to the old terminal",
					Statement{
						Binders: "∀x:(prod(num, num) → real).",
						Hypotheses: []string{
							"port_flow(V ∪ «pendants», τ, «new terminals», x)",
						},
						Conclusion: "∀i:num. " +
							"    i < s ⇒ " +
							"    x(b(i)) = x((N + i, 0)) ∧ " +
							"    x((N + i, 1)) = -x((N + i, 0)) ∧ " +
							"    x((N + i, 2)) = &0 ∧ " +
							"    x((N + i, 3)) = &0",
					},
					Derive(func(q *Argument) {
						q.FixAs[Fun[Prod[Nat, Nat], Real]]("x")
						flow := q.Assume()
						laws := q.Conjuncts(
							q.Unfolded(flow, port_map.PortFlowDef),
							"x is opposite across each pair off the new terminals",
							"and balanced at each vertex")
						i := q.FixAs[Nat]("i")
						inRange := q.Assume()
						bounds := q.Have(
							"N + i is a pendant",
							"N ≤ N + i ∧ N + i < N + s",
							ByArith(inRange))
						vertex := q.Have(
							"so a vertex of the hung map",
							"N + i ∈ V ∪ «pendants»",
							BySets(bounds))
						balance := q.Have(
							"the four values at N + i add up to 0",
							"x((N + i, 0)) + x((N + i, 1)) + x((N + i, 2)) + x((N + i, 3)) = &0",
							ByArith(
								laws[1].At(q.TermAs[Nat]("N + i")),
								vertex,
								real_sum.SumBelowFour.At(q.TermAs[Fun[Nat, Real]]("λp:num. x((N + i, p))"))))
						port1 := q.TermAs[Prod[Nat, Nat]]("(N + i, 1)")
						port2 := q.TermAs[Prod[Nat, Nat]]("(N + i, 2)")
						port3 := q.TermAs[Prod[Nat, Nat]]("(N + i, 3)")
						inner := q.Have(
							"ports 1, 2 and 3 of the pendant and the terminal b(i) are darts off the new terminals",
							"(N + i, 1) ∈ port_darts(V ∪ «pendants») ∧ "+
								"(N + i, 2) ∈ port_darts(V ∪ «pendants») ∧ "+
								"(N + i, 3) ∈ port_darts(V ∪ «pendants») ∧ "+
								"b(i) ∈ port_darts(V ∪ «pendants») ∧ "+
								"(N + i, 1) ∉ «new terminals» ∧ "+
								"(N + i, 2) ∉ «new terminals» ∧ "+
								"(N + i, 3) ∉ «new terminals» ∧ "+
								"b(i) ∉ «new terminals»",
							ByArith(
								terminalDarts.At(i),
								darts.At(port1),
								darts.At(port2),
								darts.At(port3),
								darts.At(b.Apply(i)),
								newTerminalPorts.At(port1),
								newTerminalPorts.At(port2),
								newTerminalPorts.At(port3),
								newTerminalPorts.At(b.Apply(i)),
								inRange,
								pairs.Fst.At(q.TermAs[Nat]("N + i"), q.TermAs[Nat]("1")),
								pairs.Snd.At(q.TermAs[Nat]("N + i"), q.TermAs[Nat]("1")),
								pairs.Fst.At(q.TermAs[Nat]("N + i"), q.TermAs[Nat]("2")),
								pairs.Snd.At(q.TermAs[Nat]("N + i"), q.TermAs[Nat]("2")),
								pairs.Fst.At(q.TermAs[Nat]("N + i"), q.TermAs[Nat]("3")),
								pairs.Snd.At(q.TermAs[Nat]("N + i"), q.TermAs[Nat]("3"))))
						q.Show(
							"ports 2 and 3 are fixed, so carry 0; ports 1 and 0 cancel; and port 1 is opposite b(i)",
							ByArith(
								otherPorts.At(i, q.TermAs[Nat]("2")),
								otherPorts.At(i, q.TermAs[Nat]("3")),
								atTerminals.At(i),
								laws[0].At(port1),
								laws[0].At(port2),
								laws[0].At(port3),
								laws[0].At(b.Apply(i)),
								inRange,
								balance,
								inner))
					}))
				pendantArea := stage.Have(
					"two flows add no area at the pendants",
					Statement{
						Binders: "∀x y:(prod(num, num) → real).",
						Hypotheses: []string{
							"port_flow(V ∪ «pendants», τ, «new terminals», x)",
							"port_flow(V ∪ «pendants», τ, «new terminals», y)",
						},
						Conclusion: "port_total(«pendants», x, y) = &0",
					},
					Derive(func(q *Argument) {
						x := q.FixAs[Fun[Prod[Nat, Nat], Real]]("x")
						y := q.FixAs[Fun[Prod[Nat, Nat], Real]]("y")
						flows := q.Conjuncts(
							q.Assume(),
							"x is a flow",
							"y is a flow")
						each := q.Have(
							"the area at each pendant is 0",
							"∀v:num. v ∈ «pendants» ⇒ port_area(4, λi:num. x((v, i)), λi:num. y((v, i))) = &0",
							Derive(func(r *Argument) {
								r.FixAs[Nat]("v")
								pendant := r.Assume()
								X := r.TermAs[Fun[Nat, Real]]("λi:num. x((v, i))")
								Y := r.TermAs[Fun[Nat, Real]]("λi:num. y((v, i))")
								bounds := r.Have(
									"v is the pendant N + (v − N)",
									"N ≤ v ∧ v < N + s",
									BySets(pendant))
								values := r.Have(
									"both flows vanish at ports 2 and 3 of v and cancel at ports 0 and 1",
									"x((v, 2)) = &0 ∧ "+
										"x((v, 3)) = &0 ∧ "+
										"x((v, 1)) = -x((v, 0)) ∧ "+
										"y((v, 2)) = &0 ∧ "+
										"y((v, 3)) = &0 ∧ "+
										"y((v, 1)) = -y((v, 0))",
									ByArith(
										pendantValues.At(x, r.TermAs[Nat]("v - N")),
										pendantValues.At(y, r.TermAs[Nat]("v - N")),
										bounds,
										flows[0],
										flows[1]))
								spare := r.Have(
									"the ports past the first two carry nothing",
									"∀p:num. 2 ≤ p ∧ p < 4 ⇒ x((v, p)) = &0 ∧ y((v, p)) = &0",
									Derive(func(w *Argument) {
										w.FixAs[Nat]("p")
										past := w.Assume()
										w.Cases(w.TermAs[Bool]("p = 2"))
										w.When(
											"port 2",
											func(z *Argument, two Fact) {
												z.Show(
													"as read",
													By(Normalized, two, values))
											})
										w.Otherwise(
											"port 3",
											func(z *Argument, notTwo Fact) {
												three := z.Have(
													"p is 3",
													"p = 3",
													ByArith(notTwo, past))
												z.Show(
													"as read",
													By(Normalized, three, values))
											})
									}))
								padded := r.Have(
									"so the area along four ports is the area along two",
									"port_area(4, λi:num. x((v, i)), λi:num. y((v, i))) = "+
										"port_area(2, λi:num. x((v, i)), λi:num. y((v, i)))",
									By(spare, port_map.PortAreaZeroPadding.At(r.TermAs[Nat]("2"), r.TermAs[Nat]("4"), X, Y)))
								r.Show(
									"a determinant of two opposite pairs",
									ByArith(PairArea.At(X, Y), padded, values))
							}))
						q.Show(
							"a sum of zeros",
							By(
								each,
								port_map.PortTotalDef.At(pendants, x, y),
								real_sum.EqZero.At(
									pendants,
									q.TermAs[Fun[Nat, Real]]("λv:num. port_area(4, λi:num. x((v, i)), λi:num. y((v, i)))"))))
					}))
				keptMates := stage.Have(
					"a dart of V off its terminals is off the new terminals, with the same mate",
					Statement{
						Binders: "∀z:prod(num, num).",
						Hypotheses: []string{
							"z ∈ port_darts(V)",
							"z ∉ port_boundary(s, b)",
						},
						Conclusion: "z ∉ «new terminals» ∧ σ(z) = τ(z)",
					},
					Derive(func(q *Argument) {
						z := q.FixAs[Prod[Nat, Nat]]("z")
						given := q.Assume()
						q.Show(
							"its vertex lies below N",
							ByArith(
								below.At(q.TermAs[Nat]("fst(z)")),
								newTerminalPorts.At(z),
								offTerminals.At(z),
								given,
								port_map.PortDartMember.At(V, z)))
					}))
				stage.Do(Simp(Fwd(port_map.PortDiskDef)))
				x := stage.FixAs[Fun[Prod[Nat, Nat], Real]]("x")
				y := stage.FixAs[Fun[Prod[Nat, Nat], Real]]("y")
				flows := stage.Conjuncts(
					stage.Assume(),
					"x is a flow of the hung map",
					"and so is y")
				inside := stage.Have(
					"V lies in the hung map",
					"V ⊆ V ∪ «pendants»",
					BySets())
				restricted := stage.Have(
					"both restrict to flows of the disk V",
					"port_flow(V, σ, port_boundary(s, b), x) ∧ port_flow(V, σ, port_boundary(s, b), y)",
					By(
						keptMates,
						inside,
						flows[0],
						flows[1],
						port_map.PortFlowRestrict.At(hung, V, σ, τ, newTerminals, oldTerminals, x),
						port_map.PortFlowRestrict.At(hung, V, σ, τ, newTerminals, oldTerminals, y)))
				parts := stage.Have(
					"the hung vertices are V and the pendants, two finite disjoint sets",
					"finite(V) ∧ finite(«pendants») ∧ disjoint(V, «pendants»)",
					SplitConj(
						Case(
							"both are finite",
							By(finite, finite_set.FiniteUnion.At(V, pendants))),
						Case(
							"and no vertex of V is a pendant",
							Derive(func(r *Argument) {
								apart := r.Have(
									"the vertices of V lie below N",
									"∀v:num. v ∈ V ⇒ v ∉ «pendants»",
									Derive(func(w *Argument) {
										v := w.FixAs[Nat]("v")
										inV := w.Assume()
										low := w.Have(
											"v is below N",
											"¬(N ≤ v)",
											ByArith(below.At(v), inV))
										w.Show(
											"so v is no pendant",
											BySets(low))
									}))
								r.Show(
									"as disjoint sets",
									BySets(apart))
							}))))
				terminalsAgree := stage.Have(
					"the flows read the same values at the old and the new terminals",
					"∀i:num. i < s ⇒ x(b(i)) = x((N + i, 0)) ∧ y(b(i)) = y((N + i, 0))",
					By(pendantValues.At(x), pendantValues.At(y), flows[0], flows[1]))
				stage.Show(
					"the total is that of V, which is the area along the old terminals, that along the new",
					ByArith(
						pendantArea.At(x, y),
						terminalsAgree,
						parts,
						restricted,
						disk,
						flows[0],
						flows[1],
						port_map.PortTotalUnion.At(V, pendants, x, y),
						port_map.PortDiskDef.At(V, σ, s, b),
						port_map.PortAreaCongruence.At(
							s,
							stage.TermAs[Fun[Nat, Real]]("λi:num. x(b(i))"),
							stage.TermAs[Fun[Nat, Real]]("λi:num. y(b(i))"),
							stage.TermAs[Fun[Nat, Real]]("λi:num. x((N + i, 0))"),
							stage.TermAs[Fun[Nat, Real]]("λi:num. y((N + i, 0))"))))
			}))
		distinct := a.Have(
			"the new terminals are distinct",
			"injective_on({i:num | i < s}, λi:num. (N + i, 0))",
			Derive(func(q *Argument) {
				q.Do(Simp(Fwd(functions.InjectiveOnDef)))
				q.FixAs[Nat]("i")
				q.FixAs[Nat]("j")
				same := q.Assume()
				q.Show(
					"their first coordinates differ",
					ByArith(
						same,
						pairs.PairEq.At(
							q.TermAs[Nat]("N + i"), q.TermAs[Nat]("0"), q.TermAs[Nat]("N + j"), q.TermAs[Nat]("0"))))
			}))
		fixedTerminals := a.Have(
			"τ fixes each new terminal, a dart of the hung map",
			"∀i:num. i < s ⇒ (N + i, 0) ∈ port_darts(V ∪ «pendants») ∧ τ((N + i, 0)) = (N + i, 0)",
			Derive(func(q *Argument) {
				i := q.FixAs[Nat]("i")
				inRange := q.Assume()
				zero := q.TermAs[Nat]("0")
				q.Show(
					"port 0 of the pendant N + i",
					ByArith(
						otherPorts.At(i, zero),
						darts.At(q.TermAs[Prod[Nat, Nat]]("(N + i, 0)")),
						inRange,
						pairs.Fst.At(q.TermAs[Nat]("N + i"), zero),
						pairs.Snd.At(q.TermAs[Nat]("N + i"), zero)))
			}))
		open := a.Have(
			"so the new terminals are open",
			"«new terminals» ⊆ port_open(V ∪ «pendants», τ)",
			BySets(
				fixedTerminals,
				port_map.PortBoundaryDef.At(s, a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (N + i, 0)")),
				port_map.PortOpenDef.At(hung, τ)))
		a.Show(
			"the hung map is a disk patch",
			By(
				τDef,
				base[2],
				connected,
				distinct,
				portMap,
				open,
				newDisk,
				port_map.PortPatchDef.At(hung, τ, s, a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. (N + i, 0)"))))
	}),
})}
