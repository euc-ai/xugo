package disk_compression

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/registry"
)

// PortContractIdentity — under the identity pairing, where every dart is open,
// the contraction of labels x below m is the product of the vertex weights at
// x: the only state compatible with x is x itself cut to the darts, and at a
// vertex it reads the labels of the four ports.
var PortContractIdentity = portContractIdentityThm{family.Add(registry.ProofEntry{
	Name: "PortContractIdentity",
	Key:  "prop_ca3febd0f26b1a5f",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀m:num. ∀f:(num → (num → num) → int). ∀x:(prod(num, num) → num).",
		Hypotheses: []string{
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ x(d) < m",
		},
		Conclusion: "port_contract(V, λd:prod(num, num). d, m, f, x) = " +
			"Π_{v∈V} f(v, λi:num. COND(i < 4, x((v, i)), 0))",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			m *Expr[Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			x *Arrow[Prod[Nat, Nat], Nat],
			labelsBelow Fact,
		) {
			expanded := a.Have(
				"the contraction sums the weight products over the states compatible with x",
				"port_contract(V, λd:prod(num, num). d, m, f, x) = "+
					"Σ_{y∈{y:prod(num, num) → num | y ∈ port_states(port_darts(V), m) ∧ (∀d:prod(num, num). d ∈ port_darts(V) ⇒ y(d) = x(d))}} Π_{v∈V} f(v, λi:num. COND(i < 4, y((v, i)), 0))",
				By(
					At(
						port_map.PortContractDef,
						V,
						a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("λd:prod(num, num). d"),
						m,
						f,
						x)))
			cutIsState := a.Have(
				"x cut to the darts is a state below m",
				"(λd:prod(num, num). COND(d ∈ port_darts(V), x(d), 0)) ∈ port_states(port_darts(V), m)",
				Derive(func(b *Argument) {
					belowOnDarts := b.Have(
						"on the darts the cut labels lie below m",
						"∀d:prod(num, num). d ∈ port_darts(V) ⇒ COND(d ∈ port_darts(V), x(d), 0) < m",
						Derive(func(c *Argument) {
							d := c.FixAs[Prod[Nat, Nat]]("d")
							dart := c.Assume()
							c.Show(
								"a dart keeps its label",
								By(At(labelsBelow, d), dart))
						}))
					zeroOff := b.Have(
						"off the darts the cut labels vanish",
						"∀d:prod(num, num). d ∉ port_darts(V) ⇒ COND(d ∈ port_darts(V), x(d), 0) = 0",
						Derive(func(c *Argument) {
							c.FixAs[Prod[Nat, Nat]]("d")
							offDarts := c.Assume()
							c.Show(
								"a non-dart is cut to zero",
								By(offDarts))
						}))
					b.Show(
						"a state is an assignment below m on the darts and zero elsewhere",
						BySets(
							belowOnDarts,
							zeroOff,
							At(port_map.PortStatesDef, b.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"), m),
							At(
								indexed_functions.IndexedFunctionsDef.Inst(
									TypeBinder.BindA[Nat](), TypeBinder.BindI[Prod[Nat, Nat]]()),
								b.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"),
								b.TermAs[Fun[Prod[Nat, Nat], Nat]]("λi:prod(num, num). 0"),
								b.TermAs[Fun2[Prod[Nat, Nat], Nat, Bool]]("λi:prod(num, num). {v:num | v < m}"))))
				}))
			onlyState := a.Have(
				"the cut of x is the only compatible state",
				"{y:prod(num, num) → num | "+
					"    y ∈ port_states(port_darts(V), m) ∧ (∀d:prod(num, num). d ∈ port_darts(V) ⇒ y(d) = x(d))} = "+
					"{λd:prod(num, num). COND(d ∈ port_darts(V), x(d), 0)}",
				Simp(Fwd(set_basic.Extension)),
				Derive(func(b *Argument) {
					b.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
					b.Iff()
					b.Forward(
						"a compatible state is the cut of x",
						func(c *Argument, compatible Fact) {
							state := c.Have(
								"y is a state",
								"y ∈ port_states(port_darts(V), m)",
								BySets(compatible))
							agrees := c.Have(
								"y agrees with x on the darts",
								"∀d:prod(num, num). d ∈ port_darts(V) ⇒ y(d) = x(d)",
								BySets(compatible))
							isCut := c.Have(
								"y is x cut to the darts",
								"y = λd:prod(num, num). COND(d ∈ port_darts(V), x(d), 0)",
								Funext(),
								Derive(func(d *Argument) {
									dart := d.FixAs[Prod[Nat, Nat]]("d")
									d.Cases(d.Term("d ∈ port_darts(V)"))
									d.When(
										"on a dart y reads x",
										func(e *Argument, onDart Fact) {
											e.Show(
												"y agrees with x there",
												By(At(agrees, dart), onDart))
										})
									d.Otherwise(
										"off the darts y vanishes, being a state",
										func(e *Argument, offDart Fact) {
											indexed := e.Have(
												"y is an assignment of values below m to the darts",
												"y ∈ indexed_functions(port_darts(V), λd:prod(num, num). 0, λd:prod(num, num). {v:num | v < m})",
												By(state, At(port_map.PortStatesDef, e.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"), m)))
											e.Show(
												"an indexed assignment is zero off its index set",
												By(
													indexed,
													offDart,
													At(
														indexed_functions.IndexedFunctionsInactive.Inst(
															TypeBinder.BindA[Nat](), TypeBinder.BindI[Prod[Nat, Nat]]()),
														e.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"),
														e.TermAs[Fun[Prod[Nat, Nat], Nat]]("λi:prod(num, num). 0"),
														e.TermAs[Fun2[Prod[Nat, Nat], Nat, Bool]]("λi:prod(num, num). {v:num | v < m}"),
														dart,
														e.Term("y"))))
										})
								}))
							c.Show(
								"so y is the one element",
								BySets(isCut))
						})
					b.Backward(
						"the cut of x is a compatible state",
						func(c *Argument, single Fact) {
							isCut := c.Have(
								"y is x cut to the darts",
								"y = λd:prod(num, num). COND(d ∈ port_darts(V), x(d), 0)",
								BySets(single))
							state := c.Have(
								"y is a state",
								"y ∈ port_states(port_darts(V), m)",
								By(isCut, cutIsState))
							agrees := c.Have(
								"y agrees with x on the darts",
								"∀d:prod(num, num). d ∈ port_darts(V) ⇒ y(d) = x(d)",
								Derive(func(d *Argument) {
									d.FixAs[Prod[Nat, Nat]]("d")
									dart := d.Assume()
									d.Show(
										"the cut keeps the label of a dart",
										By(isCut, dart))
								}))
							c.Show(
								"so y is compatible",
								BySets(state, agrees))
						})
				}))
			single := a.Have(
				"a sum over one state is its term",
				"Σ_{y∈{λd:prod(num, num). COND(d ∈ port_darts(V), x(d), 0)}} (Π_{v∈V} f(v, λi:num. COND(i < 4, y((v, i)), 0))) = "+
					"Π_{v∈V} f(v, λi:num. COND(i < 4, (λd:prod(num, num). COND(d ∈ port_darts(V), x(d), 0))((v, i)), 0))",
				By(
					At(
						int_sum.Sing.Inst[Fun[Prod[Nat, Nat], Nat]](),
						a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
							"λy:(prod(num, num) → num). Π_{v∈V} f(v, λi:num. COND(i < 4, y((v, i)), 0))"),
						a.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). COND(d ∈ port_darts(V), x(d), 0)"))))
			portLabels := a.Have(
				"at a vertex the four ports are darts, so the cut reads x there",
				Statement{
					Binders: "∀v:num.",
					Hypotheses: []string{
						"v ∈ V",
					},
					Conclusion: "(λi:num. COND(i < 4, COND((v, i) ∈ port_darts(V), x((v, i)), 0), 0)) = " +
						"λi:num. COND(i < 4, x((v, i)), 0)",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					inV := b.Assume()
					b.Show(
						"compare the two label functions port by port",
						Funext(),
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							c.Cases(c.Term("i < 4"))
							c.When(
								"a port below 4 is a dart",
								func(d *Argument, port Fact) {
									d.Show(
										"the cut keeps its label",
										By(At(port_map.PortDartAt, V, v, i), inV, port))
								})
							c.Otherwise(
								"there is no port from 4 on",
								func(d *Argument, noPort Fact) {
									d.Show(
										"both label functions vanish",
										By(noPort))
								})
						}))
				}))
			weights := a.Have(
				"the weights at each vertex agree",
				Statement{
					Binders: "∀v:num.",
					Hypotheses: []string{
						"v ∈ V",
					},
					Conclusion: "f(v, λi:num. COND(i < 4, COND((v, i) ∈ port_darts(V), x((v, i)), 0), 0)) = " +
						"f(v, λi:num. COND(i < 4, x((v, i)), 0))",
				},
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					inV := b.Assume()
					b.Show(
						"the label functions agree",
						By(At(portLabels, v), inV))
				}))
			products := a.Have(
				"so do the products of the weights",
				"Π_{v∈V} f(v, λi:num. COND(i < 4, COND((v, i) ∈ port_darts(V), x((v, i)), 0), 0)) = "+
					"Π_{v∈V} f(v, λi:num. COND(i < 4, x((v, i)), 0))",
				Unfold(int_product.IntProductDef),
				By(
					weights,
					int_ring.MonoidalMul,
					At(
						monoidal.Congruence.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Int]()),
						a.TermAs[Op[Int]]("int_mul"),
						V,
						a.TermAs[Fun[Nat, Int]](
							"λv:num. f(v, λi:num. COND(i < 4, COND((v, i) ∈ port_darts(V), x((v, i)), 0), 0))"),
						a.TermAs[Fun[Nat, Int]]("λv:num. f(v, λi:num. COND(i < 4, x((v, i)), 0))"))))
			a.Show(
				"the contraction is the weight product at the one compatible state",
				By(expanded, onlyState, single, products))
		}),
})}

// PortMapDisjointUnion — port maps on disjoint vertex sets combine to a port
// map on their union, each dart paired by the map of its vertex: a dart of the
// union is a dart of exactly one side, and that side's pairing keeps it there.
var PortMapDisjointUnion = portMapDisjointUnionThm{family.Add(registry.ProofEntry{
	Name: "PortMapDisjointUnion",
	Key:  "prop_85d6e5205a8292ca",
	Build: family.Theorem(Statement{
		Binders: "∀V W:set(num). ∀σ τ:(prod(num, num) → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_map_on(W, τ)",
			"V ∩ W = ∅",
		},
		Conclusion: "port_map_on(V ∪ W, λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d)))",
	},
		func(
			a *Argument,
			V, W *Expr[Set[Nat]],
			σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			onV, onW, disjoint Fact,
		) {
			finiteSides := a.Have(
				"both vertex sets are finite",
				"finite(V) ∧ finite(W)",
				By(onV, onW, port_map.PortMapOnDef))
			finiteUnion := a.Have(
				"so is their union",
				"finite(V ∪ W)",
				By(finiteSides, finite_set.FiniteUnion))
			unionDarts := a.Have(
				"a dart of the union is a dart of one of the sides",
				"∀d:prod(num, num). d ∈ port_darts(V ∪ W) ⇔ d ∈ port_darts(V) ∨ d ∈ port_darts(W)",
				Derive(func(b *Argument) {
					d := b.FixAs[Prod[Nat, Nat]]("d")
					b.Show(
						"a dart is a vertex and a port below 4",
						BySets(
							At(port_map.PortDartMember, b.TermAs[Set[Nat]]("V ∪ W"), d),
							At(port_map.PortDartMember, V, d),
							At(port_map.PortDartMember, W, d)))
				}))
			pairingV := a.Have(
				"σ fixes the non-darts of V and pairs its darts",
				"(∀d:prod(num, num). d ∉ port_darts(V) ⇒ σ(d) = d) ∧ "+
					"(∀d:prod(num, num). d ∈ port_darts(V) ⇒ σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d)",
				By(Normalized, onV, port_map.PortMapOnDef))
			pairingW := a.Have(
				"τ fixes the non-darts of W and pairs its darts",
				"(∀d:prod(num, num). d ∉ port_darts(W) ⇒ τ(d) = d) ∧ "+
					"(∀d:prod(num, num). d ∈ port_darts(W) ⇒ τ(d) ∈ port_darts(W) ∧ τ(τ(d)) = d)",
				By(Normalized, onW, port_map.PortMapOnDef))
			fixesOutside := a.Have(
				"the combined map fixes every non-dart of the union",
				Statement{
					Binders: "∀d:prod(num, num).",
					Hypotheses: []string{
						"d ∉ port_darts(V ∪ W)",
					},
					Conclusion: "(λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d)))(d) = d",
				},
				Derive(func(b *Argument) {
					b.FixAs[Prod[Nat, Nat]]("d")
					outside := b.Assume()
					neither := b.Have(
						"the point is a dart of neither side",
						"d ∉ port_darts(V) ∧ d ∉ port_darts(W)",
						By(outside, unionDarts))
					b.Show(
						"both pairings fix it",
						By(neither, pairingV, pairingW))
				}))
			pairsDarts := a.Have(
				"the combined map pairs the darts of the union",
				Statement{
					Binders: "∀d:prod(num, num).",
					Hypotheses: []string{
						"d ∈ port_darts(V ∪ W)",
					},
					Conclusion: "(λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d)))(d) ∈ port_darts(V ∪ W) ∧ " +
						"(λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d)))( " +
						"    (λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d)))(d)) = " +
						"d",
				},
				Derive(func(b *Argument) {
					d := b.FixAs[Prod[Nat, Nat]]("d")
					inUnion := b.Assume()
					oneSide := b.Have(
						"the dart lies on one of the sides",
						"d ∈ port_darts(V) ∨ d ∈ port_darts(W)",
						By(inUnion, unionDarts))
					b.Cases(b.Term("d ∈ port_darts(V)"))
					b.When(
						"a dart of V is paired by σ within V",
						func(c *Argument, onVSide Fact) {
							mate := c.Have(
								"σ pairs it with a dart of V",
								"σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
								By(onVSide, pairingV))
							mateInUnion := c.Have(
								"the mate is a dart of the union",
								"σ(d) ∈ port_darts(V ∪ W)",
								By(mate, unionDarts))
							vertices := c.Have(
								"the dart and its mate sit at vertices of V",
								"fst(d) ∈ V ∧ fst(σ(d)) ∈ V",
								By(
									At(port_map.PortDartMember, V, d),
									At(port_map.PortDartMember, V, c.TermAs[Prod[Nat, Nat]]("σ(d)")),
									onVSide,
									mate))
							c.Show(
								"the combined map acts as σ on both",
								By(vertices, mate, mateInUnion))
						})
					b.Otherwise(
						"a dart of W is paired by τ within W",
						func(c *Argument, offVSide Fact) {
							onWSide := c.Have(
								"the dart is a dart of W",
								"d ∈ port_darts(W)",
								By(offVSide, oneSide))
							mate := c.Have(
								"τ pairs it with a dart of W",
								"τ(d) ∈ port_darts(W) ∧ τ(τ(d)) = d",
								By(onWSide, pairingW))
							mateInUnion := c.Have(
								"the mate is a dart of the union",
								"τ(d) ∈ port_darts(V ∪ W)",
								By(mate, unionDarts))
							vertices := c.Have(
								"the dart and its mate sit at vertices of W",
								"fst(d) ∈ W ∧ fst(τ(d)) ∈ W",
								By(
									At(port_map.PortDartMember, W, d),
									At(port_map.PortDartMember, W, c.TermAs[Prod[Nat, Nat]]("τ(d)")),
									onWSide,
									mate))
							notV := c.Have(
								"vertices of W are not vertices of V",
								"fst(d) ∉ V ∧ fst(τ(d)) ∉ V",
								BySets(vertices, disjoint))
							c.Show(
								"the combined map acts as τ on both",
								By(notV, mate, mateInUnion))
						})
				}))
			a.Show(
				"the combined map is a port map on the union",
				By(
					finiteUnion,
					fixesOutside,
					pairsDarts,
					At(
						port_map.PortMapOnDef,
						a.TermAs[Set[Nat]]("V ∪ W"),
						a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d))"))))
		}),
})}

// PortMapPairOpen — pairing two open darts of a port map with each other gives
// a port map: the swap of p and q is an involution on the darts, and every
// other dart keeps its mate, which is neither p nor q since those are open.
var PortMapPairOpen = portMapPairOpenThm{family.Add(registry.ProofEntry{
	Name: "PortMapPairOpen",
	Key:  "prop_7a3fd9e348b429ff",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). ∀σ:(prod(num, num) → prod(num, num)). ∀p q:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"p ∈ port_open(V, σ)",
			"q ∈ port_open(V, σ)",
		},
		Conclusion: "port_map_on(V, λd:prod(num, num). COND(d = p, q, COND(d = q, p, σ(d))))",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p, q *Expr[Prod[Nat, Nat]],
			portMap, pOpen, qOpen Fact,
		) {
			open := a.Have(
				"p and q are darts that σ fixes",
				"p ∈ port_darts(V) ∧ σ(p) = p ∧ q ∈ port_darts(V) ∧ σ(q) = q",
				BySets(pOpen, qOpen, At(port_map.PortOpenDef, V, σ)))
			pairing := a.Have(
				"σ fixes the non-darts and pairs the darts",
				"finite(V) ∧ "+
					"(∀d:prod(num, num). d ∉ port_darts(V) ⇒ σ(d) = d) ∧ "+
					"(∀d:prod(num, num). d ∈ port_darts(V) ⇒ σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d)",
				By(portMap, port_map.PortMapOnDef))
			fixesOutside := a.Have(
				"the new map fixes every non-dart",
				"∀d:prod(num, num). d ∉ port_darts(V) ⇒ COND(d = p, q, COND(d = q, p, σ(d))) = d",
				Derive(func(b *Argument) {
					b.FixAs[Prod[Nat, Nat]]("d")
					outside := b.Assume()
					b.Show(
						"a non-dart is neither p nor q, and σ fixes it",
						By(Normalized, outside, pairing, open))
				}))
			pairsDarts := a.Have(
				"the new map pairs the darts",
				Statement{
					Binders: "∀d:prod(num, num).",
					Hypotheses: []string{
						"d ∈ port_darts(V)",
					},
					Conclusion: "COND(d = p, q, COND(d = q, p, σ(d))) ∈ port_darts(V) ∧ " +
						"COND(COND(d = p, q, COND(d = q, p, σ(d))) = p, " +
						"    q, " +
						"    COND(COND(d = p, q, COND(d = q, p, σ(d))) = q, " +
						"        p, " +
						"        σ(COND(d = p, q, COND(d = q, p, σ(d)))))) = " +
						"d",
				},
				Derive(func(b *Argument) {
					b.FixAs[Prod[Nat, Nat]]("d")
					dart := b.Assume()
					b.Cases(b.Term("d = p"))
					b.When(
						"p goes to q and back",
						func(c *Argument, atP Fact) {
							c.Show(
								"q is a dart sent back to p",
								By(Normalized, atP, open))
						})
					b.Otherwise(
						"a dart other than p",
						func(c *Argument, notP Fact) {
							c.Cases(c.Term("d = q"))
							c.When(
								"q goes to p and back",
								func(e *Argument, atQ Fact) {
									e.Show(
										"p is a dart sent back to q",
										By(fixesOutside, atQ, open))
								})
							c.Otherwise(
								"any other dart keeps its mate under σ",
								func(e *Argument, notQ Fact) {
									mate := e.Have(
										"σ pairs the dart with a dart",
										"σ(d) ∈ port_darts(V) ∧ σ(σ(d)) = d",
										By(dart, pairing))
									mateNotOpen := e.Have(
										"its mate is neither p nor q, which σ fixes",
										"σ(d) ≠ p ∧ σ(d) ≠ q",
										By(Normalized, notP, notQ, open, mate))
									e.Show(
										"the new map acts as σ on the dart and its mate",
										By(notP, notQ, mateNotOpen, mate))
								})
						})
				}))
			a.Show(
				"the new map is a port map",
				By(
					pairing,
					fixesOutside,
					pairsDarts,
					At(
						port_map.PortMapOnDef,
						V,
						a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
							"λd:prod(num, num). COND(d = p, q, COND(d = q, p, σ(d)))"))))
		}),
})}

// PortMapJoin — two port maps on disjoint vertex sets, joined by pairing an
// open dart p of the first with an open dart q of the second, give a port map
// on the union: the two maps combine on the disjoint union, where p and q stay
// open, and pairing two open darts keeps a port map.
var PortMapJoin = portMapJoinThm{family.Add(registry.ProofEntry{
	Name: "PortMapJoin",
	Key:  "prop_f19ba59984680d89",
	Build: family.Theorem(Statement{
		Binders: "∀V W:set(num). ∀σ τ:(prod(num, num) → prod(num, num)). ∀p q:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_map_on(W, τ)",
			"V ∩ W = ∅",
			"p ∈ port_open(V, σ)",
			"q ∈ port_open(W, τ)",
		},
		Conclusion: "port_map_on(V ∪ W, " +
			"    λd:prod(num, num). COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d)))))",
	},
		func(
			a *Argument,
			V, W *Expr[Set[Nat]],
			σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p, q *Expr[Prod[Nat, Nat]],
			onV, onW, disjoint, pOpen, qOpen Fact,
		) {
			combined := a.Have(
				"the two maps combine to a port map on the union",
				"port_map_on(V ∪ W, λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d)))",
				By(onV, onW, disjoint, At(PortMapDisjointUnion, V, W, σ, τ)))
			fixedP := a.Have(
				"p is a dart of V that σ fixes",
				"p ∈ port_darts(V) ∧ σ(p) = p",
				BySets(pOpen, At(port_map.PortOpenDef, V, σ)))
			fixedQ := a.Have(
				"q is a dart of W that τ fixes",
				"q ∈ port_darts(W) ∧ τ(q) = q",
				BySets(qOpen, At(port_map.PortOpenDef, W, τ)))
			ends := a.Have(
				"p sits at a vertex of V and q at a vertex of W",
				"fst(p) ∈ V ∧ fst(q) ∈ W ∧ snd(p) < 4 ∧ snd(q) < 4",
				By(At(port_map.PortDartMember, V, p), At(port_map.PortDartMember, W, q), fixedP, fixedQ))
			apart := a.Have(
				"q is not at a vertex of V, so q is not p",
				"fst(q) ∉ V ∧ p ≠ q",
				BySets(ends, disjoint))
			unionDarts := a.Have(
				"p and q are darts of the union",
				"p ∈ port_darts(V ∪ W) ∧ q ∈ port_darts(V ∪ W)",
				BySets(
					ends,
					At(port_map.PortDartMember, a.TermAs[Set[Nat]]("V ∪ W"), p),
					At(port_map.PortDartMember, a.TermAs[Set[Nat]]("V ∪ W"), q)))
			stillFixed := a.Have(
				"the combined map fixes p and q",
				"COND(fst(p) ∈ V, σ(p), τ(p)) = p ∧ COND(fst(q) ∈ V, σ(q), τ(q)) = q",
				By(ends, apart, fixedP, fixedQ))
			stillOpen := a.Have(
				"so p and q are open in the combined map",
				"p ∈ port_open(V ∪ W, λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d))) ∧ "+
					"q ∈ port_open(V ∪ W, λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d)))",
				BySets(
					unionDarts,
					stillFixed,
					At(
						port_map.PortOpenDef,
						a.TermAs[Set[Nat]]("V ∪ W"),
						a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d))"))))
			a.Show(
				"pairing the two open darts keeps a port map",
				By(
					combined,
					stillOpen,
					At(
						PortMapPairOpen,
						a.TermAs[Set[Nat]]("V ∪ W"),
						a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("λd:prod(num, num). COND(fst(d) ∈ V, σ(d), τ(d))"),
						p,
						q)))
		}),
})}

// PortFlowSewnRestrict — a flow of a sewn port map restricts to flows of the
// two parts, with the sewn darts open again: off its openings a dart of one
// part is a dart of the union, off the sewn openings, where the sewn pairing
// agrees with the part's, and the vertex balance is the union's.
var PortFlowSewnRestrict = portFlowSewnRestrictThm{family.Add(registry.ProofEntry{
	Name: "PortFlowSewnRestrict",
	Key:  "prop_6830546c6b571f75",
	Build: family.Theorem(Statement{
		Binders: "∀V W:set(num). " +
			"∀Γ σ τ:(prod(num, num) → prod(num, num)). " +
			"∀C D:set(prod(num, num)). " +
			"∀p q:prod(num, num). " +
			"∀x:(prod(num, num) → real).",
		Hypotheses: []string{
			"V ∩ W = ∅",
			"C ⊆ port_darts(V)",
			"D ⊆ port_darts(W)",
			"p ∈ C",
			"q ∈ D",
			"∀d:prod(num, num). d ∈ port_darts(V) ∧ d ≠ p ⇒ Γ(d) = σ(d)",
			"∀d:prod(num, num). d ∈ port_darts(W) ∧ d ≠ q ⇒ Γ(d) = τ(d)",
			"port_flow(V ∪ W, Γ, C ∪ D ∖ {p, q}, x)",
		},
		Conclusion: "port_flow(V, σ, C, x) ∧ port_flow(W, τ, D, x)",
	},
		func(
			a *Argument,
			V, W *Expr[Set[Nat]],
			Γ, σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			C, D *Expr[Set[Prod[Nat, Nat]]],
			p, q *Expr[Prod[Nat, Nat]],
			x *Arrow[Prod[Nat, Nat], Real],
			disjoint, cInV, dInW, pInC, qInD, agreeV, agreeW, flow Fact,
		) {
			sewn := a.Have(
				"the sewn flow is antisymmetric off its openings and balanced at every vertex",
				"(∀d:prod(num, num). d ∈ port_darts(V ∪ W) ∧ d ∉ C ∪ D ∖ {p, q} ⇒ x(d) = -x(Γ(d))) ∧ "+
					"(∀v:num. v ∈ V ∪ W ⇒ Σ_{i<4} x((v, i)) = &0)",
				By(
					flow,
					At(
						port_map.PortFlowDef,
						a.TermAs[Set[Nat]]("V ∪ W"),
						Γ,
						a.TermAs[Set[Prod[Nat, Nat]]]("C ∪ D ∖ {p, q}"),
						x)))
			a.Show(
				"each part inherits the flow equations",
				SplitConj(
					Case(
						"x is a flow of the first part",
						Derive(func(b *Argument) {
							inherited := b.Have(
								"a dart of V off C is a dart of the union off the sewn openings, paired as by σ",
								Statement{
									Binders: "∀d:prod(num, num).",
									Hypotheses: []string{
										"d ∈ port_darts(V)",
										"d ∉ C",
									},
									Conclusion: "d ∈ port_darts(V ∪ W) ∧ d ∉ C ∪ D ∖ {p, q} ∧ Γ(d) = σ(d)",
								},
								Derive(func(c *Argument) {
									d := c.FixAs[Prod[Nat, Nat]]("d")
									inner := c.Assume()
									c.Show(
										"it is not in D, whose darts sit at vertices of W, and it is not p",
										BySets(
											At(port_map.PortDartMember, V, d),
											At(port_map.PortDartMember, W, d),
											At(port_map.PortDartMember, c.TermAs[Set[Nat]]("V ∪ W"), d),
											inner,
											disjoint,
											dInW,
											pInC,
											agreeV))
								}))
							antisymmetric := b.Have(
								"x is antisymmetric under σ off C",
								"∀d:prod(num, num). d ∈ port_darts(V) ∧ d ∉ C ⇒ x(d) = -x(σ(d))",
								Derive(func(c *Argument) {
									c.FixAs[Prod[Nat, Nat]]("d")
									inner := c.Assume()
									c.Show(
										"the sewn flow is antisymmetric there",
										By(inherited, sewn, inner))
								}))
							balanced := b.Have(
								"x is balanced at the vertices of V",
								"∀v:num. v ∈ V ⇒ Σ_{i<4} x((v, i)) = &0",
								Derive(func(c *Argument) {
									c.FixAs[Nat]("v")
									inV := c.Assume()
									inUnion := c.Have(
										"the vertex lies in the union",
										"v ∈ V ∪ W",
										BySets(inV))
									c.Show(
										"the sewn flow is balanced there",
										By(sewn, inUnion))
								}))
							b.Show(
								"these are the flow equations of the first part",
								By(antisymmetric, balanced, At(port_map.PortFlowDef, V, σ, C, x)))
						})),
					Case(
						"x is a flow of the second part",
						Derive(func(b *Argument) {
							inherited := b.Have(
								"a dart of W off D is a dart of the union off the sewn openings, paired as by τ",
								Statement{
									Binders: "∀d:prod(num, num).",
									Hypotheses: []string{
										"d ∈ port_darts(W)",
										"d ∉ D",
									},
									Conclusion: "d ∈ port_darts(V ∪ W) ∧ d ∉ C ∪ D ∖ {p, q} ∧ Γ(d) = τ(d)",
								},
								Derive(func(c *Argument) {
									d := c.FixAs[Prod[Nat, Nat]]("d")
									inner := c.Assume()
									c.Show(
										"it is not in C, whose darts sit at vertices of V, and it is not q",
										BySets(
											At(port_map.PortDartMember, V, d),
											At(port_map.PortDartMember, W, d),
											At(port_map.PortDartMember, c.TermAs[Set[Nat]]("V ∪ W"), d),
											inner,
											disjoint,
											cInV,
											qInD,
											agreeW))
								}))
							antisymmetric := b.Have(
								"x is antisymmetric under τ off D",
								"∀d:prod(num, num). d ∈ port_darts(W) ∧ d ∉ D ⇒ x(d) = -x(τ(d))",
								Derive(func(c *Argument) {
									c.FixAs[Prod[Nat, Nat]]("d")
									inner := c.Assume()
									c.Show(
										"the sewn flow is antisymmetric there",
										By(inherited, sewn, inner))
								}))
							balanced := b.Have(
								"x is balanced at the vertices of W",
								"∀v:num. v ∈ W ⇒ Σ_{i<4} x((v, i)) = &0",
								Derive(func(c *Argument) {
									c.FixAs[Nat]("v")
									inW := c.Assume()
									inUnion := c.Have(
										"the vertex lies in the union",
										"v ∈ V ∪ W",
										BySets(inW))
									c.Show(
										"the sewn flow is balanced there",
										By(sewn, inUnion))
								}))
							b.Show(
								"these are the flow equations of the second part",
								By(antisymmetric, balanced, At(port_map.PortFlowDef, W, τ, D, x)))
						}))))
		}),
})}

// PortDiskSewing — two disks sewn at the last boundary dart of the first and
// the first boundary dart of the second give a disk: the joined port map is a
// port map, the walk that runs along the first boundary and then along the
// second is injective and visits only open darts, and for two flows of the
// sewn map the total splits over the two disks while the two boundary areas
// add up to the area along the joined walk.
var PortDiskSewing = portDiskSewingThm{family.Add(registry.ProofEntry{
	Name: "PortDiskSewing",
	Key:  "prop_9b07907795a093f3",
	Build: family.Sections(Statement{
		Binders: "∀V W:set(num). " +
			"∀σ τ:(prod(num, num) → prod(num, num)). " +
			"∀n m:num. " +
			"∀b c:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_disk(V, σ, suc(n), b)",
			"injective_on({i:num | i < suc(n)}, b)",
			"port_boundary(suc(n), b) ⊆ port_open(V, σ)",
			"port_map_on(W, τ)",
			"port_disk(W, τ, 1 + m, c)",
			"injective_on({i:num | i < 1 + m}, c)",
			"port_boundary(1 + m, c) ⊆ port_open(W, τ)",
			"V ∩ W = ∅",
		},
		Conclusion: "port_map_on(V ∪ W, «sewn map») ∧ " +
			"injective_on({i:num | i < n + m}, «joined walk») ∧ " +
			"port_boundary(n + m, «joined walk») ⊆ port_open(V ∪ W, «sewn map») ∧ " +
			"port_disk(V ∪ W, «sewn map», n + m, «joined walk»)",
		Abbrev: Abbrev{
			{Name: "sewn map", Text: "λd:prod(num, num). " +
				"    COND(d = b(n), c(0), COND(d = c(0), b(n), COND(fst(d) ∈ V, σ(d), τ(d))))"},
			{Name: "joined walk", Text: "λi:num. COND(i < n, b(i), c(1 + (i - n)))"},
		},
	}, portDiskSewingSections),
})}

func portDiskSewingSections(ctx *Script, headline string) *GoalStackNode {
	// The joined walk visits the darts of b before n and those of c from index 1 on.
	joinedBoundarySet := ctx.Lemma("∀n m:num. ∀b c:(num → prod(num, num)). "+
		"    port_boundary(n + m, λi:num. COND(i < n, b(i), c(1 + (i - n)))) = "+
		"    port_boundary(n, b) ∪ port_boundary(m, λi:num. c(1 + i))",
		func(a *Argument, n, m *Expr[Nat], b, c *Arrow[Nat, Prod[Nat, Nat]]) {
			joined := a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. COND(i < n, b(i), c(1 + (i - n)))")
			tail := a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. c(1 + i)")
			members := a.Have(
				"a dart is visited by the joined walk exactly when b or the tail of c visits it",
				"∀d:prod(num, num). "+
					"    d ∈ port_boundary(n + m, λi:num. COND(i < n, b(i), c(1 + (i - n)))) ⇔ "+
					"    d ∈ port_boundary(n, b) ∪ port_boundary(m, λi:num. c(1 + i))",
				Derive(func(sub *Argument) {
					d := sub.FixAs[Prod[Nat, Nat]]("d")
					onJoined := sub.Have(
						"the joined walk visits d at an index below n + m",
						"d ∈ port_boundary(n + m, λi:num. COND(i < n, b(i), c(1 + (i - n)))) ⇔ "+
							"∃i:num. i < n + m ∧ COND(i < n, b(i), c(1 + (i - n))) = d",
						By(At(PortBoundaryMember, sub.TermAs[Nat]("n + m"), joined, d)))
					onB := sub.Have(
						"b visits d at an index below n",
						"d ∈ port_boundary(n, b) ⇔ ∃i:num. i < n ∧ b(i) = d",
						By(At(PortBoundaryMember, n, b, d)))
					onTail := sub.Have(
						"the tail of c visits d at an index below m",
						"d ∈ port_boundary(m, λi:num. c(1 + i)) ⇔ ∃i:num. i < m ∧ c(1 + i) = d",
						By(At(PortBoundaryMember, m, tail, d)))
					sub.Iff()
					sub.Forward(
						"a visit of the joined walk is a visit of b or of the tail of c",
						func(e *Argument, joinedVisit Fact) {
							_, visit := e.Obtain(
								"the joined walk visits d at k",
								"∃i:num. i < n + m ∧ COND(i < n, b(i), c(1 + (i - n))) = d",
								By(onJoined, joinedVisit),
								Named("k"))
							e.Cases(e.TermAs[Bool]("k < n"))
							e.When(
								"before n the joined walk is b",
								func(f *Argument, early Fact) {
									found := f.Have(
										"b visits d at k",
										"∃i:num. i < n ∧ b(i) = d",
										Witness(f.Term("k")),
										By(early, visit))
									f.Show(
										"so d lies on the boundary of b",
										BySets(found, onB))
								})
							e.Otherwise(
								"from n on the joined walk is the tail of c",
								func(f *Argument, late Fact) {
									offset := f.Have(
										"k - n is an index of the tail",
										"k - n < m",
										ByArith(visit, late))
									found := f.Have(
										"the tail of c visits d at k - n",
										"∃i:num. i < m ∧ c(1 + i) = d",
										Witness(f.TermAs[Nat]("k - n")),
										By(offset, late, visit))
									f.Show(
										"so d lies on the boundary of the tail",
										BySets(found, onTail))
								})
						})
					sub.Backward(
						"a visit of b or of the tail of c is a visit of the joined walk",
						func(e *Argument, inUnion Fact) {
							e.Cases(e.TermAs[Bool]("d ∈ port_boundary(n, b)"))
							e.When(
								"b visits d at an index below n, where the joined walk is b",
								func(f *Argument, inB Fact) {
									_, visit := f.Obtain(
										"b visits d at k",
										"∃i:num. i < n ∧ b(i) = d",
										By(inB, onB),
										Named("k"))
									inRange := f.Have(
										"k is below n + m",
										"k < n + m",
										ByArith(visit))
									found := f.Have(
										"the joined walk visits d at k",
										"∃i:num. i < n + m ∧ COND(i < n, b(i), c(1 + (i - n))) = d",
										Witness(f.Term("k")),
										By(inRange, visit))
									f.Show(
										"so d lies on the boundary of the joined walk",
										By(found, onJoined))
								})
							e.Otherwise(
								"the tail of c visits d at k, where the joined walk reads index n + k",
								func(f *Argument, notB Fact) {
									inTail := f.Have(
										"d lies on the boundary of the tail of c",
										"d ∈ port_boundary(m, λi:num. c(1 + i))",
										BySets(notB, inUnion))
									_, visit := f.Obtain(
										"the tail of c visits d at k",
										"∃i:num. i < m ∧ c(1 + i) = d",
										By(inTail, onTail),
										Named("k"))
									inRange := f.Have(
										"n + k is below n + m",
										"n + k < n + m",
										ByArith(visit))
									shifted := f.Have(
										"n + k is not below n and returns to k",
										"¬(n + k < n) ∧ n + k - n = k",
										ByArith())
									found := f.Have(
										"the joined walk visits d at n + k",
										"∃i:num. i < n + m ∧ COND(i < n, b(i), c(1 + (i - n))) = d",
										Witness(f.TermAs[Nat]("n + k")),
										By(Normalized, inRange, visit, shifted))
									f.Show(
										"so d lies on the boundary of the joined walk",
										By(found, onJoined))
								})
						})
				}))
			a.Show(
				"sets with the same members are equal",
				By(
					members,
					set_basic.Extension.At(
						a.TermAs[Set[Prod[Nat, Nat]]]("port_boundary(n + m, λi:num. COND(i < n, b(i), c(1 + (i - n))))"),
						a.TermAs[Set[Prod[Nat, Nat]]]("port_boundary(n, b) ∪ port_boundary(m, λi:num. c(1 + i))"))))
		})

	// An injective walk loses exactly its last dart when its last index is dropped.
	dropLastBoundaryPort := ctx.Lemma(Statement{
		Binders: "∀b:(num → prod(num, num)). ∀n:num.",
		Hypotheses: []string{
			"injective_on({i:num | i < suc(n)}, b)",
		},
		Conclusion: "port_boundary(n, b) = port_boundary(suc(n), b) ∖ {b(n)}",
	},
		func(a *Argument, b *Arrow[Nat, Prod[Nat, Nat]], n *Expr[Nat], injective Fact) {
			indices := a.TermAs[Set[Nat]]("{i:num | i < suc(n)}")
			belowN := a.Have(
				"an index is below n exactly when it is below suc(n) and is not n",
				"∀i:num. i < n ⇔ i < suc(n) ∧ i ≠ n",
				a.ForEach(func(i *Expr[Nat]) Action { return ByArith() }))
			fewerIndices := a.Have(
				"the indices below n are those below suc(n) other than n",
				"{i:num | i < n} = {i:num | i < suc(n)} ∖ {n}",
				BySets(belowN))
			nBelow := a.Have(
				"n is below suc(n)",
				"n < suc(n)",
				ByArith())
			lastIndex := a.Have(
				"so {n} lies among the indices below suc(n)",
				"{n} ⊆ {i:num | i < suc(n)}",
				BySets(nBelow))
			lastValue := a.Have(
				"the image of {n} is {b(n)}",
				"image(b, {n}) = {b(n)}",
				BySets())
			removed := a.Have(
				"b, injective below suc(n), maps the difference to the difference of the images",
				"image(b, {i:num | i < suc(n)} ∖ {n}) = image(b, {i:num | i < suc(n)}) ∖ image(b, {n})",
				By(
					injective,
					lastIndex,
					set_image.ImageDiffInjOn.At(b, indices, a.TermAs[Set[Nat]]("{n}"), indices),
					set_order.SubsetRefl.At(indices)))
			a.Show(
				"the boundary is the image of the indices",
				By(
					fewerIndices,
					lastValue,
					removed,
					At(port_map.PortBoundaryDef, n, b),
					At(port_map.PortBoundaryDef, a.TermAs[Nat]("suc(n)"), b)))
		})

	// An injective walk loses exactly its first dart when its first index is dropped.
	dropFirstBoundaryPort := ctx.Lemma(Statement{
		Binders: "∀c:(num → prod(num, num)). ∀m:num.",
		Hypotheses: []string{
			"injective_on({i:num | i < 1 + m}, c)",
		},
		Conclusion: "port_boundary(m, λi:num. c(1 + i)) = port_boundary(1 + m, c) ∖ {c(0)}",
	},
		func(a *Argument, c *Arrow[Nat, Prod[Nat, Nat]], m *Expr[Nat], injective Fact) {
			indices := a.TermAs[Set[Nat]]("{i:num | i < 1 + m}")
			shift := a.TermAs[Fun[Nat, Nat]]("λi:num. 1 + i")
			members := a.Have(
				"an index is shifted from one below m exactly when it is below 1 + m and is not 0",
				"∀j:num. j ∈ image(λi:num. 1 + i, {i:num | i < m}) ⇔ j ∈ {i:num | i < 1 + m} ∖ {0}",
				Derive(func(sub *Argument) {
					sub.FixAs[Nat]("j")
					sub.Iff()
					sub.Forward(
						"a shifted index is positive and below 1 + m",
						func(e *Argument, shifted Fact) {
							_, preimage := e.Obtain(
								"j is 1 + i for an index i below m",
								"∃i:num. i < m ∧ 1 + i = j",
								BySets(shifted))
							bounds := e.Have(
								"so j is below 1 + m and is not 0",
								"j < 1 + m ∧ j ≠ 0",
								ByArith(preimage))
							e.Show(
								"hence j lies in the difference",
								BySets(bounds))
						})
					sub.Backward(
						"a positive index below 1 + m is shifted from j - 1",
						func(e *Argument, inDifference Fact) {
							bounds := e.Have(
								"j is below 1 + m and is not 0",
								"j < 1 + m ∧ j ≠ 0",
								BySets(inDifference))
							preimage := e.Have(
								"j - 1 is an index below m shifted to j",
								"∃i:num. i < m ∧ 1 + i = j",
								Witness(e.TermAs[Nat]("j - 1")),
								ByArith(bounds))
							e.Show(
								"hence j is a shifted index",
								BySets(preimage))
						})
				}))
			tailIndices := a.Have(
				"shifting the indices below m by one gives those below 1 + m other than 0",
				"image(λi:num. 1 + i, {i:num | i < m}) = {i:num | i < 1 + m} ∖ {0}",
				By(
					members,
					set_basic.Extension.At(
						a.TermAs[Set[Nat]]("image(λi:num. 1 + i, {i:num | i < m})"),
						a.TermAs[Set[Nat]]("{i:num | i < 1 + m} ∖ {0}"))))
			zeroBelow := a.Have(
				"0 is below 1 + m",
				"0 < 1 + m",
				ByArith())
			firstIndex := a.Have(
				"so {0} lies among the indices below 1 + m",
				"{0} ⊆ {i:num | i < 1 + m}",
				BySets(zeroBelow))
			firstValue := a.Have(
				"the image of {0} is {c(0)}",
				"image(c, {0}) = {c(0)}",
				BySets())
			removed := a.Have(
				"c, injective below 1 + m, maps the difference to the difference of the images",
				"image(c, {i:num | i < 1 + m} ∖ {0}) = image(c, {i:num | i < 1 + m}) ∖ image(c, {0})",
				By(
					injective,
					firstIndex,
					set_image.ImageDiffInjOn.At(c, indices, a.TermAs[Set[Nat]]("{0}"), indices),
					set_order.SubsetRefl))
			tailImage := a.Have(
				"the boundary of the tail is the image of the shifted indices under c",
				"port_boundary(m, λi:num. c(1 + i)) = image(c, image(λi:num. 1 + i, {i:num | i < m}))",
				By(
					At(port_map.PortBoundaryDef, m, a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. c(1 + i)")),
					set_image.ImageCompose.At(c, shift, a.TermAs[Set[Nat]]("{i:num | i < m}")),
					functions.ComposeApply.At(c, shift)))
			a.Show(
				"the boundary is the image of the indices",
				By(
					tailIndices,
					firstValue,
					removed,
					tailImage,
					At(port_map.PortBoundaryDef, a.TermAs[Nat]("1 + m"), c)))
		})

	// The joined walk is injective when b and c are and their boundaries are disjoint.
	joinedBoundaryInjective := ctx.Lemma(Statement{
		Binders: "∀n m:num. ∀b c:(num → prod(num, num)).",
		Hypotheses: []string{
			"injective_on({i:num | i < suc(n)}, b)",
			"injective_on({i:num | i < 1 + m}, c)",
			"disjoint(port_boundary(suc(n), b), port_boundary(1 + m, c))",
		},
		Conclusion: "injective_on({i:num | i < n + m}, λi:num. COND(i < n, b(i), c(1 + (i - n))))",
	},
		func(
			a *Argument,
			n, m *Expr[Nat],
			b, c *Arrow[Nat, Prod[Nat, Nat]],
			injectiveB, injectiveC, apart Fact,
		) {
			separates := a.Have(
				"the joined walk takes equal values only at equal indices",
				Statement{
					Binders: "∀i j:num.",
					Hypotheses: []string{
						"i < n + m",
						"j < n + m",
						"COND(i < n, b(i), c(1 + (i - n))) = COND(j < n, b(j), c(1 + (j - n)))",
					},
					Conclusion: "i = j",
				},
				Derive(func(sub *Argument) {
					sub.FixAs[Nat]("i")
					sub.FixAs[Nat]("j")
					equal := sub.Assume()
					sub.Cases(sub.TermAs[Bool]("i < n"))
					sub.When(
						"i indexes b",
						func(e *Argument, iOnB Fact) {
							e.Cases(e.TermAs[Bool]("j < n"))
							e.When(
								"both indices fall in b, which is injective",
								func(f *Argument, jOnB Fact) {
									sameValue := f.Have(
										"b takes one value at i and j",
										"b(i) = b(j)",
										By(iOnB, jOnB, equal))
									iBelow := f.Have(
										"i is below suc(n)",
										"i < suc(n)",
										ByArith(iOnB, equal))
									jBelow := f.Have(
										"j is below suc(n)",
										"j < suc(n)",
										ByArith(jOnB, equal))
									f.Show(
										"so i = j",
										By(
											iBelow,
											jBelow,
											sameValue,
											injectiveB,
											functions.InjectiveOnDef.At(f.TermAs[Set[Nat]]("{i:num | i < suc(n)}"), b)))
								})
							e.Otherwise(
								"i falls in b and j in c, whose boundaries are disjoint",
								func(f *Argument, jOnC Fact) {
									sameValue := f.Have(
										"b at i meets c at 1 + (j - n)",
										"b(i) = c(1 + (j - n))",
										By(jOnC, iOnB, equal))
									iBelow := f.Have(
										"i is below suc(n)",
										"i < suc(n)",
										ByArith(iOnB, equal))
									jBelow := f.Have(
										"1 + (j - n) is below 1 + m",
										"1 + (j - n) < 1 + m",
										ByArith(jOnC, equal))
									onB := f.Have(
										"b(i) lies on the boundary of b",
										"b(i) ∈ port_boundary(suc(n), b)",
										BySets(iBelow, At(port_map.PortBoundaryDef, f.TermAs[Nat]("suc(n)"), b), set_image.ImageI))
									onC := f.Have(
										"c(1 + (j - n)) lies on the boundary of c",
										"c(1 + (j - n)) ∈ port_boundary(1 + m, c)",
										BySets(jBelow, At(port_map.PortBoundaryDef, f.TermAs[Nat]("1 + m"), c), set_image.ImageI))
									f.Show(
										"one dart on both boundaries is impossible",
										BySets(onB, onC, sameValue, apart))
								})
						})
					sub.Otherwise(
						"i indexes the tail of c",
						func(e *Argument, iOnC Fact) {
							e.Cases(e.TermAs[Bool]("j < n"))
							e.When(
								"i falls in c and j in b, whose boundaries are disjoint",
								func(f *Argument, jOnB Fact) {
									sameValue := f.Have(
										"c at 1 + (i - n) meets b at j",
										"c(1 + (i - n)) = b(j)",
										By(iOnC, jOnB, equal))
									iBelow := f.Have(
										"1 + (i - n) is below 1 + m",
										"1 + (i - n) < 1 + m",
										ByArith(iOnC, equal))
									jBelow := f.Have(
										"j is below suc(n)",
										"j < suc(n)",
										ByArith(jOnB, equal))
									onC := f.Have(
										"c(1 + (i - n)) lies on the boundary of c",
										"c(1 + (i - n)) ∈ port_boundary(1 + m, c)",
										BySets(iBelow, At(port_map.PortBoundaryDef, f.TermAs[Nat]("1 + m"), c), set_image.ImageI))
									onB := f.Have(
										"b(j) lies on the boundary of b",
										"b(j) ∈ port_boundary(suc(n), b)",
										BySets(jBelow, At(port_map.PortBoundaryDef, f.TermAs[Nat]("suc(n)"), b), set_image.ImageI))
									f.Show(
										"one dart on both boundaries is impossible",
										BySets(onC, onB, sameValue, apart))
								})
							e.Otherwise(
								"both indices fall in c, which is injective",
								func(f *Argument, jOnC Fact) {
									sameValue := f.Have(
										"c takes one value at 1 + (i - n) and 1 + (j - n)",
										"c(1 + (i - n)) = c(1 + (j - n))",
										By(iOnC, jOnC, equal))
									iBelow := f.Have(
										"1 + (i - n) is below 1 + m",
										"1 + (i - n) < 1 + m",
										ByArith(iOnC, equal))
									jBelow := f.Have(
										"1 + (j - n) is below 1 + m",
										"1 + (j - n) < 1 + m",
										ByArith(jOnC, equal))
									sameIndex := f.Have(
										"c is injective, so the shifted indices agree",
										"1 + (i - n) = 1 + (j - n)",
										By(
											iBelow,
											jBelow,
											sameValue,
											injectiveC,
											functions.InjectiveOnDef.At(f.TermAs[Set[Nat]]("{i:num | i < 1 + m}"), c)))
									f.Show(
										"so i = j",
										ByArith(iOnC, jOnC, sameIndex))
								})
						})
				}))
			a.Show(
				"so the joined walk is injective",
				By(separates, functions.InjectiveOnDef))
		})

	// The sewn map acts as σ on the darts of V, as τ on those of W, and swaps
	// the two sewn darts.
	sewnPairing := ctx.Lemma(Statement{
		Binders: "∀V W:set(num). ∀σ τ:(prod(num, num) → prod(num, num)). ∀p q:prod(num, num).",
		Hypotheses: []string{
			"V ∩ W = ∅",
			"p ∈ port_darts(V)",
			"q ∈ port_darts(W)",
		},
		Conclusion: "(∀d:prod(num, num). " +
			"    d ∈ port_darts(V) ∧ d ≠ p ⇒ " +
			"    COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d)))) = σ(d)) ∧ " +
			"(∀d:prod(num, num). " +
			"    d ∈ port_darts(W) ∧ d ≠ q ⇒ " +
			"    COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d)))) = τ(d)) ∧ " +
			"COND(p = p, q, COND(p = q, p, COND(fst(p) ∈ V, σ(p), τ(p)))) = q ∧ " +
			"COND(q = p, q, COND(q = q, p, COND(fst(q) ∈ V, σ(q), τ(q)))) = p",
	},
		func(
			a *Argument,
			V, W *Expr[Set[Nat]],
			σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p, q *Expr[Prod[Nat, Nat]],
			disjoint, pDart, qDart Fact,
		) {
			ends := a.Have(
				"p sits at a vertex of V and q at a vertex of W, so p ≠ q",
				"fst(p) ∈ V ∧ fst(q) ∈ W ∧ p ≠ q",
				BySets(
					disjoint,
					pDart,
					qDart,
					At(port_map.PortDartMember, V, p),
					At(port_map.PortDartMember, W, q)))
			a.Show(
				"the sewn map acts on each part as its own map and swaps p and q",
				SplitConjAll(
					Case(
						"on a dart of V other than p the sewn map acts as σ",
						Derive(func(sub *Argument) {
							d := sub.FixAs[Prod[Nat, Nat]]("d")
							onV := sub.Assume()
							side := sub.Have(
								"d sits at a vertex of V and is not q",
								"fst(d) ∈ V ∧ d ≠ q",
								BySets(onV, At(port_map.PortDartMember, V, d), disjoint, ends))
							sub.Show(
								"so the sewn map reads σ at d",
								By(side, onV))
						})),
					Case(
						"on a dart of W other than q the sewn map acts as τ",
						Derive(func(sub *Argument) {
							d := sub.FixAs[Prod[Nat, Nat]]("d")
							onW := sub.Assume()
							side := sub.Have(
								"d sits at a vertex of W, not of V, and is not p",
								"fst(d) ∉ V ∧ d ≠ p",
								BySets(onW, At(port_map.PortDartMember, W, d), disjoint, ends))
							sub.Show(
								"so the sewn map reads τ at d",
								By(side, onW))
						})),
					Case(
						"the sewn map sends p to q",
						TrivialNormalized()),
					Case(
						"the sewn map sends q to p, which differs from q",
						By(ends))))
		})

	// For two flows of the sewn map on the joined boundary, the total is the
	// area along the joined walk.
	sewnAreaIdentity := ctx.Lemma(Statement{
		Binders: "∀V W:set(num). " +
			"∀Γ σ τ:(prod(num, num) → prod(num, num)). " +
			"∀n m:num. " +
			"∀b c:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_disk(V, σ, suc(n), b)",
			"injective_on({i:num | i < suc(n)}, b)",
			"port_boundary(suc(n), b) ⊆ port_open(V, σ)",
			"port_map_on(W, τ)",
			"port_disk(W, τ, 1 + m, c)",
			"injective_on({i:num | i < 1 + m}, c)",
			"port_boundary(1 + m, c) ⊆ port_open(W, τ)",
			"V ∩ W = ∅",
			"∀d:prod(num, num). d ∈ port_darts(V) ∧ d ≠ b(n) ⇒ Γ(d) = σ(d)",
			"∀d:prod(num, num). d ∈ port_darts(W) ∧ d ≠ c(0) ⇒ Γ(d) = τ(d)",
			"Γ(b(n)) = c(0)",
			"port_boundary(n + m, λi:num. COND(i < n, b(i), c(1 + (i - n)))) = " +
				"port_boundary(suc(n), b) ∪ port_boundary(1 + m, c) ∖ {b(n), c(0)}",
		},
		Conclusion: "port_disk(V ∪ W, Γ, n + m, λi:num. COND(i < n, b(i), c(1 + (i - n))))",
	},
		func(
			a *Argument,
			V, W *Expr[Set[Nat]],
			Γ, σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			n, m *Expr[Nat],
			b, c *Arrow[Nat, Prod[Nat, Nat]],
			mapV, diskV, injectiveB, openB, mapW, diskW, injectiveC, openC, disjoint, agreeV, agreeW, sewnEnds, joinedBoundary Fact,
		) {
			diskIdentityV := a.Unfolded(diskV, port_map.PortDiskDef)
			diskIdentityW := a.Unfolded(diskW, port_map.PortDiskDef)
			joinedArea := a.Have(
				"for two flows on the joined boundary, the sewn total is the area along the joined walk",
				Statement{
					Binders: "∀x y:(prod(num, num) → real).",
					Hypotheses: []string{
						"port_flow(V ∪ W, Γ, port_boundary(n + m, λi:num. COND(i < n, b(i), c(1 + (i - n)))), x)",
						"port_flow(V ∪ W, Γ, port_boundary(n + m, λi:num. COND(i < n, b(i), c(1 + (i - n)))), y)",
					},
					Conclusion: "port_total(V ∪ W, x, y) = " +
						"port_area(n + m, " +
						"    λi:num. x(COND(i < n, b(i), c(1 + (i - n)))), " +
						"    λi:num. y(COND(i < n, b(i), c(1 + (i - n)))))",
				},
				Derive(func(sub *Argument) {
					x := sub.FixAs[Fun[Prod[Nat, Nat], Real]]("x")
					y := sub.FixAs[Fun[Prod[Nat, Nat], Real]]("y")
					joinedFlows := sub.Assume()
					boundaryB := sub.Have(
						"the boundary of b consists of darts of V",
						"port_boundary(suc(n), b) ⊆ port_darts(V)",
						BySets(openB, At(port_map.PortOpenDef, V, σ)))
					boundaryC := sub.Have(
						"the boundary of c consists of darts of W",
						"port_boundary(1 + m, c) ⊆ port_darts(W)",
						BySets(openC, At(port_map.PortOpenDef, W, τ)))
					nBelow := sub.Have(
						"n is below suc(n)",
						"n < suc(n)",
						ByArith())
					lastB := sub.Have(
						"b ends at b(n)",
						"b(n) ∈ port_boundary(suc(n), b)",
						BySets(nBelow, At(port_map.PortBoundaryDef, sub.TermAs[Nat]("suc(n)"), b), set_image.ImageI))
					zeroBelow := sub.Have(
						"0 is below 1 + m",
						"0 < 1 + m",
						ByArith())
					firstC := sub.Have(
						"c starts at c(0)",
						"c(0) ∈ port_boundary(1 + m, c)",
						BySets(zeroBelow, At(port_map.PortBoundaryDef, sub.TermAs[Nat]("1 + m"), c), set_image.ImageI))
					openings := sub.TermAs[Set[Prod[Nat, Nat]]](
						"port_boundary(suc(n), b) ∪ port_boundary(1 + m, c) ∖ {b(n), c(0)}")
					sewnFlowX := sub.Have(
						"x is a flow of the sewn map off the two boundaries without the sewn pair",
						"port_flow(V ∪ W, Γ, port_boundary(suc(n), b) ∪ port_boundary(1 + m, c) ∖ {b(n), c(0)}, x)",
						By(joinedBoundary, joinedFlows))
					sewnFlowY := sub.Have(
						"y is a flow of the sewn map off the two boundaries without the sewn pair",
						"port_flow(V ∪ W, Γ, port_boundary(suc(n), b) ∪ port_boundary(1 + m, c) ∖ {b(n), c(0)}, y)",
						By(joinedBoundary, joinedFlows))
					partsX := sub.Have(
						"so x is a flow of each disk on its own boundary",
						"port_flow(V, σ, port_boundary(suc(n), b), x) ∧ port_flow(W, τ, port_boundary(1 + m, c), x)",
						By(
							disjoint,
							agreeV,
							agreeW,
							boundaryB,
							boundaryC,
							lastB,
							firstC,
							sewnFlowX,
							At(
								PortFlowSewnRestrict,
								V,
								W,
								Γ,
								σ,
								τ,
								sub.TermAs[Set[Prod[Nat, Nat]]]("port_boundary(suc(n), b)"),
								sub.TermAs[Set[Prod[Nat, Nat]]]("port_boundary(1 + m, c)"),
								sub.TermAs[Prod[Nat, Nat]]("b(n)"),
								sub.TermAs[Prod[Nat, Nat]]("c(0)"),
								x)))
					partsY := sub.Have(
						"so y is a flow of each disk on its own boundary",
						"port_flow(V, σ, port_boundary(suc(n), b), y) ∧ port_flow(W, τ, port_boundary(1 + m, c), y)",
						By(
							disjoint,
							agreeV,
							agreeW,
							boundaryB,
							boundaryC,
							lastB,
							firstC,
							sewnFlowY,
							At(
								PortFlowSewnRestrict,
								V,
								W,
								Γ,
								σ,
								τ,
								sub.TermAs[Set[Prod[Nat, Nat]]]("port_boundary(suc(n), b)"),
								sub.TermAs[Set[Prod[Nat, Nat]]]("port_boundary(1 + m, c)"),
								sub.TermAs[Prod[Nat, Nat]]("b(n)"),
								sub.TermAs[Prod[Nat, Nat]]("c(0)"),
								y)))
					totalV := sub.Have(
						"on V the total is the area along b",
						"port_total(V, x, y) = port_area(suc(n), λi:num. x(b(i)), λi:num. y(b(i)))",
						By(diskIdentityV.At(x, y), partsX, partsY))
					totalW := sub.Have(
						"on W the total is the area along c",
						"port_total(W, x, y) = port_area(1 + m, λi:num. x(c(i)), λi:num. y(c(i)))",
						By(diskIdentityW.At(x, y), partsX, partsY))
					finite := sub.Have(
						"V and W are finite",
						"finite(V) ∧ finite(W)",
						By(mapV, mapW, port_map.PortMapOnDef))
					apartVW := sub.Have(
						"V and W are disjoint",
						"disjoint(V, W)",
						BySets(disjoint))
					totalUnion := sub.Have(
						"the total over V ∪ W adds the totals over V and W",
						"port_total(V ∪ W, x, y) = port_total(V, x, y) + port_total(W, x, y)",
						By(
							Normalized,
							finite,
							apartVW,
							port_map.PortTotalDef,
							At(
								real_sum.Union.Inst[Nat](),
								V,
								W,
								sub.TermAs[Fun[Nat, Real]]("λv:num. port_area(4, λi:num. x((v, i)), λi:num. y((v, i)))"))))
					sewnDart := sub.Have(
						"b(n) is a dart of V ∪ W",
						"b(n) ∈ port_darts(V ∪ W)",
						BySets(
							lastB,
							boundaryB,
							At(port_map.PortDartMember, V, sub.TermAs[Prod[Nat, Nat]]("b(n)")),
							At(port_map.PortDartMember, sub.TermAs[Set[Nat]]("V ∪ W"), sub.TermAs[Prod[Nat, Nat]]("b(n)"))))
					notOpening := sub.Have(
						"b(n) is no opening of the sewn flows",
						"b(n) ∉ port_boundary(suc(n), b) ∪ port_boundary(1 + m, c) ∖ {b(n), c(0)}",
						BySets())
					cancelX := sub.Have(
						"x cancels across the sewn pair",
						"x(b(n)) = -x(c(0))",
						By(
							sewnEnds,
							sewnFlowX,
							sewnDart,
							notOpening,
							At(port_map.PortFlowDef, sub.TermAs[Set[Nat]]("V ∪ W"), Γ, openings, x)))
					cancelY := sub.Have(
						"y cancels across the sewn pair",
						"y(b(n)) = -y(c(0))",
						By(
							sewnEnds,
							sewnFlowY,
							sewnDart,
							notOpening,
							At(port_map.PortFlowDef, sub.TermAs[Set[Nat]]("V ∪ W"), Γ, openings, y)))
					closedXB := sub.Have(
						"the values of x along b sum to zero",
						"Σ_{i<suc(n)} x(b(i)) = &0",
						By(
							mapV,
							injectiveB,
							openB,
							partsX,
							At(port_map.PortFlowTerminalSum, V, σ, sub.TermAs[Nat]("suc(n)"), b, x)))
					closedXC := sub.Have(
						"the values of x along c sum to zero",
						"Σ_{i<1 + m} x(c(i)) = &0",
						By(
							mapW,
							injectiveC,
							openC,
							partsX,
							At(port_map.PortFlowTerminalSum, W, τ, sub.TermAs[Nat]("1 + m"), c, x)))
					closedYB := sub.Have(
						"the values of y along b sum to zero",
						"Σ_{i<suc(n)} y(b(i)) = &0",
						By(
							mapV,
							injectiveB,
							openB,
							partsY,
							At(port_map.PortFlowTerminalSum, V, σ, sub.TermAs[Nat]("suc(n)"), b, y)))
					closedYC := sub.Have(
						"the values of y along c sum to zero",
						"Σ_{i<1 + m} y(c(i)) = &0",
						By(
							mapW,
							injectiveC,
							openC,
							partsY,
							At(port_map.PortFlowTerminalSum, W, τ, sub.TermAs[Nat]("1 + m"), c, y)))
					headX := sub.Have(
						"below n the joined walk reads b",
						"∀i:num. i < n ⇒ x(b(i)) = x(COND(i < n, b(i), c(1 + (i - n))))",
						Derive(func(inner *Argument) {
							inner.FixAs[Nat]("i")
							early := inner.Assume()
							inner.Show(
								"the condition holds",
								By(early))
						}))
					tailX := sub.Have(
						"from n on the joined walk reads the tail of c",
						"∀i:num. i < m ⇒ x(c(1 + i)) = x(COND(n + i < n, b(n + i), c(1 + (n + i - n))))",
						Derive(func(inner *Argument) {
							inner.FixAs[Nat]("i")
							inner.Assume()
							shifted := inner.Have(
								"n + i is not below n and returns to i",
								"¬(n + i < n) ∧ n + i - n = i",
								ByArith())
							inner.Show(
								"so the condition fails and the tail is read",
								By(Normalized, shifted))
						}))
					headY := sub.Have(
						"below n the joined walk reads b",
						"∀i:num. i < n ⇒ y(b(i)) = y(COND(i < n, b(i), c(1 + (i - n))))",
						Derive(func(inner *Argument) {
							inner.FixAs[Nat]("i")
							early := inner.Assume()
							inner.Show(
								"the condition holds",
								By(early))
						}))
					tailY := sub.Have(
						"from n on the joined walk reads the tail of c",
						"∀i:num. i < m ⇒ y(c(1 + i)) = y(COND(n + i < n, b(n + i), c(1 + (n + i - n))))",
						Derive(func(inner *Argument) {
							inner.FixAs[Nat]("i")
							inner.Assume()
							shifted := inner.Have(
								"n + i is not below n and returns to i",
								"¬(n + i < n) ∧ n + i - n = i",
								ByArith())
							inner.Show(
								"so the condition fails and the tail is read",
								By(Normalized, shifted))
						}))
					lastTermX := sub.Have(
						"the sum of x along b peels off its last term",
						"Σ_{i<suc(n)} x(b(i)) = Σ_{i<n} x(b(i)) + x(b(n))",
						By(At(real_sum.BelowClauses, sub.TermAs[Fun[Nat, Real]]("λi:num. x(b(i))"))))
					prefixX := sub.Have(
						"so x along b before n sums to minus x(b(n))",
						"Σ_{i<n} x(b(i)) = -x(b(n))",
						ByArith(closedXB, lastTermX))
					commuted := sub.Have(
						"m + 1 is 1 + m",
						"m + 1 = 1 + m",
						ByArith())
					firstTermX := sub.Have(
						"the sum of x along c peels off its first term",
						"Σ_{i<1 + m} x(c(i)) = x(c(0)) + Σ_{i<m} x(c(1 + i))",
						By(
							commuted,
							At(real_sum.SumBelowPeelFirst, m, sub.TermAs[Fun[Nat, Real]]("λi:num. x(c(i))")),
							nat_arith.AddSym))
					suffixX := sub.Have(
						"so x along the tail of c sums to minus x(c(0))",
						"Σ_{i<m} x(c(1 + i)) = -x(c(0))",
						ByArith(closedXC, firstTermX))
					lastTermY := sub.Have(
						"the sum of y along b peels off its last term",
						"Σ_{i<suc(n)} y(b(i)) = Σ_{i<n} y(b(i)) + y(b(n))",
						By(At(real_sum.BelowClauses, sub.TermAs[Fun[Nat, Real]]("λi:num. y(b(i))"))))
					prefixY := sub.Have(
						"so y along b before n sums to minus y(b(n))",
						"Σ_{i<n} y(b(i)) = -y(b(n))",
						ByArith(closedYB, lastTermY))
					firstTermY := sub.Have(
						"the sum of y along c peels off its first term",
						"Σ_{i<1 + m} y(c(i)) = y(c(0)) + Σ_{i<m} y(c(1 + i))",
						By(
							commuted,
							At(real_sum.SumBelowPeelFirst, m, sub.TermAs[Fun[Nat, Real]]("λi:num. y(c(i))")),
							nat_arith.AddSym))
					suffixY := sub.Have(
						"so y along the tail of c sums to minus y(c(0))",
						"Σ_{i<m} y(c(1 + i)) = -y(c(0))",
						ByArith(closedYC, firstTermY))
					joinedPrefixX := sub.Have(
						"x along the joined walk before n sums as along b",
						"Σ_{i<n} x(COND(i < n, b(i), c(1 + (i - n)))) = -x(b(n))",
						By(
							prefixX,
							headX,
							At(
								real_sum.Congruence.Inst[Nat](),
								sub.TermAs[Set[Nat]]("{i:num | i < n}"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. x(b(i))"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. x(COND(i < n, b(i), c(1 + (i - n))))"))))
					joinedSuffixX := sub.Have(
						"x along the joined walk from n sums as along the tail of c",
						"Σ_{i<m} x(COND(n + i < n, b(n + i), c(1 + (n + i - n)))) = -x(c(0))",
						By(
							suffixX,
							tailX,
							At(
								real_sum.Congruence.Inst[Nat](),
								sub.TermAs[Set[Nat]]("{i:num | i < m}"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. x(c(1 + i))"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. x(COND(n + i < n, b(n + i), c(1 + (n + i - n))))"))))
					joinedPrefixY := sub.Have(
						"y along the joined walk before n sums as along b",
						"Σ_{i<n} y(COND(i < n, b(i), c(1 + (i - n)))) = -y(b(n))",
						By(
							prefixY,
							headY,
							At(
								real_sum.Congruence.Inst[Nat](),
								sub.TermAs[Set[Nat]]("{i:num | i < n}"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. y(b(i))"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. y(COND(i < n, b(i), c(1 + (i - n))))"))))
					joinedSuffixY := sub.Have(
						"y along the joined walk from n sums as along the tail of c",
						"Σ_{i<m} y(COND(n + i < n, b(n + i), c(1 + (n + i - n)))) = -y(c(0))",
						By(
							suffixY,
							tailY,
							At(
								real_sum.Congruence.Inst[Nat](),
								sub.TermAs[Set[Nat]]("{i:num | i < m}"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. y(c(1 + i))"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. y(COND(n + i < n, b(n + i), c(1 + (n + i - n))))"))))
					sewnArea := sub.Have(
						"the area along the joined walk adds the areas along b and c",
						"port_area(n + m, "+
							"    λi:num. x(COND(i < n, b(i), c(1 + (i - n)))), "+
							"    λi:num. y(COND(i < n, b(i), c(1 + (i - n))))) = "+
							"port_area(suc(n), λi:num. x(b(i)), λi:num. y(b(i))) + "+
							"port_area(1 + m, λi:num. x(c(i)), λi:num. y(c(i)))",
						By(
							headX,
							tailX,
							joinedPrefixX,
							joinedSuffixX,
							cancelX,
							headY,
							tailY,
							joinedPrefixY,
							joinedSuffixY,
							cancelY,
							At(
								PortAreaSewing,
								n,
								m,
								sub.TermAs[Fun[Nat, Real]]("λi:num. x(COND(i < n, b(i), c(1 + (i - n))))"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. y(COND(i < n, b(i), c(1 + (i - n))))"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. x(b(i))"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. y(b(i))"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. x(c(i))"),
								sub.TermAs[Fun[Nat, Real]]("λi:num. y(c(i))"))))
					sub.Show(
						"the total splits over the two disks as the area splits over the two walks",
						By(sewnArea, totalV, totalW, totalUnion))
				}))
			a.Show(
				"so the sewn map bounds a disk along the joined walk",
				By(
					joinedArea,
					At(
						port_map.PortDiskDef,
						a.TermAs[Set[Nat]]("V ∪ W"),
						Γ,
						a.TermAs[Nat]("n + m"),
						a.TermAs[Fun[Nat, Prod[Nat, Nat]]]("λi:num. COND(i < n, b(i), c(1 + (i - n)))"))))
		})

	return ctx.Theorem(headline, func(
		a *Argument,
		V, W *Expr[Set[Nat]],
		σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		n, m *Expr[Nat],
		b, c *Arrow[Nat, Prod[Nat, Nat]],
		mapV, diskV, injectiveB, openB, mapW, diskW, injectiveC, openC, disjoint Fact,
	) {
		sewn := a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«sewn map»")
		lastDart := a.TermAs[Prod[Nat, Nat]]("b(n)")
		firstDart := a.TermAs[Prod[Nat, Nat]]("c(0)")
		joinedTails := a.Have(
			"the joined walk visits the darts of b before n and those of c from 1 on",
			"port_boundary(n + m, «joined walk») = port_boundary(n, b) ∪ port_boundary(m, λi:num. c(1 + i))",
			By(At(joinedBoundarySet, n, m, b, c)))
		withoutLast := a.Have(
			"dropping the last index of b drops b(n)",
			"port_boundary(n, b) = port_boundary(suc(n), b) ∖ {b(n)}",
			By(injectiveB, At(dropLastBoundaryPort, b, n)))
		withoutFirst := a.Have(
			"dropping the first index of c drops c(0)",
			"port_boundary(m, λi:num. c(1 + i)) = port_boundary(1 + m, c) ∖ {c(0)}",
			By(injectiveC, At(dropFirstBoundaryPort, c, m)))
		boundaryB := a.Have(
			"the boundary of b consists of darts of V",
			"port_boundary(suc(n), b) ⊆ port_darts(V)",
			BySets(openB, At(port_map.PortOpenDef, V, σ)))
		nBelow := a.Have(
			"n is below suc(n)",
			"n < suc(n)",
			ByArith())
		lastB := a.Have(
			"b ends at b(n)",
			"b(n) ∈ port_boundary(suc(n), b)",
			BySets(nBelow, At(port_map.PortBoundaryDef, a.TermAs[Nat]("suc(n)"), b), set_image.ImageI))
		lastOpen := a.Have(
			"b(n) is an open dart of V",
			"b(n) ∈ port_open(V, σ) ∧ b(n) ∈ port_darts(V)",
			BySets(openB, lastB, boundaryB))
		boundaryC := a.Have(
			"the boundary of c consists of darts of W",
			"port_boundary(1 + m, c) ⊆ port_darts(W)",
			BySets(openC, At(port_map.PortOpenDef, W, τ)))
		zeroBelow := a.Have(
			"0 is below 1 + m",
			"0 < 1 + m",
			ByArith())
		firstC := a.Have(
			"c starts at c(0)",
			"c(0) ∈ port_boundary(1 + m, c)",
			BySets(zeroBelow, At(port_map.PortBoundaryDef, a.TermAs[Nat]("1 + m"), c), set_image.ImageI))
		firstOpen := a.Have(
			"c(0) is an open dart of W",
			"c(0) ∈ port_open(W, τ) ∧ c(0) ∈ port_darts(W)",
			BySets(openC, firstC, boundaryC))
		apart := a.Have(
			"the boundaries of b and c are disjoint, lying over the disjoint V and W",
			"disjoint(port_boundary(suc(n), b), port_boundary(1 + m, c))",
			Derive(func(sub *Argument) {
				outside := sub.Have(
					"a dart on the boundary of b is not on that of c",
					"∀d:prod(num, num). d ∈ port_boundary(suc(n), b) ⇒ d ∉ port_boundary(1 + m, c)",
					Derive(func(inner *Argument) {
						d := inner.FixAs[Prod[Nat, Nat]]("d")
						onB := inner.Assume()
						inner.Show(
							"its vertex lies in V, which W does not meet",
							BySets(
								boundaryB,
								boundaryC,
								onB,
								At(port_map.PortDartMember, V, d),
								At(port_map.PortDartMember, W, d),
								disjoint))
					}))
				sub.Show(
					"so the two boundaries share no dart",
					BySets(outside))
			}))
		sewnBoundary := a.Have(
			"the joined walk visits both boundaries but the sewn pair",
			"port_boundary(n + m, «joined walk») = "+
				"port_boundary(suc(n), b) ∪ port_boundary(1 + m, c) ∖ {b(n), c(0)}",
			BySets(joinedTails, withoutLast, withoutFirst, apart, lastB, firstC, set_basic.DisjointDef))
		pairing := a.Have(
			"the sewn map acts as σ on V and as τ on W off the sewn pair, and swaps b(n) and c(0)",
			"(∀d:prod(num, num). "+
				"    d ∈ port_darts(V) ∧ d ≠ b(n) ⇒ "+
				"    COND(d = b(n), c(0), COND(d = c(0), b(n), COND(fst(d) ∈ V, σ(d), τ(d)))) = σ(d)) ∧ "+
				"(∀d:prod(num, num). "+
				"    d ∈ port_darts(W) ∧ d ≠ c(0) ⇒ "+
				"    COND(d = b(n), c(0), COND(d = c(0), b(n), COND(fst(d) ∈ V, σ(d), τ(d)))) = τ(d)) ∧ "+
				"COND(b(n) = b(n), c(0), COND(b(n) = c(0), b(n), COND(fst(b(n)) ∈ V, σ(b(n)), τ(b(n))))) = "+
				"c(0) ∧ "+
				"COND(c(0) = b(n), c(0), COND(c(0) = c(0), b(n), COND(fst(c(0)) ∈ V, σ(c(0)), τ(c(0))))) = b(n)",
			By(disjoint, lastOpen, firstOpen, At(sewnPairing, V, W, σ, τ, lastDart, firstDart)))
		a.Show(
			"the sewn map is a port map, and the joined walk "+
				"an injective boundary of open darts bounding a disk",
			SplitConjAll(
				Case(
					"joining two port maps at an open dart of each gives a port map",
					By(mapV, mapW, disjoint, lastOpen, firstOpen, At(PortMapJoin, V, W, σ, τ, lastDart, firstDart))),
				Case(
					"the joined walk is injective",
					By(injectiveB, injectiveC, apart, At(joinedBoundaryInjective, n, m, b, c))),
				Case(
					"the joined walk visits only open darts of the sewn map",
					Derive(func(sub *Argument) {
						stillOpen := sub.Have(
							"each dart of the joined walk is a dart of the union fixed by the sewn map",
							Statement{
								Binders: "∀d:prod(num, num).",
								Hypotheses: []string{
									"d ∈ port_boundary(n + m, «joined walk»)",
								},
								Conclusion: "d ∈ port_darts(V ∪ W) ∧ " +
									"COND(d = b(n), c(0), COND(d = c(0), b(n), COND(fst(d) ∈ V, σ(d), τ(d)))) = d",
							},
							Derive(func(inner *Argument) {
								d := inner.FixAs[Prod[Nat, Nat]]("d")
								onJoined := inner.Assume()
								located := inner.Have(
									"d lies on the boundary of b or of c and is neither sewn dart",
									"(d ∈ port_boundary(suc(n), b) ∨ d ∈ port_boundary(1 + m, c)) ∧ d ≠ b(n) ∧ d ≠ c(0)",
									BySets(onJoined, sewnBoundary))
								inner.Cases(inner.TermAs[Bool]("d ∈ port_boundary(suc(n), b)"))
								inner.When(
									"a dart on the boundary of b is open in V",
									func(e *Argument, onB Fact) {
										fixed := e.Have(
											"d is a dart of V that σ fixes",
											"d ∈ port_darts(V) ∧ σ(d) = d",
											BySets(openB, onB, At(port_map.PortOpenDef, V, σ)))
										inUnion := e.Have(
											"so d is a dart of the union",
											"d ∈ port_darts(V ∪ W)",
											BySets(
												fixed,
												At(port_map.PortDartMember, V, d),
												At(port_map.PortDartMember, e.TermAs[Set[Nat]]("V ∪ W"), d)))
										e.Show(
											"the sewn map acts as σ at d, which σ fixes",
											By(fixed, inUnion, pairing, located))
									})
								inner.Otherwise(
									"a dart on the boundary of c is open in W",
									func(e *Argument, offB Fact) {
										onC := e.Have(
											"d lies on the boundary of c",
											"d ∈ port_boundary(1 + m, c)",
											By(offB, located))
										fixed := e.Have(
											"d is a dart of W that τ fixes",
											"d ∈ port_darts(W) ∧ τ(d) = d",
											BySets(openC, onC, At(port_map.PortOpenDef, W, τ)))
										inUnion := e.Have(
											"so d is a dart of the union",
											"d ∈ port_darts(V ∪ W)",
											BySets(
												fixed,
												At(port_map.PortDartMember, W, d),
												At(port_map.PortDartMember, e.TermAs[Set[Nat]]("V ∪ W"), d)))
										e.Show(
											"the sewn map acts as τ at d, which τ fixes",
											By(fixed, inUnion, pairing, located))
									})
							}))
						sub.Show(
							"an open dart is a dart the map fixes",
							BySets(stillOpen, At(port_map.PortOpenDef, sub.TermAs[Set[Nat]]("V ∪ W"), sewn)))
					})),
				Case(
					"the sewn map bounds a disk along the joined walk",
					By(
						mapV,
						diskV,
						injectiveB,
						openB,
						mapW,
						diskW,
						injectiveC,
						openC,
						disjoint,
						pairing,
						sewnBoundary,
						At(sewnAreaIdentity, V, W, sewn, σ, τ, n, m, b, c)))))
	})
}

// PortDiskSplice — a disk sewn into another at the boundary index a of the
// first and the first boundary dart of the second is a disk whose boundary walk
// runs along the first boundary up to a, then along the second, then along the
// rest of the first: rotate the first boundary to end at index a, sew as in
// PortDiskSewing, and rotate the joined walk back, which then agrees with the
// spliced walk index by index.
var PortDiskSplice = portDiskSpliceThm{family.Add(registry.ProofEntry{
	Name: "PortDiskSplice",
	Key:  "prop_6795f3f5c53ac381",
	Build: family.Sections(Statement{
		Binders: "∀V W:set(num). " +
			"∀σ τ:(prod(num, num) → prod(num, num)). " +
			"∀a b m:num. " +
			"∀p q:(num → prod(num, num)).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_disk(V, σ, a + 1 + b, p)",
			"injective_on({i:num | i < a + 1 + b}, p)",
			"port_boundary(a + 1 + b, p) ⊆ port_open(V, σ)",
			"port_map_on(W, τ)",
			"port_disk(W, τ, 1 + m, q)",
			"injective_on({i:num | i < 1 + m}, q)",
			"port_boundary(1 + m, q) ⊆ port_open(W, τ)",
			"V ∩ W = ∅",
		},
		Conclusion: "port_map_on(V ∪ W, «sewn map») ∧ " +
			"port_disk(V ∪ W, «sewn map», a + m + b, «spliced walk») ∧ " +
			"injective_on({i:num | i < a + m + b}, «spliced walk») ∧ " +
			"port_boundary(a + m + b, «spliced walk») ⊆ port_open(V ∪ W, «sewn map»)",
		Abbrev: Abbrev{
			{Name: "sewn map", Text: "λd:prod(num, num). " +
				"    COND(d = p(a), q(0), COND(d = q(0), p(a), COND(fst(d) ∈ V, σ(d), τ(d))))"},
			{Name: "spliced walk", Text: "λi:num. " +
				"    COND(i < a, p(i), COND(i < a + m, q(1 + (i - a)), p(1 + (i - m))))"},
			{Name: "rotated walk", Text: "λi:num. p(COND(i < b, a + 1 + i, i - b))"},
			{Name: "joined walk", Text: "λi:num. " +
				"    COND(i < b + a, p(COND(i < b, a + 1 + i, i - b)), q(1 + (i - (b + a))))"},
			{Name: "turned walk", Text: "λi:num. " +
				"    COND(COND(i < a + m, b + i, i - (a + m)) < b + a, " +
				"        p(COND(COND(i < a + m, b + i, i - (a + m)) < b, " +
				"                a + 1 + COND(i < a + m, b + i, i - (a + m)), " +
				"                COND(i < a + m, b + i, i - (a + m)) - b)), " +
				"        q(1 + (COND(i < a + m, b + i, i - (a + m)) - (b + a))))"},
		},
	}, portDiskSpliceSections),
})}

func portDiskSpliceSections(ctx *Script, headline string) *GoalStackNode {
	// Turning the joined walk back by b places reads, at an index i below
	// a + m + b, the first boundary at i before a, the second at 1 + (i - a)
	// up to a + m, and the first again at 1 + (i - m) after.
	turnedIndices := ctx.Lemma(Statement{
		Binders: "∀a b m i:num.",
		Hypotheses: []string{
			"i < a + m + b",
		},
		Conclusion: "(i < a ⇒ " +
			"    COND(i < a + m, b + i, i - (a + m)) < b + a ∧ " +
			"    COND(COND(i < a + m, b + i, i - (a + m)) < b, " +
			"        a + 1 + COND(i < a + m, b + i, i - (a + m)), " +
			"        COND(i < a + m, b + i, i - (a + m)) - b) = " +
			"    i) ∧ " +
			"(a ≤ i ∧ i < a + m ⇒ " +
			"    b + a ≤ COND(i < a + m, b + i, i - (a + m)) ∧ " +
			"    1 + (COND(i < a + m, b + i, i - (a + m)) - (b + a)) = 1 + (i - a)) ∧ " +
			"(a + m ≤ i ⇒ " +
			"    COND(i < a + m, b + i, i - (a + m)) < b + a ∧ " +
			"    COND(COND(i < a + m, b + i, i - (a + m)) < b, " +
			"        a + 1 + COND(i < a + m, b + i, i - (a + m)), " +
			"        COND(i < a + m, b + i, i - (a + m)) - b) = " +
			"    1 + (i - m))",
	},
		func(arg *Argument, a, b, m, i *Expr[Nat], inRange Fact) {
			arg.Show(
				"evaluate the two rotations on each of the three stretches",
				ByArith(inRange))
		})

	return ctx.Theorem(headline, func(
		arg *Argument,
		V, W *Expr[Set[Nat]],
		σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		a, b, m *Expr[Nat],
		p, q *Arrow[Nat, Prod[Nat, Nat]],
		portMapV, diskV, injectiveV, openV, portMapW, diskW, injectiveW, openW, disjoint Fact,
	) {
		union := arg.TermAs[Set[Nat]]("V ∪ W")
		sewnMap := arg.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«sewn map»")
		afterA := arg.TermAs[Nat]("a + 1")
		rotatedWalk := arg.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«rotated walk»")
		joinedWalk := arg.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«joined walk»")
		firstLength := arg.Have(
			"the first boundary has suc(b + a) darts",
			"suc(b + a) = b + (a + 1)",
			ByArith())
		rotated := arg.Have(
			"started after index a, the first boundary is an injective boundary walk of its disk",
			"port_disk(V, σ, suc(b + a), «rotated walk») ∧ "+
				"injective_on({i:num | i < suc(b + a)}, «rotated walk») ∧ "+
				"port_boundary(suc(b + a), «rotated walk») ⊆ port_open(V, σ)",
			By(
				portMapV,
				diskV,
				injectiveV,
				openV,
				firstLength,
				PortBoundaryRotation.At(afterA, b, p),
				PortDiskRotation.At(V, σ, afterA, b, p)))
		lastDart := arg.Have(
			"the rotated walk ends at p(a)",
			"p(COND(b + a < b, a + 1 + (b + a), b + a - b)) = p(a)",
			ByArith())
		sewn := arg.Have(
			"sewing the rotated first disk to the second at p(a) and q(0) gives a disk along the joined walk",
			"port_map_on(V ∪ W, «sewn map») ∧ "+
				"port_disk(V ∪ W, «sewn map», b + a + m, «joined walk») ∧ "+
				"injective_on({i:num | i < b + a + m}, «joined walk») ∧ "+
				"port_boundary(b + a + m, «joined walk») ⊆ port_open(V ∪ W, «sewn map»)",
			By(
				lastDart,
				portMapV,
				rotated,
				portMapW,
				diskW,
				injectiveW,
				openW,
				disjoint,
				PortDiskSewing.At(V, W, σ, τ, arg.TermAs[Nat]("b + a"), m, rotatedWalk, q)))
		regrouped := arg.Have(
			"the joined walk has b + (a + m) darts",
			"b + (a + m) = b + a + m",
			ByArith())
		joinedLength := arg.Have(
			"so its indices are those below b + (a + m)",
			"{i:num | i < b + (a + m)} = {i:num | i < b + a + m}",
			BySets(regrouped, set_basic.Extension))
		regroupedSewn := arg.Have(
			"so the joined walk, of length b + (a + m), bounds the sewn disk",
			"port_map_on(V ∪ W, «sewn map») ∧ "+
				"port_disk(V ∪ W, «sewn map», b + (a + m), «joined walk») ∧ "+
				"injective_on({i:num | i < b + (a + m)}, «joined walk») ∧ "+
				"port_boundary(b + (a + m), «joined walk») ⊆ port_open(V ∪ W, «sewn map»)",
			By(regrouped, sewn, joinedLength))
		restAfter := arg.TermAs[Nat]("a + m")
		turned := arg.Have(
			"started after the rest of the first boundary, the joined "+
				"walk is an injective boundary walk of the sewn disk",
			"port_disk(V ∪ W, «sewn map», a + m + b, «turned walk») ∧ "+
				"injective_on({i:num | i < a + m + b}, «turned walk») ∧ "+
				"port_boundary(a + m + b, «turned walk») ⊆ port_open(V ∪ W, «sewn map»)",
			By(
				regroupedSewn,
				PortBoundaryRotation.At(b, restAfter, joinedWalk),
				PortDiskRotation.At(union, sewnMap, b, restAfter, joinedWalk)))
		agree := arg.Have(
			"below a + m + b the turned walk is the spliced walk",
			Statement{
				Binders: "∀i:num.",
				Hypotheses: []string{
					"i < a + m + b",
				},
				Conclusion: "COND(COND(i < a + m, b + i, i - (a + m)) < b + a, " +
					"    p(COND(COND(i < a + m, b + i, i - (a + m)) < b, " +
					"            a + 1 + COND(i < a + m, b + i, i - (a + m)), " +
					"            COND(i < a + m, b + i, i - (a + m)) - b)), " +
					"    q(1 + (COND(i < a + m, b + i, i - (a + m)) - (b + a)))) = " +
					"COND(i < a, p(i), COND(i < a + m, q(1 + (i - a)), p(1 + (i - m))))",
			},
			Derive(func(sub *Argument) {
				i := sub.FixAs[Nat]("i")
				inRange := sub.Assume()
				stretches := At(turnedIndices, a, b, m, i)
				sub.Cases(sub.TermAs[Bool]("i < a"))
				sub.When(
					"before a both walks read the first boundary at i",
					func(c *Argument, early Fact) {
						c.Show(
							"the rotations return i",
							ByArith(early, inRange, stretches))
					})
				sub.Otherwise(
					"from a on, the second boundary comes first and then the rest of the first",
					func(c *Argument, late Fact) {
						c.Cases(c.TermAs[Bool]("i < a + m"))
						c.When(
							"up to a + m both walks read the second boundary at 1 + (i - a)",
							func(d *Argument, middle Fact) {
								d.Show(
									"the rotations land on the second boundary",
									ByArith(late, middle, inRange, stretches))
							})
						c.Otherwise(
							"after a + m both walks read the first boundary at 1 + (i - m)",
							func(d *Argument, final Fact) {
								d.Show(
									"the rotations land back on the first boundary",
									ByArith(late, final, inRange, stretches))
							})
					})
			}))
		spliced := arg.Have(
			"so the spliced walk shares its boundary, injectivity and disk with the turned walk",
			"port_boundary(a + m + b, «turned walk») = port_boundary(a + m + b, «spliced walk») ∧ "+
				"injective_on({i:num | i < a + m + b}, «spliced walk») ∧ "+
				"port_disk(V ∪ W, «sewn map», a + m + b, «spliced walk»)",
			By(
				agree,
				turned,
				At(
					PortDiskCongruence,
					union,
					sewnMap,
					arg.TermAs[Nat]("a + m + b"),
					arg.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«turned walk»"),
					arg.TermAs[Fun[Nat, Prod[Nat, Nat]]]("«spliced walk»"))))
		arg.Show(
			"the sewn map, with the spliced walk, bounds the sewn disk",
			By(spliced, turned, sewn))
	})
}
