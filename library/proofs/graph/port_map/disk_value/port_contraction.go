package disk_value

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_bounds"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// PortStatesMember — a state on a set of darts D is read coordinatewise: a map
// is a state with values below m exactly when it is below m on D and zero off D.
var PortStatesMember = portStatesMemberThm{family.Add(registry.ProofEntry{
	Name: "PortStatesMember",
	Key:  "prop_5fdb696c53e1746",
	Build: family.Theorem("∀D:set(prod(num, num)). ∀m:num. ∀f:(prod(num, num) → num). "+
		"    f ∈ port_states(D, m) ⇔ "+
		"    (∀d:prod(num, num). d ∈ D ⇒ f(d) < m) ∧ (∀d:prod(num, num). d ∉ D ⇒ f(d) = 0)",
		func(a *Argument, D *Expr[Set[Prod[Nat, Nat]]], m *Expr[Nat], f *Arrow[Prod[Nat, Nat], Nat]) {
			coordinates := a.Have(
				"membership in the indexed functions is read coordinatewise",
				"f ∈ indexed_functions(D, λd:prod(num, num). 0, λd:prod(num, num). {i:num | i < m}) ⇔ "+
					"(∀d:prod(num, num). d ∈ D ⇒ f(d) < m) ∧ (∀d:prod(num, num). d ∉ D ⇒ f(d) = 0)",
				BySets(At(
					indexed_functions.IndexedFunctionsDef.Inst(
						TypeBinder.BindA[Nat](), TypeBinder.BindI[Prod[Nat, Nat]]()),
					D,
					a.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). 0"),
					a.TermAs[Fun2[Prod[Nat, Nat], Nat, Bool]]("λd:prod(num, num). {i:num | i < m}"))))
			a.Show(
				"a state is an indexed function with values below m",
				By(At(port_map.PortStatesDef, D, m), coordinates))
		}),
})}

// PortStatesFinite — a finite set of darts carries finitely many states with
// values below m: they are the assignments of one of m values to each dart.
var PortStatesFinite = portStatesFiniteThm{family.Add(registry.ProofEntry{
	Name: "PortStatesFinite",
	Key:  "prop_c32cfdd6c42aa528",
	Build: family.Theorem(Statement{
		Binders: "∀D:set(prod(num, num)). ∀m:num.",
		Hypotheses: []string{
			"finite(D)",
		},
		Conclusion: "finite(port_states(D, m))",
	},
		func(a *Argument, D *Expr[Set[Prod[Nat, Nat]]], m *Expr[Nat], finite Fact) {
			values := a.Have(
				"the values below m form a finite set",
				"finite({i:num | i < m})",
				By(num_segment.FiniteBelowStrict))
			assignments := a.Have(
				"so do the assignments of such values to the darts of D",
				"finite(indexed_functions(D, λd:prod(num, num). 0, λd:prod(num, num). {i:num | i < m}))",
				By(
					values,
					finite,
					At(
						indexed_functions.IndexedFunctionsFinite.Inst(
							TypeBinder.BindA[Nat](), TypeBinder.BindI[Prod[Nat, Nat]]()),
						D,
						a.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). 0"),
						a.TermAs[Fun2[Prod[Nat, Nat], Nat, Bool]]("λd:prod(num, num). {i:num | i < m}"))))
			a.Show(
				"which are the states",
				By(assignments, At(port_map.PortStatesDef, D, m)))
		}),
})}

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

// PortContractSingleton — the contraction of one vertex under the identity pairing, at labels below
// m, is its table at the labels of its four ports: the contraction of the identity is the product
// of the tables (PortContractIdentity), here over a single vertex.
var PortContractSingleton = portContractSingletonThm{family.Add(registry.ProofEntry{
	Name: "PortContractSingleton",
	Key:  "prop_9502a2203abfe69b",
	Build: family.Theorem(Statement{
		Binders: "∀u m:num. ∀f:(num → (num → num) → int). ∀x:(prod(num, num) → num).",
		Hypotheses: []string{
			"∀d:prod(num, num). d ∈ port_darts({u}) ⇒ x(d) < m",
		},
		Conclusion: "port_contract({u}, λd:prod(num, num). d, m, f, x) = " +
			"f(u, λi:num. COND(i < 4, x((u, i)), 0))",
	},
		func(
			a *Argument,
			u, m *Expr[Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			x *Arrow[Prod[Nat, Nat], Nat],
			below Fact,
		) {
			a.Show(
				"the product of the tables over the single vertex u is its table",
				By(
					below,
					PortContractIdentity.At(a.TermAs[Set[Nat]]("{u}"), m, f, x),
					int_product.IntProductSing.At(
						a.TermAs[Fun[Nat, Int]]("λv:num. f(v, λi:num. COND(i < 4, x((v, i)), 0))"),
						u)))
		}),
})}

// PortContractDisjointUnion — the contraction of two port maps on disjoint
// vertex sets, combined into one map, is the product of their contractions: a
// compatible state of the combined map is a pair of compatible states of the
// two parts, and the vertex weights of the union factor over the parts.
var PortContractDisjointUnion = portContractDisjointUnionThm{family.Add(registry.ProofEntry{
	Name: "PortContractDisjointUnion",
	Key:  "prop_383bc3ea86427faa",
	Build: family.Sections(Statement{
		Binders: "∀V W:set(num). " +
			"∀σ τ:(prod(num, num) → prod(num, num)). " +
			"∀m:num. " +
			"∀w:(num → (num → num) → int). " +
			"∀x:(prod(num, num) → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_map_on(W, τ)",
			"disjoint(V, W)",
		},
		Conclusion: "port_contract(V ∪ W, " +
			"    λd:prod(num, num). COND(d ∈ port_darts(V), σ(d), τ(d)), " +
			"    m, " +
			"    w, " +
			"    x) = " +
			"port_contract(V, σ, m, w, x) * port_contract(W, τ, m, w, x)",
	}, portContractDisjointUnionSections),
})}

func portContractDisjointUnionSections(ctx *Script, headline string) *GoalStackNode {
	// A state on two disjoint sets of darts restricts to states on each, which
	// glue back to it; and two states on the parts glue to a state of the
	// union restricting back to them.
	splitIndependentStates := ctx.Lemma(Statement{
		Binders: "∀S T:set(prod(num, num)). ∀m:num.",
		Hypotheses: []string{
			"disjoint(S, T)",
		},
		Conclusion: "(∀y:(prod(num, num) → num). " +
			"    y ∈ port_states(S ∪ T, m) ⇒ " +
			"    normalize_on(S, 0, y) ∈ port_states(S, m) ∧ " +
			"    normalize_on(T, 0, y) ∈ port_states(T, m) ∧ " +
			"    (λd:prod(num, num). COND(d ∈ S, normalize_on(S, 0, y, d), normalize_on(T, 0, y, d))) = y) ∧ " +
			"(∀f g:(prod(num, num) → num). " +
			"    f ∈ port_states(S, m) ∧ g ∈ port_states(T, m) ⇒ " +
			"    (λd:prod(num, num). COND(d ∈ S, f(d), g(d))) ∈ port_states(S ∪ T, m) ∧ " +
			"    normalize_on(S, 0, λd:prod(num, num). COND(d ∈ S, f(d), g(d))) = f ∧ " +
			"    normalize_on(T, 0, λd:prod(num, num). COND(d ∈ S, f(d), g(d))) = g)",
	},
		func(a *Argument, S, T *Expr[Set[Prod[Nat, Nat]]], m *Expr[Nat], disjoint Fact) {
			zero := a.TermAs[Nat]("0")
			a.Show(
				"restriction splits a state of the union, and gluing joins two states of the parts",
				SplitConj(
					Case(
						"a state of S ∪ T restricts to states of S and T that glue back to it",
						Derive(func(sub *Argument) {
							y := sub.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
							state := sub.Assume()
							coordinates := sub.Have(
								"y is below m on S ∪ T and zero off it",
								"(∀d:prod(num, num). d ∈ S ∪ T ⇒ y(d) < m) ∧ (∀d:prod(num, num). d ∉ S ∪ T ⇒ y(d) = 0)",
								By(state, At(PortStatesMember, sub.TermAs[Set[Prod[Nat, Nat]]]("S ∪ T"), m, y)))
							glued := sub.Have(
								"at every dart the glued restrictions read y",
								"∀d:prod(num, num). COND(d ∈ S, normalize_on(S, 0, y, d), normalize_on(T, 0, y, d)) = y(d)",
								Derive(func(inner *Argument) {
									inner.FixAs[Prod[Nat, Nat]]("d")
									inner.Cases(inner.TermAs[Bool]("d ∈ S"))
									inner.When(
										"on S the restriction to S reads y",
										func(e *Argument, onS Fact) {
											e.Show(
												"normalization keeps the values on S",
												By(
													onS,
													At(
														functions.NormalizeOnDef.Inst(TypeBinder.BindA[Prod[Nat, Nat]](), TypeBinder.BindB[Nat]()),
														S,
														zero,
														y)))
										})
									inner.Otherwise(
										"off S the restriction to T is read",
										func(e *Argument, offS Fact) {
											e.Cases(e.TermAs[Bool]("d ∈ T"))
											e.When(
												"on T the restriction to T reads y",
												func(f *Argument, onT Fact) {
													f.Show(
														"normalization keeps the values on T",
														By(
															offS,
															onT,
															At(
																functions.NormalizeOnDef.Inst(TypeBinder.BindA[Prod[Nat, Nat]](), TypeBinder.BindB[Nat]()),
																T,
																zero,
																y)))
												})
											e.Otherwise(
												"off S ∪ T both y and the restriction vanish",
												func(f *Argument, offT Fact) {
													outside := f.Have(
														"d lies off S ∪ T",
														"d ∉ S ∪ T",
														BySets(offS, offT))
													f.Show(
														"so y is zero there, as the restriction is",
														By(
															Normalized,
															outside,
															offS,
															offT,
															coordinates,
															At(
																functions.NormalizeOnDef.Inst(TypeBinder.BindA[Prod[Nat, Nat]](), TypeBinder.BindB[Nat]()),
																T,
																zero,
																y)))
												})
										})
								}))
							sub.Show(
								"the restrictions are states, and they glue back to y",
								SplitConjAll(
									Case(
										"the restriction to S is a state of S",
										Derive(func(inner *Argument) {
											restricted := inner.Have(
												"it is below m on S and zero off S",
												"(∀d:prod(num, num). d ∈ S ⇒ normalize_on(S, 0, y, d) < m) ∧ "+
													"(∀d:prod(num, num). d ∉ S ⇒ normalize_on(S, 0, y, d) = 0)",
												BySets(
													coordinates,
													At(
														functions.NormalizeOnDef.Inst(TypeBinder.BindA[Prod[Nat, Nat]](), TypeBinder.BindB[Nat]()),
														S,
														zero,
														y)))
											inner.Show(
												"so it is a state of S",
												By(
													restricted,
													At(PortStatesMember, S, m, inner.TermAs[Fun[Prod[Nat, Nat], Nat]]("normalize_on(S, 0, y)"))))
										})),
									Case(
										"the restriction to T is a state of T",
										Derive(func(inner *Argument) {
											restricted := inner.Have(
												"it is below m on T and zero off T",
												"(∀d:prod(num, num). d ∈ T ⇒ normalize_on(T, 0, y, d) < m) ∧ "+
													"(∀d:prod(num, num). d ∉ T ⇒ normalize_on(T, 0, y, d) = 0)",
												BySets(
													coordinates,
													At(
														functions.NormalizeOnDef.Inst(TypeBinder.BindA[Prod[Nat, Nat]](), TypeBinder.BindB[Nat]()),
														T,
														zero,
														y)))
											inner.Show(
												"so it is a state of T",
												By(
													restricted,
													At(PortStatesMember, T, m, inner.TermAs[Fun[Prod[Nat, Nat], Nat]]("normalize_on(T, 0, y)"))))
										})),
									Case(
										"the glued restrictions are y",
										By(glued))))
						})),
					Case(
						"two states of S and T glue to a state of S ∪ T restricting back to them",
						Derive(func(sub *Argument) {
							sub.FixAs[Fun[Prod[Nat, Nat], Nat]]("f")
							sub.FixAs[Fun[Prod[Nat, Nat], Nat]]("g")
							states := sub.Assume()
							onS := sub.Have(
								"f is below m on S and zero off S",
								"(∀d:prod(num, num). d ∈ S ⇒ f(d) < m) ∧ (∀d:prod(num, num). d ∉ S ⇒ f(d) = 0)",
								By(states, At(PortStatesMember, S, m, sub.Term("f"))))
							onT := sub.Have(
								"g is below m on T and zero off T",
								"(∀d:prod(num, num). d ∈ T ⇒ g(d) < m) ∧ (∀d:prod(num, num). d ∉ T ⇒ g(d) = 0)",
								By(states, At(PortStatesMember, T, m, sub.Term("g"))))
							glued := sub.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). COND(d ∈ S, f(d), g(d))")
							sub.Show(
								"the glued map is a state of the union restricting to f and g",
								SplitConjAll(
									Case(
										"the glued map is a state of S ∪ T",
										Derive(func(inner *Argument) {
											bounds := inner.Have(
												"it is below m on S ∪ T and zero off it",
												"(∀d:prod(num, num). d ∈ S ∪ T ⇒ COND(d ∈ S, f(d), g(d)) < m) ∧ "+
													"(∀d:prod(num, num). d ∉ S ∪ T ⇒ COND(d ∈ S, f(d), g(d)) = 0)",
												BySets(onS, onT))
											inner.Show(
												"so it is a state of S ∪ T",
												By(bounds, At(PortStatesMember, inner.TermAs[Set[Prod[Nat, Nat]]]("S ∪ T"), m, glued)))
										})),
									Case(
										"restricting the glued map to S gives f",
										Derive(func(inner *Argument) {
											agree := inner.Have(
												"at every dart the restriction to S reads f",
												"∀d:prod(num, num). normalize_on(S, 0, λd:prod(num, num). COND(d ∈ S, f(d), g(d)), d) = f(d)",
												Derive(func(e *Argument) {
													e.FixAs[Prod[Nat, Nat]]("d")
													e.Cases(e.TermAs[Bool]("d ∈ S"))
													e.When(
														"on S the glued map is f",
														func(h *Argument, onSd Fact) {
															h.Show(
																"normalization keeps the value f(d)",
																By(
																	onSd,
																	At(
																		functions.NormalizeOnDef.Inst(TypeBinder.BindA[Prod[Nat, Nat]](), TypeBinder.BindB[Nat]()),
																		S,
																		zero,
																		glued)))
														})
													e.Otherwise(
														"off S both the restriction and f vanish",
														func(h *Argument, offS Fact) {
															h.Show(
																"f is a state of S",
																By(
																	offS,
																	onS,
																	At(
																		functions.NormalizeOnDef.Inst(TypeBinder.BindA[Prod[Nat, Nat]](), TypeBinder.BindB[Nat]()),
																		S,
																		zero,
																		glued)))
														})
												}))
											inner.Show(
												"so the restriction is f",
												By(agree))
										})),
									Case(
										"restricting the glued map to T gives g",
										Derive(func(inner *Argument) {
											agree := inner.Have(
												"at every dart the restriction to T reads g",
												"∀d:prod(num, num). normalize_on(T, 0, λd:prod(num, num). COND(d ∈ S, f(d), g(d)), d) = g(d)",
												Derive(func(e *Argument) {
													e.FixAs[Prod[Nat, Nat]]("d")
													e.Cases(e.TermAs[Bool]("d ∈ T"))
													e.When(
														"on T, off S, the glued map is g",
														func(h *Argument, onTd Fact) {
															offS := h.Have(
																"d lies off S, which T does not meet",
																"d ∉ S",
																BySets(onTd, disjoint))
															h.Show(
																"normalization keeps the value g(d)",
																By(
																	onTd,
																	offS,
																	At(
																		functions.NormalizeOnDef.Inst(TypeBinder.BindA[Prod[Nat, Nat]](), TypeBinder.BindB[Nat]()),
																		T,
																		zero,
																		glued)))
														})
													e.Otherwise(
														"off T both the restriction and g vanish",
														func(h *Argument, offT Fact) {
															h.Show(
																"g is a state of T",
																By(
																	offT,
																	onT,
																	At(
																		functions.NormalizeOnDef.Inst(TypeBinder.BindA[Prod[Nat, Nat]](), TypeBinder.BindB[Nat]()),
																		T,
																		zero,
																		glued)))
														})
												}))
											inner.Show(
												"so the restriction is g",
												By(agree))
										}))))
						}))))
		})

	// The rule a state obeys under the combined map is the rule under σ on S
	// together with the rule under τ on T.
	unionStateCompatibility := ctx.Lemma(Statement{
		Binders: "∀S T:set(prod(num, num)). " +
			"∀σ τ:(prod(num, num) → prod(num, num)). " +
			"∀x y:(prod(num, num) → num).",
		Hypotheses: []string{
			"disjoint(S, T)",
		},
		Conclusion: "(∀d:prod(num, num). " +
			"    d ∈ S ∪ T ⇒ " +
			"    y(d) = y(COND(d ∈ S, σ(d), τ(d))) ∧ (COND(d ∈ S, σ(d), τ(d)) = d ⇒ y(d) = x(d))) ⇔ " +
			"(∀d:prod(num, num). d ∈ S ⇒ y(d) = y(σ(d)) ∧ (σ(d) = d ⇒ y(d) = x(d))) ∧ " +
			"(∀d:prod(num, num). d ∈ T ⇒ y(d) = y(τ(d)) ∧ (τ(d) = d ⇒ y(d) = x(d)))",
	},
		func(
			a *Argument,
			S, T *Expr[Set[Prod[Nat, Nat]]],
			σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			x, y *Arrow[Prod[Nat, Nat], Nat],
			disjoint Fact,
		) {
			a.Iff()
			a.Forward(
				"the rule on S ∪ T gives the rules on S and on T",
				func(b *Argument, onUnion Fact) {
					b.Show(
						"the combined map is σ on S and τ on T",
						SplitConj(
							Case(
								"on S the combined map is σ",
								Derive(func(c *Argument) {
									c.FixAs[Prod[Nat, Nat]]("d")
									onS := c.Assume()
									inUnion := c.Have(
										"d lies in S ∪ T",
										"d ∈ S ∪ T",
										BySets(onS))
									c.Show(
										"the rule at d reads σ",
										By(onS, inUnion, onUnion))
								})),
							Case(
								"on T, which S does not meet, the combined map is τ",
								Derive(func(c *Argument) {
									c.FixAs[Prod[Nat, Nat]]("d")
									onT := c.Assume()
									inUnion := c.Have(
										"d lies in S ∪ T",
										"d ∈ S ∪ T",
										BySets(onT))
									offS := c.Have(
										"d lies off S",
										"d ∉ S",
										BySets(onT, disjoint))
									c.Show(
										"the rule at d reads τ",
										By(onT, offS, inUnion, onUnion))
								}))))
				})
			a.Backward(
				"the rules on S and on T give the rule on S ∪ T",
				func(b *Argument, onParts Fact) {
					b.FixAs[Prod[Nat, Nat]]("d")
					inUnion := b.Assume()
					b.Cases(b.TermAs[Bool]("d ∈ S"))
					b.When(
						"on S the combined map is σ",
						func(c *Argument, onS Fact) {
							c.Show(
								"the rule on S applies",
								By(onS, onParts))
						})
					b.Otherwise(
						"off S the dart lies in T, where the combined map is τ",
						func(c *Argument, offS Fact) {
							onT := c.Have(
								"d lies in T",
								"d ∈ T",
								BySets(offS, inUnion))
							c.Show(
								"the rule on T applies",
								By(offS, onT, onParts))
						})
				})
		})

	// Two maps agreeing on a set of darts that σ keeps obey the same rule there.
	compatibilityByAgreement := ctx.Lemma(Statement{
		Binders: "∀D:set(prod(num, num)). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀x y z:(prod(num, num) → num).",
		Hypotheses: []string{
			"∀d:prod(num, num). d ∈ D ⇒ σ(d) ∈ D",
			"∀d:prod(num, num). d ∈ D ⇒ y(d) = z(d)",
		},
		Conclusion: "(∀d:prod(num, num). d ∈ D ⇒ y(d) = y(σ(d)) ∧ (σ(d) = d ⇒ y(d) = x(d))) ⇔ " +
			"∀d:prod(num, num). d ∈ D ⇒ z(d) = z(σ(d)) ∧ (σ(d) = d ⇒ z(d) = x(d))",
	},
		func(
			a *Argument,
			D *Expr[Set[Prod[Nat, Nat]]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			x, y, z *Arrow[Prod[Nat, Nat], Nat],
			closed, agree Fact,
		) {
			a.Iff()
			a.Forward(
				"z agrees with y at d and at σ(d), so obeys y's rule",
				func(b *Argument, ruleY Fact) {
					b.FixAs[Prod[Nat, Nat]]("d")
					inD := b.Assume()
					mateInD := b.Have(
						"σ(d) lies in D",
						"σ(d) ∈ D",
						By(closed, inD))
					b.Show(
						"so the rule carries over",
						By(Normalized, ruleY, inD, mateInD, closed, agree))
				})
			a.Backward(
				"y agrees with z at d and at σ(d), so obeys z's rule",
				func(b *Argument, ruleZ Fact) {
					b.FixAs[Prod[Nat, Nat]]("d")
					inD := b.Assume()
					mateInD := b.Have(
						"σ(d) lies in D",
						"σ(d) ∈ D",
						By(closed, inD))
					b.Show(
						"so the rule carries over",
						By(Normalized, ruleZ, inD, mateInD, closed, agree))
				})
		})

	// For maps keeping their own darts, restriction and gluing match the
	// compatible states of the combined map with pairs of compatible states of
	// the parts.
	splitCompatibleStates := ctx.Lemma(Statement{
		Binders: "∀S T:set(prod(num, num)). " +
			"∀σ τ:(prod(num, num) → prod(num, num)). " +
			"∀m:num. " +
			"∀x:(prod(num, num) → num).",
		Hypotheses: []string{
			"disjoint(S, T)",
			"∀d:prod(num, num). d ∈ S ⇒ σ(d) ∈ S",
			"∀d:prod(num, num). d ∈ T ⇒ τ(d) ∈ T",
		},
		Conclusion: "(∀y:(prod(num, num) → num). " +
			"    y ∈ «states on S ∪ T» ⇒ " +
			"    normalize_on(S, 0, y) ∈ «states on S» ∧ " +
			"    normalize_on(T, 0, y) ∈ «states on T» ∧ " +
			"    (λd:prod(num, num). COND(d ∈ S, normalize_on(S, 0, y, d), normalize_on(T, 0, y, d))) = y) ∧ " +
			"(∀f g:(prod(num, num) → num). " +
			"    f ∈ «states on S» ∧ g ∈ «states on T» ⇒ " +
			"    (λd:prod(num, num). COND(d ∈ S, f(d), g(d))) ∈ «states on S ∪ T» ∧ " +
			"    normalize_on(S, 0, λd:prod(num, num). COND(d ∈ S, f(d), g(d))) = f ∧ " +
			"    normalize_on(T, 0, λd:prod(num, num). COND(d ∈ S, f(d), g(d))) = g)",
		Abbrev: Abbrev{
			{Name: "states on S ∪ T", Text: "{c:prod(num, num) → num | " +
				"    c ∈ port_states(S ∪ T, m) ∧ " +
				"    (∀d:prod(num, num). d ∈ S ⇒ c(d) = c(σ(d)) ∧ (σ(d) = d ⇒ c(d) = x(d))) ∧ " +
				"    (∀d:prod(num, num). d ∈ T ⇒ c(d) = c(τ(d)) ∧ (τ(d) = d ⇒ c(d) = x(d)))}"},
			{Name: "states on S", Text: "{c:prod(num, num) → num | " +
				"    c ∈ port_states(S, m) ∧ " +
				"    (∀d:prod(num, num). d ∈ S ⇒ c(d) = c(σ(d)) ∧ (σ(d) = d ⇒ c(d) = x(d)))}"},
			{Name: "states on T", Text: "{c:prod(num, num) → num | " +
				"    c ∈ port_states(T, m) ∧ " +
				"    (∀d:prod(num, num). d ∈ T ⇒ c(d) = c(τ(d)) ∧ (τ(d) = d ⇒ c(d) = x(d)))}"},
		},
	},
		func(
			a *Argument,
			S, T *Expr[Set[Prod[Nat, Nat]]],
			σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			m *Expr[Nat],
			x *Arrow[Prod[Nat, Nat], Nat],
			disjoint, closedS, closedT Fact,
		) {
			zero := a.TermAs[Nat]("0")
			a.Show(
				"restriction and gluing respect the rules of the parts",
				SplitConj(
					Case(
						"a compatible state of the union restricts to compatible states of the parts",
						Derive(func(sub *Argument) {
							y := sub.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
							compatible := sub.Assume()
							parts := sub.Conjuncts(
								compatible,
								"y is a state of S ∪ T",
								"y obeys the rule of σ on S",
								"y obeys the rule of τ on T")
							split := sub.Have(
								"its restrictions are states of S and of T gluing back to y",
								"normalize_on(S, 0, y) ∈ port_states(S, m) ∧ "+
									"normalize_on(T, 0, y) ∈ port_states(T, m) ∧ "+
									"(λd:prod(num, num). COND(d ∈ S, normalize_on(S, 0, y, d), normalize_on(T, 0, y, d))) = y",
								By(disjoint, parts[0], At(splitIndependentStates, S, T, m)))
							agreeS := sub.Have(
								"on S the restriction to S reads y",
								"∀d:prod(num, num). d ∈ S ⇒ y(d) = normalize_on(S, 0, y, d)",
								Derive(func(inner *Argument) {
									d := inner.FixAs[Prod[Nat, Nat]]("d")
									onS := inner.Assume()
									inner.Show(
										"normalization keeps the values on S",
										By(
											onS,
											At(
												functions.NormalizeOnIn.Inst(TypeBinder.BindA[Prod[Nat, Nat]](), TypeBinder.BindB[Nat]()),
												S,
												zero,
												y,
												d)))
								}))
							ruleS := sub.Have(
								"so the restriction to S obeys the rule of σ",
								Statement{
									Binders: "∀d:prod(num, num).",
									Hypotheses: []string{
										"d ∈ S",
									},
									Conclusion: "normalize_on(S, 0, y, d) = normalize_on(S, 0, y, σ(d)) ∧ " +
										"(σ(d) = d ⇒ normalize_on(S, 0, y, d) = x(d))",
								},
								By(
									closedS,
									parts[1],
									agreeS,
									At(
										compatibilityByAgreement,
										S,
										σ,
										x,
										y,
										sub.TermAs[Fun[Prod[Nat, Nat], Nat]]("normalize_on(S, 0, y)"))))
							agreeT := sub.Have(
								"on T the restriction to T reads y",
								"∀d:prod(num, num). d ∈ T ⇒ y(d) = normalize_on(T, 0, y, d)",
								Derive(func(inner *Argument) {
									d := inner.FixAs[Prod[Nat, Nat]]("d")
									onT := inner.Assume()
									inner.Show(
										"normalization keeps the values on T",
										By(
											onT,
											At(
												functions.NormalizeOnIn.Inst(TypeBinder.BindA[Prod[Nat, Nat]](), TypeBinder.BindB[Nat]()),
												T,
												zero,
												y,
												d)))
								}))
							ruleT := sub.Have(
								"so the restriction to T obeys the rule of τ",
								Statement{
									Binders: "∀d:prod(num, num).",
									Hypotheses: []string{
										"d ∈ T",
									},
									Conclusion: "normalize_on(T, 0, y, d) = normalize_on(T, 0, y, τ(d)) ∧ " +
										"(τ(d) = d ⇒ normalize_on(T, 0, y, d) = x(d))",
								},
								By(
									closedT,
									parts[2],
									agreeT,
									At(
										compatibilityByAgreement,
										T,
										τ,
										x,
										y,
										sub.TermAs[Fun[Prod[Nat, Nat], Nat]]("normalize_on(T, 0, y)"))))
							sub.Show(
								"the restrictions are compatible states of the parts gluing back to y",
								SplitConjAll(
									Case(
										"the restriction to S is a compatible state of S",
										BySets(split, ruleS)),
									Case(
										"the restriction to T is a compatible state of T",
										BySets(split, ruleT)),
									Case(
										"the two restrictions glue back to y",
										By(split))))
						})),
					Case(
						"two compatible states of the parts glue to a compatible state of the union",
						Derive(func(sub *Argument) {
							f := sub.FixAs[Fun[Prod[Nat, Nat], Nat]]("f")
							g := sub.FixAs[Fun[Prod[Nat, Nat], Nat]]("g")
							compatible := sub.Assume()
							parts := sub.Have(
								"f and g are states of S and T obeying the rules of σ and τ",
								"f ∈ port_states(S, m) ∧ "+
									"(∀d:prod(num, num). d ∈ S ⇒ f(d) = f(σ(d)) ∧ (σ(d) = d ⇒ f(d) = x(d))) ∧ "+
									"g ∈ port_states(T, m) ∧ "+
									"(∀d:prod(num, num). d ∈ T ⇒ g(d) = g(τ(d)) ∧ (τ(d) = d ⇒ g(d) = x(d)))",
								BySets(compatible))
							glued := sub.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). COND(d ∈ S, f(d), g(d))")
							split := sub.Have(
								"their gluing is a state of the union restricting to f and g",
								"(λd:prod(num, num). COND(d ∈ S, f(d), g(d))) ∈ port_states(S ∪ T, m) ∧ "+
									"normalize_on(S, 0, λd:prod(num, num). COND(d ∈ S, f(d), g(d))) = f ∧ "+
									"normalize_on(T, 0, λd:prod(num, num). COND(d ∈ S, f(d), g(d))) = g",
								By(parts, disjoint, At(splitIndependentStates, S, T, m)))
							agreeS := sub.Have(
								"on S the glued map reads f",
								"∀d:prod(num, num). d ∈ S ⇒ f(d) = COND(d ∈ S, f(d), g(d))",
								Derive(func(inner *Argument) {
									inner.FixAs[Prod[Nat, Nat]]("d")
									onS := inner.Assume()
									inner.Show(
										"the condition holds",
										By(onS))
								}))
							ruleS := sub.Have(
								"so the glued map obeys the rule of σ on S",
								Statement{
									Binders: "∀d:prod(num, num).",
									Hypotheses: []string{
										"d ∈ S",
									},
									Conclusion: "COND(d ∈ S, f(d), g(d)) = COND(σ(d) ∈ S, f(σ(d)), g(σ(d))) ∧ " +
										"(σ(d) = d ⇒ COND(d ∈ S, f(d), g(d)) = x(d))",
								},
								By(closedS, parts, agreeS, At(compatibilityByAgreement, S, σ, x, f, glued)))
							agreeT := sub.Have(
								"on T the glued map reads g",
								"∀d:prod(num, num). d ∈ T ⇒ g(d) = COND(d ∈ S, f(d), g(d))",
								Derive(func(inner *Argument) {
									inner.FixAs[Prod[Nat, Nat]]("d")
									onT := inner.Assume()
									offS := inner.Have(
										"d lies off S, which T does not meet",
										"d ∉ S",
										BySets(onT, disjoint))
									inner.Show(
										"the condition fails",
										By(offS))
								}))
							ruleT := sub.Have(
								"so the glued map obeys the rule of τ on T",
								Statement{
									Binders: "∀d:prod(num, num).",
									Hypotheses: []string{
										"d ∈ T",
									},
									Conclusion: "COND(d ∈ S, f(d), g(d)) = COND(τ(d) ∈ S, f(τ(d)), g(τ(d))) ∧ " +
										"(τ(d) = d ⇒ COND(d ∈ S, f(d), g(d)) = x(d))",
								},
								By(closedT, parts, agreeT, At(compatibilityByAgreement, T, τ, x, g, glued)))
							sub.Show(
								"the glued map is compatible and restricts to f and g",
								SplitConjAll(
									Case(
										"the glued map is a compatible state of the union",
										BySets(split, ruleS, ruleT)),
									Case(
										"it restricts to f on S",
										By(split)),
									Case(
										"it restricts to g on T",
										By(split))))
						}))))
		})

	// Restriction to the parts reindexes the sum over compatible states of the
	// combined map by pairs of compatible states, so a product of weights of
	// the two restrictions sums to the product of the two sums.
	factorIndependentStateSum := ctx.Lemma(Statement{
		Binders: "∀S T:set(prod(num, num)). " +
			"∀σ τ:(prod(num, num) → prod(num, num)). " +
			"∀m:num. " +
			"∀x:(prod(num, num) → num). " +
			"∀a b:((prod(num, num) → num) → int).",
		Hypotheses: []string{
			"finite(S)",
			"finite(T)",
			"disjoint(S, T)",
			"∀d:prod(num, num). d ∈ S ⇒ σ(d) ∈ S",
			"∀d:prod(num, num). d ∈ T ⇒ τ(d) ∈ T",
		},
		Conclusion: "Σ_{y∈«states on S ∪ T»} a(normalize_on(S, 0, y)) * b(normalize_on(T, 0, y)) = " +
			"sum(«states on S», a) * sum(«states on T», b)",
		Abbrev: Abbrev{
			{Name: "states on S ∪ T", Text: "{c:prod(num, num) → num | " +
				"    c ∈ port_states(S ∪ T, m) ∧ " +
				"    (∀d:prod(num, num). d ∈ S ⇒ c(d) = c(σ(d)) ∧ (σ(d) = d ⇒ c(d) = x(d))) ∧ " +
				"    (∀d:prod(num, num). d ∈ T ⇒ c(d) = c(τ(d)) ∧ (τ(d) = d ⇒ c(d) = x(d)))}"},
			{Name: "states on S", Text: "{c:prod(num, num) → num | " +
				"    c ∈ port_states(S, m) ∧ " +
				"    (∀d:prod(num, num). d ∈ S ⇒ c(d) = c(σ(d)) ∧ (σ(d) = d ⇒ c(d) = x(d)))}"},
			{Name: "states on T", Text: "{c:prod(num, num) → num | " +
				"    c ∈ port_states(T, m) ∧ " +
				"    (∀d:prod(num, num). d ∈ T ⇒ c(d) = c(τ(d)) ∧ (τ(d) = d ⇒ c(d) = x(d)))}"},
		},
	},
		func(
			arg *Argument,
			S, T *Expr[Set[Prod[Nat, Nat]]],
			σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			m *Expr[Nat],
			x *Arrow[Prod[Nat, Nat], Nat],
			a, b *Arrow[Fun[Prod[Nat, Nat], Nat], Int],
			finiteS, finiteT, disjoint, closedS, closedT Fact,
		) {
			statesS := arg.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«states on S»")
			statesT := arg.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«states on T»")
			statesUnion := arg.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«states on S ∪ T»")
			bijection := arg.Have(
				"gluing pairs of compatible states and restricting compatible states to the parts are inverse",
				"(∀p:prod(prod(num, num) → num, prod(num, num) → num). "+
					"    p ∈ set_cross(«states on S», «states on T») ⇒ "+
					"    (λd:prod(num, num). COND(d ∈ S, fst(p, d), snd(p, d))) ∈ «states on S ∪ T» ∧ "+
					"    (normalize_on(S, 0, λd:prod(num, num). COND(d ∈ S, fst(p, d), snd(p, d))), "+
					"        normalize_on(T, 0, λd:prod(num, num). COND(d ∈ S, fst(p, d), snd(p, d)))) = "+
					"    p) ∧ "+
					"(∀y:(prod(num, num) → num). "+
					"    y ∈ «states on S ∪ T» ⇒ "+
					"    (normalize_on(S, 0, y), normalize_on(T, 0, y)) ∈ set_cross(«states on S», «states on T») ∧ "+
					"    (λd:prod(num, num). COND(d ∈ S, normalize_on(S, 0, y, d), normalize_on(T, 0, y, d))) = y)",
				SplitConj(
					Case(
						"a pair of compatible states glues to a compatible state restricting back to the pair",
						Derive(func(sub *Argument) {
							p := sub.FixAs[Prod[Fun[Prod[Nat, Nat], Nat], Fun[Prod[Nat, Nat], Nat]]]("p")
							inProduct := sub.Assume()
							coordinates := sub.Have(
								"the coordinates of p are compatible states of S and of T",
								"fst(p) ∈ «states on S» ∧ snd(p) ∈ «states on T»",
								BySets(
									inProduct,
									At(
										set_product.InCrossProjections.Inst(
											TypeBinder.BindA[Fun[Prod[Nat, Nat], Nat]](), TypeBinder.BindB[Fun[Prod[Nat, Nat], Nat]]()),
										statesS,
										statesT)))
							glued := sub.Have(
								"their gluing is compatible and restricts back to them",
								"(λd:prod(num, num). COND(d ∈ S, fst(p, d), snd(p, d))) ∈ «states on S ∪ T» ∧ "+
									"normalize_on(S, 0, λd:prod(num, num). COND(d ∈ S, fst(p, d), snd(p, d))) = fst(p) ∧ "+
									"normalize_on(T, 0, λd:prod(num, num). COND(d ∈ S, fst(p, d), snd(p, d))) = snd(p)",
								By(disjoint, closedS, closedT, coordinates, At(splitCompatibleStates, S, T, σ, τ, m, x)))
							sub.Show(
								"so the pair of restrictions is p",
								By(
									glued,
									At(
										pairs.PairEta.Inst(
											TypeBinder.BindA[Fun[Prod[Nat, Nat], Nat]](), TypeBinder.BindB[Fun[Prod[Nat, Nat], Nat]]()),
										p)))
						})),
					Case(
						"a compatible state restricts to a pair of compatible states gluing back to it",
						Derive(func(sub *Argument) {
							sub.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
							compatible := sub.Assume()
							split := sub.Have(
								"its restrictions are compatible states of the parts gluing back to it",
								"normalize_on(S, 0, y) ∈ «states on S» ∧ "+
									"normalize_on(T, 0, y) ∈ «states on T» ∧ "+
									"(λd:prod(num, num). COND(d ∈ S, normalize_on(S, 0, y, d), normalize_on(T, 0, y, d))) = y",
								By(disjoint, closedS, closedT, compatible, At(splitCompatibleStates, S, T, σ, τ, m, x)))
							sub.Show(
								"so the pair of restrictions lies in the product",
								By(
									split,
									set_product.InCross,
									At(
										set_product.InCrossProjections.Inst(
											TypeBinder.BindA[Fun[Prod[Nat, Nat], Nat]](), TypeBinder.BindB[Fun[Prod[Nat, Nat], Nat]]()),
										statesS,
										statesT)))
						}))))
			projections := arg.Have(
				"the coordinates of a pair of restrictions are the restrictions",
				"∀y:(prod(num, num) → num). "+
					"    a(fst((normalize_on(S, 0, y), normalize_on(T, 0, y)))) * "+
					"    b(snd((normalize_on(S, 0, y), normalize_on(T, 0, y)))) = "+
					"    a(normalize_on(S, 0, y)) * b(normalize_on(T, 0, y))",
				arg.ForEach(func(y *Expr[Fun[Prod[Nat, Nat], Nat]]) Action { return By(pairs.Fst, pairs.Snd) }))
			reindexed := arg.Have(
				"restriction reindexes the sum over compatible states by the pairs of compatible states",
				"Σ_{y∈«states on S ∪ T»} a(normalize_on(S, 0, y)) * b(normalize_on(T, 0, y)) = "+
					"Σ_{p∈set_cross(«states on S», «states on T»)} a(fst(p)) * b(snd(p))",
				Derive(func(sub *Argument) {
					restricts := sub.Have(
						"a compatible state restricts to a pair in the product, glues back from it, and keeps its weight",
						Statement{
							Binders: "∀y:(prod(num, num) → num).",
							Hypotheses: []string{
								"y ∈ «states on S ∪ T»",
							},
							Conclusion: "(normalize_on(S, 0, y), normalize_on(T, 0, y)) ∈ " +
								"set_cross(«states on S», «states on T») ∧ " +
								"(λd:prod(num, num). " +
								"    COND(d ∈ S, " +
								"        fst((normalize_on(S, 0, y), normalize_on(T, 0, y)), d), " +
								"        snd((normalize_on(S, 0, y), normalize_on(T, 0, y)), d))) = " +
								"y ∧ " +
								"a(fst((normalize_on(S, 0, y), normalize_on(T, 0, y)))) * " +
								"b(snd((normalize_on(S, 0, y), normalize_on(T, 0, y)))) = " +
								"a(normalize_on(S, 0, y)) * b(normalize_on(T, 0, y))",
						},
						Derive(func(inner *Argument) {
							inner.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
							compatible := inner.Assume()
							inner.Show(
								"by the bijection and the projections of a pair",
								By(projections, compatible, bijection, pairs.Fst, pairs.Snd))
						}))
					sub.Have(
						"a monoidal sum is reindexed along a bijection",
						"iterated_op(int_add, "+
							"    «states on S ∪ T», "+
							"    λy:(prod(num, num) → num). a(normalize_on(S, 0, y)) * b(normalize_on(T, 0, y))) = "+
							"iterated_op(int_add, "+
							"    set_cross(«states on S», «states on T»), "+
							"    λp:prod(prod(num, num) → num, prod(num, num) → num). a(fst(p)) * b(snd(p)))",
						By(
							restricts,
							bijection,
							int_ring.MonoidalAdd,
							At(
								monoidal.Reindex.Inst(
									TypeBinder.BindA[Fun[Prod[Nat, Nat], Nat]](),
									TypeBinder.BindB[Int](),
									TypeBinder.BindC[Prod[Fun[Prod[Nat, Nat], Nat], Fun[Prod[Nat, Nat], Nat]]]()),
								sub.TermAs[Op[Int]]("int_add"),
								statesUnion,
								sub.TermAs[Set[Prod[Fun[Prod[Nat, Nat], Nat], Fun[Prod[Nat, Nat], Nat]]]](
									"set_cross(«states on S», «states on T»)"),
								sub.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
									"λy:(prod(num, num) → num). a(normalize_on(S, 0, y)) * b(normalize_on(T, 0, y))"),
								sub.TermAs[Fun[Prod[Fun[Prod[Nat, Nat], Nat], Fun[Prod[Nat, Nat], Nat]], Int]](
									"λp:prod(prod(num, num) → num, prod(num, num) → num). a(fst(p)) * b(snd(p))"),
								sub.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Prod[Fun[Prod[Nat, Nat], Nat], Fun[Prod[Nat, Nat], Nat]]]](
									"λy:(prod(num, num) → num). (normalize_on(S, 0, y), normalize_on(T, 0, y))"),
								sub.TermAs[Fun2[Prod[Fun[Prod[Nat, Nat], Nat], Fun[Prod[Nat, Nat], Nat]], Prod[Nat, Nat], Nat]](
									"λp:prod(prod(num, num) → num, prod(num, num) → num). λd:prod(num, num). "+
										"    COND(d ∈ S, fst(p, d), snd(p, d))"))))
					sub.Show(
						"which are the two integer sums written out",
						Unfold(int_sum.IntSumDef))
				}))
			insideS := arg.Have(
				"compatible states of S are states of S",
				"«states on S» ⊆ port_states(S, m)",
				BySets())
			finiteStatesS := arg.Have(
				"so they are finitely many",
				"finite(«states on S»)",
				By(finiteS, insideS, At(PortStatesFinite, S, m), finite_set.FiniteSubset))
			insideT := arg.Have(
				"compatible states of T are states of T",
				"«states on T» ⊆ port_states(T, m)",
				BySets())
			finiteStatesT := arg.Have(
				"so they are finitely many",
				"finite(«states on T»)",
				By(finiteT, insideT, At(PortStatesFinite, T, m), finite_set.FiniteSubset))
			arg.Show(
				"the sum over pairs of a product of weights is the product of the two sums",
				By(
					reindexed,
					finiteStatesS,
					finiteStatesT,
					At(
						ctx.AtTypeVars(
							ctx.Dep(int_bounds.IntSumCrossProduct),
							TypeBinder.BindA[Fun[Prod[Nat, Nat], Nat]](),
							TypeBinder.BindB[Fun[Prod[Nat, Nat], Nat]]()),
						statesS,
						statesT,
						a,
						b)))
		})

	// The weight product of a vertex set reads the labels of its darts alone.
	vertexWeightCongruence := ctx.Lemma(Statement{
		Binders: "∀V:set(num). ∀w:(num → (num → num) → int). ∀y z:(prod(num, num) → num).",
		Hypotheses: []string{
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ y(d) = z(d)",
		},
		Conclusion: "Π_{v∈V} w(v, λi:num. COND(i < 4, y((v, i)), 0)) = " +
			"Π_{v∈V} w(v, λi:num. COND(i < 4, z((v, i)), 0))",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			w *Arrow2[Nat, Fun[Nat, Nat], Int],
			y, z *Arrow[Prod[Nat, Nat], Nat],
			agree Fact,
		) {
			weights := a.Have(
				"at each vertex the port labels agree, and so do the weights",
				"∀v:num. v ∈ V ⇒ w(v, λi:num. COND(i < 4, y((v, i)), 0)) = w(v, λi:num. COND(i < 4, z((v, i)), 0))",
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					inV := b.Assume()
					labels := b.Have(
						"the labels of the four ports at v agree",
						"∀i:num. COND(i < 4, y((v, i)), 0) = COND(i < 4, z((v, i)), 0)",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							c.Cases(c.TermAs[Bool]("i < 4"))
							c.When(
								"a port below 4 at v is a dart of V",
								func(e *Argument, port Fact) {
									dart := e.Have(
										"(v, i) is a dart of V",
										"(v, i) ∈ port_darts(V)",
										By(port, inV, At(port_map.PortDartAt, V, v, i)))
									e.Show(
										"where y and z agree",
										By(agree, port, dart))
								})
							c.Otherwise(
								"there is no port from 4 on",
								func(e *Argument, noPort Fact) {
									e.Show(
										"both labels are 0",
										By(noPort))
								})
						}))
					b.Show(
						"so the weights agree",
						By(labels))
				}))
			a.Show(
				"the products agree factor by factor",
				Unfold(int_product.IntProductDef),
				By(
					weights,
					int_ring.MonoidalMul,
					At(
						monoidal.Congruence.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Int]()),
						a.TermAs[Op[Int]]("int_mul"),
						V,
						a.TermAs[Fun[Nat, Int]]("λv:num. w(v, λi:num. COND(i < 4, z((v, i)), 0))"),
						a.TermAs[Fun[Nat, Int]]("λv:num. w(v, λi:num. COND(i < 4, y((v, i)), 0))"))))
		})

	// The weight product over a disjoint union splits into the products over
	// the parts, each reading the labels restricted to its own darts.
	splitVertexWeights := ctx.Lemma(Statement{
		Binders: "∀V W:set(num). ∀w:(num → (num → num) → int). ∀y:(prod(num, num) → num).",
		Hypotheses: []string{
			"finite(V)",
			"finite(W)",
			"disjoint(V, W)",
		},
		Conclusion: "Π_{v∈V ∪ W} w(v, λi:num. COND(i < 4, y((v, i)), 0)) = " +
			"(Π_{v∈V} w(v, λi:num. COND(i < 4, normalize_on(port_darts(V), 0, y, (v, i)), 0))) * " +
			"Π_{v∈W} w(v, λi:num. COND(i < 4, normalize_on(port_darts(W), 0, y, (v, i)), 0))",
	},
		func(
			a *Argument,
			V, W *Expr[Set[Nat]],
			w *Arrow2[Nat, Fun[Nat, Nat], Int],
			y *Arrow[Prod[Nat, Nat], Nat],
			finiteV, finiteW, disjoint Fact,
		) {
			zero := a.TermAs[Nat]("0")
			union := a.Have(
				"the product over V ∪ W is the product over V times the product over W",
				"Π_{v∈V ∪ W} w(v, λi:num. COND(i < 4, y((v, i)), 0)) = "+
					"(Π_{v∈V} w(v, λi:num. COND(i < 4, y((v, i)), 0))) * "+
					"Π_{v∈W} w(v, λi:num. COND(i < 4, y((v, i)), 0))",
				Unfold(int_product.IntProductDef),
				By(
					finiteV,
					finiteW,
					disjoint,
					int_ring.MonoidalMul,
					At(
						monoidal.Union.Inst(TypeBinder.BindA[Nat](), TypeBinder.BindB[Int]()),
						a.TermAs[Op[Int]]("int_mul"),
						V,
						W,
						a.TermAs[Fun[Nat, Int]]("λv:num. w(v, λi:num. COND(i < 4, y((v, i)), 0))"))))
			agreeV := a.Have(
				"on the darts of V the restriction reads y",
				"∀d:prod(num, num). d ∈ port_darts(V) ⇒ y(d) = normalize_on(port_darts(V), 0, y, d)",
				Derive(func(b *Argument) {
					d := b.FixAs[Prod[Nat, Nat]]("d")
					onV := b.Assume()
					b.Show(
						"normalization keeps the values on the darts",
						By(
							onV,
							At(
								functions.NormalizeOnIn.Inst(TypeBinder.BindA[Prod[Nat, Nat]](), TypeBinder.BindB[Nat]()),
								b.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)"),
								zero,
								y,
								d)))
				}))
			weightsV := a.Have(
				"so the weights over V read the restriction to the darts of V",
				"Π_{v∈V} w(v, λi:num. COND(i < 4, y((v, i)), 0)) = "+
					"Π_{v∈V} w(v, λi:num. COND(i < 4, normalize_on(port_darts(V), 0, y, (v, i)), 0))",
				By(
					agreeV,
					At(
						vertexWeightCongruence,
						V,
						w,
						y,
						a.TermAs[Fun[Prod[Nat, Nat], Nat]]("normalize_on(port_darts(V), 0, y)"))))
			agreeW := a.Have(
				"on the darts of W the restriction reads y",
				"∀d:prod(num, num). d ∈ port_darts(W) ⇒ y(d) = normalize_on(port_darts(W), 0, y, d)",
				Derive(func(b *Argument) {
					d := b.FixAs[Prod[Nat, Nat]]("d")
					onW := b.Assume()
					b.Show(
						"normalization keeps the values on the darts",
						By(
							onW,
							At(
								functions.NormalizeOnIn.Inst(TypeBinder.BindA[Prod[Nat, Nat]](), TypeBinder.BindB[Nat]()),
								b.TermAs[Set[Prod[Nat, Nat]]]("port_darts(W)"),
								zero,
								y,
								d)))
				}))
			weightsW := a.Have(
				"so the weights over W read the restriction to the darts of W",
				"Π_{v∈W} w(v, λi:num. COND(i < 4, y((v, i)), 0)) = "+
					"Π_{v∈W} w(v, λi:num. COND(i < 4, normalize_on(port_darts(W), 0, y, (v, i)), 0))",
				By(
					agreeW,
					At(
						vertexWeightCongruence,
						W,
						w,
						y,
						a.TermAs[Fun[Prod[Nat, Nat], Nat]]("normalize_on(port_darts(W), 0, y)"))))
			a.Show(
				"the product splits with each part reading its own darts",
				By(weightsV, weightsW, union))
		})

	return ctx.Theorem(headline, func(
		a *Argument,
		V, W *Expr[Set[Nat]],
		σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		m *Expr[Nat],
		w *Arrow2[Nat, Fun[Nat, Nat], Int],
		x *Arrow[Prod[Nat, Nat], Nat],
		mapV, mapW, disjoint Fact,
	) {
		dartsV := a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)")
		dartsW := a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(W)")
		combined := a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
			"λd:prod(num, num). COND(d ∈ port_darts(V), σ(d), τ(d))")
		finite := a.Have(
			"V and W are finite",
			"finite(V) ∧ finite(W)",
			By(mapV, mapW, port_map.PortMapOnDef))
		unionDarts := a.Have(
			"the darts of V ∪ W are those of V and those of W",
			"port_darts(V ∪ W) = port_darts(V) ∪ port_darts(W)",
			By(At(port_map.PortDartsUnion, V, W)))
		apartDarts := a.Have(
			"the darts of V and of W are disjoint",
			"disjoint(port_darts(V), port_darts(W))",
			By(disjoint, At(port_map.PortDartsDisjoint, V, W)))
		closed := a.Have(
			"σ keeps the darts of V and τ those of W",
			"(∀d:prod(num, num). d ∈ port_darts(V) ⇒ σ(d) ∈ port_darts(V)) ∧ "+
				"(∀d:prod(num, num). d ∈ port_darts(W) ⇒ τ(d) ∈ port_darts(W))",
			By(Normalized, mapV, mapW, port_map.PortMapOnDef))
		finiteDarts := a.Have(
			"V and W have finitely many darts",
			"finite(port_darts(V)) ∧ finite(port_darts(W))",
			By(finite, At(port_map.PortDartsFinite, V), At(port_map.PortDartsFinite, W)))
		sameStates := a.Have(
			"the compatible states of the combined map are the states obeying σ's rule on V and τ's on W",
			"{a:prod(num, num) → num | "+
				"    a ∈ port_states(port_darts(V ∪ W), m) ∧ "+
				"    (∀d:prod(num, num). "+
				"        d ∈ port_darts(V ∪ W) ⇒ "+
				"        a(d) = a((λd:prod(num, num). COND(d ∈ port_darts(V), σ(d), τ(d)))(d)) ∧ "+
				"        ((λd:prod(num, num). COND(d ∈ port_darts(V), σ(d), τ(d)))(d) = d ⇒ a(d) = x(d)))} = "+
				"{a:prod(num, num) → num | "+
				"    a ∈ port_states(port_darts(V) ∪ port_darts(W), m) ∧ "+
				"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ a(d) = a(σ(d)) ∧ (σ(d) = d ⇒ a(d) = x(d))) ∧ "+
				"    (∀d:prod(num, num). d ∈ port_darts(W) ⇒ a(d) = a(τ(d)) ∧ (τ(d) = d ⇒ a(d) = x(d)))}",
			Derive(func(sub *Argument) {
				members := sub.Have(
					"a state is compatible with the combined map exactly when it obeys both rules",
					"∀a:(prod(num, num) → num). "+
						"    a ∈ "+
						"    {a:prod(num, num) → num | "+
						"        a ∈ port_states(port_darts(V ∪ W), m) ∧ "+
						"        (∀d:prod(num, num). "+
						"            d ∈ port_darts(V ∪ W) ⇒ "+
						"            a(d) = a((λd:prod(num, num). COND(d ∈ port_darts(V), σ(d), τ(d)))(d)) ∧ "+
						"            ((λd:prod(num, num). COND(d ∈ port_darts(V), σ(d), τ(d)))(d) = d ⇒ a(d) = x(d)))} ⇔ "+
						"    a ∈ "+
						"    {a:prod(num, num) → num | "+
						"        a ∈ port_states(port_darts(V) ∪ port_darts(W), m) ∧ "+
						"        (∀d:prod(num, num). d ∈ port_darts(V) ⇒ a(d) = a(σ(d)) ∧ (σ(d) = d ⇒ a(d) = x(d))) ∧ "+
						"        (∀d:prod(num, num). d ∈ port_darts(W) ⇒ a(d) = a(τ(d)) ∧ (τ(d) = d ⇒ a(d) = x(d)))}",
					Derive(func(inner *Argument) {
						state := inner.FixAs[Fun[Prod[Nat, Nat], Nat]]("a")
						rules := inner.Have(
							"on the two dart sets the combined rule is the two rules",
							"(∀d:prod(num, num). "+
								"    d ∈ port_darts(V) ∪ port_darts(W) ⇒ "+
								"    a(d) = a(COND(d ∈ port_darts(V), σ(d), τ(d))) ∧ "+
								"    (COND(d ∈ port_darts(V), σ(d), τ(d)) = d ⇒ a(d) = x(d))) ⇔ "+
								"(∀d:prod(num, num). d ∈ port_darts(V) ⇒ a(d) = a(σ(d)) ∧ (σ(d) = d ⇒ a(d) = x(d))) ∧ "+
								"(∀d:prod(num, num). d ∈ port_darts(W) ⇒ a(d) = a(τ(d)) ∧ (τ(d) = d ⇒ a(d) = x(d)))",
							By(apartDarts, At(unionStateCompatibility, dartsV, dartsW, σ, τ, x, state)))
						rulesOnUnion := inner.Have(
							"which are the darts of V ∪ W",
							"(∀d:prod(num, num). "+
								"    d ∈ port_darts(V ∪ W) ⇒ "+
								"    a(d) = a(COND(d ∈ port_darts(V), σ(d), τ(d))) ∧ "+
								"    (COND(d ∈ port_darts(V), σ(d), τ(d)) = d ⇒ a(d) = x(d))) ⇔ "+
								"(∀d:prod(num, num). d ∈ port_darts(V) ⇒ a(d) = a(σ(d)) ∧ (σ(d) = d ⇒ a(d) = x(d))) ∧ "+
								"(∀d:prod(num, num). d ∈ port_darts(W) ⇒ a(d) = a(τ(d)) ∧ (τ(d) = d ⇒ a(d) = x(d)))",
							By(unionDarts, rules))
						statesOnUnion := inner.Have(
							"and the states of V ∪ W are those on the two dart sets",
							"a ∈ port_states(port_darts(V ∪ W), m) ⇔ a ∈ port_states(port_darts(V) ∪ port_darts(W), m)",
							By(Normalized, unionDarts))
						left := inner.Have(
							"membership on the left reads the state and the combined rule",
							"a ∈ "+
								"{a:prod(num, num) → num | "+
								"    a ∈ port_states(port_darts(V ∪ W), m) ∧ "+
								"    (∀d:prod(num, num). "+
								"        d ∈ port_darts(V ∪ W) ⇒ "+
								"        a(d) = a((λd:prod(num, num). COND(d ∈ port_darts(V), σ(d), τ(d)))(d)) ∧ "+
								"        ((λd:prod(num, num). COND(d ∈ port_darts(V), σ(d), τ(d)))(d) = d ⇒ a(d) = x(d)))} ⇔ "+
								"a ∈ port_states(port_darts(V ∪ W), m) ∧ "+
								"(∀d:prod(num, num). "+
								"    d ∈ port_darts(V ∪ W) ⇒ "+
								"    a(d) = a(COND(d ∈ port_darts(V), σ(d), τ(d))) ∧ "+
								"    (COND(d ∈ port_darts(V), σ(d), τ(d)) = d ⇒ a(d) = x(d)))",
							BySets())
						right := inner.Have(
							"membership on the right reads the state and the two rules",
							"a ∈ "+
								"{a:prod(num, num) → num | "+
								"    a ∈ port_states(port_darts(V) ∪ port_darts(W), m) ∧ "+
								"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ a(d) = a(σ(d)) ∧ (σ(d) = d ⇒ a(d) = x(d))) ∧ "+
								"    (∀d:prod(num, num). d ∈ port_darts(W) ⇒ a(d) = a(τ(d)) ∧ (τ(d) = d ⇒ a(d) = x(d)))} ⇔ "+
								"a ∈ port_states(port_darts(V) ∪ port_darts(W), m) ∧ "+
								"(∀d:prod(num, num). d ∈ port_darts(V) ⇒ a(d) = a(σ(d)) ∧ (σ(d) = d ⇒ a(d) = x(d))) ∧ "+
								"(∀d:prod(num, num). d ∈ port_darts(W) ⇒ a(d) = a(τ(d)) ∧ (τ(d) = d ⇒ a(d) = x(d)))",
							BySets())
						inner.Show(
							"so the two memberships agree",
							By(rulesOnUnion, left, right, statesOnUnion))
					}))
				sub.Show(
					"sets with the same members are equal",
					By(
						members,
						set_basic.Extension.At(
							sub.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]](
								"{a:prod(num, num) → num | "+
									"    a ∈ port_states(port_darts(V ∪ W), m) ∧ "+
									"    (∀d:prod(num, num). "+
									"        d ∈ port_darts(V ∪ W) ⇒ "+
									"        a(d) = a((λd:prod(num, num). COND(d ∈ port_darts(V), σ(d), τ(d)))(d)) ∧ "+
									"        ((λd:prod(num, num). COND(d ∈ port_darts(V), σ(d), τ(d)))(d) = d ⇒ a(d) = x(d)))}"),
							sub.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]](
								"{a:prod(num, num) → num | "+
									"    a ∈ port_states(port_darts(V) ∪ port_darts(W), m) ∧ "+
									"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ a(d) = a(σ(d)) ∧ (σ(d) = d ⇒ a(d) = x(d))) ∧ "+
									"    (∀d:prod(num, num). d ∈ port_darts(W) ⇒ a(d) = a(τ(d)) ∧ (τ(d) = d ⇒ a(d) = x(d)))}"))))
			}))
		factored := a.Have(
			"summing the weights of the two restrictions over the "+
				"compatible states gives the product of the two sums",
			"Σ_{y∈{a:prod(num, num) → num | a ∈ port_states(port_darts(V) ∪ port_darts(W), m) ∧ (∀d:prod(num, num). d ∈ port_darts(V) ⇒ a(d) = a(σ(d)) ∧ (σ(d) = d ⇒ a(d) = x(d))) ∧ (∀d:prod(num, num). d ∈ port_darts(W) ⇒ a(d) = a(τ(d)) ∧ (τ(d) = d ⇒ a(d) = x(d)))}} (Π_{v∈V} w(v, λi:num. COND(i < 4, normalize_on(port_darts(V), 0, y, (v, i)), 0))) * "+
				"(Π_{v∈W} w(v, λi:num. COND(i < 4, normalize_on(port_darts(W), 0, y, (v, i)), 0))) = "+
				"(Σ_{y∈{a:prod(num, num) → num | a ∈ port_states(port_darts(V), m) ∧ (∀d:prod(num, num). d ∈ port_darts(V) ⇒ a(d) = a(σ(d)) ∧ (σ(d) = d ⇒ a(d) = x(d)))}} Π_{v∈V} w(v, λi:num. COND(i < 4, y((v, i)), 0))) * "+
				"Σ_{y∈{a:prod(num, num) → num | a ∈ port_states(port_darts(W), m) ∧ (∀d:prod(num, num). d ∈ port_darts(W) ⇒ a(d) = a(τ(d)) ∧ (τ(d) = d ⇒ a(d) = x(d)))}} Π_{v∈W} w(v, λi:num. COND(i < 4, y((v, i)), 0))",
			By(
				finiteDarts,
				apartDarts,
				closed,
				At(
					factorIndependentStateSum,
					dartsV,
					dartsW,
					σ,
					τ,
					m,
					x,
					a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
						"λy:(prod(num, num) → num). Π_{v∈V} w(v, λi:num. COND(i < 4, y((v, i)), 0))"),
					a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
						"λy:(prod(num, num) → num). Π_{v∈W} w(v, λi:num. COND(i < 4, y((v, i)), 0))"))))
		splitWeights := a.Have(
			"each compatible state's weight over V ∪ W splits over V and W",
			Statement{
				Binders: "∀y:(prod(num, num) → num).",
				Hypotheses: []string{
					"y ∈ " +
						"{a:prod(num, num) → num | " +
						"    a ∈ port_states(port_darts(V) ∪ port_darts(W), m) ∧ " +
						"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ a(d) = a(σ(d)) ∧ (σ(d) = d ⇒ a(d) = x(d))) ∧ " +
						"    (∀d:prod(num, num). d ∈ port_darts(W) ⇒ a(d) = a(τ(d)) ∧ (τ(d) = d ⇒ a(d) = x(d)))}",
				},
				Conclusion: "Π_{v∈V ∪ W} w(v, λi:num. COND(i < 4, y((v, i)), 0)) = " +
					"(Π_{v∈V} w(v, λi:num. COND(i < 4, normalize_on(port_darts(V), 0, y, (v, i)), 0))) * " +
					"Π_{v∈W} w(v, λi:num. COND(i < 4, normalize_on(port_darts(W), 0, y, (v, i)), 0))",
			},
			Derive(func(sub *Argument) {
				y := sub.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
				sub.Assume()
				sub.Show(
					"the vertex weights split over the disjoint V and W",
					By(disjoint, finite, At(splitVertexWeights, V, W, w, y)))
			}))
		summedWeights := a.Have(
			"so the sums of the weights over the compatible states agree",
			"Σ_{y∈{a:prod(num, num) → num | a ∈ port_states(port_darts(V) ∪ port_darts(W), m) ∧ (∀d:prod(num, num). d ∈ port_darts(V) ⇒ a(d) = a(σ(d)) ∧ (σ(d) = d ⇒ a(d) = x(d))) ∧ (∀d:prod(num, num). d ∈ port_darts(W) ⇒ a(d) = a(τ(d)) ∧ (τ(d) = d ⇒ a(d) = x(d)))}} (Π_{v∈V ∪ W} w(v, λi:num. COND(i < 4, y((v, i)), 0))) = "+
				"Σ_{y∈{a:prod(num, num) → num | a ∈ port_states(port_darts(V) ∪ port_darts(W), m) ∧ (∀d:prod(num, num). d ∈ port_darts(V) ⇒ a(d) = a(σ(d)) ∧ (σ(d) = d ⇒ a(d) = x(d))) ∧ (∀d:prod(num, num). d ∈ port_darts(W) ⇒ a(d) = a(τ(d)) ∧ (τ(d) = d ⇒ a(d) = x(d)))}} (Π_{v∈V} w(v, λi:num. COND(i < 4, normalize_on(port_darts(V), 0, y, (v, i)), 0))) * "+
				"Π_{v∈W} w(v, λi:num. COND(i < 4, normalize_on(port_darts(W), 0, y, (v, i)), 0))",
			By(
				splitWeights,
				At(
					int_sum.Congruence.Inst[Fun[Prod[Nat, Nat], Nat]](),
					a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]](
						"{a:prod(num, num) → num | "+
							"    a ∈ port_states(port_darts(V) ∪ port_darts(W), m) ∧ "+
							"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ a(d) = a(σ(d)) ∧ (σ(d) = d ⇒ a(d) = x(d))) ∧ "+
							"    (∀d:prod(num, num). d ∈ port_darts(W) ⇒ a(d) = a(τ(d)) ∧ (τ(d) = d ⇒ a(d) = x(d)))}"),
					a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
						"λy:(prod(num, num) → num). "+
							"    (Π_{v∈V} w(v, λi:num. COND(i < 4, normalize_on(port_darts(V), 0, y, (v, i)), 0))) * "+
							"    Π_{v∈W} w(v, λi:num. COND(i < 4, normalize_on(port_darts(W), 0, y, (v, i)), 0))"),
					a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
						"λy:(prod(num, num) → num). Π_{v∈V ∪ W} w(v, λi:num. COND(i < 4, y((v, i)), 0))"))))
		a.Show(
			"the contraction of the combined map is the product of the two contractions",
			By(
				sameStates,
				factored,
				summedWeights,
				At(port_map.PortContractDef, V, σ, m, w, x),
				At(port_map.PortContractDef, W, τ, m, w, x),
				At(port_map.PortContractDef, a.TermAs[Set[Nat]]("V ∪ W"), combined, m, w, x)))
	})
}

// PortContractSewing — the contraction of two port maps sewn at an open dart
// of each is the sum, over the common label k of the sewn pair, of the
// products of the two contractions with both darts labelled k: cutting the
// sewn pair sums over its labels, a label on the pair is a common label below
// m, and with the pair cut the sewn map is the two maps side by side.
var PortContractSewing = portContractSewingThm{family.Add(registry.ProofEntry{
	Name: "PortContractSewing",
	Key:  "prop_4c27b5247e70ecf8",
	Build: family.Sections(Statement{
		Binders: "∀V W:set(num). " +
			"∀σ τ:(prod(num, num) → prod(num, num)). " +
			"∀p q:prod(num, num). " +
			"∀m:num. " +
			"∀w:(num → (num → num) → int). " +
			"∀x:(prod(num, num) → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_map_on(W, τ)",
			"disjoint(V, W)",
			"p ∈ port_open(V, σ)",
			"q ∈ port_open(W, τ)",
		},
		Conclusion: "port_contract(V ∪ W, «sewn map», m, w, x) = " +
			"Σ_{k<m} port_contract(V, σ, m, w, λd:prod(num, num). COND(d ∈ {p, q}, k, x(d))) * " +
			"port_contract(W, τ, m, w, λd:prod(num, num). COND(d ∈ {p, q}, k, x(d)))",
		Abbrev: Abbrev{
			{Name: "sewn map", Text: "λd:prod(num, num). " +
				"    COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d))))"},
		},
	}, portContractSewingSections),
})}

func portContractSewingSections(ctx *Script, headline string) *GoalStackNode {
	// With the sewn pair cut, the sewn map is σ on the darts of V and τ elsewhere.
	cutSewnMap := ctx.Lemma(Statement{
		Binders: "∀V W:set(num). ∀σ τ:(prod(num, num) → prod(num, num)). ∀p q:prod(num, num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"port_map_on(W, τ)",
			"disjoint(V, W)",
			"p ∈ port_open(V, σ)",
			"q ∈ port_open(W, τ)",
		},
		Conclusion: "(λd:prod(num, num). " +
			"    COND(d ∈ {p, q}, d, COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d)))))) = " +
			"λd:prod(num, num). COND(d ∈ port_darts(V), σ(d), τ(d))",
	},
		func(
			a *Argument,
			V, W *Expr[Set[Nat]],
			σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p, q *Expr[Prod[Nat, Nat]],
			mapV, mapW, disjoint, pOpen, qOpen Fact,
		) {
			pFixed := a.Have(
				"p is a dart of V that σ fixes",
				"p ∈ port_darts(V) ∧ σ(p) = p",
				BySets(pOpen, At(port_map.PortOpenDef, V, σ)))
			qFixed := a.Have(
				"q is a dart of W that τ fixes",
				"q ∈ port_darts(W) ∧ τ(q) = q",
				BySets(qOpen, At(port_map.PortOpenDef, W, τ)))
			offDarts := a.Have(
				"σ and τ fix the non-darts of V and of W",
				"(∀d:prod(num, num). d ∉ port_darts(V) ⇒ σ(d) = d) ∧ "+
					"(∀d:prod(num, num). d ∉ port_darts(W) ⇒ τ(d) = d)",
				By(mapV, mapW, port_map.PortMapOnDef))
			pointwise := a.Have(
				"at every dart the cut sewn map agrees with the combined map",
				"∀d:prod(num, num). "+
					"    COND(d ∈ {p, q}, d, COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d))))) = "+
					"    COND(d ∈ port_darts(V), σ(d), τ(d))",
				Derive(func(b *Argument) {
					d := b.FixAs[Prod[Nat, Nat]]("d")
					b.Cases(b.TermAs[Bool]("d = p"))
					b.When(
						"at p both maps fix p",
						func(c *Argument, atP Fact) {
							cut := c.Have(
								"p is one of the cut darts",
								"d ∈ {p, q}",
								BySets(atP))
							c.Show(
								"σ fixes p",
								By(Normalized, cut, atP, pFixed))
						})
					b.Otherwise(
						"off p",
						func(c *Argument, notP Fact) {
							c.Cases(c.TermAs[Bool]("d = q"))
							c.When(
								"at q both maps fix q, which is no dart of V",
								func(e *Argument, atQ Fact) {
									qOffV := e.Have(
										"q is not a dart of V, and d is cut",
										"q ∉ port_darts(V) ∧ d ∈ {p, q}",
										BySets(At(port_map.PortDartMember, V, q), At(port_map.PortDartMember, W, q), qFixed, atQ, disjoint))
									e.Show(
										"τ fixes q",
										By(Normalized, qOffV, atQ, qFixed))
								})
							c.Otherwise(
								"off the sewn pair the cut map is the sewn one",
								func(e *Argument, notQ Fact) {
									notCut := e.Have(
										"d is not cut",
										"d ∉ {p, q}",
										BySets(notP, notQ))
									e.Cases(e.TermAs[Bool]("fst(d) ∈ V"))
									e.When(
										"d sits at a vertex of V",
										func(f *Argument, atV Fact) {
											f.Cases(f.TermAs[Bool]("snd(d) < 4"))
											f.When(
												"a port of a vertex of V is a dart of V, where both maps read σ",
												func(g *Argument, port Fact) {
													dart := g.Have(
														"d is a dart of V",
														"d ∈ port_darts(V)",
														By(atV, port, At(port_map.PortDartMember, V, d)))
													g.Show(
														"both maps read σ at d",
														By(Normalized, notP, notQ, notCut, atV, dart))
												})
											f.Otherwise(
												"a non-port is a dart of neither part, fixed by both maps",
												func(g *Argument, noPort Fact) {
													neither := g.Have(
														"d is a dart of neither V nor W",
														"d ∉ port_darts(V) ∧ d ∉ port_darts(W)",
														By(noPort, At(port_map.PortDartMember, V, d), At(port_map.PortDartMember, W, d)))
													g.Show(
														"σ and τ both fix d",
														By(Normalized, notP, notQ, notCut, atV, neither, offDarts))
												})
										})
									e.Otherwise(
										"off V both maps read τ",
										func(f *Argument, offV Fact) {
											notDart := f.Have(
												"d is not a dart of V",
												"d ∉ port_darts(V)",
												By(offV, At(port_map.PortDartMember, V, d)))
											f.Show(
												"both maps read τ at d",
												By(Normalized, notP, notQ, notCut, offV, notDart))
										})
								})
						})
				}))
			a.Show(
				"so the two maps are equal",
				By(pointwise))
		})

	// The states on the pair {p, q} with one value at p and q are the constant
	// maps of their labels below m.
	commonLabelStates := ctx.Lemma("∀p q:prod(num, num). ∀m:num. "+
		"    (∀z:(prod(num, num) → num). "+
		"        z ∈ {z:prod(num, num) → num | z ∈ port_states({p, q}, m) ∧ z(p) = z(q)} ⇒ "+
		"        z(p) < m ∧ (λd:prod(num, num). COND(d ∈ {p, q}, z(p), 0)) = z) ∧ "+
		"    (∀k:num. "+
		"        k < m ⇒ "+
		"        (λd:prod(num, num). COND(d ∈ {p, q}, k, 0)) ∈ "+
		"        {z:prod(num, num) → num | z ∈ port_states({p, q}, m) ∧ z(p) = z(q)} ∧ "+
		"        COND(p ∈ {p, q}, k, 0) = k)",
		func(a *Argument, p, q *Expr[Prod[Nat, Nat]], m *Expr[Nat]) {
			pair := a.TermAs[Set[Prod[Nat, Nat]]]("{p, q}")
			a.Show(
				"a state constant on the pair is the constant map of its label, and each label below m gives one",
				SplitConj(
					Case(
						"a state constant on the pair is the constant map of its label below m",
						Derive(func(sub *Argument) {
							z := sub.FixAs[Fun[Prod[Nat, Nat], Nat]]("z")
							member := sub.Assume()
							constant := sub.Have(
								"z is a state of {p, q} with z(p) = z(q)",
								"z ∈ port_states({p, q}, m) ∧ z(p) = z(q)",
								BySets(member))
							coordinates := sub.Have(
								"so z is below m on the pair and zero off it",
								"(∀d:prod(num, num). d ∈ {p, q} ⇒ z(d) < m) ∧ (∀d:prod(num, num). d ∉ {p, q} ⇒ z(d) = 0)",
								By(constant, At(PortStatesMember, pair, m, z)))
							sub.Show(
								"its label is below m and it is the constant map of that label",
								SplitConj(
									Case(
										"the label z(p) lies below m",
										BySets(coordinates)),
									Case(
										"z is the constant map of z(p) on the pair",
										Derive(func(inner *Argument) {
											agree := inner.Have(
												"the two maps agree at every dart",
												"∀d:prod(num, num). COND(d ∈ {p, q}, z(p), 0) = z(d)",
												inner.ForEach(func(d *Expr[Prod[Nat, Nat]]) Action { return BySets(coordinates, constant) }))
											inner.Show(
												"so they are equal",
												By(agree))
										}))))
						})),
					Case(
						"each label below m gives a state constant on the pair",
						Derive(func(sub *Argument) {
							sub.FixAs[Nat]("k")
							below := sub.Assume()
							constantMap := sub.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). COND(d ∈ {p, q}, k, 0)")
							sub.Show(
								"the constant map of k is such a state, reading k at p",
								SplitConj(
									Case(
										"the constant map of k is a state constant on the pair",
										Derive(func(inner *Argument) {
											bounds := inner.Have(
												"it is below m on the pair and zero off it",
												"(∀d:prod(num, num). d ∈ {p, q} ⇒ COND(d ∈ {p, q}, k, 0) < m) ∧ "+
													"(∀d:prod(num, num). d ∉ {p, q} ⇒ COND(d ∈ {p, q}, k, 0) = 0)",
												BySets(below))
											state := inner.Have(
												"so it is a state of {p, q}",
												"(λd:prod(num, num). COND(d ∈ {p, q}, k, 0)) ∈ port_states({p, q}, m)",
												By(bounds, At(PortStatesMember, pair, m, constantMap)))
											inner.Show(
												"which takes one value at p and q",
												BySets(state))
										})),
									Case(
										"it reads k at p",
										BySets())))
						}))))
		})

	// Summing over the states constant on the pair is summing over their
	// common label below m.
	sumOverCommonLabel := ctx.Lemma("∀p q:prod(num, num). ∀m:num. ∀h:((prod(num, num) → num) → int). "+
		"    int_sum({z:prod(num, num) → num | z ∈ port_states({p, q}, m) ∧ z(p) = z(q)}, h) = "+
		"    Σ_{k<m} h(λd:prod(num, num). COND(d ∈ {p, q}, k, 0))",
		func(
			a *Argument,
			p, q *Expr[Prod[Nat, Nat]],
			m *Expr[Nat],
			h *Arrow[Fun[Prod[Nat, Nat], Nat], Int],
		) {
			bijection := a.Have(
				"the states constant on the pair correspond to their labels below m",
				"(∀z:(prod(num, num) → num). "+
					"    z ∈ {z:prod(num, num) → num | z ∈ port_states({p, q}, m) ∧ z(p) = z(q)} ⇒ "+
					"    z(p) < m ∧ (λd:prod(num, num). COND(d ∈ {p, q}, z(p), 0)) = z) ∧ "+
					"(∀k:num. "+
					"    k < m ⇒ "+
					"    (λd:prod(num, num). COND(d ∈ {p, q}, k, 0)) ∈ "+
					"    {z:prod(num, num) → num | z ∈ port_states({p, q}, m) ∧ z(p) = z(q)} ∧ "+
					"    COND(p ∈ {p, q}, k, 0) = k)",
				By(At(commonLabelStates, p, q, m)))
			labelsGiveStates := a.Have(
				"each label below m gives a state constant on the pair, reading that label at p",
				Statement{
					Binders: "∀k:num.",
					Hypotheses: []string{
						"k ∈ {i:num | i < m}",
					},
					Conclusion: "(λd:prod(num, num). COND(d ∈ {p, q}, k, 0)) ∈ " +
						"{z:prod(num, num) → num | z ∈ port_states({p, q}, m) ∧ z(p) = z(q)} ∧ " +
						"COND(p ∈ {p, q}, k, 0) = k",
				},
				BySets(bijection))
			statesGiveLabels := a.Have(
				"each state constant on the pair has its label below m and is the constant map of it",
				Statement{
					Binders: "∀z:(prod(num, num) → num).",
					Hypotheses: []string{
						"z ∈ {z:prod(num, num) → num | z ∈ port_states({p, q}, m) ∧ z(p) = z(q)}",
					},
					Conclusion: "z(p) ∈ {i:num | i < m} ∧ " +
						"(λd:prod(num, num). COND(d ∈ {p, q}, z(p), 0)) = z ∧ " +
						"h(λd:prod(num, num). COND(d ∈ {p, q}, z(p), 0)) = h(z)",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Prod[Nat, Nat], Nat]]("z")
					member := b.Assume()
					label := b.Have(
						"z(p) lies below m and z is its constant map",
						"z(p) < m ∧ (λd:prod(num, num). COND(d ∈ {p, q}, z(p), 0)) = z",
						By(member, bijection))
					inRange := b.Have(
						"so z(p) is an index below m",
						"z(p) ∈ {i:num | i < m}",
						BySets(label))
					b.Show(
						"and h reads z there",
						By(label, inRange))
				}))
			a.Show(
				"a monoidal sum is reindexed along the bijection between the states and their labels",
				Unfold(int_sum.IntSumDef),
				By(
					statesGiveLabels,
					labelsGiveStates,
					int_ring.MonoidalAdd,
					At(
						monoidal.Reindex.Inst(
							TypeBinder.BindA[Fun[Prod[Nat, Nat], Nat]](), TypeBinder.BindB[Int](), TypeBinder.BindC[Nat]()),
						a.TermAs[Op[Int]]("int_add"),
						a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]](
							"{z:prod(num, num) → num | z ∈ port_states({p, q}, m) ∧ z(p) = z(q)}"),
						a.TermAs[Set[Nat]]("{i:num | i < m}"),
						h,
						a.TermAs[Fun[Nat, Int]]("λk:num. h(λd:prod(num, num). COND(d ∈ {p, q}, k, 0))"),
						a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Nat]]("λz:(prod(num, num) → num). z(p)"),
						a.TermAs[Fun2[Nat, Prod[Nat, Nat], Nat]]("λk:num. λd:prod(num, num). COND(d ∈ {p, q}, k, 0)"))))
		})

	return ctx.Theorem(headline, func(
		a *Argument,
		V, W *Expr[Set[Nat]],
		σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p, q *Expr[Prod[Nat, Nat]],
		m *Expr[Nat],
		w *Arrow2[Nat, Fun[Nat, Nat], Int],
		x *Arrow[Prod[Nat, Nat], Nat],
		mapV, mapW, disjoint, pOpen, qOpen Fact,
	) {
		union := a.TermAs[Set[Nat]]("V ∪ W")
		sewn := a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«sewn map»")
		cutIsCombined := a.Have(
			"with the sewn pair cut, the sewn map is σ on the darts of V and τ elsewhere",
			"(λd:prod(num, num). "+
				"    COND(d ∈ {p, q}, d, COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d)))))) = "+
				"λd:prod(num, num). COND(d ∈ port_darts(V), σ(d), τ(d))",
			By(mapV, mapW, disjoint, pOpen, qOpen, At(cutSewnMap, V, W, σ, τ, p, q)))
		pFixed := a.Have(
			"p is a dart of V that σ fixes",
			"p ∈ port_darts(V) ∧ σ(p) = p",
			BySets(pOpen, At(port_map.PortOpenDef, V, σ)))
		qFixed := a.Have(
			"q is a dart of W that τ fixes",
			"q ∈ port_darts(W) ∧ τ(q) = q",
			BySets(qOpen, At(port_map.PortOpenDef, W, τ)))
		apart := a.Have(
			"V and W do not meet",
			"V ∩ W = ∅",
			BySets(disjoint))
		sewnMap := a.Have(
			"the sewn map is a port map on V ∪ W",
			"port_map_on(V ∪ W, «sewn map»)",
			By(mapV, mapW, apart, pOpen, qOpen, At(port_map.PortMapJoin, V, W, σ, τ, p, q)))
		distinct := a.Have(
			"p and q sit at vertices of the disjoint V and W, so differ",
			"p ≠ q",
			BySets(
				disjoint,
				pFixed,
				qFixed,
				At(port_map.PortDartMember, V, p),
				At(port_map.PortDartMember, W, q)))
		unionDarts := a.Have(
			"p and q are darts of V ∪ W",
			"p ∈ port_darts(V ∪ W) ∧ q ∈ port_darts(V ∪ W)",
			BySets(
				pFixed,
				qFixed,
				At(port_map.PortDartMember, V, p),
				At(port_map.PortDartMember, W, q),
				At(port_map.PortDartMember, union, p),
				At(port_map.PortDartMember, union, q)))
		paired := a.Have(
			"the sewn map pairs p with q, so neither is open",
			"{p, q} ⊆ port_darts(V ∪ W) ∖ port_open(V ∪ W, «sewn map»)",
			BySets(unionDarts, distinct, At(port_map.PortOpenDef, union, sewn)))
		swapped := a.Have(
			"the sewn map swaps p and q",
			"image(«sewn map», {p, q}) = {p, q}",
			BySets())
		cut := a.Have(
			"cutting the sewn pair sums the cut contraction over the labels of the pair",
			"port_contract(V ∪ W, «sewn map», m, w, x) = "+
				"Σ_{z∈{z:prod(num, num) → num | z ∈ port_states({p, q}, m) ∧ (∀d:prod(num, num). d ∈ {p, q} ⇒ z(d) = z(COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d))))))}} port_contract(V ∪ W, λd:prod(num, num). COND(d ∈ {p, q}, d, COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d))))), m, w, λd:prod(num, num). COND(d ∈ {p, q}, z(d), x(d)))",
			By(
				sewnMap,
				paired,
				swapped,
				At(port_map.PortContraction, union, sewn, m, w, x, a.TermAs[Set[Prod[Nat, Nat]]]("{p, q}"))))
		samePairLabels := a.Have(
			"a labelling of the pair compatible with the sewn map gives p and q one label",
			"{z:prod(num, num) → num | "+
				"    z ∈ port_states({p, q}, m) ∧ "+
				"    (∀d:prod(num, num). "+
				"        d ∈ {p, q} ⇒ z(d) = z(COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d))))))} = "+
				"{z:prod(num, num) → num | z ∈ port_states({p, q}, m) ∧ z(p) = z(q)}",
			Derive(func(b *Argument) {
				members := b.Have(
					"the two conditions agree for every labelling",
					"∀z:(prod(num, num) → num). "+
						"    z ∈ "+
						"    {z:prod(num, num) → num | "+
						"        z ∈ port_states({p, q}, m) ∧ "+
						"        (∀d:prod(num, num). "+
						"            d ∈ {p, q} ⇒ "+
						"            z(d) = z(COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d))))))} ⇔ "+
						"    z ∈ {z:prod(num, num) → num | z ∈ port_states({p, q}, m) ∧ z(p) = z(q)}",
					b.ForEach(func(z *Expr[Fun[Prod[Nat, Nat], Nat]]) Action { return BySets() }))
				b.Show(
					"sets with the same members are equal",
					By(
						members,
						set_basic.Extension.At(
							b.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]](
								"{z:prod(num, num) → num | "+
									"    z ∈ port_states({p, q}, m) ∧ "+
									"    (∀d:prod(num, num). "+
									"        d ∈ {p, q} ⇒ z(d) = z(COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d))))))}"),
							b.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]](
								"{z:prod(num, num) → num | z ∈ port_states({p, q}, m) ∧ z(p) = z(q)}"))))
			}))
		byLabel := a.Have(
			"a labelling with one label on the pair is the constant map of a label below m",
			"Σ_{z∈{z:prod(num, num) → num | z ∈ port_states({p, q}, m) ∧ z(p) = z(q)}} port_contract(V ∪ W, λd:prod(num, num). COND(d ∈ {p, q}, d, COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d))))), m, w, λd:prod(num, num). COND(d ∈ {p, q}, z(d), x(d))) = "+
				"Σ_{k<m} port_contract(V ∪ W, λd:prod(num, num). COND(d ∈ {p, q}, d, COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d))))), m, w, λd:prod(num, num). COND(d ∈ {p, q}, COND(d ∈ {p, q}, k, 0), x(d)))",
			By(At(
				sumOverCommonLabel,
				p,
				q,
				m,
				a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
					"λz:(prod(num, num) → num). "+
						"    port_contract(V ∪ W, "+
						"        λd:prod(num, num). "+
						"            COND(d ∈ {p, q}, d, COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d))))), "+
						"        m, "+
						"        w, "+
						"        λd:prod(num, num). COND(d ∈ {p, q}, z(d), x(d)))"))))
		factorsAtLabel := a.Have(
			"at each common label the cut contraction is the product of the two contractions",
			Statement{
				Binders: "∀k:num.",
				Hypotheses: []string{
					"k < m",
				},
				Conclusion: "port_contract(V ∪ W, " +
					"    λd:prod(num, num). " +
					"        COND(d ∈ {p, q}, d, COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d))))), " +
					"    m, " +
					"    w, " +
					"    λd:prod(num, num). COND(d ∈ {p, q}, COND(d ∈ {p, q}, k, 0), x(d))) = " +
					"port_contract(V, σ, m, w, λd:prod(num, num). COND(d ∈ {p, q}, k, x(d))) * " +
					"port_contract(W, τ, m, w, λd:prod(num, num). COND(d ∈ {p, q}, k, x(d)))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("k")
				b.Assume()
				boundary := b.Have(
					"the boundary labels read k on the pair and x elsewhere",
					"(λd:prod(num, num). COND(d ∈ {p, q}, COND(d ∈ {p, q}, k, 0), x(d))) = "+
						"λd:prod(num, num). COND(d ∈ {p, q}, k, x(d))",
					Derive(func(c *Argument) {
						pointwise := c.Have(
							"at every dart the two labellings agree",
							"∀d:prod(num, num). COND(d ∈ {p, q}, COND(d ∈ {p, q}, k, 0), x(d)) = COND(d ∈ {p, q}, k, x(d))",
							Derive(func(e *Argument) {
								e.FixAs[Prod[Nat, Nat]]("d")
								e.Cases(e.TermAs[Bool]("d ∈ {p, q}"))
								e.When(
									"on the pair both read k",
									func(f *Argument, onPair Fact) {
										f.Show(
											"the inner condition holds too",
											By(onPair))
									})
								e.Otherwise(
									"off the pair both read x",
									func(f *Argument, offPair Fact) {
										f.Show(
											"the outer condition fails",
											By(offPair))
									})
							}))
						c.Show(
							"so the labellings are equal",
							By(pointwise))
					}))
				product := b.Have(
					"the contraction of the two maps side by side is the product of their contractions",
					"port_contract(V ∪ W, "+
						"    λd:prod(num, num). COND(d ∈ port_darts(V), σ(d), τ(d)), "+
						"    m, "+
						"    w, "+
						"    λd:prod(num, num). COND(d ∈ {p, q}, k, x(d))) = "+
						"port_contract(V, σ, m, w, λd:prod(num, num). COND(d ∈ {p, q}, k, x(d))) * "+
						"port_contract(W, τ, m, w, λd:prod(num, num). COND(d ∈ {p, q}, k, x(d)))",
					By(
						mapV,
						mapW,
						disjoint,
						At(
							PortContractDisjointUnion,
							V,
							W,
							σ,
							τ,
							m,
							w,
							b.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). COND(d ∈ {p, q}, k, x(d))"))))
				b.Show(
					"with the pair cut the sewn map is the two maps side by side",
					By(boundary, cutIsCombined, product))
			}))
		summed := a.Have(
			"so the sums over the common labels agree",
			"Σ_{k<m} port_contract(V ∪ W, λd:prod(num, num). COND(d ∈ {p, q}, d, COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d))))), m, w, λd:prod(num, num). COND(d ∈ {p, q}, COND(d ∈ {p, q}, k, 0), x(d))) = "+
				"Σ_{k<m} port_contract(V, σ, m, w, λd:prod(num, num). COND(d ∈ {p, q}, k, x(d))) * "+
				"port_contract(W, τ, m, w, λd:prod(num, num). COND(d ∈ {p, q}, k, x(d)))",
			By(
				factorsAtLabel,
				At(
					int_sum.Congruence.Inst[Nat](),
					a.TermAs[Set[Nat]]("{i:num | i < m}"),
					a.TermAs[Fun[Nat, Int]](
						"λk:num. "+
							"    port_contract(V, σ, m, w, λd:prod(num, num). COND(d ∈ {p, q}, k, x(d))) * "+
							"    port_contract(W, τ, m, w, λd:prod(num, num). COND(d ∈ {p, q}, k, x(d)))"),
					a.TermAs[Fun[Nat, Int]](
						"λk:num. "+
							"    port_contract(V ∪ W, "+
							"        λd:prod(num, num). "+
							"            COND(d ∈ {p, q}, d, COND(d = p, q, COND(d = q, p, COND(fst(d) ∈ V, σ(d), τ(d))))), "+
							"        m, "+
							"        w, "+
							"        λd:prod(num, num). COND(d ∈ {p, q}, COND(d ∈ {p, q}, k, 0), x(d)))"))))
		a.Show(
			"the sewn contraction sums the products of the two contractions over the common label",
			By(samePairLabels, byLabel, summed, cut))
	})
}

// PortContractOpenLabels — a contraction reads its boundary labels only at the
// open darts: two labelings agreeing there pin the same compatible states.
var PortContractOpenLabels = portContractOpenLabelsThm{family.Add(registry.ProofEntry{
	Name: "PortContractOpenLabels",
	Key:  "prop_c3dd39f7d84ed4f2",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀m:num. " +
			"∀f:(num → (num → num) → int). " +
			"∀x y:(prod(num, num) → num).",
		Hypotheses: []string{
			"∀d:prod(num, num). d ∈ port_open(V, σ) ⇒ x(d) = y(d)",
		},
		Conclusion: "port_contract(V, σ, m, f, x) = port_contract(V, σ, m, f, y)",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			m *Expr[Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			x, y *Arrow[Prod[Nat, Nat], Nat],
			agree Fact,
		) {
			sameStates := a.Have(
				"a state is pinned to the labels only at the open darts, where x and y agree",
				"{z:prod(num, num) → num | "+
					"    z ∈ port_states(port_darts(V), m) ∧ "+
					"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ z(d) = z(σ(d)) ∧ (σ(d) = d ⇒ z(d) = x(d)))} = "+
					"{z:prod(num, num) → num | "+
					"    z ∈ port_states(port_darts(V), m) ∧ "+
					"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ z(d) = z(σ(d)) ∧ (σ(d) = d ⇒ z(d) = y(d)))}",
				Unfold(port_map.PortOpenDef),
				BySets(agree))
			a.Show(
				"so both contractions sum the same weights over the same states",
				Unfold(port_map.PortContractDef),
				By(sameStates))
		}),
})}

// PortContractOpenCongruence — a contraction reads each table only at the labellings that agree
// with the boundary at the open darts of its vertex: tables agreeing there give the same
// contraction. At a state every open dart carries its boundary label, so at every vertex the two
// tables are read where they agree, and the states have equal products.
var PortContractOpenCongruence = portContractOpenCongruenceThm{family.Add(registry.ProofEntry{
	Name: "PortContractOpenCongruence",
	Key:  "prop_5db18a710e7cbfdc",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀m:num. " +
			"∀f g:(num → (num → num) → int). " +
			"∀z:(prod(num, num) → num).",
		Hypotheses: []string{
			"∀v:num. ∀y:(num → num). " +
				"    v ∈ V ∧ (∀p:num. p < 4 ∧ (v, p) ∈ port_open(V, σ) ⇒ y(p) = z((v, p))) ⇒ f(v, y) = g(v, y)",
		},
		Conclusion: "port_contract(V, σ, m, f, z) = port_contract(V, σ, m, g, z)",
		Abbrev: Abbrev{
			{Name: "row", Text: "λv:num. λy:(prod(num, num) → num). λi:num. COND(i < 4, y((v, i)), 0)"},
		},
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			m *Expr[Nat],
			f, g *Arrow2[Nat, Fun[Nat, Nat], Int],
			z *Arrow[Prod[Nat, Nat], Nat],
			agree Fact,
		) {
			weights := a.Have(
				"at every state the tables of f and of g have the same product",
				Statement{
					Binders: "∀y:(prod(num, num) → num).",
					Hypotheses: []string{
						"∀e:prod(num, num). e ∈ port_darts(V) ⇒ y(e) = y(σ(e)) ∧ (σ(e) = e ⇒ y(e) = z(e))",
					},
					Conclusion: "Π_{v∈V} f(v, «row»(v, y)) = Π_{v∈V} g(v, «row»(v, y))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
					state := b.Assume()
					tables := b.Have(
						"f and g agree at every vertex of V, read at the state",
						"∀v:num. v ∈ V ⇒ f(v, «row»(v, y)) = g(v, «row»(v, y))",
						Derive(func(c *Argument) {
							v := c.FixAs[Nat]("v")
							vertex := c.Assume()
							boundary := c.Have(
								"the state reads the boundary label at every open dart of v",
								"∀p:num. p < 4 ∧ (v, p) ∈ port_open(V, σ) ⇒ COND(p < 4, y((v, p)), 0) = z((v, p))",
								Derive(func(e *Argument) {
									e.FixAs[Nat]("p")
									port := e.Conjuncts(
										e.Assume(),
										"p is a port",
										"the dart (v, p) is open")
									dart := e.TermAs[Prod[Nat, Nat]]("(v, p)")
									e.Show(
										"an open dart is a dart of V that σ leaves fixed",
										By(state.At(dart), port[0], e.Unfolded(port[1], port_map.PortOpenDef)))
								}))
							c.Show(
								"so f and g are read where they agree",
								By(agree.At(v, c.TermAs[Fun[Nat, Nat]]("«row»(v, y)")), boundary, vertex))
						}))
					b.Show(
						"so the two products have equal factors",
						Unfold(int_product.IntProductDef),
						By(
							tables,
							monoidal.Congruence.At(
								b.TermAs[Op[Int]]("int_mul"),
								V,
								b.TermAs[Fun[Nat, Int]]("λv:num. f(v, «row»(v, y))"),
								b.TermAs[Fun[Nat, Int]]("λv:num. g(v, «row»(v, y))")),
							int_ring.MonoidalMul))
				}))
			a.Show(
				"so the two contractions sum equal products over the same states",
				Unfold(port_map.PortContractDef),
				By(weights, int_sum.Congruence))
		}),
})}

// PortContractTruncate — tables cut to 0 wherever a port label reaches 2^h contract over any
// wider alphabet 2^H as the tables themselves contract over 2^h. A state below 2^H that is not
// below 2^h labels some dart at least 2^h, so the cut table of that dart's vertex reads 0 and the
// state's product vanishes; on the states below 2^h every label is below 2^h, where the cut
// tables are the tables.
var PortContractTruncate = portContractTruncateThm{family.Add(registry.ProofEntry{
	Name: "PortContractTruncate",
	Key:  "prop_62421f5f589bb38",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀h H:num. " +
			"∀f:(num → (num → num) → int). " +
			"∀z:(prod(num, num) → num).",
		Hypotheses: []string{
			"finite(V)",
			"h ≤ H",
		},
		Conclusion: "port_contract(V, σ, 2 ^ H, «cut», z) = port_contract(V, σ, 2 ^ h, f, z)",
		Abbrev: Abbrev{
			{Name: "cut", Text: "λv:num. λy:(num → num). COND(∀i:num. i < 4 ⇒ y(i) < 2 ^ h, f(v, y), 0)"},
			{Name: "row", Text: "λv:num. λy:(prod(num, num) → num). λi:num. COND(i < 4, y((v, i)), 0)"},
			{Name: "narrow states", Text: "{y:prod(num, num) → num | " +
				"    y ∈ port_states(port_darts(V), 2 ^ h) ∧ " +
				"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ y(d) = y(σ(d)) ∧ (σ(d) = d ⇒ y(d) = z(d)))}"},
			{Name: "wide states", Text: "{y:prod(num, num) → num | " +
				"    y ∈ port_states(port_darts(V), 2 ^ H) ∧ " +
				"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ y(d) = y(σ(d)) ∧ (σ(d) = d ⇒ y(d) = z(d)))}"},
		},
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			h, H *Expr[Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			z *Arrow[Prod[Nat, Nat], Nat],
			finite, wider Fact,
		) {
			darts := a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)")
			narrow := a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«narrow states»")
			wide := a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«wide states»")
			cutWeight := a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
				"λy:(prod(num, num) → num). Π_{v∈V} «cut»(v, «row»(v, y))")
			highLabel := a.Have(
				"a state below 2^H that is not below 2^h labels some dart at least 2^h",
				Statement{
					Binders: "∀y:(prod(num, num) → num).",
					Hypotheses: []string{
						"y ∈ port_states(port_darts(V), 2 ^ H)",
						"y ∉ port_states(port_darts(V), 2 ^ h)",
					},
					Conclusion: "∃d:prod(num, num). d ∈ port_darts(V) ∧ 2 ^ h ≤ y(d)",
				},
				By(PortStatesMember, nat_order.NotLessThan))
			vanishes := a.Have(
				"at such a state the cut table of that dart's vertex reads 0, so the product vanishes",
				Statement{
					Binders: "∀y:(prod(num, num) → num).",
					Hypotheses: []string{
						"∃d:prod(num, num). d ∈ port_darts(V) ∧ 2 ^ h ≤ y(d)",
					},
					Conclusion: "Π_{v∈V} «cut»(v, «row»(v, y)) = 0",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
					d, high := b.UnpackAs[Prod[Nat, Nat]](b.Assume(), "d")
					b.Show(
						"the factor at the vertex fst(d) is 0",
						By(
							finite,
							high,
							port_map.PortDartMember.At(V, d),
							pairs.PairEta.At(d),
							int_bounds.IntProductZero.At(
								V,
								b.TermAs[Nat]("fst(d)"),
								b.TermAs[Fun[Nat, Int]]("λv:num. «cut»(v, «row»(v, y))")),
							nat_order.NotLessThan))
				}))
			agree := a.Have(
				"at a state below 2^h the cut tables are the tables",
				Statement{
					Binders:    "∀y:(prod(num, num) → num).",
					Hypotheses: []string{"y ∈ port_states(port_darts(V), 2 ^ h)"},
					Conclusion: "Π_{v∈V} «cut»(v, «row»(v, y)) = Π_{v∈V} f(v, «row»(v, y))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
					state := b.Assume()
					tables := b.Have(
						"every vertex of V reads its four labels below 2^h",
						"∀v:num. v ∈ V ⇒ «cut»(v, «row»(v, y)) = f(v, «row»(v, y))",
						Derive(func(c *Argument) {
							v := c.FixAs[Nat]("v")
							vertex := c.Assume()
							below := c.Have(
								"the four labels at v are labels of darts of V",
								"∀i:num. i < 4 ⇒ COND(i < 4, y((v, i)), 0) < 2 ^ h",
								By(
									state,
									vertex,
									PortStatesMember.At(darts, c.TermAs[Nat]("2 ^ h"), y),
									At(port_map.PortDartAt, V, v)))
							c.Show(
								"so the cut keeps the table at v",
								By(below))
						}))
					b.Show(
						"so the two products have equal factors",
						Unfold(int_product.IntProductDef),
						By(
							tables,
							monoidal.Congruence.At(
								b.TermAs[Op[Int]]("int_mul"),
								V,
								b.TermAs[Fun[Nat, Int]]("λv:num. «cut»(v, «row»(v, y))"),
								b.TermAs[Fun[Nat, Int]]("λv:num. f(v, «row»(v, y))")),
							int_ring.MonoidalMul))
				}))
			widens := a.Have(
				"a state below 2^h is a state below 2^H",
				Statement{
					Binders:    "∀y:(prod(num, num) → num).",
					Hypotheses: []string{"y ∈ port_states(port_darts(V), 2 ^ h)"},
					Conclusion: "y ∈ port_states(port_darts(V), 2 ^ H)",
				},
				By(wider, nat_order.PowTwoMonotone.At(h, H), PortStatesMember, nat_order.LessThanLessEqTrans))
			a.Show(
				"the wide contraction sums over the narrow states alone, where the cut tables are the tables",
				Unfold(port_map.PortContractDef),
				Derive(func(b *Argument) {
					kept := b.Have(
						"on the narrow states the cut weights are the weights",
						"Σ_{y∈«narrow states»} Π_{v∈V} f(v, «row»(v, y)) = "+
							"Σ_{y∈«narrow states»} Π_{v∈V} «cut»(v, «row»(v, y))",
						By(
							agree,
							int_sum.Congruence.At(
								narrow,
								b.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
									"λy:(prod(num, num) → num). Π_{v∈V} f(v, «row»(v, y))"),
								cutWeight)))
					dropped := b.Have(
						"the wide states that are not narrow weigh 0",
						Statement{
							Binders: "∀y:(prod(num, num) → num).",
							Hypotheses: []string{
								"y ∈ «wide states»",
								"y ∉ «narrow states»",
							},
							Conclusion: "Π_{v∈V} «cut»(v, «row»(v, y)) = 0",
						},
						By(vanishes, highLabel))
					among := b.Have(
						"the narrow states are among the wide ones",
						"«narrow states» ⊆ «wide states»",
						BySets(widens))
					b.Show(
						"so both contractions sum the same weights",
						By(kept, among, dropped, int_sum.Superset.At(narrow, wide, cutWeight)))
				}))
		}),
})}

// PortContractBound — a contraction over the alphabet below 2^h of tables bounded by 2^h is at
// most 2^(5h·card(V)) in size: it sums over at most (2^h)^(4·card(V)) states, the labelings of
// the 4·card(V) darts below 2^h, a product of card(V) tables each, at most (2^h)^card(V).
var PortContractBound = portContractBoundThm{family.Add(registry.ProofEntry{
	Name: "PortContractBound",
	Key:  "prop_c8593c5b155fe486",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀h:num. " +
			"∀f:(num → (num → num) → int). " +
			"∀z:(prod(num, num) → num).",
		Hypotheses: []string{
			"finite(V)",
			"∀v:num. ∀y:(num → num). v ∈ V ⇒ |f(v, y)| ≤ 2 ^ h",
		},
		Conclusion: "|port_contract(V, σ, 2 ^ h, f, z)| ≤ 2 ^ (5 * h * card(V))",
		Abbrev: Abbrev{
			{Name: "row", Text: "λv:num. λy:(prod(num, num) → num). λi:num. COND(i < 4, y((v, i)), 0)"},
			{Name: "states", Text: "{y:prod(num, num) → num | " +
				"    y ∈ port_states(port_darts(V), 2 ^ h) ∧ " +
				"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ y(d) = y(σ(d)) ∧ (σ(d) = d ⇒ y(d) = z(d)))}"},
		},
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			h *Expr[Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			z *Arrow[Prod[Nat, Nat], Nat],
			finite, bounded Fact,
		) {
			darts := a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)")
			labelings := a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("port_states(port_darts(V), 2 ^ h)")
			states := a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«states»")
			count := a.Conjuncts(
				a.Have(
					"the labelings of the 4·card(V) darts below 2^h are 2^(4·card(V)·h) in number",
					"finite(port_states(port_darts(V), 2 ^ h)) ∧ "+
						"card(port_states(port_darts(V), 2 ^ h)) = 2 ^ (4 * card(V) * h)",
					Simp(Fwd(port_map.PortStatesDef)),
					ByArith(
						finite,
						port_map.PortDartCount.At(V),
						nat_sum.SumConst.At(darts, h),
						int_bounds.BoundedAssignmentsSize.At(
							darts, a.TermAs[Fun[Prod[Nat, Nat], Nat]]("λd:prod(num, num). h")),
						cardinality.HasSizeDef)),
				"there are finitely many labelings",
				"there are 2^(4·card(V)·h) of them")
			a.Show(
				"the contraction sums, over at most that many states, products of card(V) tables",
				Unfold(port_map.PortContractDef),
				Derive(func(b *Argument) {
					among := b.Have(
						"the states of the contraction are labelings",
						"«states» ⊆ port_states(port_darts(V), 2 ^ h)",
						BySets())
					term := b.Have(
						"each state contributes a product of card(V) tables, at most (2^h)^card(V)",
						"∀y:(prod(num, num) → num). |Π_{v∈V} f(v, «row»(v, y))| ≤ &(2 ^ h) ^ card(V)",
						Derive(func(c *Argument) {
							c.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
							c.Show(
								"every table is at most 2^h",
								ByArith(
									finite,
									bounded,
									int_bounds.IntProductAbsBound.At(
										V,
										c.TermAs[Fun[Nat, Int]]("λv:num. f(v, «row»(v, y))"),
										c.TermAs[Int]("&(2 ^ h)"))))
						}))
					exponent := b.Have(
						"5h·card(V) is 4·card(V)·h + h·card(V)",
						"5 * h * card(V) = 4 * card(V) * h + h * card(V)",
						ByArith())
					power := b.Have(
						"so 2^(5h·card(V)) is 2^(4·card(V)·h) times (2^h)^card(V)",
						"2 ^ (5 * h * card(V)) = 2 ^ (4 * card(V) * h) * (2 ^ h) ^ card(V)",
						exponent.Rw(),
						Simp(Fwd(nat_arith.PowAdd), Fwd(nat_arith.PowPow)),
						Refl())
					total := b.Have(
						"the states, at most 2^(4·card(V)·h), times the bound on each product, are at most 2^(5h·card(V))",
						"card(«states») * (2 ^ h) ^ card(V) ≤ 2 ^ (5 * h * card(V))",
						ByArith(count[0], among, count[1], power, cardinality.CardSubset.At(states, labelings)))
					b.Show(
						"so the sum is at most 2^(5h·card(V))",
						ByArith(
							count[0],
							among,
							term,
							total,
							finite_set.FiniteSubset.At(states, labelings),
							int_bounds.IntSumAbsBound.At(
								states,
								b.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
									"λy:(prod(num, num) → num). Π_{v∈V} f(v, «row»(v, y))"),
								b.TermAs[Int]("&(2 ^ h) ^ card(V)")),
							int_pow.OfNumPow.At(b.TermAs[Nat]("2 ^ h"), b.TermAs[Nat]("card(V)"))))
				}))
		}),
})}

// PortContractOpenVanishing — a contraction vanishes once the table at the vertex of an open dart
// reads 0 at every labelling that gives the dart its boundary label. Every state of the
// contraction labels the open dart by the boundary, so the factor of that vertex is 0 in the
// product of every state.
var PortContractOpenVanishing = portContractOpenVanishingThm{family.Add(registry.ProofEntry{
	Name: "PortContractOpenVanishing",
	Key:  "prop_510e79b8f838b5f",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀m:num. " +
			"∀f:(num → (num → num) → int). " +
			"∀z:(prod(num, num) → num). " +
			"∀d:prod(num, num).",
		Hypotheses: []string{
			"finite(V)",
			"d ∈ port_open(V, σ)",
			"∀y:(num → num). y(snd(d)) = z(d) ⇒ f(fst(d), y) = 0",
		},
		Conclusion: "port_contract(V, σ, m, f, z) = 0",
		Abbrev: Abbrev{
			{Name: "row", Text: "λv:num. λy:(prod(num, num) → num). λi:num. COND(i < 4, y((v, i)), 0)"},
		},
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			m *Expr[Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			z *Arrow[Prod[Nat, Nat], Nat],
			d *Expr[Prod[Nat, Nat]],
			finite, open, dead Fact,
		) {
			dart := a.Have(
				"d is a dart of V that σ leaves fixed, at a vertex of V and a port below 4",
				"fst(d) ∈ V ∧ snd(d) < 4 ∧ σ(d) = d ∧ d ∈ port_darts(V)",
				By(a.Unfolded(open, port_map.PortOpenDef), port_map.PortDartMember.At(V, d)))
			vanishes := a.Have(
				"every state labels d by z(d), so the factor of the vertex of d is 0",
				Statement{
					Binders: "∀y:(prod(num, num) → num).",
					Hypotheses: []string{
						"∀e:prod(num, num). e ∈ port_darts(V) ⇒ y(e) = y(σ(e)) ∧ (σ(e) = e ⇒ y(e) = z(e))",
					},
					Conclusion: "Π_{v∈V} f(v, «row»(v, y)) = 0",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
					state := b.Assume()
					b.Show(
						"the factor at fst(d) reads the label z(d) at the port of d",
						By(
							finite,
							dead,
							state,
							dart,
							int_bounds.IntProductZero.At(
								V,
								b.TermAs[Nat]("fst(d)"),
								b.TermAs[Fun[Nat, Int]]("λv:num. f(v, «row»(v, y))")),
							pairs.PairEta.At(d)))
				}))
			a.Show(
				"so the contraction is a sum of zeros",
				Unfold(port_map.PortContractDef),
				By(vanishes, int_sum.Vanish))
		}),
})}

// PortContractWiden — tables that vanish wherever a port label reaches 2^w contract over any wider
// alphabet 2^h as they do over 2^w. Such tables are their own cut at 2^w, and the cut tables
// contract over the wider alphabet as the tables do over 2^w (PortContractTruncate).
var PortContractWiden = portContractWidenThm{family.Add(registry.ProofEntry{
	Name: "PortContractWiden",
	Key:  "prop_b6d056b59364a2b9",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀w h:num. " +
			"∀f:(num → (num → num) → int). " +
			"∀z:(prod(num, num) → num).",
		Hypotheses: []string{
			"finite(V)",
			"w ≤ h",
			"∀v:num. ∀y:(num → num). ∀p:num. v ∈ V ∧ p < 4 ∧ 2 ^ w ≤ y(p) ⇒ f(v, y) = 0",
		},
		Conclusion: "port_contract(V, σ, 2 ^ h, f, z) = port_contract(V, σ, 2 ^ w, f, z)",
		Abbrev: Abbrev{
			{Name: "cut", Text: "λv:num. λy:(num → num). COND(∀i:num. i < 4 ⇒ y(i) < 2 ^ w, f(v, y), 0)"},
		},
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			w, h *Expr[Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Int],
			z *Arrow[Prod[Nat, Nat], Nat],
			finite, wider, vanishing Fact,
		) {
			own := a.Have(
				"the tables are their own cut at 2^w",
				"∀v:num. ∀y:(num → num). v ∈ V ⇒ f(v, y) = «cut»(v, y)",
				By(vanishing, nat_order.NotLessThan))
			a.Show(
				"so they contract over 2^h as their cut does, and the cut as they do over 2^w",
				By(
					finite,
					own,
					wider,
					At(
						PortContractOpenCongruence,
						V,
						σ,
						a.TermAs[Nat]("2 ^ h"),
						f,
						a.TermAs[Fun2[Nat, Fun[Nat, Nat], Int]]("«cut»"),
						z),
					PortContractTruncate.At(V, σ, w, h, f, z)))
		}),
})}
