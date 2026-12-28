package disk_value

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// PortContractMapCongruence — a contraction reads its port map on the darts of its vertices only:
// two maps that agree on those darts admit the same labellings, and so have one contraction.
var PortContractMapCongruence = portContractMapCongruenceThm{family.Add(registry.ProofEntry{
	Name: "PortContractMapCongruence",
	Key:  "prop_b446bad44b3356b4",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ τ:(prod(num, num) → prod(num, num)). " +
			"∀m:num. " +
			"∀w:(num → (num → num) → int). " +
			"∀x:(prod(num, num) → num).",
		Hypotheses: []string{
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ σ(d) = τ(d)",
		},
		Conclusion: "port_contract(V, σ, m, w, x) = port_contract(V, τ, m, w, x)",
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ, τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			m *Expr[Nat],
			w *Arrow2[Nat, Fun[Nat, Nat], Int],
			x *Arrow[Prod[Nat, Nat], Nat],
			agree Fact,
		) {
			labellings := a.Have(
				"the two maps admit the same labellings",
				"{y:prod(num, num) → num | "+
					"    y ∈ port_states(port_darts(V), m) ∧ "+
					"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ y(d) = y(σ(d)) ∧ (σ(d) = d ⇒ y(d) = x(d)))} = "+
					"{y:prod(num, num) → num | "+
					"    y ∈ port_states(port_darts(V), m) ∧ "+
					"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ y(d) = y(τ(d)) ∧ (τ(d) = d ⇒ y(d) = x(d)))}",
				BySets(agree))
			a.Show(
				"so the two contractions sum over one set",
				By(labellings, port_map.PortContractDef))
		}),
})}

// PortContractProduct — the contraction over a port map that keeps every part of its vertices, by
// a labelling q, factors over the parts: over the vertices of finitely many parts it is the product
// of the contractions of the parts, each under σ restricted to it. By induction on the parts: no
// parts leave no vertices, whose contraction is 1; a new part's vertices lie apart from the others,
// σ restricted to the union is the restriction to the part of each dart, and the contraction of a
// disjoint union is the product of the two.
var PortContractProduct = portContractProductThm{family.Add(registry.ProofEntry{
	Name: "PortContractProduct",
	Key:  "prop_de85920ae849aeb3",
	Build: family.Sections(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀q:(num → A). " +
			"∀m:num. " +
			"∀w:(num → (num → num) → int). " +
			"∀x:(prod(num, num) → num). " +
			"∀P:set(A).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"∀d:prod(num, num). d ∈ port_darts(V) ⇒ q(fst(σ(d))) = q(fst(d))",
			"finite(P)",
		},
		Conclusion: "port_contract(«parts»(P), port_internal(«parts»(P), σ), m, w, x) = " +
			"Π_{i∈P} port_contract(«part»(i), port_internal(«part»(i), σ), m, w, x)",
		Abbrev: Abbrev{
			{Name: "parts", Text: "λP:set(A). {v:num | v ∈ V ∧ q(v) ∈ P}"},
			{Name: "part", Text: "λi:A. {v:num | v ∈ V ∧ q(v) = i}"},
		},
	}, portContractProductSections),
})}

func portContractProductSections(ctx *Script, headline string) *GoalStackNode {
	// No vertices contract to 1, the empty product.
	empty := ctx.Lemma(Statement{
		Binders: "∀τ:(prod(num, num) → prod(num, num)). " +
			"∀m:num. " +
			"∀w:(num → (num → num) → int). " +
			"∀x:(prod(num, num) → num).",
		Conclusion: "port_contract(∅, τ, m, w, x) = &1",
	},
		func(
			a *Argument,
			τ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			m *Expr[Nat],
			w *Arrow2[Nat, Fun[Nat, Nat], Int],
			x *Arrow[Prod[Nat, Nat], Nat],
		) {
			noVertices := a.TermAs[Set[Nat]]("∅")
			vacuous := a.Have(
				"no vertices have no darts",
				"∀d:prod(num, num). d ∈ port_darts(∅) ⇒ τ(d) = d ∧ x(d) < m",
				By(Normalized, port_map.PortDartMember, set_basic.NotInEmpty))
			a.Show(
				"so τ acts as the identity, whose contraction is the empty product",
				By(
					Normalized,
					vacuous,
					At(
						PortContractMapCongruence,
						noVertices,
						τ,
						a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("λd:prod(num, num). d"),
						m,
						w,
						x),
					PortContractIdentity.At(noVertices, m, w, x),
					int_product.IntProductClauses))
		})

	return ctx.Theorem(headline, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		q *Arrow[Nat, A],
		m *Expr[Nat],
		w *Arrow2[Nat, Fun[Nat, Nat], Int],
		x *Arrow[Prod[Nat, Nat], Nat],
		P *Expr[Set[A]],
		portMap, kept, finiteP Fact,
	) {
		a.Show(
			"by induction on the finite set of parts",
			ByInduction(
				finite_set.FiniteInductFresh,
				finiteP,
				Case(
					"no parts have no vertices, and both sides are 1",
					Derive(func(p *Argument) {
						none := p.Have(
							"no vertex lies in no part",
							"«parts»(∅) = ∅",
							BySets())
						p.Show(
							"the empty contraction and the empty product",
							Simp(Fwd(none)),
							By(empty, int_product.IntProductClauses))
					})),
				Case(
					"a new part contributes one more factor",
					Derive(func(p *Argument) {
						p.FixAs[A]("y")
						p.FixAs[Set[A]]("s")
						given := p.Conjuncts(
							p.Assume(),
							"the parts of s multiply out",
							"y is not among them",
							"s is finite")
						multiplied, notAmong, finiteS := given[0], given[1], given[2]
						old := p.TermAs[Set[Nat]]("«parts»(s)")
						fresh := p.TermAs[Set[Nat]]("«part»(y)")
						split := p.Conjuncts(
							p.Have(
								"the vertices of the parts of insert(y, s) are those of s and those of y, apart",
								"«parts»(insert(y, s)) = «parts»(s) ∪ «part»(y) ∧ disjoint(«parts»(s), «part»(y))",
								BySets(notAmong)),
							"the vertices split",
							"apart")
						unionOfParts, partsApart := split[0], split[1]
						maps := p.Have(
							"σ restricted to each is a port map",
							"port_map_on(«parts»(s), port_internal(«parts»(s), σ)) ∧ "+
								"port_map_on(«part»(y), port_internal(«part»(y), σ))",
							BySets(portMap, port_map.PortInternalMap.At(V, old, σ), port_map.PortInternalMap.At(V, fresh, σ)))
						agree := p.Have(
							"restricted to the union, σ is restricted to the part of each dart",
							Statement{
								Binders: "∀d:prod(num, num).",
								Hypotheses: []string{
									"d ∈ port_darts(«parts»(s) ∪ «part»(y))",
								},
								Conclusion: "port_internal(«parts»(s) ∪ «part»(y), σ, d) = " +
									"COND(d ∈ port_darts(«parts»(s)), port_internal(«parts»(s), σ, d), port_internal(«part»(y), σ, d))",
							},
							Derive(func(r *Argument) {
								r.FixAs[Prod[Nat, Nat]]("d")
								inUnion := r.Assume()
								dart := r.Have(
									"d is a dart of V, whose mate is a dart of V in the same part",
									"d ∈ port_darts(V) ∧ σ(d) ∈ port_darts(V) ∧ q(fst(σ(d))) = q(fst(d))",
									BySets(kept, portMap, inUnion, port_map.PortMapOnDef, port_map.PortDartMember))
								r.Cases(r.TermAs[Bool]("d ∈ port_darts(«parts»(s))"))
								r.When(
									"d lies in a part of s",
									func(t *Argument, inOld Fact) {
										where := t.Have(
											"so does its mate, and both lie in the union",
											"σ(d) ∈ port_darts(«parts»(s)) ∧ "+
												"d ∈ port_darts(«parts»(s) ∪ «part»(y)) ∧ "+
												"σ(d) ∈ port_darts(«parts»(s) ∪ «part»(y))",
											BySets(inOld, dart, port_map.PortDartMember))
										t.Show(
											"both restrictions keep the mate",
											Simp(Fwd(port_map.PortInternalDef)),
											By(inOld, where))
									})
								r.Otherwise(
									"d lies in the part y",
									func(t *Argument, notOld Fact) {
										where := t.Have(
											"so does its mate, which lies in the union",
											"d ∈ port_darts(«part»(y)) ∧ "+
												"σ(d) ∈ port_darts(«part»(y)) ∧ "+
												"σ(d) ∈ port_darts(«parts»(s) ∪ «part»(y))",
											BySets(notOld, inUnion, dart, port_map.PortDartMember))
										t.Show(
											"both restrictions keep the mate",
											Simp(Fwd(port_map.PortInternalDef)),
											By(inUnion, where))
									})
							}))
						joined := p.Have(
							"so the contraction over the union is the product of the two",
							"port_contract(«parts»(s) ∪ «part»(y), port_internal(«parts»(s) ∪ «part»(y), σ), m, w, x) = "+
								"port_contract(«parts»(s), port_internal(«parts»(s), σ), m, w, x) * "+
								"port_contract(«part»(y), port_internal(«part»(y), σ), m, w, x)",
							By(
								agree,
								partsApart,
								maps,
								At(
									PortContractMapCongruence,
									p.TermAs[Set[Nat]]("«parts»(s) ∪ «part»(y)"),
									p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("port_internal(«parts»(s) ∪ «part»(y), σ)"),
									p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]](
										"λd:prod(num, num). "+
											"    COND(d ∈ port_darts(«parts»(s)), "+
											"        port_internal(«parts»(s), σ, d), "+
											"        port_internal(«part»(y), σ, d))"),
									m,
									w,
									x),
								PortContractDisjointUnion.At(
									old,
									fresh,
									p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("port_internal(«parts»(s), σ)"),
									p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("port_internal(«part»(y), σ)"),
									m,
									w,
									x)))
						peel := p.Have(
							"a product over insert(y, s) gains the factor at y",
							"∀f:(A → int). product(insert(y, s), f) = f(y) * product(s, f)",
							By(notAmong, finiteS, int_product.IntProductClauses))
						p.Show(
							"so the product over insert(y, s) is the contraction over its parts",
							Simp(Fwd(unionOfParts)),
							ByArith(
								multiplied,
								joined,
								peel.At(
									p.TermAs[Fun[A, Int]]("λi:A. port_contract(«part»(i), port_internal(«part»(i), σ), m, w, x)"))))
					}))))
	})
}

// PortContractParts — the contraction over a port map factors over a partition of its vertices by
// a labelling q: it is the sum, over the labellings z of the cut darts (the darts joining different
// parts) that agree across each cut wire, of the product over the parts of their contractions, each
// part under σ restricted to it and each cut dart reading its label in z. Opening the cut wires
// sums over their labellings (PortContraction) and leaves a port map that keeps every part, whose
// contraction is the product of the parts' (PortContractProduct); on each part the opened map is σ
// restricted to the part, a cut dart's mate lying outside it (PortContractMapCongruence).
var PortContractParts = portContractPartsThm{family.Add(registry.ProofEntry{
	Name: "PortContractParts",
	Key:  "prop_603d42efe11da805",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀q:(num → A). " +
			"∀m:num. " +
			"∀w:(num → (num → num) → int). " +
			"∀x:(prod(num, num) → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
		},
		Conclusion: "port_contract(V, σ, m, w, x) = " +
			"Σ_{z∈«labels»} Π_{i∈image(q, V)} port_contract(«part»(i), port_internal(«part»(i), σ), m, w, «read»(z))",
		Abbrev: Abbrev{
			{Name: "cut", Text: "{d:prod(num, num) | d ∈ port_darts(V) ∧ q(fst(σ(d))) ≠ q(fst(d))}"},
			{Name: "labels", Text: "{z:prod(num, num) → num | " +
				"    z ∈ port_states(«cut», m) ∧ (∀d:prod(num, num). d ∈ «cut» ⇒ z(d) = z(σ(d)))}"},
			{Name: "part", Text: "λi:A. {v:num | v ∈ V ∧ q(v) = i}"},
			{Name: "read", Text: "λz:prod(num, num) → num. λd:prod(num, num). COND(d ∈ «cut», z(d), x(d))"},
			{Name: "opened", Text: "λd:prod(num, num). COND(d ∈ «cut», d, σ(d))"},
		},
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			q *Arrow[Nat, A],
			m *Expr[Nat],
			w *Arrow2[Nat, Fun[Nat, Nat], Int],
			x *Arrow[Prod[Nat, Nat], Nat],
			portMap Fact,
		) {
			cut := a.TermAs[Set[Prod[Nat, Nat]]]("«cut»")
			opened := a.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("«opened»")
			parts := a.TermAs[Set[A]]("image(q, V)")
			wires := a.Have(
				"the cut darts are inner darts, which σ pairs among themselves",
				"«cut» ⊆ port_darts(V) ∖ port_open(V, σ) ∧ image(σ, «cut») = «cut»",
				BySets(portMap, port_map.PortMapOnDef, port_map.PortOpenDef))
			cutOpen := a.Have(
				"so opening them sums over their labellings",
				"port_contract(V, σ, m, w, x) = Σ_{z∈«labels»} port_contract(V, «opened», m, w, «read»(z))",
				By(portMap, wires, port_map.PortContraction.At(V, σ, m, w, x, cut)))
			openedMap := a.Have(
				"opened, σ is a port map that keeps every part",
				"port_map_on(V, «opened») ∧ "+
					"(∀d:prod(num, num). d ∈ port_darts(V) ⇒ q(fst(«opened»(d))) = q(fst(d)))",
				SplitConj(
					Case(
						"a cut dart is fixed, any other dart keeps its mate",
						Simp(Fwd(port_map.PortMapOnDef)),
						By(portMap, port_map.PortMapOnDef)),
					Case(
						"an uncut dart's mate lies in its part",
						By(port_map.PortMapOnDef))))
			factored := a.Have(
				"for every labelling of the cut darts the opened contraction is the product over the parts",
				"∀z:prod(num, num) → num. "+
					"    port_contract(V, «opened», m, w, «read»(z)) = "+
					"    Π_{i∈image(q, V)} port_contract(«part»(i), port_internal(«part»(i), σ), m, w, «read»(z))",
				Derive(func(p *Argument) {
					p.FixAs[Fun[Prod[Nat, Nat], Nat]]("z")
					read := p.TermAs[Fun[Prod[Nat, Nat], Nat]]("«read»(z)")
					covered := p.Have(
						"the parts cover V and are finitely many",
						"{v:num | v ∈ V ∧ q(v) ∈ image(q, V)} = V ∧ finite(image(q, V))",
						SplitConj(
							Case(
								"every vertex lies in its own part",
								BySets()),
							Case(
								"V is finite",
								By(portMap, port_map.PortMapOnDef, finite_set.FiniteImage))))
					restrictsV := p.Have(
						"on V the opened map is its own restriction",
						"∀d:prod(num, num). d ∈ port_darts(V) ⇒ «opened»(d) = port_internal(V, «opened», d)",
						By(openedMap, port_map.PortInternalDef, port_map.PortMapOnDef))
					restrictsParts := p.Have(
						"on a part it is σ restricted to the part",
						Statement{
							Binders: "∀i:A. ∀d:prod(num, num).",
							Hypotheses: []string{
								"d ∈ port_darts(«part»(i))",
							},
							Conclusion: "port_internal(«part»(i), «opened», d) = port_internal(«part»(i), σ, d)",
						},
						Derive(func(r *Argument) {
							r.FixAs[A]("i")
							r.FixAs[Prod[Nat, Nat]]("d")
							inPart := r.Assume()
							r.Cases(r.TermAs[Bool]("d ∈ «cut»"))
							r.When(
								"a cut dart is fixed by both restrictions",
								func(t *Argument, isCut Fact) {
									away := t.Have(
										"its mate lies outside the part",
										"σ(d) ∉ port_darts(«part»(i))",
										BySets(inPart, isCut, port_map.PortDartMember))
									t.Show(
										"neither restriction moves it",
										Simp(Fwd(port_map.PortInternalDef)),
										By(away, inPart, isCut))
								})
							r.Otherwise(
								"an uncut dart goes to its mate under both",
								func(t *Argument, uncut Fact) {
									t.Show(
										"both restrictions send it to σ(d)",
										Simp(Fwd(port_map.PortInternalDef)),
										By(uncut, inPart))
								})
						}))
					product := p.Have(
						"so the opened contraction is the product over the parts of its restrictions",
						"port_contract(V, «opened», m, w, «read»(z)) = "+
							"Π_{i∈image(q, V)} port_contract(«part»(i), port_internal(«part»(i), «opened»), m, w, «read»(z))",
						By(
							restrictsV,
							covered,
							openedMap,
							At(PortContractProduct, V, opened, q, m, w, read, parts),
							At(
								PortContractMapCongruence,
								V,
								opened,
								p.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("port_internal(V, «opened»)"),
								m,
								w,
								read)))
					partwise := p.Have(
						"part by part, the restriction of the opened map is that of σ",
						"∀i:A. "+
							"    port_contract(«part»(i), port_internal(«part»(i), «opened»), m, w, «read»(z)) = "+
							"    port_contract(«part»(i), port_internal(«part»(i), σ), m, w, «read»(z))",
						Derive(func(r *Argument) {
							i := r.FixAs[A]("i")
							r.Show(
								"the two restrictions agree on the darts of the part",
								By(
									restrictsParts.At(i),
									At(
										PortContractMapCongruence,
										r.TermAs[Set[Nat]]("«part»(i)"),
										r.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("port_internal(«part»(i), «opened»)"),
										r.TermAs[Fun[Prod[Nat, Nat], Prod[Nat, Nat]]]("port_internal(«part»(i), σ)"),
										m,
										w,
										read)))
						}))
					p.Show(
						"so the product is that of σ's restrictions",
						By(
							product,
							partwise,
							monoidal.Congruence.Read(int_ring.MonoidalMul).At(
								parts,
								p.TermAs[Fun[A, Int]](
									"λi:A. port_contract(«part»(i), port_internal(«part»(i), «opened»), m, w, «read»(z))"),
								p.TermAs[Fun[A, Int]](
									"λi:A. port_contract(«part»(i), port_internal(«part»(i), σ), m, w, «read»(z))")),
							int_product.IntProductDef))
				}))
			a.Show(
				"summed over the labellings of the cut darts",
				By(
					factored,
					cutOpen,
					int_sum.Congruence.At(
						a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«labels»"),
						a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
							"λz:prod(num, num) → num. port_contract(V, «opened», m, w, «read»(z))"),
						a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
							"λz:prod(num, num) → num. "+
								"    Π_{i∈image(q, V)} port_contract(«part»(i), port_internal(«part»(i), σ), m, w, «read»(z))"))))
		}),
})}
