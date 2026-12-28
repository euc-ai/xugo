package disk_knit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_value"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/port_map"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_bounds"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/monoidal"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ChoiceContraction — on a port map σ on V, let each vertex v choose a record of Q above f(v),
// each record j carrying a label ℓ(j, p) below m at each port p and a weight g(j), the record above
// an open dart carrying the label x of that dart. Then the sum, over the choices whose labels agree
// along every wire of σ, of the product of the chosen weights is the contraction of the tables
// that give at each vertex and each labelling of its ports the total weight of the records above
// the vertex with those labels. An agreeing choice labels the darts as the contraction does; its
// fibre over a labelling y is the set of all choices of records labelled by y (a choice in it
// agrees along σ because y does); and over that set the products multiply out into the product of
// the tables at y.
var ChoiceContraction = choiceContractionThm{family.Add(registry.ProofEntry{
	Name: "ChoiceContraction",
	Key:  "prop_1ff379637fd143d0",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀Q:set(C). " +
			"∀π:(C → A). " +
			"∀f:(num → A). " +
			"∀ℓ:(C → num → num). " +
			"∀g:(C → int). " +
			"∀z:(num → C). " +
			"∀m:num. " +
			"∀x:(prod(num, num) → num).",
		Hypotheses: []string{
			"port_map_on(V, σ)",
			"finite(Q)",
			"∀j:C. ∀p:num. j ∈ Q ∧ p < 4 ⇒ ℓ(j, p) < m",
			"∀d:prod(num, num). ∀j:C. d ∈ port_open(V, σ) ∧ j ∈ Q ∧ π(j) = f(fst(d)) ⇒ ℓ(j, snd(d)) = x(d)",
		},
		Conclusion: "Σ_{H∈«agreeing»} (Π_{v∈V} g(H(v))) = port_contract(V, σ, m, «table», x)",
		Abbrev: Abbrev{
			{Name: "agreeing", Text: "{H:num → C | " +
				"    H ∈ indexed_functions(V, z, λv:num. {j:C | j ∈ Q ∧ π(j) = f(v)}) ∧ " +
				"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ ℓ(H(fst(σ(d))), snd(σ(d))) = ℓ(H(fst(d)), snd(d)))}"},
			{Name: "table", Text: "λv:num. λy:(num → num). " +
				"    Σ_{j∈{j:C | j ∈ Q ∧ π(j) = f(v) ∧ (∀p:num. p < 4 ⇒ ℓ(j, p) = y(p))}} g(j)"},
			{Name: "labelled", Text: "{y:prod(num, num) → num | " +
				"    y ∈ port_states(port_darts(V), m) ∧ " +
				"    (∀d:prod(num, num). d ∈ port_darts(V) ⇒ y(d) = y(σ(d)) ∧ (σ(d) = d ⇒ y(d) = x(d)))}"},
			{Name: "labels", Text: "λH:num → C. λd:prod(num, num). " +
				"    COND(d ∈ port_darts(V), ℓ(H(fst(d)), snd(d)), 0)"},
			// The label of a port is compared with COND(p < 4, y((v, p)), 0) under its own guard p < 4:
			// that is the row λi. COND(i < 4, y((v, i)), 0) at which port_contract reads the table of
			// v, so the records of the fibre above v are the records «table» sums at that row.
			{Name: "fibre", Text: "λy:prod(num, num) → num. " +
				"    indexed_functions(V, " +
				"        z, " +
				"        λv:num. " +
				"            {j:C | j ∈ Q ∧ π(j) = f(v) ∧ (∀p:num. p < 4 ⇒ ℓ(j, p) = COND(p < 4, y((v, p)), 0))})"},
		},
	},
		func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			Q *Expr[Set[C]],
			π *Arrow[C, A],
			f *Arrow[Nat, A],
			ℓ *Arrow2[C, Nat, Nat],
			g *Arrow[C, Int],
			z *Arrow[Nat, C],
			m *Expr[Nat],
			x *Arrow[Prod[Nat, Nat], Nat],
			portMap, finiteQ, below, opened Fact,
		) {
			above := a.TermAs[Fun2[Nat, C, Bool]]("λv:num. {j:C | j ∈ Q ∧ π(j) = f(v)}")
			agreeing := a.TermAs[Set[Fun[Nat, C]]]("«agreeing»")
			labelled := a.TermAs[Set[Fun[Prod[Nat, Nat], Nat]]]("«labelled»")
			labels := a.TermAs[Fun[Fun[Nat, C], Fun[Prod[Nat, Nat], Nat]]]("«labels»")
			darts := a.TermAs[Set[Prod[Nat, Nat]]]("port_darts(V)")
			finiteV := a.Have(
				"V is finite",
				"finite(V)",
				By(portMap, port_map.PortMapOnDef))
			finiteAbove := a.Have(
				"above each point lie finitely many records of Q",
				"∀v:num. finite({j:C | j ∈ Q ∧ π(j) = f(v)})",
				By(finiteQ, finite_set.FiniteRestrict))
			finiteAgreeing := a.Have(
				"the agreeing choices are finitely many",
				"finite(«agreeing»)",
				By(
					finiteV,
					finiteAbove,
					indexed_functions.IndexedFunctionsFinite.At(V, z, above),
					finite_set.FiniteRestrict.At(
						a.TermAs[Set[Fun[Nat, C]]]("indexed_functions(V, z, λv:num. {j:C | j ∈ Q ∧ π(j) = f(v)})"),
						a.TermAs[Set[Fun[Nat, C]]](
							"λH:num → C. ∀d:prod(num, num). "+
								"    d ∈ port_darts(V) ⇒ ℓ(H(fst(σ(d))), snd(σ(d))) = ℓ(H(fst(d)), snd(d))"))))
			labelling := a.Have(
				"the labels of an agreeing choice label the darts as the contraction does",
				"∀H:num → C. H ∈ «agreeing» ⇒ «labels»(H) ∈ «labelled»",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, C]]("H")
					chosen := b.Conjuncts(
						b.Assume(),
						"H chooses above every vertex",
						"its labels agree along σ")
					atDarts := b.Have(
						"at each dart H has a record of Q above the point of its vertex",
						"∀d:prod(num, num). d ∈ port_darts(V) ⇒ H(fst(d)) ∈ Q ∧ π(H(fst(d))) = f(fst(d)) ∧ snd(d) < 4",
						By(chosen[0], indexed_functions.IndexedFunctionsCoordinate, port_map.PortDartMember))
					states := b.Have(
						"its labels lie below m on the darts and vanish off them",
						"«labels»(H) ∈ port_states(port_darts(V), m)",
						By(
							below,
							atDarts,
							disk_value.PortStatesMember.At(darts, m, b.TermAs[Fun[Prod[Nat, Nat], Nat]]("«labels»(H)"))))
					wired := b.Have(
						"they agree along σ and read x at the open darts",
						Statement{
							Binders: "∀d:prod(num, num).",
							Hypotheses: []string{
								"d ∈ port_darts(V)",
							},
							Conclusion: "«labels»(H, d) = «labels»(H, σ(d)) ∧ (σ(d) = d ⇒ «labels»(H, d) = x(d))",
						},
						Derive(func(c *Argument) {
							d := c.FixAs[Prod[Nat, Nat]]("d")
							dart := c.Assume()
							mate := c.Have(
								"σ(d) is a dart",
								"σ(d) ∈ port_darts(V)",
								By(dart, portMap, port_map.PortMapOnDef.At(V, σ)))
							c.Show(
								"at both ends of the wire the records carry one label",
								SplitConj(
									Case(
										"the labels agree along σ",
										By(dart, mate, chosen[1].At(d))),
									Case(
										"at an open dart the record reads x",
										Derive(func(e *Argument) {
											fixed := e.Assume()
											isOpen := e.Have(
												"d is open",
												"d ∈ port_open(V, σ)",
												BySets(dart, fixed, port_map.PortOpenDef.At(V, σ)))
											e.Show(
												"the record above its vertex carries the label x(d)",
												By(dart, isOpen, atDarts.At(d), opened.At(d, e.TermAs[C]("H(fst(d))"))))
										}))))
						}))
					b.Show(
						"so they label the contraction",
						By(states, wired))
				}))
			intoFibre := a.Have(
				"an agreeing choice labelled y chooses, at each vertex, a record labelled by y",
				"∀y:prod(num, num) → num. ∀H:num → C. H ∈ «agreeing» ∧ «labels»(H) = y ⇒ H ∈ «fibre»(y)",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
					b.FixAs[Fun[Nat, C]]("H")
					given := b.Conjuncts(
						b.Assume(),
						"H agrees along σ",
						"its labels are y")
					chosen := b.Conjuncts(
						given[0],
						"H chooses above every vertex",
						"its labels agree along σ")
					reads := b.Have(
						"y reads the labels of the records H chooses",
						"∀v p:num. v ∈ V ∧ p < 4 ⇒ y((v, p)) = ℓ(H(v), p)",
						By(given[1], port_map.PortDartAt, pairs.Fst, pairs.Snd))
					b.Show(
						"so H chooses in the fibre of y",
						Unfold(indexed_functions.IndexedFunctionsDef),
						By(chosen[0], reads))
				}))
			fromFibre := a.Have(
				"a choice of records labelled by a labelling y agrees along σ and is labelled y",
				Statement{
					Binders: "∀y:(prod(num, num) → num). ∀H:(num → C).",
					Hypotheses: []string{
						"y ∈ «labelled»",
						"H ∈ «fibre»(y)",
					},
					Conclusion: "H ∈ «agreeing» ∧ «labels»(H) = y",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
					H := b.FixAs[Fun[Nat, C]]("H")
					given := b.Conjuncts(
						b.Assume(),
						"y labels the contraction",
						"H chooses records labelled by y")
					labelling := b.Conjuncts(
						given[0],
						"y is a state of the darts below m",
						"it agrees along σ and reads x at the open darts")
					coordinates := b.Have(
						"H puts at each vertex a record of Q above its point, labelled by y",
						Statement{
							Binders: "∀v:num.",
							Hypotheses: []string{
								"v ∈ V",
							},
							Conclusion: "H(v) ∈ Q ∧ π(H(v)) = f(v) ∧ (∀p:num. p < 4 ⇒ ℓ(H(v), p) = COND(p < 4, y((v, p)), 0))",
						},
						Derive(func(c *Argument) {
							v := c.FixAs[Nat]("v")
							inV := c.Assume()
							c.Show(
								"the coordinate of H at v",
								By(
									inV,
									given[1],
									indexed_functions.IndexedFunctionsCoordinate.At(
										V,
										z,
										c.TermAs[Fun2[Nat, C, Bool]](
											"λv:num. {j:C | j ∈ Q ∧ π(j) = f(v) ∧ (∀p:num. p < 4 ⇒ ℓ(j, p) = COND(p < 4, y((v, p)), 0))}"),
										v,
										H)))
						}))
					reads := b.Have(
						"at each dart the record H chooses carries the label y gives it",
						"∀d:prod(num, num). d ∈ port_darts(V) ⇒ ℓ(H(fst(d)), snd(d)) = y(d)",
						Derive(func(c *Argument) {
							d := c.FixAs[Prod[Nat, Nat]]("d")
							dart := c.Assume()
							c.Show(
								"a dart is its vertex and its port",
								By(
									dart,
									coordinates.At(c.TermAs[Nat]("fst(d)")),
									port_map.PortDartMember.At(V, d),
									pairs.PairEta.At(d)))
						}))
					inChoices := b.Have(
						"H chooses above every vertex",
						"H ∈ indexed_functions(V, z, λv:num. {j:C | j ∈ Q ∧ π(j) = f(v)})",
						Unfold(indexed_functions.IndexedFunctionsDef),
						By(given[1]))
					agree := b.Have(
						"its labels agree along σ, as y does",
						"∀d:prod(num, num). d ∈ port_darts(V) ⇒ ℓ(H(fst(σ(d))), snd(σ(d))) = ℓ(H(fst(d)), snd(d))",
						Derive(func(c *Argument) {
							d := c.FixAs[Prod[Nat, Nat]]("d")
							dart := c.Assume()
							c.Show(
								"through the labels y gives at d and at σ(d)",
								By(
									dart,
									portMap,
									reads.At(d),
									reads.At(c.TermAs[Prod[Nat, Nat]]("σ(d)")),
									labelling[1].At(d),
									port_map.PortMapOnDef.At(V, σ)))
						}))
					b.Show(
						"so H agrees along σ and is labelled y",
						SplitConj(
							Case(
								"H agrees along σ",
								By(inChoices, agree)),
							Case(
								"its labels are y",
								By(reads, labelling[0], disk_value.PortStatesMember.At(darts, m, y)))))
				}))
			fibres := a.Have(
				"the agreeing choices labelled y are the choices of records labelled by y",
				Statement{
					Binders: "∀y:(prod(num, num) → num).",
					Hypotheses: []string{
						"y ∈ «labelled»",
					},
					Conclusion: "{H:num → C | H ∈ «agreeing» ∧ «labels»(H) = y} = «fibre»(y)",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
					isLabelling := b.Assume()
					members := b.Have(
						"a choice is agreeing and labelled y exactly when it chooses records labelled by y",
						"∀H:num → C. H ∈ {H:num → C | H ∈ «agreeing» ∧ «labels»(H) = y} ⇔ H ∈ «fibre»(y)",
						Derive(func(c *Argument) {
							H := c.FixAs[Fun[Nat, C]]("H")
							c.Iff()
							c.Forward(
								"an agreeing choice labelled y chooses records labelled by y",
								func(d *Argument, labelledChoice Fact) {
									d.Show(
										"it lies in the fibre of y",
										By(labelledChoice, intoFibre.At(y, H)))
								})
							c.Backward(
								"a choice of records labelled by y is agreeing and labelled y",
								func(d *Argument, inFibre Fact) {
									d.Show(
										"it agrees along σ and its labels are y, y labelling the contraction",
										By(inFibre, isLabelling, fromFibre.At(y, H)))
								})
						}))
					b.Show(
						"so the two sets are one",
						By(
							members,
							set_basic.Extension.At(
								b.TermAs[Set[Fun[Nat, C]]]("{H:num → C | H ∈ «agreeing» ∧ «labels»(H) = y}"),
								b.TermAs[Set[Fun[Nat, C]]]("«fibre»(y)"))))
				}))
			products := a.Have(
				"over the choices of records labelled by y the products multiply out into the tables at y",
				"∀y:prod(num, num) → num. "+
					"    Σ_{H∈«fibre»(y)} (Π_{v∈V} g(H(v))) = Π_{v∈V} «table»(v, λi:num. COND(i < 4, y((v, i)), 0))",
				Derive(func(b *Argument) {
					b.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
					factors := b.Have(
						"above each point finitely many records are labelled by y",
						"∀v:num. "+
							"    finite({j:C | j ∈ Q ∧ π(j) = f(v) ∧ (∀p:num. p < 4 ⇒ ℓ(j, p) = COND(p < 4, y((v, p)), 0))})",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("v")
							c.Show(
								"they are records of Q",
								By(
									finiteQ,
									finite_set.FiniteRestrict.At(
										Q,
										c.TermAs[Set[C]]("λj:C. π(j) = f(v) ∧ (∀p:num. p < 4 ⇒ ℓ(j, p) = COND(p < 4, y((v, p)), 0))"))))
						}))
					b.Show(
						"multiply out the choices",
						By(
							finiteV,
							factors,
							int_bounds.IntIndexedProductsSum.At(
								V,
								b.TermAs[Fun2[Nat, C, Bool]](
									"λv:num. {j:C | j ∈ Q ∧ π(j) = f(v) ∧ (∀p:num. p < 4 ⇒ ℓ(j, p) = COND(p < 4, y((v, p)), 0))}"),
								z,
								b.TermAs[Fun2[Nat, C, Int]]("λv:num. λj:C. g(j)"))))
				}))
			covered := a.Have(
				"the labels of the agreeing choices label the contraction",
				"image(«labels», «agreeing») ⊆ «labelled»",
				Derive(func(b *Argument) {
					b.Do(Simp(Fwd(set_basic.SubsetDef)))
					b.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
					imaged := b.Assume()
					H, chosen := b.UnpackAs[Fun[Nat, C]](b.Simplified(imaged, Fwd(set_basic.InImage)), "H")
					b.Show(
						"y is the labels of an agreeing choice H",
						By(chosen, labelling.At(H)))
				}))
			totals := a.Have(
				"over a labelling y the agreeing choices labelled y total the product of the tables at y",
				Statement{
					Binders: "∀y:(prod(num, num) → num).",
					Hypotheses: []string{
						"y ∈ «labelled»",
					},
					Conclusion: "Σ_{H∈{H:num → C | H ∈ «agreeing» ∧ «labels»(H) = y}} (Π_{v∈V} g(H(v))) = " +
						"Π_{v∈V} «table»(v, λi:num. COND(i < 4, y((v, i)), 0))",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Prod[Nat, Nat], Nat]]("y")
					isLabelling := b.Assume()
					b.Show(
						"they are the choices of records labelled by y",
						By(isLabelling, fibres.At(y), products.At(y)))
				}))
			a.Show(
				"group the agreeing choices by their labels",
				CalcEq(
					Leg(
						a.TermAs[Int](
							"Σ_{y∈«labelled»} Σ_{H∈{H:num → C | H ∈ «agreeing» ∧ «labels»(H) = y}} Π_{v∈V} g(H(v))"),
						"the labels of the agreeing choices are labellings of the contraction",
						Unfold(int_sum.IntSumDef),
						By(
							finiteAgreeing,
							covered,
							int_ring.MonoidalAdd,
							monoidal.Regroup.At(
								a.TermAs[Op[Int]]("int_add"),
								labels,
								a.TermAs[Fun[Fun[Nat, C], Int]]("λH:num → C. Π_{v∈V} g(H(v))"),
								agreeing,
								labelled))),
					Leg(
						a.TermAs[Int]("Σ_{y∈«labelled»} Π_{v∈V} «table»(v, λi:num. COND(i < 4, y((v, i)), 0))"),
						"over each labelling the choices total the product of the tables",
						By(
							totals,
							int_sum.Congruence.At(
								labelled,
								a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
									"λy:prod(num, num) → num. Σ_{H∈{H:num → C | H ∈ «agreeing» ∧ «labels»(H) = y}} Π_{v∈V} g(H(v))"),
								a.TermAs[Fun[Fun[Prod[Nat, Nat], Nat], Int]](
									"λy:prod(num, num) → num. Π_{v∈V} «table»(v, λi:num. COND(i < 4, y((v, i)), 0))")))),
					FinalLeg(
						"which is the contraction",
						Unfold(port_map.PortContractDef))))
		}),
})}
