package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/registry"
)

// RawSlotPairGate stores one product for each pair of tagged input slots.
// Summing projections along a routing fibre gives the homomorphism to its
// output grade while preserving each product for individual evaluation.
var RawSlotPairGate = rawSlotPairGateThm{family.Add(registry.ProofEntry{
	Name: "RawSlotPairGate",
	Key:  "prop_edf6370b100fc32d",
	Build: family.Theorem(Statement{
		Binders: "∀L:num. " +
			"∀A:(num → group_ops(num)). " +
			"∀X Y Q:group_ops(num). " +
			"∀β:(num → num → num). " +
			"∀u v:(prod(num, num) → num → num).",
		Hypotheses: []string{
			"abelian_group_on(Q)",
			"gate_biadditive(Q, Q, Q, β)",
			"∀m:num. " +
				"    m ≤ 2 * L ⇒ " +
				"    abelian_group_on(A(m)) ∧ " +
				"    finite(A(m).carrier) ∧ " +
				"    group_homomorphism(A(m), Q, λz:num. z) ∧ " +
				"    A(m).mul = Q.mul ∧ " +
				"    A(m).one = Q.one",
			"∀i j x y:num. i ≤ L ∧ j ≤ L ∧ x ∈ A(i).carrier ∧ y ∈ A(j).carrier ⇒ β(x, y) ∈ A(i + j).carrier",
			"∀w:prod(num, num). w ∈ slot_positions(L) ⇒ group_homomorphism(X, A(fst(w)), u(w))",
			"∀w:prod(num, num). w ∈ slot_positions(L) ⇒ group_homomorphism(Y, A(fst(w)), v(w))",
		},
		Conclusion: "∃Z:group_ops(num). " +
			"∃g:(num → num → num). " +
			"∃d:(num → prod(prod(num, num), prod(num, num)) → num). " +
			"∃r:(prod(num, num) → num → num). " +
			"    abelian_group_on(Z) ∧ " +
			"    finite(Z.carrier) ∧ " +
			"    gate_biadditive(X, Y, Z, g) ∧ " +
			"    (∀w:prod(num, num). w ∈ slot_positions(2 * L) ⇒ group_homomorphism(Z, A(fst(w)), r(w))) ∧ " +
			"    (∀p:prod(prod(num, num), prod(num, num)). " +
			"        p ∈ «pairs» ⇒ group_homomorphism(Z, Q, λz:num. d(z, p))) ∧ " +
			"    (∀x y:num. ∀p:prod(prod(num, num), prod(num, num)). " +
			"        x ∈ X.carrier ∧ y ∈ Y.carrier ∧ p ∈ «pairs» ⇒ " +
			"        d(g(x, y), p) = β(u(fst(p), x), v(snd(p), y))) ∧ " +
			"    (∀z:num. ∀w:prod(num, num). " +
			"        z ∈ Z.carrier ∧ w ∈ slot_positions(2 * L) ⇒ r(w, z) = «read»(d, w, z)) ∧ " +
			"    (∀x y:num. " +
			"        x ∈ X.carrier ∧ y ∈ Y.carrier ⇒ " +
			"        module_sum(Q.mul, Q.one, slot_positions(2 * L), λw:prod(num, num). r(w, g(x, y))) = " +
			"        β(module_sum(Q.mul, Q.one, slot_positions(L), λw:prod(num, num). u(w, x)), " +
			"            module_sum(Q.mul, Q.one, slot_positions(L), λw:prod(num, num). v(w, y))))",
		Abbrev: Abbrev{
			{Name: "route", Text: "λp:prod(prod(num, num), prod(num, num)). " +
				"    (fst(fst(p)) + fst(snd(p)), COND(snd(fst(p)) = 0 ∧ snd(snd(p)) = 0, 0, 1))"},
			{Name: "pairs", Text: "set_cross(slot_positions(L), slot_positions(L))"},
			{Name: "fibre", Text: "λw:prod(num, num). " +
				"    {p:prod(prod(num, num), prod(num, num)) | p ∈ «pairs» ∧ «route»(p) = w}"},
			{Name: "degree", Text: "λp:prod(prod(num, num), prod(num, num)). fst(fst(p)) + fst(snd(p))"},
			{Name: "read", Text: "λd:(num → prod(prod(num, num), prod(num, num)) → num). " +
				"λw:prod(num, num). " +
				"λz:num. " +
				"    module_sum(Q.mul, Q.one, «fibre»(w), d(z))"},
			{Name: "products", Text: "λx y:num. λw:prod(num, num). " +
				"    module_sum(Q.mul, " +
				"        Q.one, " +
				"        «fibre»(w), " +
				"        λp:prod(prod(num, num), prod(num, num)). β(u(fst(p), x), v(snd(p), y)))"},
		},
	},
		func(
			a *Argument,
			L *Expr[Nat],
			A *Arrow[Nat, GroupOps[Nat]],
			X, Y, Q *Expr[GroupOps[Nat]],
			β *Arrow2[Nat, Nat, Nat],
			u, v *Arrow2[Prod[Nat, Nat], Nat, Nat],
			abelian, gate, grades, multiply, uHom, vHom Fact,
		) {
			type slot = Prod[Nat, Nat]
			type slotPair = Prod[slot, slot]

			bounds := a.Have(
				"Both kinds of slots have degree at most the endpoint",
				"∀n:num. ∀w:prod(num, num). w ∈ slot_positions(n) ⇒ fst(w) ≤ n",
				Simp(Fwd(SlotPositionsDef)),
				BySets(pairs.Fst, nat_order.LessEqOfLessThan))
			include := a.Have(
				"A homomorphism to a grade is also a homomorphism to Q",
				Statement{
					Binders:    "∀G:group_ops(num). ∀m:num. ∀f:(num → num).",
					Hypotheses: []string{"m ≤ 2 * L", "group_homomorphism(G, A(m), f)"},
					Conclusion: "group_homomorphism(G, Q, f)",
				},
				Derive(func(b *Argument) {
					b.FixAs[GroupOps[Nat]]("G")
					m, f := b.FixAs[Nat]("m"), b.FixAs[Fun[Nat, Nat]]("f")
					h := b.Conjuncts(
						b.Assume(),
						"The grade lies in range",
						"The map takes values in this grade")
					id := b.TermAs[Fun[Nat, Nat]]("λz:num. z")
					b.Show(
						"Compose with the inclusion of the grade",
						By(
							Normalized,
							h[0],
							grades.At(m),
							group_homomorphism.ComposeHom.Read(h[1]).At(Q, id),
							functions.ComposeApply.At(id, f)))
				}))
			ambient := a.Have(
				"View both inputs in the common group Q",
				Statement{
					Binders:    "∀w:prod(num, num).",
					Hypotheses: []string{"w ∈ slot_positions(L)"},
					Conclusion: "group_homomorphism(X, Q, u(w)) ∧ group_homomorphism(Y, Q, v(w))",
				},
				Derive(func(b *Argument) {
					w := b.FixAs[slot]("w")
					active := b.Assume()
					i := b.TermAs[Nat]("fst(w)")
					b.Show(
						"The input degrees are bounded by L and hence by 2L",
						ByArith(
							active,
							bounds.At(L, w),
							uHom.At(w),
							vHom.At(w),
							include.At(X, i, b.TermAs[Fun[Nat, Nat]]("u(w)")),
							include.At(Y, i, b.TermAs[Fun[Nat, Nat]]("v(w)"))))
				}))

			zero := a.TermAs[slot]("(0, 1)")
			remainder := a.Have(
				"The degree-zero remainder is present even when L is zero",
				"(0, 1) ∈ slot_positions(L)",
				Simp(Fwd(SlotPositionsDef)),
				BySets(nat_order.ZeroLessEq.At(L)))
			sources := a.Have(
				"The two remainder homomorphisms supply their source groups",
				"group_on(X) ∧ group_on(Y)",
				By(
					remainder,
					ambient.At(zero),
					group_homomorphism.Source.At(X, Q, a.TermAs[Fun[Nat, Nat]]("u((0, 1))")),
					group_homomorphism.Source.At(Y, Q, a.TermAs[Fun[Nat, Nat]]("v((0, 1))"))))

			routing := a.Conjuncts(
				RawSlotRouting.At(L),
				"The input slots are finite",
				"Every pair routes to an output slot",
				"The lift fibres are indexed by their first degree")
			slots := a.TermAs[Set[slot]]("slot_positions(L)")
			J := a.TermAs[Set[slotPair]]("«pairs»")
			finitePairs := a.Have(
				"There are finitely many pairs",
				"finite(«pairs»)",
				By(routing[0], finite_set.FiniteProduct))
			degrees := a.Have(
				"The sum of the input degrees is at most 2L",
				"∀p:prod(prod(num, num), prod(num, num)). p ∈ «pairs» ⇒ «degree»(p) ≤ 2 * L",
				Derive(func(b *Argument) {
					p := b.FixAs[slotPair]("p")
					b.Show(
						"Add the bounds on the two slots",
						ByArith(
							bounds.At(L, b.TermAs[slot]("fst(p)")),
							bounds.At(L, b.TermAs[slot]("snd(p)")),
							set_product.InCrossProjections.At(slots, slots, p)))
				}))
			factors := a.Have(
				"Each pair contributes a finite abelian factor of the prescribed degree",
				Statement{
					Binders:    "∀p:prod(prod(num, num), prod(num, num)).",
					Hypotheses: []string{"p ∈ «pairs»"},
					Conclusion: "abelian_group_on(A(«degree»(p))) ∧ " +
						"finite(A(«degree»(p)).carrier) ∧ " +
						"group_homomorphism(A(«degree»(p)), Q, λz:num. z)",
				},
				By(degrees, grades))
			inputs := a.Have(
				"Feed each pair from its two input slots",
				Statement{
					Binders:    "∀p:prod(prod(num, num), prod(num, num)).",
					Hypotheses: []string{"p ∈ «pairs»"},
					Conclusion: "group_homomorphism(X, Q, u(fst(p))) ∧ group_homomorphism(Y, Q, v(snd(p)))",
				},
				Derive(func(b *Argument) {
					p := b.FixAs[slotPair]("p")
					b.Show(
						"Use the two coordinate homomorphisms into Q",
						By(
							ambient.At(b.TermAs[slot]("fst(p)")),
							ambient.At(b.TermAs[slot]("snd(p)")),
							set_product.InCrossProjections.At(slots, slots, p)))
				}))
			values := a.Have(
				"Each product belongs to its factor",
				Statement{
					Binders:    "∀x y:num. ∀p:prod(prod(num, num), prod(num, num)).",
					Hypotheses: []string{"x ∈ X.carrier", "y ∈ Y.carrier", "p ∈ «pairs»"},
					Conclusion: "β(u(fst(p), x), v(snd(p), y)) ∈ A(«degree»(p)).carrier",
				},
				Derive(func(b *Argument) {
					x, y := b.FixAs[Nat]("x"), b.FixAs[Nat]("y")
					b.FixAs[slotPair]("p")
					active := b.Assume()
					children := b.Have(
						"Both slots of this pair are active",
						"fst(p) ∈ slot_positions(L) ∧ snd(p) ∈ slot_positions(L)",
						By(active, set_product.InCrossProjections))
					s, t := b.TermAs[slot]("fst(p)"), b.TermAs[slot]("snd(p)")
					i, j := b.TermAs[Nat]("fst(fst(p))"), b.TermAs[Nat]("fst(snd(p))")
					b.Show(
						"Apply the multiplication law in degrees i and j",
						By(
							children,
							active,
							bounds.At(L, s),
							bounds.At(L, t),
							uHom.At(s),
							vHom.At(t),
							multiply.At(i, j, u.Apply(s, x), v.Apply(t, y)),
							group_homomorphism.MapIn.At(X, A.Apply(i), b.TermAs[Fun[Nat, Nat]]("u(fst(p))"), x),
							group_homomorphism.MapIn.At(Y, A.Apply(j), b.TermAs[Fun[Nat, Nat]]("v(snd(p))"), y)))
				}))

			B := a.TermAs[Fun[slotPair, GroupOps[Nat]]](
				"λp:prod(prod(num, num), prod(num, num)). A(«degree»(p))")
			first := a.TermAs[Fun2[slotPair, Nat, Nat]]("λp:prod(prod(num, num), prod(num, num)). u(fst(p))")
			second := a.TermAs[Fun2[slotPair, Nat, Nat]]("λp:prod(prod(num, num), prod(num, num)). v(snd(p))")
			Z, d, g, product := a.Unpack3As[GroupOps[Nat], Fun2[Nat, slotPair, Nat], Op[Nat]](
				GroupPremises(
					finitePairs,
					sources,
					gate,
					factors,
					inputs,
					values,
					FiniteSlotProductGate.At(J, B, X, Y, Q, β, first, second)),
				"Z", "d", "g")
			parts := a.Conjuncts(
				product,
				"Z is abelian",
				"Z is finite",
				"The product gate is biadditive",
				"Each projection is a homomorphism to its grade",
				"The projections recover the individual products")
			projections, evaluate := parts[3], parts[4]
			endpoint := a.TermAs[Nat]("2 * L")
			a.Take(Z)
			a.Take(g)
			a.Take(d)
			a.Take(a.TermAs[Fun2[slot, Nat, Nat]]("«read»(d)"))
			a.Show(
				"Keep all pair coordinates and sum only when reading an output slot",
				SplitConjAll(
					Case(
						"The product group is abelian",
						By(parts[0])),
					Case(
						"The product group is finite",
						By(parts[1])),
					Case(
						"The gate is biadditive in its inputs",
						By(parts[2])),
					Case(
						"Each output is a homomorphism to the grade of its slot",
						Derive(func(b *Argument) {
							w := b.FixAs[slot]("w")
							active := b.Assume()
							m := b.TermAs[Nat]("fst(w)")
							summands := b.Have(
								"All projections in one fibre have the same target",
								Statement{
									Binders:    "∀p:prod(prod(num, num), prod(num, num)).",
									Hypotheses: []string{"p ∈ «fibre»(w)"},
									Conclusion: "group_homomorphism(Z, A(fst(w)), λz:num. d(z, p))",
								},
								Derive(func(c *Argument) {
									p := c.FixAs[slotPair]("p")
									inFibre := c.Assume()
									c.Show(
										"The first coordinate of the route is the degree sum",
										By(inFibre, projections.At(p), pairs.Fst))
								}))
							fibre := b.TermAs[Set[slotPair]]("«fibre»(w)")
							toSlot := b.TermAs[Set[slotPair]]("λp:prod(prod(num, num), prod(num, num)). «route»(p) = w")
							coordinates := b.TermAs[Fun2[slotPair, Nat, Nat]](
								"λp:prod(prod(num, num), prod(num, num)). λz:num. d(z, p)")
							b.Show(
								"Sum the projections in this grade using the operations of Q",
								By(
									abelian_group.GroupOn.Read(parts[0]),
									finitePairs,
									active,
									summands,
									bounds.At(endpoint, w),
									grades.At(m),
									finite_set.FiniteRestrict.At(J, toSlot),
									module_homomorphism.FiniteSumHom.At(Z, A.Apply(m), fibre, coordinates)))
						})),
					Case(
						"Each pair can also be read in Q",
						Derive(func(b *Argument) {
							p := b.FixAs[slotPair]("p")
							b.Show(
								"Include the factor of this degree",
								By(
									degrees.At(p),
									projections.At(p),
									include.At(Z, b.TermAs[Nat]("«degree»(p)"), b.TermAs[Fun[Nat, Nat]]("λz:num. d(z, p)"))))
						})),
					Case(
						"The pair projections give exactly the products",
						By(evaluate)),
					Case(
						"Reading a slot sums its fibre by definition",
						Basic()),
					Case(
						"The sum of all outputs multiplies the two input sums",
						Derive(func(b *Argument) {
							x, y := b.FixAs[Nat]("x"), b.FixAs[Nat]("y")
							points := b.Assume()
							leftIn := b.Have(
								"All left summands belong to Q",
								"∀w:prod(num, num). w ∈ slot_positions(L) ⇒ u(w, x) ∈ Q.carrier",
								Derive(func(c *Argument) {
									w := c.FixAs[slot]("w")
									c.Show(
										"Evaluate the left homomorphism",
										By(points, ambient.At(w), group_homomorphism.MapIn.At(X, Q, c.TermAs[Fun[Nat, Nat]]("u(w)"), x)))
								}))
							rightIn := b.Have(
								"All right summands belong to Q",
								"∀w:prod(num, num). w ∈ slot_positions(L) ⇒ v(w, y) ∈ Q.carrier",
								Derive(func(c *Argument) {
									w := c.FixAs[slot]("w")
									c.Show(
										"Evaluate the right homomorphism",
										By(points, ambient.At(w), group_homomorphism.MapIn.At(Y, Q, c.TermAs[Fun[Nat, Nat]]("v(w)"), y)))
								}))
							bySlot := b.Have(
								"Each slot sums the products routed to it",
								"∀w:prod(num, num). «read»(d, w, g(x, y)) = «products»(x, y, w)",
								b.ForEach(func(w *Expr[slot]) Action { return ByModuleSum(points, evaluate.At(x, y)) }))
							outputs := b.TermAs[Set[slot]]("slot_positions(2 * L)")
							leftValues := b.TermAs[Fun[slot, Nat]]("λw:prod(num, num). u(w, x)")
							rightValues := b.TermAs[Fun[slot, Nat]]("λw:prod(num, num). v(w, y)")
							route := b.TermAs[Fun[slotPair, slot]]("«route»")
							b.Show(
								"Sum over all fibres of the routing map",
								CalcEq(
									Leg(
										b.TermAs[Nat]("module_sum(Q.mul, Q.one, slot_positions(2 * L), «products»(x, y))"),
										"Replace each slot by the products in its fibre",
										ByModuleSum(bySlot)),
									FinalLeg(
										"Biadditivity recovers the product of the two sums",
										By(
											abelian,
											gate,
											routing[0],
											leftIn,
											rightIn,
											routing[1],
											RawSlotRouting.At(endpoint),
											GateSumFibres.At(Q, Q, Q, β, slots, slots, outputs, leftValues, rightValues, route)))))
						}))))
		}),
})}
