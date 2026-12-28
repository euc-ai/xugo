package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawSlotStep joins two length-L nodes into a length-2L node. The same
// products give the ambient total when summed over all slots and the
// coded convolution when projected along the lift fibres.
var RawSlotStep = rawSlotStepThm{family.Add(registry.ProofEntry{
	Name: "RawSlotStep",
	Key:  "prop_4fac9b27c363f919",
	Build: family.Theorem(Statement{
		Binders: "∀L:num. " +
			"∀Q:group_ops(num). " +
			"∀A:(num → group_ops(num)). " +
			"∀F:field_ops(num). " +
			"∀β π:(num → num → num). " +
			"∀V₁ V₂ V:group_ops(num). " +
			"∀ψ₁ ψ₂ ψ γ:(num → num → num). " +
			"∀X Y:group_ops(num). " +
			"∀u v:(prod(num, num) → num → num). " +
			"∀σ₁ σ₂ φ₁ φ₂:(num → num).",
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
			"∀m:num. m < 2 * L ⇒ group_homomorphism(A(m), additive_group(field_ring(F)), π(m))",
			"∀i j x y:num. " +
				"    i < L ∧ j < L ∧ x ∈ A(i).carrier ∧ y ∈ A(j).carrier ⇒ " +
				"    π(i + j, β(x, y)) = F.mul(π(i, x), π(j, y))",
			"vector_coding(F, 2 * L, V, ψ)",
			"∀u₁ u₂:num. " +
				"    u₁ ∈ V₁.carrier ∧ u₂ ∈ V₂.carrier ⇒ " +
				"    γ(u₁, u₂) ∈ V.carrier ∧ ψ(γ(u₁, u₂)) = field_convolution(F, L, ψ₁(u₁), ψ₂(u₂))",
			"«node»(L, V₁, ψ₁, X, u, σ₁, φ₁)",
			"«node»(L, V₂, ψ₂, Y, v, σ₂, φ₂)",
		},
		Conclusion: "∃Z:group_ops(num). " +
			"∃r:(prod(num, num) → num → num). " +
			"∃σ φ:(num → num). " +
			"∃g:(num → num → num). " +
			"    «node»(2 * L, V, ψ, Z, r, σ, φ) ∧ «edge»(Z, r, σ, φ, g)",
		Abbrev: Abbrev{
			{Name: "route", Text: "λp:prod(prod(num, num), prod(num, num)). " +
				"    (fst(fst(p)) + fst(snd(p)), COND(snd(fst(p)) = 0 ∧ snd(snd(p)) = 0, 0, 1))"},
			{Name: "pairs", Text: "set_cross(slot_positions(L), slot_positions(L))"},
			{Name: "fibre", Text: "λw:prod(num, num). " +
				"    {p:prod(prod(num, num), prod(num, num)) | p ∈ «pairs» ∧ «route»(p) = w}"},
			{Name: "total", Text: "λn:num. λs:(prod(num, num) → num → num). λx:num. " +
				"    module_sum(Q.mul, Q.one, slot_positions(n), λw:prod(num, num). s(w, x))"},
			{Name: "node", Text: "λn:num. " +
				"λW:group_ops(num). " +
				"λδ:(num → num → num). " +
				"λG:group_ops(num). " +
				"λs:(prod(num, num) → num → num). " +
				"λτ θ:(num → num). " +
				"    abelian_group_on(G) ∧ " +
				"    finite(G.carrier) ∧ " +
				"    (∀w:prod(num, num). " +
				"        w ∈ slot_positions(n) ⇒ " +
				"        group_homomorphism(G, A(fst(w)), s(w)) ∧ group_homomorphism(G, Q, s(w))) ∧ " +
				"    group_homomorphism(G, Q, τ) ∧ " +
				"    (∀x:num. x ∈ G.carrier ⇒ τ(x) = «total»(n, s, x)) ∧ " +
				"    group_homomorphism(G, W, θ) ∧ " +
				"    (∀x i:num. x ∈ G.carrier ∧ i < n ⇒ δ(θ(x), i) = π(i, s((i, 0), x)))"},
			{Name: "edge", Text: "λZ:group_ops(num). " +
				"λr:(prod(num, num) → num → num). " +
				"λσ φ:(num → num). " +
				"λg:(num → num → num). " +
				"    gate_biadditive(X, Y, Z, g) ∧ " +
				"    (∃d:(num → prod(prod(num, num), prod(num, num)) → num). " +
				"        (∀p:prod(prod(num, num), prod(num, num)). " +
				"            p ∈ «pairs» ⇒ group_homomorphism(Z, Q, λz:num. d(z, p))) ∧ " +
				"        (∀x y:num. ∀p:prod(prod(num, num), prod(num, num)). " +
				"            x ∈ X.carrier ∧ y ∈ Y.carrier ∧ p ∈ «pairs» ⇒ " +
				"            d(g(x, y), p) = β(u(fst(p), x), v(snd(p), y))) ∧ " +
				"        (∀z:num. ∀w:prod(num, num). " +
				"            z ∈ Z.carrier ∧ w ∈ slot_positions(2 * L) ⇒ " +
				"            r(w, z) = module_sum(Q.mul, Q.one, «fibre»(w), d(z)))) ∧ " +
				"    (∀x y:num. " +
				"        x ∈ X.carrier ∧ y ∈ Y.carrier ⇒ " +
				"        σ(g(x, y)) = β(σ₁(x), σ₂(y)) ∧ φ(g(x, y)) = γ(φ₁(x), φ₂(y)))"},
			{Name: "liftPair", Text: "λi j:num. ((i, 0), (j, 0))"},
			{Name: "leftVector", Text: "λx:num. ψ₁(φ₁(x))"},
			{Name: "rightVector", Text: "λy:num. ψ₂(φ₂(y))"},
			{Name: "productCode", Text: "λx y:num. γ(φ₁(x), φ₂(y))"},
		},
	},
		func(
			a *Argument,
			L *Expr[Nat],
			Q *Expr[GroupOps[Nat]],
			A *Arrow[Nat, GroupOps[Nat]],
			F *Expr[FieldOps[Nat]],
			β, π *Arrow2[Nat, Nat, Nat],
			V1, V2, V *Expr[GroupOps[Nat]],
			ψ1, ψ2, ψ, γ *Arrow2[Nat, Nat, Nat],
			X, Y *Expr[GroupOps[Nat]],
			u, v *Arrow2[Prod[Nat, Nat], Nat, Nat],
			σ1, σ2, φ1, φ2 *Arrow[Nat, Nat],
			abelian, gate, grades, multiply, leading, leadingProduct, coding, fieldGate, left, right Fact,
		) {
			type slot = Prod[Nat, Nat]
			type slotPair = Prod[slot, slot]
			width := a.TermAs[Nat]("2 * L")
			first := a.Conjuncts(
				left,
				"X is abelian",
				"X is finite",
				"The left slots map to their grades and to Q",
				"The left total is a homomorphism",
				"The left total sums the slots",
				"The left code is a homomorphism",
				"The left code reads the leading coefficients")
			leftLeading := first[6]
			second := a.Conjuncts(
				right,
				"Y is abelian",
				"Y is finite",
				"The right slots map to their grades and to Q",
				"The right total is a homomorphism",
				"The right total sums the slots",
				"The right code is a homomorphism",
				"The right code reads the leading coefficients")
			rightLeading := second[6]
			uHom := a.Have(
				"Each left slot maps to its grade",
				"∀w:prod(num, num). w ∈ slot_positions(L) ⇒ group_homomorphism(X, A(fst(w)), u(w))",
				By(first[2]))
			vHom := a.Have(
				"Each right slot maps to its grade",
				"∀w:prod(num, num). w ∈ slot_positions(L) ⇒ group_homomorphism(Y, A(fst(w)), v(w))",
				By(second[2]))

			Z, g, d, r, product := a.Unpack4As[GroupOps[Nat], Op[Nat], Fun2[Nat, slotPair, Nat], Fun2[slot, Nat, Nat]](
				GroupPremises(abelian, gate, grades, multiply, uHom, vHom,
					RawSlotPairGate.At(L, A, X, Y, Q, β, u, v)), "Z", "g", "d", "r")
			output := a.Conjuncts(
				product,
				"The product group is abelian",
				"The product group is finite",
				"The product gate is biadditive",
				"Each output slot maps to its grade",
				"A pair projection is a homomorphism to Q",
				"Each pair projection reads the corresponding product",
				"Each output slot sums the pairs in its fibre",
				"The output total multiplies the input totals")
			source := abelian_group.GroupOn.Read(output[0])
			rHom, evaluate, fibres := output[3], output[5], output[6]
			totalProduct := output[7]
			ambient := a.Have(
				"Every output slot maps to the common group",
				"∀w:prod(num, num). w ∈ slot_positions(2 * L) ⇒ group_homomorphism(Z, Q, r(w))",
				Derive(func(b *Argument) {
					w := b.FixAs[slot]("w")
					active := b.Assume()
					position := b.Unfolded(active, SlotPositionsDef)
					bound := b.Have(
						"The degree is at most the output length",
						"fst(w) ≤ 2 * L",
						BySets(position, pairs.Fst, nat_order.LessEqOfLessThan))
					m := b.TermAs[Nat]("fst(w)")
					f := b.TermAs[Fun[Nat, Nat]]("r(w)")
					id := b.TermAs[Fun[Nat, Nat]]("λz:num. z")
					b.Show(
						"Compose the slot map with the inclusion of its grade",
						By(
							bound,
							active,
							grades.At(m),
							rHom.At(w),
							group_homomorphism.ComposeHom.At(Z, A.Apply(m), f, Q, id),
							functions.ComposeApply.At(id, f)))
				}))

			lift := a.Have(
				"Each degree below the endpoint has a lift slot",
				"∀n m:num. m < n ⇒ (m, 0) ∈ slot_positions(n)",
				Simp(Fwd(SlotPositionsDef)),
				BySets())
			layers := a.Have(
				"The lift maps land in grades with additive leading coefficients",
				Statement{
					Binders:    "∀m:num.",
					Hypotheses: []string{"m < 2 * L"},
					Conclusion: "abelian_group_on(A(m)) ∧ " +
						"A(m).mul = Q.mul ∧ " +
						"A(m).one = Q.one ∧ " +
						"group_homomorphism(A(m), additive_group(field_ring(F)), π(m)) ∧ " +
						"group_homomorphism(Z, A(m), r((m, 0)))",
				},
				Derive(func(b *Argument) {
					m := b.FixAs[Nat]("m")
					b.Show(
						"Read the two homomorphisms at the lift of degree m",
						ByArith(
							grades.At(m),
							lift.At(width, m),
							leading.At(m),
							rHom.At(b.TermAs[slot]("(m, 0)")),
							pairs.Fst.At(m, b.TermAs[Nat]("0"))))
				}))
			sums := a.Have(
				"Each lift slot sums just the pairs routed to that lift",
				Statement{
					Binders:    "∀z m:num.",
					Hypotheses: []string{"z ∈ Z.carrier", "m < 2 * L"},
					Conclusion: "r((m, 0), z) = module_sum(Q.mul, Q.one, «fibre»((m, 0)), d(z))",
				},
				By(lift, fibres))
			φ, projection := a.UnpackAs[Fun[Nat, Nat]](
				GroupPremises(source, coding, layers, sums,
					RawSlotFieldProjection.At(L, A, Q, Z, V, F, π, ψ, r, d)), "φ")
			code := a.Conjuncts(
				projection,
				"The output code is a homomorphism",
				"Its coordinates are the leading coefficients of the lifts",
				"The products of the input coefficients determine the convolution code")
			identifyCode := code[2]

			commutes := a.Have(
				"The output code sends a product to the field gate on its input codes",
				"∀x y:num. x ∈ X.carrier ∧ y ∈ Y.carrier ⇒ φ(g(x, y)) = «productCode»(x, y)",
				Derive(func(b *Argument) {
					x, y := b.FixAs[Nat]("x"), b.FixAs[Nat]("y")
					points := b.Assume()
					convolution := b.Have(
						"The field gate gives a code for the convolution of the two input vectors",
						"«productCode»(x, y) ∈ V.carrier ∧ "+
							"ψ(«productCode»(x, y)) = field_convolution(F, L, «leftVector»(x), «rightVector»(y))",
						By(
							points,
							fieldGate.At(φ1.Apply(x), φ2.Apply(y)),
							group_homomorphism.MapIn.Read(first[5]).AsFact().At(x),
							group_homomorphism.MapIn.Read(second[5]).AsFact().At(y)))
					products := b.Have(
						"Each lift pair contributes the product of the two leading coefficients",
						Statement{
							Binders:    "∀i j:num.",
							Hypotheses: []string{"i < L", "j < L"},
							Conclusion: "d(g(x, y), «liftPair»(i, j)) ∈ A(i + j).carrier ∧ " +
								"π(i + j, d(g(x, y), «liftPair»(i, j))) = F.mul(«leftVector»(x, i), «rightVector»(y, j))",
						},
						Derive(func(c *Argument) {
							i, j := c.FixAs[Nat]("i"), c.FixAs[Nat]("j")
							bounds := c.Assume()
							s, t := c.TermAs[slot]("(i, 0)"), c.TermAs[slot]("(j, 0)")
							slots := c.TermAs[Set[slot]]("slot_positions(L)")
							lifts := c.Have(
								"The two lifts belong to their input grades",
								"u((i, 0), x) ∈ A(i).carrier ∧ v((j, 0), y) ∈ A(j).carrier",
								By(
									bounds,
									points,
									lift.At(L, i),
									lift.At(L, j),
									uHom.At(s),
									vHom.At(t),
									pairs.Fst,
									group_homomorphism.MapIn.At(X, A.Apply(i), c.TermAs[Fun[Nat, Nat]]("u((i, 0))"), x),
									group_homomorphism.MapIn.At(Y, A.Apply(j), c.TermAs[Fun[Nat, Nat]]("v((j, 0))"), y)))
							value := c.Have(
								"The pair projection recovers their product",
								"d(g(x, y), «liftPair»(i, j)) = β(u((i, 0), x), v((j, 0), y))",
								By(
									bounds,
									points,
									lift.At(L, i),
									lift.At(L, j),
									evaluate.At(x, y, c.TermAs[slotPair]("«liftPair»(i, j)")),
									set_product.InCross.At(slots, slots, s, t),
									pairs.Fst,
									pairs.Snd))
							p, q := u.Apply(s, x), v.Apply(t, y)
							c.Show(
								"Multiply in the sum grade and read the leading terms from the two codes",
								ByArith(
									value,
									bounds,
									points,
									lifts,
									multiply.At(i, j, p, q),
									leadingProduct.At(i, j, p, q),
									leftLeading.At(x, i),
									rightLeading.At(y, j)))
						}))
					lands := b.Unfolded(output[2], term_circuit.GateBiadditiveDef)
					b.Show(
						"The product lies in Z and its lift pairs identify its code",
						By(
							points,
							convolution,
							products,
							lands,
							identifyCode.At(b.TermAs[Nat]("g(x, y)"),
								b.TermAs[Nat]("«productCode»(x, y)"),
								b.TermAs[Fun[Nat, Nat]]("«leftVector»(x)"),
								b.TermAs[Fun[Nat, Nat]]("«rightVector»(y)"))))
				}))

			a.Take(Z)
			a.Take(r)
			a.Take(a.TermAs[Fun[Nat, Nat]]("«total»(2 * L, r)"))
			a.Take(φ)
			a.Take(g)
			a.Show(
				"The routed product supplies a node and an edge preserving the two readings",
				SplitConjAll(
					Case(
						"The output group is abelian",
						By(output[0])),
					Case(
						"The output group is finite",
						By(output[1])),
					Case(
						"Each slot maps both to its grade and to Q",
						By(rHom, ambient)),
					Case(
						"The total is a finite sum of homomorphisms to Q",
						By(
							abelian,
							source,
							ambient,
							RawSlotRouting.At(width),
							module_homomorphism.FiniteSumHom.At(Z, Q, a.TermAs[Set[slot]]("slot_positions(2 * L)"), r))),
					Case(
						"The chosen total sums the output slots",
						Basic()),
					Case(
						"The code map is a homomorphism",
						By(code[0])),
					Case(
						"Its coordinates read the lift slots",
						By(code[1])),
					Case(
						"The gate is biadditive",
						By(output[2])),
					Case(
						"Keep the individual pair projections and their fibre sums",
						Witness(d),
						By(output[4], evaluate, fibres)),
					Case(
						"The gate preserves both the ambient product and the convolution",
						Derive(func(b *Argument) {
							x, y := b.FixAs[Nat]("x"), b.FixAs[Nat]("y")
							b.Show(
								"Use the two input total formulas and the identification of the output code",
								By(totalProduct.At(x, y), first[4].At(x), second[4].At(y), commutes.At(x, y)))
						}))))
		}),
})}
