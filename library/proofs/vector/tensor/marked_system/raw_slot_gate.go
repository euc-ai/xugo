package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteSlotGate combines finitely many biadditive maps on a common pair
// of groups. Choose a product element for each tuple of outputs. The
// projections recover the maps and detect both distributive laws.
var FiniteSlotGate = finiteSlotGateThm{family.Add(registry.ProofEntry{
	Name: "FiniteSlotGate",
	Key:  "prop_4594e75815c48fcd",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(I). ∀B:(I → group_ops(num)). ∀X Y:group_ops(num). ∀β:(I → num → num → num).",
		Hypotheses: []string{
			"finite(J)",
			"∀i:I. i ∈ J ⇒ abelian_group_on(B(i)) ∧ finite(B(i).carrier)",
			"group_on(X)",
			"group_on(Y)",
			"∀i:I. i ∈ J ⇒ gate_biadditive(X, Y, B(i), β(i))",
		},
		Conclusion: "∃Z:group_ops(num). ∃d:(num → I → num). ∃g:(num → num → num). " +
			"    abelian_group_on(Z) ∧ " +
			"    finite(Z.carrier) ∧ " +
			"    gate_biadditive(X, Y, Z, g) ∧ " +
			"    (∀i:I. i ∈ J ⇒ group_homomorphism(Z, B(i), λz:num. d(z, i))) ∧ " +
			"    (∀x y:num. ∀i:I. x ∈ X.carrier ∧ y ∈ Y.carrier ∧ i ∈ J ⇒ d(g(x, y), i) = β(i, x, y))",
	}, func(
		a *Argument,
		J *Expr[Set[I]],
		B *Arrow[I, GroupOps[Nat]],
		X, Y *Expr[GroupOps[Nat]],
		β *Expr[Fun3[I, Nat, Nat, Nat]],
		finite, factors, left, right, gates Fact,
	) {
		Z, d, product := a.Unpack2As[GroupOps[Nat], Fun2[Nat, I, Nat]](
			GroupPremises(finite, factors, group_homomorphism.FiniteProductGroup.At(J, B)), "Z", "d")
		parts := a.Conjuncts(
			product,
			"The product is abelian",
			"Its carrier is finite",
			"Each projection is a homomorphism",
			"The projections separate product elements",
			"Every admissible tuple has a preimage")
		projections, separate, realize := parts[2], parts[3], parts[4]
		laws := a.Unfolded(gates, term_circuit.GateBiadditiveDef)
		outputs := a.Have(
			"Each pair gives an admissible tuple of gate outputs",
			Statement{
				Binders:    "∀x y:num.",
				Hypotheses: []string{"x ∈ X.carrier", "y ∈ Y.carrier"},
				Conclusion: "∃z:num. z ∈ Z.carrier ∧ (∀i:I. i ∈ J ⇒ d(z, i) = β(i, x, y))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Nat]("x")
				b.FixAs[Nat]("y")
				inputs := b.Assume()
				b.Show(
					"Realize all coordinates at once",
					By(inputs, laws, realize.At(b.TermAs[Fun[I, Nat]]("λi:I. β(i, x, y)"))))
			}))
		g, values := a.ObtainAs[Fun2[Nat, Nat, Nat]](
			"Choose a product element for each pair",
			"∃g:(num → num → num). ∀x y:num. "+
				"    x ∈ X.carrier ∧ y ∈ Y.carrier ⇒ "+
				"    g(x, y) ∈ Z.carrier ∧ (∀i:I. i ∈ J ⇒ d(g(x, y), i) = β(i, x, y))",
			By(outputs))
		multiply := a.Have(
			"Coordinatewise products determine the product in Z",
			Statement{
				Binders: "∀u v w:num.",
				Hypotheses: []string{
					"u ∈ Z.carrier",
					"v ∈ Z.carrier",
					"w ∈ Z.carrier",
					"∀i:I. i ∈ J ⇒ d(w, i) = B(i).mul(d(u, i), d(v, i))",
				},
				Conclusion: "w = Z.mul(u, v)",
			},
			Derive(func(b *Argument) {
				u := b.FixAs[Nat]("u")
				v := b.FixAs[Nat]("v")
				w := b.FixAs[Nat]("w")
				coordinates := b.Assume()
				agree := b.Have(
					"Every projection agrees on w and the product",
					"∀i:I. i ∈ J ⇒ d(w, i) = d(Z.mul(u, v), i)",
					Derive(func(c *Argument) {
						i := c.FixAs[I]("i")
						active := c.Assume()
						project := c.TermAs[Fun[Nat, Nat]]("λz:num. d(z, i)")
						c.Show(
							"The projection at i preserves multiplication",
							By(
								coordinates,
								active,
								projections.At(i),
								group_homomorphism.MapMul.At(Z, B.Apply(i), project, u, v)))
					}))
				b.Show(
					"Both elements lie in Z, so separation gives equality",
					By(
						coordinates,
						agree,
						separate.At(w, b.TermAs[Nat]("Z.mul(u, v)")),
						group.MulIn.Read(abelian_group.GroupOn.Read(parts[0])).AsFact().At(u, v)))
			}))
		gate := a.Have(
			"The chosen map is biadditive",
			"gate_biadditive(X, Y, Z, g)",
			Unfold(term_circuit.GateBiadditiveDef),
			SplitConjAll(
				Case(
					"The chosen values lie in Z",
					By(values)),
				Case(
					"Multiplying in X multiplies the outputs in every coordinate",
					Derive(func(b *Argument) {
						x := b.FixAs[Nat]("x")
						z := b.FixAs[Nat]("z")
						y := b.FixAs[Nat]("y")
						inputs := b.Assume()
						xz := b.TermAs[Nat]("X.mul(x, z)")
						b.Show(
							"Apply the first distributive law to the three tuples",
							By(
								inputs,
								laws,
								values.At(x, y),
								values.At(z, y),
								values.At(xz, y),
								multiply.At(
									b.TermAs[Nat]("g(x, y)"),
									b.TermAs[Nat]("g(z, y)"),
									b.TermAs[Nat]("g(X.mul(x, z), y)")),
								group.MulIn.Read(left).AsFact().At(x, z)))
					})),
				Case(
					"Multiplying in Y multiplies the outputs in every coordinate",
					Derive(func(b *Argument) {
						x := b.FixAs[Nat]("x")
						y := b.FixAs[Nat]("y")
						z := b.FixAs[Nat]("z")
						inputs := b.Assume()
						yz := b.TermAs[Nat]("Y.mul(y, z)")
						b.Show(
							"Apply the second distributive law to the three tuples",
							By(
								inputs,
								laws,
								values.At(x, y),
								values.At(x, z),
								values.At(x, yz),
								multiply.At(
									b.TermAs[Nat]("g(x, y)"),
									b.TermAs[Nat]("g(x, z)"),
									b.TermAs[Nat]("g(x, Y.mul(y, z))")),
								group.MulIn.Read(right).AsFact().At(y, z)))
					}))))
		a.Take(Z)
		a.Take(d)
		a.Take(g)
		a.Show(
			"The homomorphic projections recover the original gates",
			By(parts[0], parts[1], gate, projections, values))
	}),
})}

// FiniteSlotProductGate collects the products of finitely many pairs of input
// coordinates. Each product takes values in its own finite subgroup of Q.
// The inclusions preserve addition, so both distributive laws hold there.
var FiniteSlotProductGate = finiteSlotProductGateThm{family.Add(registry.ProofEntry{
	Name: "FiniteSlotProductGate",
	Key:  "prop_d964300258945b6f",
	Build: family.Theorem(Statement{
		Binders: "∀J:set(I). " +
			"∀B:(I → group_ops(num)). " +
			"∀X Y Q:group_ops(num). " +
			"∀β:(num → num → num). " +
			"∀u v:(I → num → num).",
		Hypotheses: []string{
			"finite(J)",
			"group_on(X)",
			"group_on(Y)",
			"gate_biadditive(Q, Q, Q, β)",
			"∀i:I. " +
				"    i ∈ J ⇒ " +
				"    abelian_group_on(B(i)) ∧ finite(B(i).carrier) ∧ group_homomorphism(B(i), Q, λa:num. a)",
			"∀i:I. i ∈ J ⇒ group_homomorphism(X, Q, u(i)) ∧ group_homomorphism(Y, Q, v(i))",
			"∀x y:num. ∀i:I. x ∈ X.carrier ∧ y ∈ Y.carrier ∧ i ∈ J ⇒ β(u(i, x), v(i, y)) ∈ B(i).carrier",
		},
		Conclusion: "∃Z:group_ops(num). ∃d:(num → I → num). ∃g:(num → num → num). " +
			"    abelian_group_on(Z) ∧ " +
			"    finite(Z.carrier) ∧ " +
			"    gate_biadditive(X, Y, Z, g) ∧ " +
			"    (∀i:I. i ∈ J ⇒ group_homomorphism(Z, B(i), λz:num. d(z, i))) ∧ " +
			"    (∀x y:num. ∀i:I. x ∈ X.carrier ∧ y ∈ Y.carrier ∧ i ∈ J ⇒ d(g(x, y), i) = β(u(i, x), v(i, y)))",
	},
		func(
			a *Argument,
			J *Expr[Set[I]],
			B *Arrow[I, GroupOps[Nat]],
			X, Y, Q *Expr[GroupOps[Nat]],
			β *Arrow2[Nat, Nat, Nat],
			u, v *Arrow2[I, Nat, Nat],
			finite, left, right, gate, factors, inputMaps, values Fact,
		) {
			gates := a.Have(
				"Each pair of homomorphisms gives a biadditive map into its own factor",
				"∀i:I. i ∈ J ⇒ gate_biadditive(X, Y, B(i), λx y:num. β(u(i, x), v(i, y)))",
				Derive(func(b *Argument) {
					i := b.FixAs[I]("i")
					active := b.Assume()
					ui, vi := b.TermAs[Fun[Nat, Nat]]("u(i)"), b.TermAs[Fun[Nat, Nat]]("v(i)")
					inclusion := b.TermAs[Fun[Nat, Nat]]("λa:num. a")
					laws := b.Conjuncts(
						b.Unfolded(gate, term_circuit.GateBiadditiveDef),
						"Products in Q stay in Q",
						"β distributes over addition in its first input",
						"β distributes over addition in its second input")
					b.Show(
						"Check the range and both distributive laws in B(i)",
						Simp(Fwd(term_circuit.GateBiadditiveDef)),
						SplitConjAll(
							Case(
								"The products lie in B(i)",
								By(values, active)),
							Case(
								"Addition in X passes through u(i) and then the first input of β",
								Derive(func(c *Argument) {
									x, z, y := c.FixAs[Nat]("x"), c.FixAs[Nat]("z"), c.FixAs[Nat]("y")
									points := c.Assume()
									ux, uz, vy := u.Apply(i, x), u.Apply(i, z), v.Apply(i, y)
									c.Show(
										"Distribute in Q and use the inclusion to add the two products in B(i)",
										By(
											active,
											points,
											inputMaps.At(i),
											factors.At(i),
											values.At(x, y, i),
											values.At(z, y, i),
											laws[1].At(ux, uz, vy),
											group_homomorphism.MapMul.At(X, Q, ui, x, z),
											group_homomorphism.MapIn.At(X, Q, ui, x),
											group_homomorphism.MapIn.At(Y, Q, vi, y),
											group_homomorphism.MapIn.At(X, Q, ui, z),
											group_homomorphism.MapMul.At(B.Apply(i), Q, inclusion, β.Apply(ux, vy), β.Apply(uz, vy))))
								})),
							Case(
								"Addition in Y passes through v(i) and then the second input of β",
								Derive(func(c *Argument) {
									x, y, z := c.FixAs[Nat]("x"), c.FixAs[Nat]("y"), c.FixAs[Nat]("z")
									points := c.Assume()
									ux, vy, vz := u.Apply(i, x), v.Apply(i, y), v.Apply(i, z)
									c.Show(
										"Distribute in Q and use the inclusion to add the two products in B(i)",
										By(
											active,
											points,
											inputMaps.At(i),
											factors.At(i),
											values.At(x, y, i),
											values.At(x, z, i),
											laws[2].At(ux, vy, vz),
											group_homomorphism.MapMul.At(Y, Q, vi, y, z),
											group_homomorphism.MapIn.At(X, Q, ui, x),
											group_homomorphism.MapIn.At(Y, Q, vi, y),
											group_homomorphism.MapIn.At(Y, Q, vi, z),
											group_homomorphism.MapMul.At(B.Apply(i), Q, inclusion, β.Apply(ux, vy), β.Apply(ux, vz))))
								}))))
				}))
			products := a.TermAs[Fun3[I, Nat, Nat, Nat]]("λi:I. λx y:num. β(u(i, x), v(i, y))")
			a.Show(
				"Combine the coordinate maps in one finite product",
				By(finite, factors, left, right, gates, FiniteSlotGate.At(J, B, X, Y, products)))
		}),
})}
