package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// RawSlotLevels builds the far binary tree with one common group at each depth.
// Its terminal slots and those of the near leaf are free. The final gate joins
// the near leaf to the far root. Its two readings are the total in the
// ambient quotient and the vector of leading coefficients.
var RawSlotLevels = rawSlotLevelsThm{family.Add(registry.ProofEntry{
	Name: "RawSlotLevels",
	Key:  "prop_43550593a4a77041",
	Build: family.Sections(Statement{
		Binders: "∀n:num. " +
			"∀L:(num → num). " +
			"∀Q:group_ops(num). " +
			"∀A:(num → group_ops(num)). " +
			"∀F:field_ops(num). " +
			"∀β π:(num → num → num). " +
			"∀V:(num → group_ops(num)). " +
			"∀ψ γ:(num → num → num → num).",
		Hypotheses: []string{
			"abelian_group_on(Q)",
			"gate_biadditive(Q, Q, Q, β)",
			"∀m:num. " +
				"    m ≤ 2 * L(0) ⇒ " +
				"    abelian_group_on(A(m)) ∧ " +
				"    finite(A(m).carrier) ∧ " +
				"    group_homomorphism(A(m), Q, λz:num. z) ∧ " +
				"    A(m).mul = Q.mul ∧ " +
				"    A(m).one = Q.one",
			"∀i j x y:num. " +
				"    i ≤ L(0) ∧ j ≤ L(0) ∧ x ∈ A(i).carrier ∧ y ∈ A(j).carrier ⇒ β(x, y) ∈ A(i + j).carrier",
			"∀m:num. m < 2 * L(0) ⇒ group_homomorphism(A(m), additive_group(field_ring(F)), π(m))",
			"∀i j x y:num. " +
				"    i < L(0) ∧ j < L(0) ∧ x ∈ A(i).carrier ∧ y ∈ A(j).carrier ⇒ " +
				"    π(i + j, β(x, y)) = F.mul(π(i, x), π(j, y))",
			"∀d:num. d < n ⇒ L(d) = 2 * L(suc(d))",
			"∀l:num. l ≤ 2 * L(0) ⇒ vector_coding(F, l, V(l), ψ(l))",
			"∀l a b:num. " +
				"    l ≤ L(0) ∧ a ∈ V(l).carrier ∧ b ∈ V(l).carrier ⇒ " +
				"    γ(l, a, b) ∈ V(2 * l).carrier ∧ " +
				"    ψ(2 * l, γ(l, a, b)) = field_convolution(F, l, ψ(l, a), ψ(l, b))",
		},
		Conclusion: "∃X:(num → group_ops(num)). " +
			"∃u:(num → prod(num, num) → num → num). " +
			"∃σ φ:(num → num → num). " +
			"∃g:(num → num → num → num). " +
			"∃B Z:group_ops(num). " +
			"∃b r:(prod(num, num) → num → num). " +
			"∃τ χ ω ρ:(num → num). " +
			"∃f:(num → num → num). " +
			"    (∀d:num. d ≤ n ⇒ «level»(L(d), X(d), u(d), σ(d), φ(d))) ∧ " +
			"    «free»(L(n), X(n), u(n)) ∧ " +
			"    (∀d:num. d < n ⇒ «link»(d, X, u, σ, φ, g)) ∧ " +
			"    «level»(L(0), B, b, τ, χ) ∧ " +
			"    «free»(L(0), B, b) ∧ " +
			"    «level»(2 * L(0), Z, r, ω, ρ) ∧ " +
			"    «edge»(L(0), B, X(0), b, u(0), τ, σ(0), χ, φ(0), Z, r, ω, ρ, f)",
		Abbrev: Abbrev{
			{Name: "route", Text: "λp:prod(prod(num, num), prod(num, num)). " +
				"    (fst(fst(p)) + fst(snd(p)), COND(snd(fst(p)) = 0 ∧ snd(snd(p)) = 0, 0, 1))"},
			{Name: "pairs", Text: "λl:num. set_cross(slot_positions(l), slot_positions(l))"},
			{Name: "fibre", Text: "λl:num. λw:prod(num, num). " +
				"    {p:prod(prod(num, num), prod(num, num)) | p ∈ «pairs»(l) ∧ «route»(p) = w}"},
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
			{Name: "edge", Text: "λl:num. " +
				"λX Y:group_ops(num). " +
				"λu v:(prod(num, num) → num → num). " +
				"λσ₁ σ₂ φ₁ φ₂:(num → num). " +
				"λZ:group_ops(num). " +
				"λr:(prod(num, num) → num → num). " +
				"λσ φ:(num → num). " +
				"λg:(num → num → num). " +
				"    gate_biadditive(X, Y, Z, g) ∧ " +
				"    (∃D₁:(num → prod(prod(num, num), prod(num, num)) → num). " +
				"        (∀p:prod(prod(num, num), prod(num, num)). " +
				"            p ∈ «pairs»(l) ⇒ group_homomorphism(Z, Q, λz:num. D₁(z, p))) ∧ " +
				"        (∀x y:num. ∀p:prod(prod(num, num), prod(num, num)). " +
				"            x ∈ X.carrier ∧ y ∈ Y.carrier ∧ p ∈ «pairs»(l) ⇒ " +
				"            D₁(g(x, y), p) = β(u(fst(p), x), v(snd(p), y))) ∧ " +
				"        (∀z:num. ∀w:prod(num, num). " +
				"            z ∈ Z.carrier ∧ w ∈ slot_positions(2 * l) ⇒ " +
				"            r(w, z) = module_sum(Q.mul, Q.one, «fibre»(l, w), D₁(z)))) ∧ " +
				"    (∀x y:num. " +
				"        x ∈ X.carrier ∧ y ∈ Y.carrier ⇒ " +
				"        σ(g(x, y)) = β(σ₁(x), σ₂(y)) ∧ φ(g(x, y)) = γ(l, φ₁(x), φ₂(y)))"},
			{Name: "level", Text: "λl:num. " +
				"λG:group_ops(num). " +
				"λs:(prod(num, num) → num → num). " +
				"λτ θ:(num → num). " +
				"    «node»(l, V(l), ψ(l), G, s, τ, θ)"},
			{Name: "free", Text: "λl:num. λG:group_ops(num). λs:(prod(num, num) → num → num). " +
				"    raw_slot_coding(l, A, G, λx i:num. s((i, 0), x), λx i:num. s((i, 1), x))"},
			{Name: "leaf", Text: "λl:num. " +
				"∃G:group_ops(num). " +
				"∃s:(prod(num, num) → num → num). " +
				"∃τ θ:(num → num). " +
				"    «level»(l, G, s, τ, θ) ∧ «free»(l, G, s)"},
			{Name: "join", Text: "λl:num. " +
				"λG H:group_ops(num). " +
				"λs t:(prod(num, num) → num → num). " +
				"λτ υ θ ξ:(num → num). " +
				"∃Z:group_ops(num). " +
				"∃r:(prod(num, num) → num → num). " +
				"∃ω ρ:(num → num). " +
				"∃f:(num → num → num). " +
				"    «level»(2 * l, Z, r, ω, ρ) ∧ «edge»(l, G, H, s, t, τ, υ, θ, ξ, Z, r, ω, ρ, f)"},
			{Name: "branch", Text: "λd:num. " +
				"λG:group_ops(num). " +
				"λs:(prod(num, num) → num → num). " +
				"λτ θ:(num → num). " +
				"λZ:group_ops(num). " +
				"λr:(prod(num, num) → num → num). " +
				"λω ρ:(num → num). " +
				"λf:(num → num → num). " +
				"    «edge»(L(suc(d)), G, G, s, s, τ, τ, θ, θ, Z, r, ω, ρ, f)"},
			{Name: "link", Text: "λd:num. " +
				"λX:(num → group_ops(num)). " +
				"λu:(num → prod(num, num) → num → num). " +
				"λσ φ:(num → num → num). " +
				"λg:(num → num → num → num). " +
				"    «branch»(d, X(suc(d)), u(suc(d)), σ(suc(d)), φ(suc(d)), X(d), u(d), σ(d), φ(d), g(d))"},
			{Name: "parent", Text: "λd:num. " +
				"λG:group_ops(num). " +
				"λs:(prod(num, num) → num → num). " +
				"λτ θ:(num → num). " +
				"∃Z:group_ops(num). " +
				"∃r:(prod(num, num) → num → num). " +
				"∃ω ρ:(num → num). " +
				"∃f:(num → num → num). " +
				"    «level»(L(d), Z, r, ω, ρ) ∧ «branch»(d, G, s, τ, θ, Z, r, ω, ρ, f)"},
			{Name: "tail", Text: "λk:num. " +
				"∃X:(num → group_ops(num)). " +
				"∃u:(num → prod(num, num) → num → num). " +
				"∃σ φ:(num → num → num). " +
				"∃g:(num → num → num → num). " +
				"    (∀d:num. k ≤ d ∧ d ≤ n ⇒ «level»(L(d), X(d), u(d), σ(d), φ(d))) ∧ " +
				"    «free»(L(n), X(n), u(n)) ∧ " +
				"    (∀d:num. k ≤ d ∧ d < n ⇒ «link»(d, X, u, σ, φ, g))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			type slots = Fun2[Prod[Nat, Nat], Nat, Nat]
			type reading = Fun[Nat, Nat]
			type groups = Fun[Nat, GroupOps[Nat]]
			type coordinates = Fun[Nat, slots]
			type readings = Op[Nat]
			type gates = Fun[Nat, Op[Nat]]

			farTree := ctx.Lemma(Statement{
				Binders: "∀n:num. " +
					"∀L:(num → num). " +
					"∀Q:group_ops(num). " +
					"∀A:(num → group_ops(num)). " +
					"∀β π:(num → num → num). " +
					"∀V:(num → group_ops(num)). " +
					"∀ψ γ:(num → num → num → num).",
				Hypotheses: []string{
					"«leaf»(L(n))",
					"∀d:num. ∀G:group_ops(num). ∀s:(prod(num, num) → num → num). ∀τ θ:(num → num). " +
						"    d < n ∧ «level»(L(suc(d)), G, s, τ, θ) ⇒ «parent»(d, G, s, τ, θ)",
				},
				Conclusion: "«tail»(0)",
			},
				func(
					a *Argument,
					n *Expr[Nat],
					L *Arrow[Nat, Nat],
					Q *Expr[GroupOps[Nat]],
					A *Arrow[Nat, GroupOps[Nat]],
					β, π *Arrow2[Nat, Nat, Nat],
					V *Arrow[Nat, GroupOps[Nat]],
					ψ, γ *Arrow[Nat, Op[Nat]],
					leaf, extend Fact,
				) {
					a.Show(
						"Build the far levels from the last depth down to zero",
						ByInduction(nat_order.DownwardInduction.At(a.TermAs[Set[Nat]]("«tail»"), n, ctx.Nat(0)),
							Case(
								"At and beyond n the free leaf suffices",
								Derive(func(b *Argument) {
									b.FixAs[Nat]("k")
									past := b.Assume()
									_, _, _, _, last := b.Unpack4As[GroupOps[Nat], slots, reading, reading](leaf)
									b.Take(b.TermAs[groups]("λd:num. G"))
									b.Take(b.TermAs[coordinates]("λd:num. s"))
									b.Take(b.TermAs[readings]("λd:num. τ"))
									b.Take(b.TermAs[readings]("λd:num. θ"))
									b.Take(b.TermAs[gates]("λd x y:num. 0"))
									b.Show(
										"Only the last depth can occur and there is no edge",
										SplitConj(
											Case(
												"The leaf supplies every required node and the terminal coding",
												SplitConj(
													Case(
														"Any required depth equals n",
														Derive(func(c *Argument) {
															c.FixAs[Nat]("d")
															inside := c.Assume()
															atEnd := c.Have(
																"The bounds force the terminal index",
																"d = n",
																ByArith(past, inside))
															c.Do(atEnd.Rw(), By(last))
														})),
													Case(
														"The terminal slots are free",
														By(last)))),
											Case(
												"There is no index strictly below n in this range",
												ByArith(past))))
								})),
							Case(
								"Join two copies of the next level and keep all deeper levels",
								Derive(func(b *Argument) {
									b.FixAs[Nat]("k")
									step := b.Conjuncts(
										b.Assume(),
										"The level lies below n",
										"Every higher starting depth admits a tail")
									next := b.TermAs[Nat]("suc(k)")
									greater := b.Have(
										"The successor lies above k",
										"k < suc(k)",
										ByArith())
									_, _, _, _, _, old := b.Unpack5As[groups, coordinates, readings, readings, gates](
										GroupPremises(greater, step[1].At(next)))
									tail := b.Conjuncts(
										old,
										"The nodes from the successor onward",
										"The free terminal leaf",
										"The gates from the successor onward")
									inside := b.Have(
										"The successor is in the previous range",
										"suc(k) ≤ suc(k) ∧ suc(k) ≤ n",
										ByArith(step[0]))
									_, _, _, _, _, parent := b.Obtain5As[GroupOps[Nat], slots, reading, reading, Op[Nat]](
										"Choose the new parent with the edge from its two identical child spaces",
										"«parent»(k, X(suc(k)), u(suc(k)), σ(suc(k)), φ(suc(k)))",
										By(
											step[0],
											inside,
											tail[0].At(next),
											extend.At(
												b.TermAs[Nat]("k"),
												b.TermAs[GroupOps[Nat]]("X(suc(k))"),
												b.TermAs[slots]("u(suc(k))"),
												b.TermAs[reading]("σ(suc(k))"),
												b.TermAs[reading]("φ(suc(k))"))))
									b.Take(b.TermAs[groups]("λd:num. COND(d = k, Z, X(d))"))
									b.Take(b.TermAs[coordinates]("λd:num. COND(d = k, r, u(d))"))
									b.Take(b.TermAs[readings]("λd:num. COND(d = k, ω, σ(d))"))
									b.Take(b.TermAs[readings]("λd:num. COND(d = k, ρ, φ(d))"))
									b.Take(b.TermAs[gates]("λd:num. COND(d = k, f, g(d))"))
									b.Show(
										"The extended tables satisfy all three requirements",
										SplitConjAll(
											Case(
												"Each depth carries a node of the prescribed length",
												Derive(func(c *Argument) {
													d := c.FixAs[Nat]("d")
													active := c.Assume()
													c.Cases(c.TermAs[Bool]("d = k"))
													c.When(
														"The new level carries the chosen parent",
														func(e *Argument, eq Fact) { e.Do(eq.Rw(), By(parent)) })
													c.Otherwise(
														"At any later level the old node remains",
														func(e *Argument, later Fact) {
															oldRange := e.Have(
																"This node belongs to the old range",
																"suc(k) ≤ d ∧ d ≤ n",
																ByArith(later, active))
															e.Show(
																"Read the node from the previous tables",
																By(later, oldRange, tail[0].At(d)))
														})
												})),
											Case(
												"The update leaves the free leaf intact",
												Derive(func(c *Argument) {
													distinct := c.Have(
														"The last depth differs from k",
														"n ≠ k",
														ByArith(step[0]))
													c.Show(
														"Both terminal tables retain their values",
														By(distinct, tail[1]))
												})),
											Case(
												"Each adjacent pair of levels has its gate",
												Derive(func(c *Argument) {
													d := c.FixAs[Nat]("d")
													active := c.Assume()
													c.Cases(c.TermAs[Bool]("d = k"))
													c.When(
														"At k the new gate still reads the old child",
														func(e *Argument, eq Fact) {
															e.Do(eq.Rw())
															distinct := e.Have(
																"The child index differs from k",
																"suc(k) ≠ k",
																ByArith())
															e.Show(
																"The chosen edge joins these levels",
																By(distinct, parent))
														})
													c.Otherwise(
														"Beyond k neither end of the edge changes",
														func(e *Argument, later Fact) {
															unchanged := e.Have(
																"The edge is old and its child is untouched",
																"suc(k) ≤ d ∧ d < n ∧ suc(d) ≠ k",
																ByArith(later, active))
															e.Show(
																"Read the gate from the previous tables",
																By(later, unchanged, tail[2].At(d)))
														})
												}))))
								}))))
				})
			return ctx.Theorem(headline, func(
				a *Argument,
				n *Expr[Nat],
				L *Arrow[Nat, Nat],
				Q *Expr[GroupOps[Nat]],
				A *Arrow[Nat, GroupOps[Nat]],
				F *Expr[FieldOps[Nat]],
				β, π *Arrow2[Nat, Nat, Nat],
				V *Arrow[Nat, GroupOps[Nat]],
				ψ, γ *Arrow[Nat, Op[Nat]],
				ambient, gate, grades, products, projections, projectedProducts, doubling, vectors, convolution Fact,
			) {
				lengths := a.Have(
					"Every far length is at most the initial one",
					"∀d:num. d ≤ n ⇒ L(d) ≤ L(0)",
					Derive(func(b *Argument) {
						d := b.Binder("d")
						b.Induct(d)
						b.Base(
							"Equality holds at depth zero",
							ByArith())
						b.Step(
							"The preceding length is twice the next one",
							func(c *Argument, previous Fact) {
								c.Do(ByArith(previous, doubling.At(d)))
							})
					}))

				leaves := a.Have(
					"A free leaf is available at any required length",
					"∀l:num. l ≤ L(0) ⇒ «leaf»(l)",
					Derive(func(b *Argument) {
						l := b.FixAs[Nat]("l")
						bounded := b.Assume()
						factors := b.Have(
							"The leaf grades are finite abelian groups in Q",
							Statement{
								Binders:    "∀i:num.",
								Hypotheses: []string{"i ≤ l"},
								Conclusion: "abelian_group_on(A(i)) ∧ " +
									"finite(A(i).carrier) ∧ " +
									"group_homomorphism(A(i), Q, λz:num. z)",
							},
							b.ForEach(func(i *Expr[Nat]) Action { return ByArith(bounded, grades.At(i)) }))
						lifts := b.Have(
							"The lift projections are additive",
							"∀m:num. m < l ⇒ group_homomorphism(A(m), additive_group(field_ring(F)), π(m))",
							b.ForEach(func(m *Expr[Nat]) Action { return ByArith(bounded, projections.At(m)) }))
						inRange := b.Have(
							"The vector code covers this length",
							"l ≤ 2 * L(0)",
							ByArith(bounded))
						b.Show(
							"Use the same vector code as the other nodes of this length",
							By(
								ambient,
								factors,
								lifts,
								inRange,
								vectors.At(l),
								RawSlotLeaf.At(l, Q, A, F, π, V.Apply(l), ψ.Apply(l))))
					}))

				join := a.Have(
					"Two nodes of the same length admit a parent of twice that length",
					Statement{
						Binders:    "∀l:num. ∀G H:group_ops(num). ∀s t:(prod(num, num) → num → num). ∀τ υ θ ξ:(num → num).",
						Hypotheses: []string{"l ≤ L(0)", "«level»(l, G, s, τ, θ)", "«level»(l, H, t, υ, ξ)"},
						Conclusion: "«join»(l, G, H, s, t, τ, υ, θ, ξ)",
					},
					Derive(func(b *Argument) {
						l := b.FixAs[Nat]("l")
						G, H := b.FixAs[GroupOps[Nat]]("G"), b.FixAs[GroupOps[Nat]]("H")
						s, t := b.FixAs[slots]("s"), b.FixAs[slots]("t")
						τ, υ := b.FixAs[reading]("τ"), b.FixAs[reading]("υ")
						θ, ξ := b.FixAs[reading]("θ"), b.FixAs[reading]("ξ")
						children := b.Assume()
						bounded := b.Have(
							"The common child length is in range",
							"l ≤ L(0)",
							By(children))
						targets := b.Have(
							"The group laws restrict to the output grades",
							Statement{
								Binders:    "∀m:num.",
								Hypotheses: []string{"m ≤ 2 * l"},
								Conclusion: "abelian_group_on(A(m)) ∧ " +
									"finite(A(m).carrier) ∧ " +
									"group_homomorphism(A(m), Q, λz:num. z) ∧ " +
									"A(m).mul = Q.mul ∧ " +
									"A(m).one = Q.one",
							},
							b.ForEach(func(m *Expr[Nat]) Action { return ByArith(bounded, grades.At(m)) }))
						closed := b.Have(
							"All products land in the sum grade, including products of remainders",
							"∀i j x y:num. i ≤ l ∧ j ≤ l ∧ x ∈ A(i).carrier ∧ y ∈ A(j).carrier ⇒ β(x, y) ∈ A(i + j).carrier",
							Derive(func(c *Argument) {
								i, j := c.FixAs[Nat]("i"), c.FixAs[Nat]("j")
								x, y := c.FixAs[Nat]("x"), c.FixAs[Nat]("y")
								c.Do(ByArith(bounded, products.At(i, j, x, y)))
							}))
						lifts := b.Have(
							"The output lift projections are additive",
							"∀m:num. m < 2 * l ⇒ group_homomorphism(A(m), additive_group(field_ring(F)), π(m))",
							b.ForEach(func(m *Expr[Nat]) Action { return ByArith(bounded, projections.At(m)) }))
						compatible := b.Have(
							"Projection carries each product of lifts to the field product",
							Statement{
								Binders:    "∀i j x y:num.",
								Hypotheses: []string{"i < l", "j < l", "x ∈ A(i).carrier", "y ∈ A(j).carrier"},
								Conclusion: "π(i + j, β(x, y)) = F.mul(π(i, x), π(j, y))",
							},
							Derive(func(c *Argument) {
								i, j := c.FixAs[Nat]("i"), c.FixAs[Nat]("j")
								x, y := c.FixAs[Nat]("x"), c.FixAs[Nat]("y")
								c.Do(ByArith(bounded, projectedProducts.At(i, j, x, y)))
							}))
						fieldGate := b.Have(
							"The common gate codes convolution at this length",
							Statement{
								Binders:    "∀a b:num.",
								Hypotheses: []string{"a ∈ V(l).carrier", "b ∈ V(l).carrier"},
								Conclusion: "γ(l, a, b) ∈ V(2 * l).carrier ∧ " +
									"ψ(2 * l, γ(l, a, b)) = field_convolution(F, l, ψ(l, a), ψ(l, b))",
							},
							Derive(func(c *Argument) {
								x, y := c.FixAs[Nat]("a"), c.FixAs[Nat]("b")
								c.Do(By(bounded, convolution.At(l, x, y)))
							}))
						width := b.TermAs[Nat]("2 * l")
						inRange := b.Have(
							"There is a code at twice the length",
							"2 * l ≤ 2 * L(0)",
							ByArith(bounded))
						b.Show(
							"Use the prescribed codes for both children and the parent",
							By(
								ambient,
								gate,
								targets,
								closed,
								lifts,
								compatible,
								inRange,
								vectors.At(width),
								fieldGate,
								children,
								RawSlotStep.At(
									l,
									Q,
									A,
									F,
									β,
									π,
									V.Apply(l),
									V.Apply(l),
									V.Apply(width),
									ψ.Apply(l),
									ψ.Apply(l),
									ψ.Apply(width),
									γ.Apply(l),
									G,
									H,
									s,
									t,
									τ,
									υ,
									θ,
									ξ)))
					}))

				extend := a.Have(
					"An adjacent pair of far levels uses two copies of the same child space",
					Statement{
						Binders:    "∀d:num. ∀G:group_ops(num). ∀s:(prod(num, num) → num → num). ∀τ θ:(num → num).",
						Hypotheses: []string{"d < n", "«level»(L(suc(d)), G, s, τ, θ)"},
						Conclusion: "«parent»(d, G, s, τ, θ)",
					},
					Derive(func(b *Argument) {
						d := b.FixAs[Nat]("d")
						G := b.FixAs[GroupOps[Nat]]("G")
						s := b.FixAs[slots]("s")
						τ, θ := b.FixAs[reading]("τ"), b.FixAs[reading]("θ")
						child := b.Assume()
						width := b.Have(
							"The parent has the prescribed length",
							"L(d) = 2 * L(suc(d))",
							By(child, doubling.At(d)))
						allowed := b.Have(
							"The child length is admissible",
							"L(suc(d)) ≤ L(0)",
							ByArith(child, lengths.At(b.TermAs[Nat]("suc(d)"))))
						b.Do(width.Rw(), By(allowed, child, join.At(b.TermAs[Nat]("L(suc(d))"), G, G, s, s, τ, τ, θ, θ)))
					}))

				last := a.Have(
					"The far leaf has an admissible length",
					"L(n) ≤ L(0)",
					ByArith(lengths.At(n)))
				X, u, σ, φ, g, tree := a.Obtain5As[groups, coordinates, readings, readings, gates](
					"Start at the free leaf and build all far levels",
					"«tail»(0)",
					By(last, leaves.At(L.Apply(n)), extend, At(farTree, n, L, Q, A, β, π, V, ψ, γ)))
				far := a.Conjuncts(
					tree,
					"The nodes through depth n",
					"The free terminal leaf",
					"The gates below depth n")
				zero := ctx.Nat(0)
				top := L.Apply(zero)
				full := a.Have(
					"The near leaf uses the full child length",
					"L(0) ≤ L(0)",
					ByArith())
				G, s, τ, θ, near := a.Unpack4As[GroupOps[Nat], slots, reading, reading](
					GroupPremises(full, leaves.At(top)))
				start := a.Have(
					"The far root belongs to the constructed range",
					"0 ≤ 0 ∧ 0 ≤ n",
					ByArith())
				Z, r, ω, ρ, f, root := a.Obtain5As[GroupOps[Nat], slots, reading, reading, Op[Nat]](
					"Join the free near leaf to the far root",
					"«join»(L(0), G, X(0), s, u(0), τ, σ(0), θ, φ(0))",
					By(
						full,
						start,
						near,
						far[0].At(zero),
						join.At(
							top,
							G,
							a.TermAs[GroupOps[Nat]]("X(0)"),
							s,
							a.TermAs[slots]("u(0)"),
							τ,
							a.TermAs[reading]("σ(0)"),
							θ,
							a.TermAs[reading]("φ(0)"))))
				a.Take(X)
				a.Take(u)
				a.Take(σ)
				a.Take(φ)
				a.Take(g)
				a.Take(G)
				a.Take(Z)
				a.Take(s)
				a.Take(r)
				a.Take(τ)
				a.Take(θ)
				a.Take(ω)
				a.Take(ρ)
				a.Take(f)
				nodes := a.Have(
					"Every depth through n has its prescribed node",
					"∀d:num. d ≤ n ⇒ «level»(L(d), X(d), u(d), σ(d), φ(d))",
					a.ForEach(func(d *Expr[Nat]) Action { return ByArith(far[0].At(d)) }))
				links := a.Have(
					"Every depth before n has its edge",
					"∀d:num. d < n ⇒ «link»(d, X, u, σ, φ, g)",
					a.ForEach(func(d *Expr[Nat]) Action { return ByArith(far[2].At(d)) }))
				a.Show(
					"The two free ends and the final join complete the tree",
					By(nodes, far[1], links, near, root))
			})
		}),
})}
