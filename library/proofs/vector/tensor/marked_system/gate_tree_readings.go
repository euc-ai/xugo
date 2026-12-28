package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// GateTreeReadings — read one realization at the near leaf and at every
// node of the far tree. The leaf readings inherit tempering from the inputs,
// and every gate supplies a fragment of its two children's readings.
var GateTreeReadings = gateTreeReadingsThm{family.Add(registry.ProofEntry{
	Name: "GateTreeReadings",
	Key:  "prop_dcfee937f0168cb1",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀η:real. " +
			"∀n:num. " +
			"∀B Y:group_ops(num). " +
			"∀X:(num → group_ops(num)). " +
			"∀γ:(num → num → num). " +
			"∀β:(num → num → num → num). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀r:(gate_term(D) → D → (num → num) → num).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"«realized»(«root»)",
		},
		Conclusion: "∃u:(D → (num → num) → num). ∃v:(num → num → D → (num → num) → num). " +
			"    probe_limit_tempered(U, K, ν, p, C, λi:D. B, «near», u) ∧ " +
			"    «same»(u, l(0)) ∈ U ∧ " +
			"    (∀j:num. " +
			"        j < 2 ^ n ⇒ " +
			"        probe_limit_tempered(U, K, ν, p, C, λi:D. X(n), far_sector(η, n, j), v(n, j)) ∧ " +
			"        «same»(v(n, j), l(j + 1)) ∈ U) ∧ " +
			"    (∀a j:num. " +
			"        a < n ∧ j < 2 ^ a ⇒ " +
			"        probe_limit_fragment(U, " +
			"            K, " +
			"            ν, " +
			"            p, " +
			"            C, " +
			"            λi:D. X(a), " +
			"            sector_hull(far_sector(η, suc(a), 2 * j), far_sector(η, suc(a), 2 * j + 1)), " +
			"            far_sector(η, a, j), " +
			"            λi:D. λx:(num → num). β(a, v(suc(a), 2 * j, i, x), v(suc(a), 2 * j + 1, i, x)), " +
			"            v(a, j))) ∧ " +
			"    probe_limit_fragment(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        C, " +
			"        λi:D. Y, " +
			"        sector_hull(«near», far_sector(η, 0, 0)), " +
			"        root_sector(η), " +
			"        λi:D. λx:(num → num). γ(u(i, x), v(0, 0, i, x)), " +
			"        r(«root»))",
		Abbrev: Abbrev{
			{Name: "same", Text: "λg f:(D → (num → num) → num). " +
				"    {i:D | ∀x:(num → num). x ∈ cone_assignments(C(i)) ⇒ g(i, x) = f(i, x)}"},
			{Name: "Z", Text: "λk:num. λi:D. COND(k = 0, B, X(n))"},
			{Name: "combine", Text: "λa j:num. λi:D. β(a)"},
			{Name: "groups", Text: "λa j:num. λi:D. X(a)"},
			{Name: "root", Text: "tree_gate(η, n, γ, Y, λa j:num. β(a), λa j:num. X(a))"},
			{Name: "node", Text: "λd j:num. far_gate(η, «combine», «groups», n - d, d, j)"},
			{Name: "realized", Text: "term_realized(U, K, ν, p, C, «Z», leaf_sector(η, n), l, r)"},
			{Name: "near", Text: "gate_child(η, root_sector(η), 0)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		descend := ctx.Lemma(Statement{
			Binders: "∀P:(num → num → bool). ∀n d j:num.",
			Hypotheses: []string{
				"P(0, 0)",
				"∀a i:num. a < n ∧ i < 2 ^ a ∧ P(a, i) ⇒ P(suc(a), 2 * i) ∧ P(suc(a), 2 * i + 1)",
				"d ≤ n",
				"j < 2 ^ d",
			},
			Conclusion: "P(d, j)",
		},
			func(a *Argument) {

				a.Induct("d")
				a.Base(
					"The far root is the only node at depth zero",
					func(b *Argument) {
						b.FixAs[Fun2[Nat, Nat, Bool]]("P")
						b.FixAs[Nat]("n")
						b.FixAs[Nat]("j")
						bounds := b.Conjuncts(
							b.Assume(),
							"The root has the property",
							"The property passes to both children",
							"The root lies within the tree",
							"The position is less than one")
						b.Show(
							"The position must be zero",
							ByArith(bounds[0], bounds[3]))
					})
				a.Step(
					"A node in the next row is one of its parent's two children",
					func(b *Argument, previous Fact) {
						P := b.FixAs[Fun2[Nat, Nat, Bool]]("P")
						n := b.FixAs[Nat]("n")
						j := b.FixAs[Nat]("j")
						bounds := b.Conjuncts(
							b.Assume(),
							"The root has the property",
							"The property passes to both children",
							"The next row lies within the tree",
							"The position lies in the next row")
						address := b.Have(
							"Division by two gives both the parent position and the choice of child",
							"d < n ∧ div(j, 2) < 2 ^ d ∧ (j = 2 * div(j, 2) ∨ j = 2 * div(j, 2) + 1)",
							ByArith(bounds[3], bounds[2], nat_div_mod.Division.At(j, b.TermAs[Nat]("2"))))
						i := b.TermAs[Nat]("div(j, 2)")
						parent := b.Have(
							"The parent has the property by induction",
							"P(d, div(j, 2))",
							ByArith(bounds[1], bounds[0], address, previous.At(P, n, i)))
						b.Show(
							"Both choices inherit the property",
							By(address, parent, bounds[1].At(b.TermAs[Nat]("d"), i)))
					})
			})
		nodeSector := ctx.Lemma(Statement{
			Binders: "∀η:real. " +
				"∀β:(num → num → D → num → num → num). " +
				"∀X:(num → num → D → group_ops(num)). " +
				"∀n d j:num.",
			Hypotheses: []string{
				"d ≤ n",
			},
			Conclusion: "term_sector(leaf_sector(η, n), far_gate(η, β, X, n - d, d, j)) = far_sector(η, d, j)",
		},
			func(
				a *Argument,
				η *Expr[Real],
				β *Expr[Fun3[Nat, Nat, D, Fun2[Nat, Nat, Nat]]],
				X *Expr[Fun3[Nat, Nat, D, GroupOps[Nat]]],
				n, d, j *Expr[Nat],
				depth Fact,
			) {

				a.Cases(a.TermAs[Bool]("d = n"))
				a.When(
					"At depth n the node is leaf j + 1",
					func(b *Argument, last Fact) {
						b.Show(
							"The far leaves start just after the near leaf",
							last.Rw(),
							Simp(
								Fwd(nat_monus.SubRefl),
								Fwd(FarGateDef),
								Fwd(term_circuit.TermSectorDef),
								Fwd(LeafSectorDef),
								Fwd(nat_monus.AddSubCancel)),
							ByArith())
					})
				a.Otherwise(
					"Above the leaves the gate carries its own sector",
					func(b *Argument, earlier Fact) {
						height := b.Have(
							"Descending one level removes one gate",
							"n - d = suc(n - suc(d))",
							ByArith(earlier, depth))
						b.Show(
							"Read the sector of that gate",
							height.Rw(),
							Simp(Fwd(FarGateDef), Fwd(term_circuit.TermSectorDef)),
							Refl())
					})
			})
		return ctx.Theorem(headline,
			func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				C *Arrow[D, ConeContext[A]],
				η *Expr[Real],
				n *Expr[Nat],
				B, Y *Expr[GroupOps[Nat]],
				X *Arrow[Nat, GroupOps[Nat]],
				γ *Arrow2[Nat, Nat, Nat],
				β *Expr[Fun3[Nat, Nat, Nat, Nat]],
				l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
				r *Expr[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]],
				system, realized Fact,
			) {

				root := a.Conjuncts(
					a.Simplified(
						realized,
						Fwd(TreeGateDef),
						Fwd(term_circuit.TermRealizedDef),
						Fwd(term_circuit.TermSectorDef)),
					"The root supplies the fragment of the two branches",
					"The near input is tempered",
					"The near reading agrees with its input on assignments",
					"The far subtree is realized")
				gate := a.Have(
					"Each realized far gate gives its two child realizations and their fragment",
					Statement{
						Binders:    "∀d j:num.",
						Hypotheses: []string{"d < n"},
						Conclusion: "«realized»(«node»(d, j)) ⇒ " +
							"«realized»(«node»(suc(d), 2 * j)) ∧ " +
							"«realized»(«node»(suc(d), 2 * j + 1)) ∧ " +
							"probe_limit_fragment(U, " +
							"    K, " +
							"    ν, " +
							"    p, " +
							"    C, " +
							"    λi:D. X(d), " +
							"    sector_hull(far_sector(η, suc(d), 2 * j), far_sector(η, suc(d), 2 * j + 1)), " +
							"    far_sector(η, d, j), " +
							"    λi:D. λx:(num → num). " +
							"        β(d, r(«node»(suc(d), 2 * j), i, x), r(«node»(suc(d), 2 * j + 1), i, x)), " +
							"    r(«node»(d, j)))",
					},
					Derive(func(b *Argument) {
						b.FixAs[Nat]("d")
						b.FixAs[Nat]("j")
						internal := b.Assume()
						b.Have(
							"The sector formula applies at the children's depth",
							"suc(d) ≤ n",
							ByArith(internal))
						height := b.Have(
							"The two children have one fewer gate level",
							"n - d = suc(n - suc(d))",
							ByArith(internal))
						b.Show(
							"Read the realization at this gate using the sectors of both children",
							Simp(Fwd(height), Fwd(FarGateDef), Fwd(term_circuit.TermRealizedDef), Fwd(nodeSector)),
							Basic())
					}))
				nodes := a.Have(
					"Realization reaches every node from the far root",
					"∀d j:num. d ≤ n ∧ j < 2 ^ d ⇒ «realized»(«node»(d, j))",
					Derive(func(b *Argument) {
						d, j := b.FixAs[Nat]("d"), b.FixAs[Nat]("j")
						inside := b.Assume()
						b.Show(
							"Apply descent to the realization predicate",
							By(
								root[3],
								gate,
								inside,
								nat_monus.Sub,
								At(descend, b.TermAs[Fun2[Nat, Nat, Bool]]("λa i:num. «realized»(«node»(a, i))"), n, d, j)))
					}))
				zero := a.TermAs[Nat]("0")
				near := a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("r(term_leaf(0))")
				a.Take(near)
				a.Take(a.TermAs[Fun3[Nat, Nat, D, Fun[Fun[Nat, Nat], Nat]]]("λd j:num. r(«node»(d, j))"))
				a.Show(
					"Read the leaves and gates of this single realization",
					SplitConjAll(
						Case(
							"The near reading inherits tempering from input zero",
							ByArith(
								system,
								root[1],
								root[2],
								LeafSectorDef.At(η, n, zero),
								term_circuit.ProbeLimitTemperedCongruence.At(
									U,
									K,
									ν,
									p,
									C,
									a.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. B"),
									a.TermAs[Prod[Real, Real]]("«near»"),
									a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l(0)"),
									near))),
						Case(
							"It agrees with input zero on assignments",
							By(root[2])),
						Case(
							"At depth n the reading at position j agrees with input j + 1 and inherits its tempering",
							Derive(func(b *Argument) {
								j := b.FixAs[Nat]("j")
								inside := b.Assume()
								leaf := b.Have(
									"The final row consists of realized leaves",
									"«realized»(«node»(n, j))",
									ByArith(inside, nodes.At(n, j)))
								input := b.Simplified(
									leaf,
									Fwd(nat_monus.SubRefl),
									Fwd(FarGateDef),
									Fwd(term_circuit.TermRealizedDef),
									Fwd(LeafSectorDef),
									Fwd(nat_monus.AddSubCancel))
								b.Show(
									"Transfer tempering along the leaf equality on assignments",
									Simp(Fwd(nat_monus.SubRefl), Fwd(FarGateDef)),
									ByArith(
										system,
										input,
										term_circuit.ProbeLimitTemperedCongruence.At(
											U,
											K,
											ν,
											p,
											C,
											b.TermAs[Fun[D, GroupOps[Nat]]]("λi:D. X(n)"),
											b.TermAs[Prod[Real, Real]]("far_sector(η, n, j)"),
											b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l(j + 1)"),
											b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("r(term_leaf(j + 1))"))))
							})),
						Case(
							"Every internal far node supplies the indicated fragment",
							Derive(func(b *Argument) {
								level, j := b.FixAs[Nat]("a"), b.FixAs[Nat]("j")
								internal := b.Assume()
								b.Show(
									"Read the gate at that node",
									ByArith(internal, nodes.At(level, j), gate.At(level, j)))
							})),
						Case(
							"The root combines the near reading with the far root at depth zero",
							Simp(Fwd(TreeGateDef)),
							ByArith(
								root[0],
								LeafSectorDef.At(η, n, zero),
								At(
									nodeSector,
									η,
									a.TermAs[Fun3[Nat, Nat, D, Fun2[Nat, Nat, Nat]]]("«combine»"),
									a.TermAs[Fun3[Nat, Nat, D, GroupOps[Nat]]]("«groups»"),
									n,
									zero,
									zero)))))
			})
	}),
})}
