package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// TreeReductionFormed — reducing the literal tree with the same finite
// abelian group and biadditive gate at every node gives a well-formed term.
// Propagate the group and sector up the far subtree, then join the near
// leaf. Both the literal and the reduced tree have the root sector.
var TreeReductionFormed = treeReductionFormedThm{family.Add(registry.ProofEntry{
	Name: "TreeReductionFormed",
	Key:  "prop_d6cb9b554debebae",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀η s:real. " +
			"∀n:num. " +
			"∀X:(D → group_ops(num)). " +
			"∀φ:(D → (num → int) → num). " +
			"∀β:(D → num → num → num).",
		Hypotheses: []string{
			"ultra_on(U)",
			"«good» ∈ U",
			"∀l:num. l ≤ 2 ^ n ⇒ fst(leaf_sector(η, n, l)) < snd(leaf_sector(η, n, l))",
			"sector_between(gate_child(η, root_sector(η), 0), " +
				"    root_sector(η), " +
				"    gate_child(η, root_sector(η), 1))",
			"«ordered»",
		},
		Conclusion: "«node»(tree_term(η, s, n), root_sector(η)) ∧ " +
			"literal_sector⟨D:D⟩(leaf_sector(η, n), tree_term(η, s, n)) = root_sector(η)",
		Abbrev: Abbrev{
			{Name: "Z", Text: "λm:num. X"},
			{Name: "leaves", Text: "{l:num | l ≤ 2 ^ n}"},
			{Name: "reduce", Text: "literal_reduce(leaf_sector(η, n), X, φ, β)"},
			{Name: "node", Text: "λt:literal_term(D). λI:prod(real, real). " +
				"    term_formed(U, «Z», leaf_sector(η, n), «leaves», «reduce»(t)) ∧ " +
				"    term_group(«Z», «reduce»(t)) = X ∧ " +
				"    term_sector(leaf_sector(η, n), «reduce»(t)) = I"},
			{Name: "farRoot", Text: "far_term⟨D:D⟩(η, s, n, 0, 0)"},
			{Name: "ordered", Text: "∀e q:num. " +
				"    e < n ∧ q < 2 ^ e ⇒ " +
				"    sector_between(far_sector(η, suc(e), 2 * q), " +
				"        far_sector(η, e, q), " +
				"        far_sector(η, suc(e), 2 * q + 1))"},
			{Name: "groups", Text: "{i:D | abelian_group_on(X(i)) ∧ finite(X(i).carrier)}"},
			{Name: "good", Text: "{i:D | " +
				"    abelian_group_on(X(i)) ∧ finite(X(i).carrier) ∧ gate_biadditive(X(i), X(i), X(i), β(i))}"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			farSubtree := ctx.Lemma(Statement{
				Binders: "∀η s:real. ∀n:num. ∀P:(literal_term(D) → prod(real, real) → bool).",
				Hypotheses: []string{
					"∀m:num. m ≤ 2 ^ n ⇒ P(literal_leaf(m), leaf_sector(η, n, m))",
					"∀t u:literal_term(D). ∀I J K:prod(real, real). " +
						"    P(t, I) ∧ P(u, K) ∧ sector_between(I, J, K) ⇒ P(literal_gate(J, s, t, u), J)",
					"«ordered»",
				},
				Conclusion: "∀h d j:num. d + h = n ∧ j < 2 ^ d ⇒ P(far_term(η, s, h, d, j), far_sector(η, d, j))",
			}, func(
				a *Argument,
				η, s *Expr[Real],
				n *Expr[Nat],
				P *Arrow2[term_circuit.LiteralTerm[D], Prod[Real, Real], Bool],
				leaf, gate, ordered Fact,
			) {
				a.Induct("h")
				a.Base(
					"A far leaf has depth n",
					func(b *Argument) {
						b.FixAs[Nat]("d")
						b.FixAs[Nat]("j")
						position := b.Assume()
						index := b.Have(
							"The near leaf occupies index zero, so the far indices start at one",
							"d = n ∧ j + 1 ≤ 2 ^ n ∧ j + 1 ≠ 0 ∧ j + 1 - 1 = j",
							ByArith(position))
						m := b.TermAs[Nat]("j + 1")
						b.Show(
							"Leaf j + 1 carries the sector of position j",
							Simp(Fwd(FarTermDef)),
							By(index, leaf.At(m), LeafSectorDef.At(η, n, m)))
					})
				a.Step(
					"A positive height leaves one gate above the two child subtrees",
					func(b *Argument, children Fact) {
						d, j := b.FixAs[Nat]("d"), b.FixAs[Nat]("j")
						position := b.Assume()
						bounds := b.Have(
							"The next level has twice as many positions",
							"d < n ∧ suc(d) + h = n ∧ 2 * j < 2 ^ suc(d) ∧ 2 * j + 1 < 2 ^ suc(d)",
							ByArith(position, nat_arith.PowTwoSuc.At(d)))
						below := b.TermAs[Nat]("suc(d)")
						b.Show(
							"Join the two children with their parent sector between them",
							Simp(Fwd(FarTermDef)),
							By(
								position,
								bounds,
								children.At(below, b.TermAs[Nat]("2 * j")),
								children.At(below, b.TermAs[Nat]("2 * j + 1")),
								ordered.At(d, j),
								gate.At(
									b.TermAs[term_circuit.LiteralTerm[D]]("far_term⟨D:D⟩(η, s, h, suc(d), 2 * j)"),
									b.TermAs[term_circuit.LiteralTerm[D]]("far_term⟨D:D⟩(η, s, h, suc(d), 2 * j + 1)"),
									b.TermAs[Prod[Real, Real]]("far_sector(η, suc(d), 2 * j)"),
									b.TermAs[Prod[Real, Real]]("far_sector(η, d, j)"),
									b.TermAs[Prod[Real, Real]]("far_sector(η, suc(d), 2 * j + 1)"))))
					})
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				η, s *Expr[Real],
				n *Expr[Nat],
				X *Arrow[D, GroupOps[Nat]],
				φ *Arrow2[D, Fun[Nat, Int], Nat],
				β *Expr[Fun3[D, Nat, Nat, Nat]],
				ultra, products, widths, root, ordered Fact,
			) {
				groups := a.Have(
					"Almost every index carries a finite abelian group",
					"«groups» ∈ U",
					Derive(func(b *Argument) {
						inclusion := b.Have(
							"The gate hypotheses include the group hypotheses",
							"«good» ⊆ «groups»",
							BySets())
						b.Show(
							"Pass to the larger set",
							By(ultra, products, inclusion, ultrafilter.UltraOnDef.At(U)))
					}))
				leaf := a.Have(
					"Reduction preserves the index and sector of every leaf",
					"∀m:num. m ≤ 2 ^ n ⇒ «node»(literal_leaf(m), leaf_sector(η, n, m))",
					Derive(func(b *Argument) {
						m := b.FixAs[Nat]("m")
						inRange := b.Assume()
						b.Show(
							"The leaf has positive width and its assigned group is X",
							Simp(
								Fwd(term_circuit.LiteralReduceDef),
								Fwd(term_circuit.TermGroupDef),
								Fwd(term_circuit.TermSectorDef),
								Fwd(term_circuit.TermFormedDef)),
							By(inRange, widths.At(m), groups))
					}))
				gate := a.Have(
					"A gate between the two child sectors preserves formation and the group X",
					Statement{
						Binders:    "∀t u:literal_term(D). ∀I J K:prod(real, real).",
						Hypotheses: []string{"«node»(t, I)", "«node»(u, K)", "sector_between(I, J, K)"},
						Conclusion: "«node»(literal_gate(J, s, t, u), J)",
					},
					Derive(func(b *Argument) {
						b.FixAs[term_circuit.LiteralTerm[D]]("t")
						b.FixAs[term_circuit.LiteralTerm[D]]("u")
						b.FixAs[Prod[Real, Real]]("I")
						b.FixAs[Prod[Real, Real]]("J")
						b.FixAs[Prod[Real, Real]]("K")
						inputs := b.Assume()
						b.Show(
							"Both inputs have group X, on which the product is biadditive",
							Simp(
								Fwd(term_circuit.LiteralReduceDef),
								Fwd(term_circuit.TermGroupDef),
								Fwd(term_circuit.TermSectorDef),
								Fwd(term_circuit.TermFormedDef)),
							By(inputs, products))
					}))
				zero := ctx.Nat(0)
				start := a.Have(
					"The near leaf and the far root both have index zero in their respective ranges",
					"0 + n = n ∧ 0 < 2 ^ 0 ∧ 0 ≤ 2 ^ n",
					ByArith())
				node := a.TermAs[Fun2[term_circuit.LiteralTerm[D], Prod[Real, Real], Bool]]("«node»")
				far := a.Have(
					"Propagate formation and the prescribed sectors up the far subtree",
					"«node»(«farRoot», far_sector(η, 0, 0))",
					By(leaf, gate, ordered, start, At(farSubtree, η, s, n, node, n, zero, zero)))
				between := a.Have(
					"The root sector lies between the near leaf and the far root",
					"sector_between(leaf_sector(η, n, 0), root_sector(η), far_sector(η, 0, 0))",
					Simp(Fwd(LeafSectorDef), Fwd(FarSectorDef)),
					By(root))
				a.Show(
					"Join the near leaf to the far subtree at the common root sector",
					Simp(Fwd(TreeTermDef), Fwd(term_circuit.LiteralSectorDef)),
					By(
						start,
						between,
						leaf.At(zero),
						far,
						gate.At(a.TermAs[term_circuit.LiteralTerm[D]]("literal_leaf⟨D:D⟩(0)"),
							a.TermAs[term_circuit.LiteralTerm[D]]("«farRoot»"),
							a.TermAs[Prod[Real, Real]]("leaf_sector(η, n, 0)"),
							a.TermAs[Prod[Real, Real]]("root_sector(η)"),
							a.TermAs[Prod[Real, Real]]("far_sector(η, 0, 0)"))))
			})
		}),
})}
