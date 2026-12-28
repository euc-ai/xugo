package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// GateTreeFormed — the tree with a finite abelian group at each position
// and a biadditive map at each gate is formed with output Y in the root
// sector. Track each far subtree's output group and sector by induction
// on its height, then attach the near leaf at the root.
var GateTreeFormed = gateTreeFormedThm{family.Add(registry.ProofEntry{
	Name: "GateTreeFormed",
	Key:  "prop_d87727702530f0d8",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀η:real. " +
			"∀n:num. " +
			"∀B Y:group_ops(num). " +
			"∀X:(num → num → group_ops(num)). " +
			"∀γ:(num → num → num). " +
			"∀β:(num → num → num → num → num).",
		Hypotheses: []string{
			"ultra_on(U)",
			"abelian_group_on(B)",
			"finite(B.carrier)",
			"abelian_group_on(Y)",
			"finite(Y.carrier)",
			"«groups»",
			"gate_biadditive(B, X(0, 0), Y, γ)",
			"«gates»",
			"«widths»",
			"sector_between(gate_child(η, root_sector(η), 0), " +
				"    root_sector(η), " +
				"    gate_child(η, root_sector(η), 1))",
			"«ordered»",
		},
		Conclusion: "«node»(tree_gate(η, n, γ, Y, β, X), Y, root_sector(η))",
		Abbrev: Abbrev{
			{Name: "groups", Text: "∀a i:num. " +
				"    a ≤ n ∧ i < 2 ^ a ⇒ abelian_group_on(X(a, i)) ∧ finite(X(a, i).carrier)"},
			{Name: "gates", Text: "∀a i:num. " +
				"    a < n ∧ i < 2 ^ a ⇒ " +
				"    gate_biadditive(X(suc(a), 2 * i), X(suc(a), 2 * i + 1), X(a, i), β(a, i))"},
			{Name: "widths", Text: "∀l:num. l ≤ 2 ^ n ⇒ fst(leaf_sector(η, n, l)) < snd(leaf_sector(η, n, l))"},
			{Name: "ordered", Text: "∀a i:num. " +
				"    a < n ∧ i < 2 ^ a ⇒ " +
				"    sector_between(far_sector(η, suc(a), 2 * i), " +
				"        far_sector(η, a, i), " +
				"        far_sector(η, suc(a), 2 * i + 1))"},
			{Name: "Z", Text: "λi:num. λz:D. COND(i = 0, B, X(n, i - 1))"},
			{Name: "leaves", Text: "{j:num | j < 2 ^ n + 1}"},
			{Name: "far", Text: "far_gate(η, λa:num. λi:num. λz:D. β(a, i), λa:num. λi:num. λz:D. X(a, i))"},
			{Name: "node", Text: "λt:gate_term(D). λG:group_ops(num). λI:prod(real, real). " +
				"    term_formed(U, «Z», leaf_sector(η, n), «leaves», t) ∧ " +
				"    term_group(«Z», t) = (λz:D. G) ∧ " +
				"    term_sector(leaf_sector(η, n), t) = I"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			farSubtree := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀η:real. " +
					"∀n:num. " +
					"∀B:group_ops(num). " +
					"∀X:(num → num → group_ops(num)). " +
					"∀β:(num → num → num → num → num).",
				Hypotheses: []string{
					"𝕌 ∈ U",
					"«groups»",
					"«gates»",
					"«widths»",
					"«ordered»",
				},
				Conclusion: "∀h d j:num. " +
					"    d + h = n ∧ j < 2 ^ d ⇒ «node»(«far»(h, d, j), X(d, j), far_sector(η, d, j))",
			}, func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				η *Expr[Real],
				n *Expr[Nat],
				B *Expr[GroupOps[Nat]],
				X *Arrow2[Nat, Nat, GroupOps[Nat]],
				β *Arrow2[Nat, Nat, Fun2[Nat, Nat, Nat]],
				full, groups, gates, widths, ordered Fact,
			) {
				a.Induct("h")
				a.Base(
					"At height zero the far leaves lie at depth n",
					func(b *Argument) {
						d, j := b.FixAs[Nat]("d"), b.FixAs[Nat]("j")
						position := b.Assume()
						index := b.Have(
							"The near leaf occupies index zero, so far position j uses leaf j + 1",
							"d = n ∧ j + 1 ≤ 2 ^ n ∧ j + 1 < 2 ^ n + 1 ∧ j + 1 ≠ 0 ∧ j + 1 - 1 = j ∧ d ≤ n",
							ByArith(position))
						m := b.TermAs[Nat]("j + 1")
						b.Show(
							"The shifted leaf has group X(d, j) and the sector of its far position",
							Simp(
								Fwd(FarGateDef),
								Fwd(term_circuit.TermGroupDef),
								Fwd(term_circuit.TermSectorDef),
								Fwd(term_circuit.TermFormedDef)),
							BySets(full, position, index, groups.At(d, j), widths.At(m), LeafSectorDef.At(η, n, m)))
					})
				a.Step(
					"A gate joins two subtrees of height h",
					func(b *Argument, children Fact) {
						d, j := b.FixAs[Nat]("d"), b.FixAs[Nat]("j")
						position := b.Assume()
						bounds := b.Have(
							"Doubling the number of positions puts both children in the next level",
							"d < n ∧ d ≤ n ∧ suc(d) + h = n ∧ 2 * j < 2 ^ suc(d) ∧ 2 * j + 1 < 2 ^ suc(d)",
							ByArith(position, nat_arith.PowTwoSuc.At(d)))
						below := b.TermAs[Nat]("suc(d)")
						b.Show(
							"The gate maps the two child groups into X(d, j) between their sectors",
							Simp(
								Fwd(FarGateDef),
								Fwd(term_circuit.TermGroupDef),
								Fwd(term_circuit.TermSectorDef),
								Fwd(term_circuit.TermFormedDef)),
							BySets(
								position,
								bounds,
								children.At(below, b.TermAs[Nat]("2 * j")),
								children.At(below, b.TermAs[Nat]("2 * j + 1")),
								ordered.At(d, j),
								groups.At(d, j),
								gates.At(d, j),
								full))
					})
			})

			return ctx.Theorem(headline, func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				η *Expr[Real],
				n *Expr[Nat],
				B, Y *Expr[GroupOps[Nat]],
				X *Arrow2[Nat, Nat, GroupOps[Nat]],
				γ *Arrow2[Nat, Nat, Nat],
				β *Arrow2[Nat, Nat, Fun2[Nat, Nat, Nat]],
				ultra, nearGroup, nearFinite, outputGroup, outputFinite Fact,
				groups, rootGate, gates, widths, rootOrder, ordered Fact,
			) {
				full := a.Have(
					"The ultrafilter contains the whole index set",
					"𝕌 ∈ U",
					BySets(ultra, ultrafilter.UltraOnDef.At(U)))
				start := a.Have(
					"Both the near leaf and the far root start at index zero",
					"0 + n = n ∧ 0 < 2 ^ 0 ∧ 0 ≤ 2 ^ n ∧ 0 < 2 ^ n + 1",
					ByArith())
				zero := ctx.Nat(0)
				far := a.Have(
					"The far subtree supplies group X(0, 0) to the root",
					"«node»(«far»(n, 0, 0), X(0, 0), far_sector(η, 0, 0))",
					By(full, groups, gates, widths, ordered, start, At(farSubtree, U, η, n, B, X, β, n, zero, zero)))
				between := a.Have(
					"The root sector lies between the near leaf and the far subtree",
					"sector_between(leaf_sector(η, n, 0), root_sector(η), far_sector(η, 0, 0))",
					Simp(Fwd(LeafSectorDef), Fwd(FarSectorDef)),
					By(rootOrder))
				a.Show(
					"Join the near leaf of group B to the far subtree by the root gate",
					Simp(
						Fwd(TreeGateDef),
						Fwd(term_circuit.TermGroupDef),
						Fwd(term_circuit.TermSectorDef),
						Fwd(term_circuit.TermFormedDef)),
					BySets(
						start,
						widths.At(zero),
						nearGroup,
						nearFinite,
						far,
						between,
						rootGate,
						outputGroup,
						outputFinite,
						full))
			})
		}),
})}
