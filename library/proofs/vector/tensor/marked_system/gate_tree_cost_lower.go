package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// GateTreeCostLower bounds the joint cost of all coordinates of the tree output.
// The near input occupies slot zero and the far leaves fill the remaining slots.
// Their carriers supply the fresh alphabets for the vector cost bound.
var GateTreeCostLower = gateTreeCostLowerThm{family.Add(registry.ProofEntry{
	Name: "GateTreeCostLower",
	Key:  "prop_156962dc4aded69d",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀η:real. " +
			"∀n:num. " +
			"∀B Y:group_ops(num). " +
			"∀X:(num → num → group_ops(num)). " +
			"∀γ:(num → num → num). " +
			"∀β:(num → num → num → num → num). " +
			"∀F:field_ops(num). " +
			"∀m:num. " +
			"∀υ:(num → num → num). " +
			"∀c h d:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"c ≤ &0",
			"c ≤ h",
			"abelian_group_on(B)",
			"finite(B.carrier)",
			"∀a i:num. a ≤ n ∧ i < 2 ^ a ⇒ abelian_group_on(X(a, i)) ∧ finite(X(a, i).carrier)",
			"gate_biadditive(B, X(0, 0), Y, γ)",
			"∀a i:num. " +
				"    a < n ∧ i < 2 ^ a ⇒ gate_biadditive(X(suc(a), 2 * i), X(suc(a), 2 * i + 1), X(a, i), β(a, i))",
			"∀l:num. l ≤ 2 ^ n ⇒ fst(leaf_sector(η, n, l)) < snd(leaf_sector(η, n, l))",
			"sector_between(gate_child(η, root_sector(η), 0), " +
				"    root_sector(η), " +
				"    gate_child(η, root_sector(η), 1))",
			"∀a i:num. " +
				"    a < n ∧ i < 2 ^ a ⇒ " +
				"    sector_between(far_sector(η, suc(a), 2 * i), " +
				"        far_sector(η, a, i), " +
				"        far_sector(η, suc(a), 2 * i + 1))",
			"field_on(F)",
			"finite(F.carrier)",
			"vector_coding(F, m, Y, υ)",
			"ultra_below(U, " +
				"    term_list_deficit(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        «C», " +
				"        «groups», " +
				"        leaf_sector(η, n), " +
				"        «reading», " +
				"        «copies», " +
				"        «tap», " +
				"        λj:num. &0, " +
				"        1), " +
				"    λi:D. d)",
		},
		Conclusion: "term_list_on(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    «C», " +
			"    «groups», " +
			"    leaf_sector(η, n), " +
			"    «reading», " +
			"    {j:num | j < «r»}, " +
			"    «copies», " +
			"    «pull», " +
			"    m) ∧ " +
			"ultra_below(U, «lower», «projected»)",
		Abbrev: Abbrev{
			{Name: "r", Text: "2 ^ n + 1"},
			{Name: "Z", Text: "λv:num. COND(v = 0, B, X(n, v - 1))"},
			{Name: "Q", Text: "λu:num. COND(u = 0, B.carrier, X(n, u - 1).carrier)"},
			{Name: "C", Text: "λi:D. fresh_context(K(i), «r», «Q», leaf_sector(η, n))"},
			{Name: "groups", Text: "λv:num. λi:D. «Z»(v)"},
			{Name: "reading", Text: "λl:num. λi:D. λy:(num → num). y(l)"},
			{Name: "copies", Text: "λj:num. tree_gate(η, n, γ, Y, β, X)"},
			{Name: "tap", Text: "λi:D. λj:num. probe_tap(K(i), Y, root_sector(η), depth_site(h))"},
			{Name: "pull", Text: "λi:D. λj:num. " +
				"    probe_pull(K(i), " +
				"        (λx:num. υ(x, j)), " +
				"        Y, " +
				"        depth_site(c), " +
				"        probe_tap(K(i), additive_group(field_ring(F)), root_sector(η), depth_site(h)))"},
			{Name: "lower", Text: "λi:D. " +
				"    h * sector_width(root_sector(η), {depth_site(&1)}) * &m * log(&card(F.carrier)) - d"},
			{Name: "projected", Text: "term_list_cost(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    «C», " +
				"    «groups», " +
				"    leaf_sector(η, n), " +
				"    «reading», " +
				"    «copies», " +
				"    «pull», " +
				"    m)"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			η *Expr[Real],
			n *Expr[Nat],
			B, Y *Expr[GroupOps[Nat]],
			X *Arrow2[Nat, Nat, GroupOps[Nat]],
			γ *Arrow2[Nat, Nat, Nat],
			β *Arrow2[Nat, Nat, Fun2[Nat, Nat, Nat]],
			F *Expr[FieldOps[Nat]],
			m *Expr[Nat],
			υ *Arrow2[Nat, Nat, Nat],
			c, h, d *Expr[Real],
			system, belowInput, belowHeight, near, finiteNear Fact,
			groups, rootGate, gates, widths, rootOrder, ordered Fact,
			fieldOn, finiteField, coding, deficit Fact,
		) {
			alphabets := a.Have(
				"The alphabet at each slot is the carrier of its input group",
				"(λu:num. «Z»(u).carrier) = «Q»",
				Derive(func(b *Argument) {
					b.Do(Funext())
					b.FixAs[Nat]("u")
					b.FixAs[Nat]("x")
					b.Cases(b.TermAs[Bool]("u = 0"))
					b.When(
						"Slot zero uses the carrier of B",
						func(branch *Argument, zero Fact) {
							branch.Show(
								"Both sides test membership in B",
								By(zero))
						})
					b.Otherwise(
						"The other slots use the carriers at depth n",
						func(branch *Argument, positive Fact) {
							branch.Show(
								"Both sides select the same far leaf",
								By(positive))
						})
				}))
			inputs := a.Have(
				"Every active input is a finite abelian group in a sector of positive width",
				Statement{
					Binders:    "∀j:num.",
					Hypotheses: []string{"j < «r»"},
					Conclusion: "abelian_group_on(«Z»(j)) ∧ " +
						"finite(«Z»(j).carrier) ∧ " +
						"fst(leaf_sector(η, n, j)) < snd(leaf_sector(η, n, j))",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					active := b.Assume()
					b.Cases(b.TermAs[Bool]("j = 0"))
					b.When(
						"The near input is B",
						func(branch *Argument, zero Fact) {
							branch.Show(
								"Use the hypotheses on B and the width at zero",
								ByArith(zero, near, finiteNear, widths.At(j)))
						})
					b.Otherwise(
						"A positive slot j indexes far leaf j − 1",
						func(branch *Argument, positive Fact) {
							i := branch.TermAs[Nat]("j - 1")
							branch.Show(
								"The active slot bound places this leaf at depth n",
								ByArith(positive, active, groups.At(n, i), widths.At(j)))
						})
				}))
			ultra := a.Have(
				"The limit system supplies the ultrafilter",
				"ultra_on(U)",
				By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
			output := a.Have(
				"The vector code gives a finite abelian output group",
				"abelian_group_on(Y) ∧ finite(Y.carrier)",
				By(fieldOn, finiteField, coding, VectorCodingProjections.At(F, m, Y, υ)))
			width := a.Have(
				"The root sector lies strictly between its children and has positive width",
				"fst(root_sector(η)) < snd(root_sector(η))",
				By(rootOrder, term_circuit.SectorBetweenDef))
			formed := GroupPremises(
				ultra,
				near,
				finiteNear,
				output,
				groups,
				rootGate,
				gates,
				widths,
				rootOrder,
				ordered,
				GateTreeFormed.At(U, η, n, B, Y, X, γ, β))
			bound := a.Simplified(deficit, Rev(alphabets))
			r := a.TermAs[Nat]("«r»")
			Z := a.TermAs[Fun[Nat, GroupOps[Nat]]]("«Z»")
			S := a.TermAs[Fun[Nat, Prod[Real, Real]]]("leaf_sector(η, n)")
			tree := a.TermAs[GateTerm[D]]("tree_gate(η, n, γ, Y, β, X)")
			I := a.TermAs[Prod[Real, Real]]("root_sector(η)")
			a.Show(
				"Apply the fresh vector cost bound to the formed tree with output Y in the root sector",
				alphabets.RwRev(),
				By(
					formed,
					system,
					belowInput,
					belowHeight,
					inputs,
					width,
					fieldOn,
					finiteField,
					coding,
					bound,
					FreshVectorCostLower.At(U, K, ν, p, r, Z, S, tree, Y, F, m, υ, I, c, h, d)))
		}),
})}
