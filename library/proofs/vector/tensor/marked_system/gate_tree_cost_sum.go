package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// GateTreeCostSum shows that each projected tree is admissible and bounds their total cost.
// Each field contributes its log size per coordinate. Apply the tree bound at
// the common input floor, then compare all local losses at the common scale N.
var GateTreeCostSum = gateTreeCostSumThm{family.Add(registry.ProofEntry{
	Name: "GateTreeCostSum",
	Key:  "prop_df40bb0128aa936f",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀η:real. " +
			"∀n:num. " +
			"∀S:set(E). " +
			"∀B Y:(E → group_ops(num)). " +
			"∀X:(E → num → num → group_ops(num)). " +
			"∀γ:(E → num → num → num). " +
			"∀β:(E → num → num → num → num → num). " +
			"∀F:(E → field_ops(num)). " +
			"∀m:(E → num). " +
			"∀υ:(E → num → num → num). " +
			"∀a₀ h c R W:real. " +
			"∀N:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"finite(S)",
			"0 < N",
			"a₀ ≤ &0",
			"&0 ≤ h",
			"&1 ≤ R",
			"&0 ≤ c",
			"&0 ≤ η",
			"&0 ≤ «ω»",
			"∀P:E. P ∈ S ⇒ 0 < m(P) ∧ &N ≤ R * &m(P)",
			"Σ_{P∈S} &m(P) * «L»(P) = &N * W",
			"∀l:num. l ≤ 2 ^ n ⇒ fst(leaf_sector(η, n, l)) < snd(leaf_sector(η, n, l))",
			"sector_between(gate_child(η, root_sector(η), 0), " +
				"    root_sector(η), " +
				"    gate_child(η, root_sector(η), 1))",
			"∀a i:num. " +
				"    a < n ∧ i < 2 ^ a ⇒ " +
				"    sector_between(far_sector(η, suc(a), 2 * i), " +
				"        far_sector(η, a, i), " +
				"        far_sector(η, suc(a), 2 * i + 1))",
			"∀P:E. " +
				"    P ∈ S ⇒ " +
				"    abelian_group_on(B(P)) ∧ " +
				"    finite(B(P).carrier) ∧ " +
				"    (∀a i:num. a ≤ n ∧ i < 2 ^ a ⇒ abelian_group_on(X(P, a, i)) ∧ finite(X(P, a, i).carrier)) ∧ " +
				"    gate_biadditive(B(P), X(P, 0, 0), Y(P), γ(P)) ∧ " +
				"    (∀a i:num. " +
				"        a < n ∧ i < 2 ^ a ⇒ " +
				"        gate_biadditive(X(P, suc(a), 2 * i), " +
				"            X(P, suc(a), 2 * i + 1), " +
				"            X(P, a, i), " +
				"            β(P, a, i))) ∧ " +
				"    field_on(F(P)) ∧ " +
				"    finite(F(P).carrier) ∧ " +
				"    vector_coding(F(P), m(P), Y(P), υ(P))",
			"∀P:E. " +
				"    P ∈ S ⇒ " +
				"    ultra_below(U, " +
				"        term_list_deficit(U, " +
				"            K, " +
				"            ν, " +
				"            p, " +
				"            «C»(P), " +
				"            «groups»(P), " +
				"            leaf_sector(η, n), " +
				"            «reading», " +
				"            «copies»(P), " +
				"            «tap»(P), " +
				"            λj:num. &0, " +
				"            1), " +
				"        λi:D. «loss»(P))",
		},
		Conclusion: "(∀P:E. P ∈ S ⇒ «admissible»(P)) ∧ " +
			"ultra_below(U, " +
			"    λi:D. &N * «ω» * (W * h - W * h * (c * R) * (&1 / real_sqrt(&N) + η)), " +
			"    λi:D. Σ_{P∈S} «projected»(P, i))",
		Abbrev: Abbrev{
			{Name: "ω", Text: "sector_width(root_sector(η), {depth_site(&1)})"},
			{Name: "L", Text: "λP:E. log(&card(F(P).carrier))"},
			{Name: "main", Text: "λP:E. h * «ω» * &m(P) * «L»(P)"},
			{Name: "loss", Text: "λP:E. c * «main»(P) * (&1 / real_sqrt(&m(P)) + η)"},
			{Name: "C", Text: "λP:E. λi:D. " +
				"    fresh_context(K(i), " +
				"        2 ^ n + 1, " +
				"        λu:num. COND(u = 0, B(P).carrier, X(P, n, u - 1).carrier), " +
				"        leaf_sector(η, n))"},
			{Name: "groups", Text: "λP:E. λv:num. λi:D. COND(v = 0, B(P), X(P, n, v - 1))"},
			{Name: "reading", Text: "λl:num. λi:D. λy:(num → num). y(l)"},
			{Name: "copies", Text: "λP:E. λj:num. tree_gate(η, n, γ(P), Y(P), β(P), X(P))"},
			{Name: "tap", Text: "λP:E. λi:D. λj:num. probe_tap(K(i), Y(P), root_sector(η), depth_site(h))"},
			{Name: "pull", Text: "λP:E. λi:D. λj:num. " +
				"    probe_pull(K(i), " +
				"        λx:num. υ(P, x, j), " +
				"        Y(P), " +
				"        depth_site(a₀), " +
				"        probe_tap(K(i), additive_group(field_ring(F(P))), root_sector(η), depth_site(h)))"},
			{Name: "admissible", Text: "λP:E. " +
				"    term_list_on(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        «C»(P), " +
				"        «groups»(P), " +
				"        leaf_sector(η, n), " +
				"        «reading», " +
				"        {j:num | j < 2 ^ n + 1}, " +
				"        «copies»(P), " +
				"        «pull»(P), " +
				"        m(P))"},
			{Name: "projected", Text: "λP:E. λi:D. " +
				"    term_list_cost(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        «C»(P), " +
				"        «groups»(P), " +
				"        leaf_sector(η, n), " +
				"        «reading», " +
				"        «copies»(P), " +
				"        «pull»(P), " +
				"        m(P), " +
				"        i)"},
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
			S *Expr[Set[E]],
			B, Y *Arrow[E, GroupOps[Nat]],
			X *Arrow[E, Fun2[Nat, Nat, GroupOps[Nat]]],
			γ *Arrow[E, Op[Nat]],
			β *Arrow[E, Fun[Nat, Fun3[Nat, Nat, Nat, Nat]]],
			F *Arrow[E, FieldOps[Nat]],
			m *Arrow[E, Nat],
			υ *Arrow[E, Op[Nat]],
			a0, h, c, R, W *Expr[Real],
			N *Expr[Nat],
			system, finite, posN, floor, height, scale, nonnegC, nonnegη, width Fact,
			sizes, mass, widths, rootOrder, ordered, trees, deficits Fact,
		) {
			weights := a.Have(
				"Each code has positive length and a nonnegative log weight per coordinate",
				"∀P:E. P ∈ S ⇒ 0 < m(P) ∧ &N ≤ R * &m(P) ∧ &0 ≤ «L»(P)",
				Derive(func(b *Argument) {
					P := b.FixAs[E]("P")
					in := b.Assume()
					nonempty := b.Have(
						"The finite field contains zero and hence has nonzero cardinality",
						"card(F(P).carrier) ≠ 0",
						BySets(
							in,
							trees.At(P),
							field.RingOn.At(F.Apply(P)),
							comm_ring.ZeroIn.At(b.TermAs[RingOps[Nat]]("field_ring(F(P))")),
							cardinality.CardEqZero.At(b.TermAs[Set[Nat]]("F(P).carrier"))))
					b.Show(
						"Its cardinality is at least one, so its logarithm is nonnegative",
						ByArith(
							in,
							sizes.At(P),
							nonempty,
							real_construction.OfNumLessEq.At(b.TermAs[Nat]("1"), b.TermAs[Nat]("card(F(P).carrier)")),
							real_exp_log.LogNonneg.At(b.TermAs[Real]("&card(F(P).carrier)"))))
				}))
			local := a.Have(
				"Each projected list is admissible and costs at least its full weight less the allowed deficit",
				"∀P:E. P ∈ S ⇒ «admissible»(P) ∧ ultra_below(U, λi:D. «main»(P) - «loss»(P), «projected»(P))",
				Derive(func(b *Argument) {
					P := b.FixAs[E]("P")
					in := b.Assume()
					tree := b.Conjuncts(
						GroupPremises(in, trees.At(P)),
						"The near group is abelian",
						"The near group is finite",
						"The far groups are finite abelian groups",
						"The root gate is biadditive",
						"The far gates are biadditive",
						"The coordinates take values in a field",
						"The field is finite",
						"The output has a vector code")
					near, finiteNear, groups, root, gates := tree[0], tree[1], tree[2], tree[3], tree[4]
					fieldOn, finiteField, coding := tree[5], tree[6], tree[7]
					belowHeight := b.Have(
						"The input floor is at most the probe height",
						"a₀ ≤ h",
						ByArith(floor, height))
					b.Show(
						"Apply the tree bound with the coordinate probes pulled back at the input floor",
						By(
							system,
							floor,
							belowHeight,
							near,
							finiteNear,
							groups,
							root,
							gates,
							widths,
							rootOrder,
							ordered,
							fieldOn,
							finiteField,
							coding,
							in,
							deficits.At(P),
							GateTreeCostLower.At(
								U,
								K,
								ν,
								p,
								η,
								n,
								B.Apply(P),
								Y.Apply(P),
								X.Apply(P),
								γ.Apply(P),
								β.Apply(P),
								F.Apply(P),
								m.Apply(P),
								υ.Apply(P),
								a0,
								h,
								b.TermAs[Real]("«loss»(P)"))))
				}))
			a.Show(
				"Keep the projected lists and combine their cost bounds",
				SplitConj(Case(
					"Each list meets the evaluation hypotheses",
					By(local)),
					Case(
						"Sum the projected costs using the total field weight and the common scale",
						By(
							system,
							finite,
							posN,
							width,
							height,
							scale,
							nonnegC,
							nonnegη,
							weights,
							mass,
							local,
							probe_limit.ProbeLimitSystemDef.At(U, K, ν, p),
							RawFieldCostSum.At(
								U,
								S,
								m,
								a.TermAs[Fun[E, Real]]("«L»"),
								N,
								a.TermAs[Real]("«ω»"),
								W,
								h,
								R,
								c,
								η,
								a.TermAs[Fun2[E, D, Real]]("«projected»"))))))
		}),
})}
