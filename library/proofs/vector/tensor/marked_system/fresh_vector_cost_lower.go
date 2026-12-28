package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// FreshVectorCostLower bounds the joint cost of the coordinate taps of
// a vector computed from fresh inputs. The original coordinate
// legs supply the input depth zero in VectorProjectedCostLower.
var FreshVectorCostLower = freshVectorCostLowerThm{family.Add(registry.ProofEntry{
	Name: "FreshVectorCostLower",
	Key:  "prop_890de0336d4d73b8",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀r:num. " +
			"∀Z:(num → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀t:gate_term(D). " +
			"∀X:group_ops(num). " +
			"∀F:field_ops(num). " +
			"∀m:num. " +
			"∀ψ:(num → num → num). " +
			"∀I:prod(real, real). " +
			"∀c h d:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"c ≤ &0",
			"c ≤ h",
			"∀j:num. j < r ⇒ abelian_group_on(Z(j)) ∧ finite(Z(j).carrier) ∧ fst(S(j)) < snd(S(j))",
			"term_formed(U, «groups», S, «active», t)",
			"term_group(«groups», t) = «source»",
			"term_sector(S, t) = I",
			"fst(I) < snd(I)",
			"field_on(F)",
			"finite(F.carrier)",
			"vector_coding(F, m, X, ψ)",
			"ultra_below(U, " +
				"    term_list_deficit(U, K, ν, p, «C», «groups», S, «reading», «copies», «tap», λj:num. &0, 1), " +
				"    λi:D. d)",
		},
		Conclusion: "term_list_on(U, " +
			"    K, " +
			"    ν, " +
			"    p, " +
			"    «C», " +
			"    «groups», " +
			"    S, " +
			"    «reading», " +
			"    «active», " +
			"    «copies», " +
			"    «pull», " +
			"    m) ∧ " +
			"ultra_below(U, «lower», «projected»)",
		Abbrev: Abbrev{
			{Name: "Q", Text: "λu:num. Z(u).carrier"},
			{Name: "C", Text: "λi:D. fresh_context(K(i), r, «Q», S)"},
			{Name: "groups", Text: "λk:num. λi:D. Z(k)"},
			{Name: "reading", Text: "λk:num. λi:D. λy:(num → num). y(k)"},
			{Name: "active", Text: "{j:num | j < r}"},
			{Name: "source", Text: "λi:D. X"},
			{Name: "copies", Text: "λj:num. t"},
			{Name: "additive", Text: "additive_group(field_ring(F))"},
			{Name: "tap", Text: "λi:D. λj:num. probe_tap(K(i), X, I, depth_site(h))"},
			{Name: "pull", Text: "λi:D. λj:num. " +
				"    probe_pull(K(i), " +
				"        (λx:num. ψ(x, j)), " +
				"        X, " +
				"        depth_site(c), " +
				"        probe_tap(K(i), «additive», I, depth_site(h)))"},
			{Name: "projected", Text: "term_list_cost(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    «C», " +
				"    «groups», " +
				"    S, " +
				"    «reading», " +
				"    «copies», " +
				"    «pull», " +
				"    m)"},
			{Name: "lower", Text: "λi:D. " +
				"    h * sector_width(I, {depth_site(&1)}) * &m * log(&card(F.carrier)) - d"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			r *Expr[Nat],
			Z *Arrow[Nat, GroupOps[Nat]],
			S *Arrow[Nat, Prod[Real, Real]],
			t *Expr[GateTerm[D]],
			X *Expr[GroupOps[Nat]],
			F *Expr[FieldOps[Nat]],
			m *Expr[Nat],
			ψ *Arrow2[Nat, Nat, Nat],
			I *Expr[Prod[Real, Real]],
			c, h, d *Expr[Real],
			system, belowInput, belowHeight, inputs, formed, outputGroup, sector Fact,
			width, fieldOn, finiteF, coding, deficit Fact,
		) {
			taps := GroupPremises(system, inputs, FreshInputTaps.At(U, K, ν, p, r, Z, S))
			C := a.TermAs[Fun[D, ConeContext[A]]]("«C»")
			groups := a.TermAs[Fun2[Nat, D, GroupOps[Nat]]]("«groups»")
			reading := a.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«reading»")
			active := a.TermAs[Set[Nat]]("«active»")
			zero := a.TermAs[Real]("&0")
			a.Show(
				"The fresh taps at depth zero give the projected cost bound for the coded output",
				By(
					taps,
					belowInput,
					belowHeight,
					formed,
					outputGroup,
					sector,
					width,
					fieldOn,
					finiteF,
					coding,
					deficit,
					VectorProjectedCostLower.At(
						U, K, ν, p, C, groups, S, reading, active, t, X, F, m, ψ, I, zero, c, h, d)))
		}),
})}
