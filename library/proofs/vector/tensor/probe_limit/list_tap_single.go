package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitListTapSingle — a tap with the joint fibres of a list at
// the same site has the same limiting cost. Recode the list as one
// entry and remove the restriction of its reading to the old variables.
var ProbeLimitListTapSingle = probeLimitListTapSingleThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitListTapSingle",
	Key:  "prop_caa206e870e02167",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀X:(D → group_ops(num)). " +
			"∀Y:(D → num → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀d:(D → num → real). " +
			"∀f:(D → (num → num) → num). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"{i:D | «good»(i)} ∈ U",
		},
		Conclusion: "ultra_equal(U, «list cost», «single cost»)",
		Abbrev: Abbrev{
			{Name: "finite tap", Text: "probe_tap(K, X, I, d)"},
			{Name: "restricted", Text: "λx:(num → num). f(cone_assignment_pull(C.arity, λv:num. v, x))"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), X(i), I(i), d(i))"},
			{Name: "group list", Text: "λi:D. λj:num. X(i)"},
			{Name: "reading list", Text: "λi:D. λj:num. f(i)"},
			{Name: "list cost", Text: "λi:D. " +
				"    probe_list_cost(K(i), p(i), C(i), λj:num. probe_tap(K(i), Y(i, j), I(i), d(i)), g(i), n)"},
			{Name: "singleton", Text: "λi:D. " +
				"    probe_list_cost(K(i), p(i), C(i), λj:num. «tap»(i), «reading list»(i), suc(0))"},
			{Name: "single cost", Text: "λi:D. probe_cost(K(i), p(i), C(i), «tap»(i), f(i))"},
			{Name: "valid list", Text: "λi:D. ∀j:num. " +
				"    j < n ⇒ " +
				"    abelian_group_on(Y(i, j)) ∧ " +
				"    finite(Y(i, j).carrier) ∧ " +
				"    probe_argument(C(i), Y(i, j), I(i), g(i, j))"},
			{Name: "agree", Text: "λi:D. λx y:(num → num). ∀j:num. j < n ⇒ g(i, j, x) = g(i, j, y)"},
			{Name: "valid single", Text: "λi:D. " +
				"    abelian_group_on(X(i)) ∧ finite(X(i).carrier) ∧ probe_argument(C(i), X(i), I(i), f(i))"},
			{Name: "good", Text: "λi:D. " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    d(i) ∈ vec_plane ∧ " +
				"    «valid single»(i) ∧ " +
				"    «valid list»(i) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(C(i)) ∧ y ∈ cone_assignments(C(i)) ⇒ " +
				"        (f(i, x) = f(i, y) ⇔ «agree»(i, x, y)))"},
			{Name: "recode", Text: "λi:D. " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    d(i) ∈ vec_plane ∧ " +
				"    «valid list»(i) ∧ " +
				"    (∀j:num. j < suc(0) ⇒ «valid single»(i)) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(C(i)) ∧ y ∈ cone_assignments(C(i)) ⇒ " +
				"        («agree»(i, x, y) ⇔ (∀j:num. j < suc(0) ⇒ f(i, x) = f(i, y))))"},
			{Name: "functionals", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))}"},
			{Name: "contexts", Text: "{i:D | cone_context_on(K(i), ν(i), C(i))}"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			singletonCost := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀p:(site_tensor(A, num → real) → real). " +
					"∀C:cone_context(A). " +
					"∀X:group_ops(num). " +
					"∀I:prod(real, real). " +
					"∀d:(num → real). " +
					"∀f:((num → num) → num).",
				Hypotheses: []string{
					"tensor_functional(K, ν, p)",
					"cone_context_on(K, ν, C)",
					"fst(I) < snd(I)",
					"d ∈ vec_plane",
					"abelian_group_on(X)",
					"finite(X.carrier)",
					"probe_argument(C, X, I, f)",
				},
				Conclusion: "probe_list_cost(K, p, C, λj:num. «finite tap», λj:num. f, suc(0)) = " +
					"probe_cost(K, p, C, «finite tap», f)",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					C *Expr[ConeContext[A]],
					X *Expr[GroupOps[Nat]],
					I *Expr[Prod[Real, Real]],
					d *Arrow[Nat, Real],
					f *Arrow[Fun[Nat, Nat], Nat],
					functional, context, sector, site, group, finite, argument Fact,
				) {
					tap := a.Have(
						"The common site supports a tap on the finite group",
						"probe_on(K, ν, X, I, «finite tap»)",
						By(group, finite, sector, site, functional, cone_probe.ProbeTapOn.At(K, ν, p, X, I, d)))
					unchanged := a.Have(
						"Restricting an assignment to its own variables leaves the reading unchanged",
						"∀x:(num → num). x ∈ cone_assignments(C) ⇒ «restricted»(x) = f(x)",
						Derive(func(b *Argument) {
							x := b.FixAs[Fun[Nat, Nat]]("x")
							assigned := b.Assume()
							b.Show(
								"The identity pullback fixes this assignment",
								By(Normalized, assigned, cone_context.ConeAssignmentPullIdentity.At(C, x)))
						}))
					a.Show(
						"The sole entry contributes the cost of the tap",
						CalcEq(
							Leg(
								a.TermAs[Real]("probe_cost(K, p, C, «finite tap», «restricted»)"),
								"The first attachment uses the restricted reading and subtracts one seed",
								Simp(
									Fwd(probe_lattice.ProbeListCostDef),
									Fwd(probe_lattice.ProbeListAttachDef),
									Fwd(real_sum.BelowClauses),
									Fwd(real_construction.AddLeftId),
									Fwd(cone_probe.ProbeCostDef)),
								Refl()),
							FinalLeg(
								"Cost depends only on the reading on assignments",
								By(functional, context, tap, argument, unchanged, cone_probe.ProbeCostCongruence))))
				})
			replace := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). ∀a b c:(D → real).",
				Hypotheses: []string{
					"∀A B:set(D). A ∈ U ∧ A ⊆ B ⇒ B ∈ U",
					"∀A B:set(D). A ∈ U ∧ B ∈ U ⇒ A ∩ B ∈ U",
					"ultra_equal(U, a, b)",
					"{i:D | b(i) = c(i)} ∈ U",
				},
				Conclusion: "ultra_equal(U, a, c)",
			},
				func(
					arg *Argument,
					U *Expr[Set[Set[D]]],
					a, b, c *Arrow[D, Real],
					upward, meet, close, equal Fact,
				) {
					near := arg.Unfolded(close, UltraEqualDef)
					arg.Do(Unfold(UltraEqualDef))
					e := arg.FixAs[Real]("e")
					positive := arg.Assume()
					inside := arg.Have(
						"Where b and c agree the same tolerance works for c",
						"{i:D | |a(i) - b(i)| < e} ∩ {i:D | b(i) = c(i)} ⊆ {i:D | |a(i) - c(i)| < e}",
						BySets())
					arg.Show(
						"The tolerance holds on a large set",
						By(upward, meet, positive, near.At(e), equal, inside))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C *Arrow[D, ConeContext[A]],
					X *Arrow[D, GroupOps[Nat]],
					Y *Arrow2[D, Nat, GroupOps[Nat]],
					I *Arrow[D, Prod[Real, Real]],
					d *Arrow2[D, Nat, Real],
					f *Arrow2[D, Fun[Nat, Nat], Nat],
					g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
					n *Expr[Nat],
					system, context, common Fact,
				) {
					filter := a.Have(
						"The limit system carries an ultrafilter",
						"ultra_on(U)",
						By(system, ProbeLimitSystemDef.At(U, K, ν, p)))
					matching := a.Have(
						"The constant one-entry list has the required joint fibres",
						"{i:D | «recode»(i)} ∈ U",
						Derive(func(b *Argument) {
							one := b.Have(
								"A constant condition on the singleton is tested at zero",
								"∀P:bool. (∀j:num. j < suc(0) ⇒ P) ⇔ P",
								By(Normalized, nat_order.ZeroLessThanSuc.At(ctx.Nat(0))))
							b.Show(
								"Both validity and agreement reduce to those of the single reading",
								Simp(Fwd(one)),
								By(common))
						}))
					recoded := a.Have(
						"Recode all the readings as one entry at the same site",
						"ultra_equal(U, «list cost», «singleton»)",
						By(
							system,
							context,
							matching,
							ProbeLimitListTapRecode.At(U, K, ν, p, C, Y,
								a.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("«group list»"), I, d, g,
								a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("«reading list»"), n, a.TermAs[Nat]("suc(0)"))))
					exact := a.Have(
						"The one-entry cost agrees exactly with the tap cost on a large set",
						"{i:D | «singleton»(i) = «single cost»(i)} ∈ U",
						Derive(func(b *Argument) {
							inside := b.Have(
								"Apply the finite identity wherever the functional, context and tap are valid",
								"«functionals» ∩ «contexts» ∩ {i:D | «good»(i)} ⊆ {i:D | «singleton»(i) = «single cost»(i)}",
								BySets(singletonCost))
							laws := ultrafilter.UltraOnDef.At(U)
							joint := b.Have(
								"All three requirements hold together on a large set",
								"«functionals» ∩ «contexts» ∩ {i:D | «good»(i)} ∈ U",
								By(
									filter,
									system,
									context,
									common,
									ProbeLimitSystemDef.At(U, K, ν, p),
									ProbeLimitContextDef.At(U, K, ν, C),
									laws))
							b.Show(
								"Pass to the full set of equal costs",
								By(filter, joint, inside, laws))
						}))
					a.Show(
						"Replace the one-entry list by its tap in the limit",
						By(a.Unfolded(filter, ultrafilter.UltraOnDef), recoded, exact, replace))
				})
		}),
})}
