package probe_limit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ProbeLimitListSupplyBound — if adjoining F supplies every reading of G,
// then G costs at most F in the limit. Rotate the two blocks to bound G
// by the cost of F plus the vanishing cost of the lifted G block.
var ProbeLimitListSupplyBound = probeLimitListSupplyBoundThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitListSupplyBound",
	Key:  "prop_d9e3ecfcce52f757",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀F G:(D → num → cone_probe(A)). " +
			"∀f g:(D → num → (num → num) → num). " +
			"∀X Y:(D → num → group_ops(num)). " +
			"∀I J:(D → num → prod(real, real)). " +
			"∀k n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"{i:D | «valid F»(i, k)} ∈ U",
			"{i:D | «valid G»(i)} ∈ U",
			"∀j:num. " +
				"    j < n ⇒ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        «after F», " +
				"        λi:D. G(i, j), " +
				"        probe_limit_carry(C, «identity», λi:D. g(i, j)))",
		},
		Conclusion: "ultra_below(U, «cost G», «cost F»)",
		Abbrev: Abbrev{
			{Name: "identity", Text: "λi:D. λv:num. v"},
			{Name: "functional", Text: "λi:D. tensor_functional(K(i), ν(i), p(i))"},
			{Name: "context", Text: "λi:D. cone_context_on(K(i), ν(i), C(i))"},
			{Name: "base", Text: "λi:D. «functional»(i) ∧ «context»(i)"},
			{Name: "valid F", Text: "λi:D. λm:num. ∀j:num. " +
				"    j < m ⇒ " +
				"    probe_on(K(i), ν(i), X(i, j), I(i, j), F(i, j)) ∧ " +
				"    probe_argument(C(i), X(i, j), I(i, j), f(i, j))"},
			{Name: "valid G", Text: "λi:D. ∀j:num. " +
				"    j < n ⇒ " +
				"    probe_on(K(i), ν(i), Y(i, j), J(i, j), G(i, j)) ∧ " +
				"    probe_argument(C(i), Y(i, j), J(i, j), g(i, j))"},
			{Name: "prefix", Text: "λi:D. λm:num. «base»(i) ∧ («valid F»(i, m))"},
			{Name: "both", Text: "λi:D. «prefix»(i, k) ∧ («valid G»(i))"},
			{Name: "after F", Text: "λi:D. probe_list_attach(K(i), C(i), F(i), f(i), k)"},
			{Name: "cost F", Text: "λi:D. probe_list_cost(K(i), p(i), C(i), F(i), f(i), k)"},
			{Name: "cost G", Text: "λi:D. probe_list_cost(K(i), p(i), C(i), G(i), g(i), n)"},
			{Name: "lift", Text: "λi:D. λj:num. λx:(num → num). " +
				"    g(i, j, cone_assignment_pull(C(i).arity, λv:num. v, x))"},
			{Name: "tail cost", Text: "λi:D. probe_list_cost(K(i), p(i), «after F»(i), G(i), «lift»(i), n)"},
			{Name: "valid tail", Text: "λi:D. " +
				"    «functional»(i) ∧ " +
				"    cone_context_on(K(i), ν(i), «after F»(i)) ∧ " +
				"    (∀j:num. " +
				"        j < n ⇒ " +
				"        probe_on(K(i), ν(i), Y(i, j), J(i, j), G(i, j)) ∧ " +
				"        probe_argument(«after F»(i), Y(i, j), J(i, j), «lift»(i, j)))"},
			{Name: "bound", Text: "λi:D. «cost G»(i) ≤ «cost F»(i) + «tail cost»(i)"},
			{Name: "last probe", Text: "λi:D. F(i, k)"},
			{Name: "last argument", Text: "λi:D. f(i, k)"},
			{Name: "increment", Text: "λi:D. " +
				"    probe_cost(K(i), " +
				"        p(i), " +
				"        «after F»(i), " +
				"        F(i, k), " +
				"        probe_limit_carry(C, «identity», «last argument», i))"},
			{Name: "next cost", Text: "λi:D. probe_list_cost(K(i), p(i), C(i), F(i), f(i), suc(k))"},
			{Name: "B", Text: "λj:num. COND(j < n, G(j), F(j - n))"},
			{Name: "b", Text: "λj:num. COND(j < n, g(j), f(j - n))"},
			{Name: "Z", Text: "λj:num. COND(j < n, Y(j), X(j - n))"},
			{Name: "H", Text: "λj:num. COND(j < n, J(j), I(j - n))"},
			{Name: "σ", Text: "λj:num. COND(j < k, n + j, j - k)"},
			{Name: "R", Text: "λj:num. «B»(«σ»(j))"},
			{Name: "r", Text: "λj:num. «b»(«σ»(j))"},
			{Name: "E", Text: "probe_list_attach(K, C, F, f, k)"},
			{Name: "T", Text: "λj:num. «R»(k + j)"},
			{Name: "old", Text: "λx:(num → num). cone_assignment_pull(C.arity, λv:num. v, x)"},
			{Name: "t", Text: "λj:num. λx:(num → num). «r»(k + j, «old»(x))"},
			{Name: "u", Text: "λj:num. λx:(num → num). g(j, «old»(x))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		combine := listCostCombine(ctx)
		meet := ctx.Lemma(Statement{
			Binders:    "∀U:set(set(D)). ∀P Q:(D → bool).",
			Hypotheses: []string{"ultra_on(U)", "{i:D | P(i)} ∈ U", "{i:D | Q(i)} ∈ U"},
			Conclusion: "{i:D | P(i) ∧ Q(i)} ∈ U",
		}, func(a *Argument, U *Expr[Set[Set[D]]], P, Q *Arrow[D, Bool], ultra, first, second Fact) {
			a.Show(
				"Both statements hold on a large set",
				By(ultra, first, second, At(combine, U, P, Q, a.TermAs[Set[D]]("λi:D. P(i) ∧ Q(i)"))))
		})
		weaken := ctx.Lemma(Statement{
			Binders:    "∀U:set(set(D)). ∀P Q:(D → bool).",
			Hypotheses: []string{"ultra_on(U)", "{i:D | P(i)} ∈ U", "∀i:D. P(i) ⇒ Q(i)"},
			Conclusion: "{i:D | Q(i)} ∈ U",
		}, func(a *Argument, U *Expr[Set[Set[D]]], P, Q *Arrow[D, Bool], ultra, large, imply Fact) {
			inside := a.Have(
				"The first set lies in the second",
				"{i:D | P(i)} ⊆ {i:D | Q(i)}",
				BySets(imply))
			a.Show(
				"Pass to the larger set",
				By(ultra, large, inside, ultrafilter.UltraOnDef.At(U)))
		})
		addZero := listCostZeroSum(ctx, combine)
		compare := listCostComparison(ctx, combine)
		extension := listCostExtension(ctx)
		free := suppliedListCost(ctx, extension, addZero)
		valid := liftedListValidity(ctx, extension)
		bound := listBlockBound(ctx)
		return ctx.Theorem(headline, func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			F, G *Arrow2[D, Nat, ConeProbe[A]],
			f, g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
			X, Y *Arrow2[D, Nat, GroupOps[Nat]],
			I, J *Arrow2[D, Nat, Prod[Real, Real]],
			k, n *Expr[Nat],
			system, context, validF, validG, supply Fact,
		) {
			ultra := a.Have(
				"The system is based on an ultrafilter",
				"ultra_on(U)",
				By(system, ProbeLimitSystemDef))
			base := a.Have(
				"The context and functional are valid together",
				"{i:D | «base»(i)} ∈ U",
				By(
					ultra,
					system,
					context,
					ProbeLimitSystemDef.At(U, K, ν, p),
					ProbeLimitContextDef.At(U, K, ν, C),
					At(meet, U, a.TermAs[Set[D]]("«functional»"), a.TermAs[Set[D]]("«context»"))))
			domain := a.TermAs[Set[D]]("«base»")
			left := a.TermAs[Set[D]]("λi:D. «valid F»(i, k)")
			right := a.TermAs[Set[D]]("«valid G»")
			common := a.Have(
				"Both lists are valid on a common large set",
				"{i:D | «both»(i)} ∈ U",
				By(
					ultra,
					base,
					validF,
					validG,
					At(meet, U, domain, left),
					At(meet, U, a.TermAs[Set[D]]("λi:D. «prefix»(i, k)"), right)))
			both := a.TermAs[Set[D]]("«both»")
			estimate := a.Have(
				"The comparison by rotation holds on a large set",
				"{i:D | «bound»(i)} ∈ U",
				Derive(func(b *Argument) {
					pointwise := b.Have(
						"Apply the block bound wherever both lists are valid",
						"∀i:D. «both»(i) ⇒ «bound»(i)",
						Derive(func(d *Argument) {
							i := d.FixAs[D]("i")
							given := d.Assume()
							d.Show(
								"Rotate the lists at this index",
								By(
									given,
									At(
										bound,
										K.Apply(i),
										d.TermAs[Fun[A, Real]]("ν(i)"),
										d.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
										C.Apply(i),
										d.TermAs[Fun[Nat, ConeProbe[A]]]("F(i)"),
										d.TermAs[Fun[Nat, ConeProbe[A]]]("G(i)"),
										d.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("f(i)"),
										d.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("g(i)"),
										d.TermAs[Fun[Nat, GroupOps[Nat]]]("X(i)"),
										d.TermAs[Fun[Nat, GroupOps[Nat]]]("Y(i)"),
										d.TermAs[Fun[Nat, Prod[Real, Real]]]("I(i)"),
										d.TermAs[Fun[Nat, Prod[Real, Real]]]("J(i)"),
										k,
										n)))
						}))
					b.Show(
						"Keep the inequality on that set",
						By(ultra, pointwise, common, At(weaken, U, both, b.TermAs[Set[D]]("«bound»"))))
				}))
			lifted := a.Have(
				"The lifted list is valid on a large set",
				"{i:D | «valid tail»(i)} ∈ U",
				Derive(func(b *Argument) {
					pointwise := b.Have(
						"Each index admits the same lift",
						"∀i:D. «both»(i) ⇒ «valid tail»(i)",
						Derive(func(d *Argument) {
							i := d.FixAs[D]("i")
							given := d.Assume()
							d.Show(
								"Read G in the context with F attached",
								By(
									given,
									At(
										valid,
										K.Apply(i),
										d.TermAs[Fun[A, Real]]("ν(i)"),
										d.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
										C.Apply(i),
										d.TermAs[Fun[Nat, ConeProbe[A]]]("F(i)"),
										d.TermAs[Fun[Nat, ConeProbe[A]]]("G(i)"),
										d.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("f(i)"),
										d.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("g(i)"),
										d.TermAs[Fun[Nat, GroupOps[Nat]]]("X(i)"),
										d.TermAs[Fun[Nat, GroupOps[Nat]]]("Y(i)"),
										d.TermAs[Fun[Nat, Prod[Real, Real]]]("I(i)"),
										d.TermAs[Fun[Nat, Prod[Real, Real]]]("J(i)"),
										k,
										n)))
						}))
					b.Show(
						"Keep validity on the common set",
						By(ultra, pointwise, common, At(weaken, U, both, b.TermAs[Set[D]]("«valid tail»"))))
				}))
			carried := a.Simplified(supply, Fwd(ProbeLimitCarryDef))
			zero := a.Have(
				"The lifted G readings are supplied, so their joint cost tends to zero",
				"ultra_equal(U, «tail cost», λi:D. &0)",
				By(
					system,
					lifted,
					carried,
					At(
						free,
						U,
						K,
						ν,
						p,
						a.TermAs[Fun[D, ConeContext[A]]]("«after F»"),
						G,
						a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("«lift»"),
						Y,
						J,
						n)))
			a.Show(
				"The original G list thus costs at most F in the limit",
				By(
					ultra,
					estimate,
					zero,
					At(
						compare,
						U,
						a.TermAs[Fun[D, Real]]("«cost G»"),
						a.TermAs[Fun[D, Real]]("«cost F»"),
						a.TermAs[Fun[D, Real]]("«tail cost»"))))
		})
	}),
})}

// ProbeLimitListMutualSupplyCost — if adjoining either list supplies the
// other, the two costs in the limit agree by the bounds in both directions.
var ProbeLimitListMutualSupplyCost = probeLimitListMutualSupplyCostThm{family.Add(registry.ProofEntry{
	Name: "ProbeLimitListMutualSupplyCost",
	Key:  "prop_ce605f67167ba94",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀F G:(D → num → cone_probe(A)). " +
			"∀f g:(D → num → (num → num) → num). " +
			"∀X Y:(D → num → group_ops(num)). " +
			"∀I J:(D → num → prod(real, real)). " +
			"∀k n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"{i:D | «valid F»(i, k)} ∈ U",
			"{i:D | «valid G»(i)} ∈ U",
			"∀j:num. " +
				"    j < n ⇒ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        «after F», " +
				"        λi:D. G(i, j), " +
				"        probe_limit_carry(C, «identity», λi:D. g(i, j)))",
			"∀j:num. " +
				"    j < k ⇒ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        «after G», " +
				"        λi:D. F(i, j), " +
				"        probe_limit_carry(C, «identity», λi:D. f(i, j)))",
		},
		Conclusion: "ultra_equal(U, «cost F», «cost G»)",
		Abbrev: Abbrev{
			{Name: "identity", Text: "λi:D. λv:num. v"},
			{Name: "valid F", Text: "λi:D. λm:num. ∀j:num. " +
				"    j < m ⇒ " +
				"    probe_on(K(i), ν(i), X(i, j), I(i, j), F(i, j)) ∧ " +
				"    probe_argument(C(i), X(i, j), I(i, j), f(i, j))"},
			{Name: "valid G", Text: "λi:D. ∀j:num. " +
				"    j < n ⇒ " +
				"    probe_on(K(i), ν(i), Y(i, j), J(i, j), G(i, j)) ∧ " +
				"    probe_argument(C(i), Y(i, j), J(i, j), g(i, j))"},
			{Name: "after F", Text: "λi:D. probe_list_attach(K(i), C(i), F(i), f(i), k)"},
			{Name: "after G", Text: "λi:D. probe_list_attach(K(i), C(i), G(i), g(i), n)"},
			{Name: "cost F", Text: "λi:D. probe_list_cost(K(i), p(i), C(i), F(i), f(i), k)"},
			{Name: "cost G", Text: "λi:D. probe_list_cost(K(i), p(i), C(i), G(i), g(i), n)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		equal := listCostAntisymmetry(ctx, listCostCombine(ctx))
		return ctx.Theorem(headline, func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			F, G *Arrow2[D, Nat, ConeProbe[A]],
			f, g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
			X, Y *Arrow2[D, Nat, GroupOps[Nat]],
			I, J *Arrow2[D, Nat, Prod[Real, Real]],
			k, n *Expr[Nat],
			system, context, validF, validG, fromF, fromG Fact,
		) {
			gBelow := a.Have(
				"Adjoining F supplies G, so G costs at most F",
				"ultra_below(U, «cost G», «cost F»)",
				By(
					system,
					context,
					validF,
					validG,
					fromF,
					ProbeLimitListSupplyBound.At(U, K, ν, p, C, F, G, f, g, X, Y, I, J, k, n)))
			fBelow := a.Have(
				"Adjoining G supplies F, so F costs at most G",
				"ultra_below(U, «cost F», «cost G»)",
				By(
					system,
					context,
					validG,
					validF,
					fromG,
					ProbeLimitListSupplyBound.At(U, K, ν, p, C, G, F, g, f, Y, X, J, I, n, k)))
			a.Show(
				"The two bounds give equality in the limit",
				By(system, ProbeLimitSystemDef.At(U, K, ν, p), fBelow, gBelow, equal))
		})
	}),
})}

func listCostCombine(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀U:set(set(D)). ∀P Q R:(D → bool).",
		Hypotheses: []string{
			"ultra_on(U)",
			"{i:D | P(i)} ∈ U",
			"{i:D | Q(i)} ∈ U",
			"∀i:D. P(i) ∧ Q(i) ⇒ R(i)",
		},
		Conclusion: "{i:D | R(i)} ∈ U",
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		P, Q, R *Arrow[D, Bool],
		ultra, first, second, imply Fact,
	) {
		inside := a.Have(
			"The conclusion holds throughout the intersection",
			"{i:D | P(i)} ∩ {i:D | Q(i)} ⊆ {i:D | R(i)}",
			BySets(imply))
		a.Show(
			"The intersection and its supersets are large",
			By(ultra, first, second, inside, ultrafilter.UltraOnDef.At(U)))
	})
}

func listCostZeroSum(ctx *Script, combine *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀U:set(set(D)). ∀a b c:(D → real).",
		Hypotheses: []string{
			"ultra_on(U)",
			"ultra_equal(U, a, λi:D. &0)",
			"ultra_equal(U, b, λi:D. &0)",
			"∀i:D. c(i) = a(i) + b(i)",
		},
		Conclusion: "ultra_equal(U, c, λi:D. &0)",
	}, func(
		arg *Argument,
		U *Expr[Set[Set[D]]],
		a, b, c *Arrow[D, Real],
		ultra, left, right, sum Fact,
	) {
		smallA := arg.Unfolded(left, UltraEqualDef)
		smallB := arg.Unfolded(right, UltraEqualDef)
		arg.Do(Simp(Fwd(UltraEqualDef)))
		arg.FixAs[Real]("e")
		positive := arg.Assume()
		half := arg.TermAs[Real]("e / &2")
		above := arg.Have(
			"Half the tolerance is positive",
			"&0 < e / &2",
			ByArith(positive))
		estimate := arg.Have(
			"Two errors below half the tolerance suffice",
			"∀i:D. |a(i) - &0| < e / &2 ∧ |b(i) - &0| < e / &2 ⇒ |c(i) - &0| < e",
			Derive(func(d *Argument) {
				i := d.FixAs[D]("i")
				bounds := d.Assume()
				d.Show(
					"Add the two estimates",
					ByArith(sum.At(i), bounds))
			}))
		arg.Show(
			"Intersect the two large sets",
			By(
				ultra,
				smallA.At(half),
				smallB.At(half),
				above,
				estimate,
				At(
					combine,
					U,
					arg.TermAs[Set[D]]("λi:D. |a(i) - &0| < e / &2"),
					arg.TermAs[Set[D]]("λi:D. |b(i) - &0| < e / &2"),
					arg.TermAs[Set[D]]("λi:D. |c(i) - &0| < e"))))
	})
}

func listCostComparison(ctx *Script, combine *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀U:set(set(D)). ∀a b c:(D → real).",
		Hypotheses: []string{
			"ultra_on(U)",
			"{i:D | a(i) ≤ b(i) + c(i)} ∈ U",
			"ultra_equal(U, c, λi:D. &0)",
		},
		Conclusion: "ultra_below(U, a, b)",
	}, func(arg *Argument, U *Expr[Set[Set[D]]], a, b, c *Arrow[D, Real], ultra, bound, zero Fact) {
		small := arg.Unfolded(zero, UltraEqualDef)
		arg.Do(Simp(Fwd(UltraBelowDef)))
		e := arg.FixAs[Real]("e")
		positive := arg.Assume()
		estimate := arg.Have(
			"The error can be absorbed in the tolerance",
			"∀i:D. a(i) ≤ b(i) + c(i) ∧ |c(i) - &0| < e ⇒ a(i) < b(i) + e",
			Derive(func(d *Argument) {
				d.FixAs[D]("i")
				bounds := d.Assume()
				d.Show(
					"Replace the error by its strict upper bound",
					ByArith(bounds))
			}))
		arg.Show(
			"Use the bound where the error is small",
			By(
				ultra,
				bound,
				positive,
				small.At(e),
				estimate,
				At(
					combine,
					U,
					arg.TermAs[Set[D]]("λi:D. a(i) ≤ b(i) + c(i)"),
					arg.TermAs[Set[D]]("λi:D. |c(i) - &0| < e"),
					arg.TermAs[Set[D]]("λi:D. a(i) < b(i) + e"))))
	})
}

func listCostAntisymmetry(ctx *Script, combine *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀U:set(set(D)). ∀a b:(D → real).",
		Hypotheses: []string{"ultra_on(U)", "ultra_below(U, a, b)", "ultra_below(U, b, a)"},
		Conclusion: "ultra_equal(U, a, b)",
	}, func(arg *Argument, U *Expr[Set[Set[D]]], a, b *Arrow[D, Real], ultra, left, right Fact) {
		lower := arg.Unfolded(left, UltraBelowDef)
		upper := arg.Unfolded(right, UltraBelowDef)
		arg.Do(Simp(Fwd(UltraEqualDef)))
		e := arg.FixAs[Real]("e")
		positive := arg.Assume()
		estimate := arg.Have(
			"The two bounds control both signs of the difference",
			"∀i:D. a(i) < b(i) + e ∧ b(i) < a(i) + e ⇒ |a(i) - b(i)| < e",
			Derive(func(d *Argument) {
				d.FixAs[D]("i")
				bounds := d.Assume()
				d.Show(
					"Bound the absolute difference",
					ByArith(bounds))
			}))
		arg.Show(
			"Apply both comparisons with the same tolerance",
			By(
				ultra,
				lower.At(e),
				upper.At(e),
				positive,
				estimate,
				At(
					combine,
					U,
					arg.TermAs[Set[D]]("λi:D. a(i) < b(i) + e"),
					arg.TermAs[Set[D]]("λi:D. b(i) < a(i) + e"),
					arg.TermAs[Set[D]]("λi:D. |a(i) - b(i)| < e"))))
	})
}

func listCostExtension(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀F:(num → cone_probe(A)). " +
			"∀f:(num → (num → num) → num). " +
			"∀X:(num → group_ops(num)). " +
			"∀I:(num → prod(real, real)). " +
			"∀k:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"∀j:num. j < k ⇒ probe_on(K, ν, X(j), I(j), F(j)) ∧ probe_argument(C, X(j), I(j), f(j))",
		},
		Conclusion: "cone_extension(K, ν, C, «E», λj:num. j)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		F *Arrow[Nat, ConeProbe[A]],
		f *Arrow2[Nat, Fun[Nat, Nat], Nat],
		X *Arrow[Nat, GroupOps[Nat]],
		I *Arrow[Nat, Prod[Real, Real]],
		k *Expr[Nat],
		functional, context, valid Fact,
	) {
		valuation := a.Have(
			"The functional uses an ultrametric valuation",
			"ultrametric_log_abs(K, ν)",
			By(functional, tensor_functional.TensorFunctionalValuation))
		a.Show(
			"Attaching the first list extends the context along the identity",
			By(
				valuation,
				functional,
				context,
				valid,
				ultrametric_log_abs.LogAbsField,
				probe_lattice.ProbeListExtension.At(K, ν, C, F, f, X, I, k),
				cone_context.ConeExtensionSelf.At(K, ν, C)))
	})
}

func liftedListValidity(ctx *Script, extension *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀F G:(num → cone_probe(A)). " +
			"∀f g:(num → (num → num) → num). " +
			"∀X Y:(num → group_ops(num)). " +
			"∀I J:(num → prod(real, real)). " +
			"∀k n:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"∀j:num. j < k ⇒ probe_on(K, ν, X(j), I(j), F(j)) ∧ probe_argument(C, X(j), I(j), f(j))",
			"∀j:num. j < n ⇒ probe_on(K, ν, Y(j), J(j), G(j)) ∧ probe_argument(C, Y(j), J(j), g(j))",
		},
		Conclusion: "tensor_functional(K, ν, p) ∧ " +
			"cone_context_on(K, ν, «E») ∧ " +
			"(∀j:num. j < n ⇒ probe_on(K, ν, Y(j), J(j), G(j)) ∧ probe_argument(«E», Y(j), J(j), «u»(j)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		F, G *Arrow[Nat, ConeProbe[A]],
		f, g *Arrow2[Nat, Fun[Nat, Nat], Nat],
		X, Y *Arrow[Nat, GroupOps[Nat]],
		I, J *Arrow[Nat, Prod[Real, Real]],
		k, n *Expr[Nat],
		functional, context, validF, validG Fact,
	) {
		extends := a.Have(
			"Attaching F preserves the original variables",
			"cone_extension(K, ν, C, «E», λj:num. j)",
			By(functional, context, validF, At(extension, K, ν, p, C, F, f, X, I, k)))
		a.Do(SplitConj(
			Case(
				"The functional is unchanged and the extended context is valid",
				By(functional, extends, cone_context.ConeExtensionDef)),
			Case(
				"Each G reading remains valid on the old variables",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					inside := b.Assume()
					b.Show(
						"Carry the argument along the extension",
						By(
							validG.At(j),
							inside,
							extends,
							cone_probe.ProbeArgumentExtension.At(
								K,
								ν,
								C,
								b.TermAs[ConeContext[A]]("«E»"),
								b.TermAs[Fun[Nat, Nat]]("λj:num. j"),
								Y.Apply(j),
								J.Apply(j),
								b.TermAs[Fun[Fun[Nat, Nat], Nat]]("g(j)"))))
				}))))
	})
}

// Start in the order G, F, so monotonicity bounds the cost of G by that of
// the whole list. Rotate to F, G to compute the latter cost.
func listBlockBound(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀F G:(num → cone_probe(A)). " +
			"∀f g:(num → (num → num) → num). " +
			"∀X Y:(num → group_ops(num)). " +
			"∀I J:(num → prod(real, real)). " +
			"∀k n:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"∀j:num. j < k ⇒ probe_on(K, ν, X(j), I(j), F(j)) ∧ probe_argument(C, X(j), I(j), f(j))",
			"∀j:num. j < n ⇒ probe_on(K, ν, Y(j), J(j), G(j)) ∧ probe_argument(C, Y(j), J(j), g(j))",
		},
		Conclusion: "probe_list_cost(K, p, C, G, g, n) ≤ " +
			"probe_list_cost(K, p, C, F, f, k) + probe_list_cost(K, p, «E», G, «u», n)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		F, G *Arrow[Nat, ConeProbe[A]],
		f, g *Arrow2[Nat, Fun[Nat, Nat], Nat],
		X, Y *Arrow[Nat, GroupOps[Nat]],
		I, J *Arrow[Nat, Prod[Real, Real]],
		k, n *Expr[Nat],
		functional, context, validF, validG Fact,
	) {
		valid := a.Have(
			"Concatenate G and F",
			Statement{
				Binders:    "∀j:num.",
				Hypotheses: []string{"j < k + n"},
				Conclusion: "probe_on(K, ν, «Z»(j), «H»(j), «B»(j)) ∧ probe_argument(C, «Z»(j), «H»(j), «b»(j))",
			},
			Derive(func(d *Argument) {
				j := d.FixAs[Nat]("j")
				inside := d.Assume()
				d.Cases(d.TermAs[Bool]("j < n"))
				d.When(
					"An index of G",
					func(e *Argument, first Fact) {
						e.Show(
							"Use the same index in G",
							By(first, validG.At(j)))
					})
				d.Otherwise(
					"An index of F",
					func(e *Argument, later Fact) {
						e.Show(
							"Subtract the length of G",
							ByArith(later, inside, validF.At(e.TermAs[Nat]("j - n"))))
					})
			}))
		permutation := a.Have(
			"Rotate the two blocks",
			"(∀j:num. j < k + n ⇒ «σ»(j) < k + n) ∧ injective_on({j:num | j < k + n}, «σ»)",
			SplitConj(
				Case(
					"The rotated indices lie in the list",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("j")
						inside := d.Assume()
						d.Show(
							"Each block fits in its new position",
							ByArith(inside))
					})),
				Case(
					"The rotated blocks are disjoint",
					Unfold(functions.InjectiveOnDef),
					Derive(func(d *Argument) {
						d.FixAs[Nat]("x")
						d.FixAs[Nat]("y")
						images := d.Assume()
						d.Show(
							"Equality after rotation identifies the indices",
							ByArith(images))
					}))))
		B := a.TermAs[Fun[Nat, ConeProbe[A]]]("«B»")
		b := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«b»")
		R := a.TermAs[Fun[Nat, ConeProbe[A]]]("«R»")
		r := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«r»")
		ordered := a.Have(
			"The prefix costs at most the whole list in either order",
			"probe_list_cost(K, p, C, «B», «b», n) ≤ probe_list_cost(K, p, C, «R», «r», k + n)",
			Derive(func(d *Argument) {
				prefix := d.Have(
					"The first n readings form a prefix",
					"n ≤ k + n",
					ByArith())
				d.Show(
					"Apply monotonicity and invariance under the rotation",
					By(
						functional,
						context,
						valid,
						permutation,
						prefix,
						probe_lattice.ProbeListCostOrder.At(
							K,
							ν,
							p,
							C,
							B,
							b,
							d.TermAs[Fun[Nat, GroupOps[Nat]]]("«Z»"),
							d.TermAs[Fun[Nat, Prod[Real, Real]]]("«H»"),
							d.TermAs[Nat]("k + n"),
							d.TermAs[Fun[Nat, Nat]]("«σ»"),
							n)))
			}))
		start := a.Have(
			"G is the original prefix",
			"(∀j:num. j < n ⇒ «B»(j) = G(j)) ∧ (∀j:num. j < n ⇒ «b»(j) = g(j))",
			ByArith())
		front := a.Have(
			"F is the rotated prefix",
			"(∀j:num. j < k ⇒ «R»(j) = F(j)) ∧ (∀j:num. j < k ⇒ «r»(j) = f(j))",
			ByArith())
		tail := a.Have(
			"The rotated suffix reads G on the original variables",
			"(∀j:num. j < n ⇒ «T»(j) = G(j)) ∧ (∀j:num. j < n ⇒ «t»(j) = «u»(j))",
			ByArith())
		attached := a.Have(
			"The rotated prefix builds the context with F attached",
			"probe_list_attach(K, C, «R», «r», k) = «E»",
			By(front, probe_lattice.ProbeListAttachCongruence.At(K, C, F, R, f, r, k)))
		a.Show(
			"Split the rotated list after F and use the three prefix agreements",
			ByArith(
				ordered,
				attached,
				front,
				start,
				tail,
				probe_lattice.ProbeListCostCongruence.At(K, p, C, B, G, b, g, n),
				probe_lattice.ProbeListCostCongruence.At(K, p, C, R, F, r, f, k),
				probe_lattice.ProbeListCostCongruence.At(
					K,
					p,
					a.TermAs[ConeContext[A]]("«E»"),
					a.TermAs[Fun[Nat, ConeProbe[A]]]("«T»"),
					G,
					a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«t»"),
					a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«u»"),
					n),
				probe_lattice.ProbeListCostSplit.At(K, p, C, R, r, k, n)))
	})
}

// In a supplied list the last reading is free in the context of its predecessors.
// Its cost there is precisely the increment of the list cost.
func suppliedListCost(ctx *Script, extension, addZero *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀X:(D → num → group_ops(num)). " +
			"∀I:(D → num → prod(real, real)). " +
			"∀k:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"{i:D | «prefix»(i, k)} ∈ U",
			"∀j:num. j < k ⇒ probe_limit_supplied(U, K, ν, p, C, λi:D. F(i, j), λi:D. f(i, j))",
		},
		Conclusion: "ultra_equal(U, «cost F», λi:D. &0)",
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		C *Arrow[D, ConeContext[A]],
		F *Arrow2[D, Nat, ConeProbe[A]],
		f *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
		X *Arrow2[D, Nat, GroupOps[Nat]],
		I *Arrow2[D, Nat, Prod[Real, Real]],
		k *Expr[Nat],
	) {
		a.Induct(k)
		a.Base(
			"The empty list has zero cost everywhere",
			func(b *Argument) {
				given := b.Assume()
				ultra := b.Have(
					"The system has an ultrafilter",
					"ultra_on(U)",
					By(given, ProbeLimitSystemDef))
				b.Do(Simp(
					Fwd(probe_lattice.ProbeListCostDef),
					Fwd(probe_lattice.ProbeListAttachDef),
					Fwd(real_sum.BelowClauses),
					Fwd(UltraEqualDef)))
				b.FixAs[Real]("e")
				positive := b.Assume()
				all := b.Have(
					"The initial value cancels at every index",
					"∀i:D. |cone_value(K(i), p(i), C(i)) - cone_value(K(i), p(i), C(i)) - &0 - &0| < e",
					StripQuant(),
					ByArith(positive))
				b.Show(
					"All indices form a large set",
					BySets(ultra, all, ultrafilter.UltraOnDef.At(U)))
			})
		a.Step(
			"Attach one more supplied reading",
			func(b *Argument, previous Fact) {
				given := b.Assume()
				ultra := b.Have(
					"The system has an ultrafilter",
					"ultra_on(U)",
					By(given, ProbeLimitSystemDef))
				valid := b.Have(
					"The preceding readings are valid on a large set",
					"{i:D | «prefix»(i, k)} ∈ U",
					Derive(func(d *Argument) {
						inside := d.Have(
							"Validity restricts to the prefix",
							"{i:D | «prefix»(i, suc(k))} ⊆ {i:D | «prefix»(i, k)}",
							BySets(nat_order.LessThanSucClause))
						d.Show(
							"Pass to the larger set",
							By(ultra, inside, given, ultrafilter.UltraOnDef.At(U)))
					}))
				prior := b.Have(
					"The prefix costs zero in the limit",
					"ultra_equal(U, «cost F», λi:D. &0)",
					By(valid, previous, given, nat_order.LessThanSucClause))
				extends := b.Have(
					"Attaching the prefix extends the context",
					"probe_limit_extension(U, K, ν, C, «after F», «identity»)",
					Simp(Fwd(ProbeLimitExtensionDef)),
					Derive(func(d *Argument) {
						inside := d.Have(
							"Every valid prefix extends by the identity",
							"{i:D | «prefix»(i, k)} ⊆ {i:D | cone_extension(K(i), ν(i), C(i), «after F»(i), λj:num. j)}",
							BySets(extension))
						d.Show(
							"The extension therefore holds on a large set",
							By(ultra, valid, inside, ultrafilter.UltraOnDef.At(U)))
					}))
				supplied := b.Have(
					"The last reading is supplied in the original context",
					"probe_limit_supplied(U, K, ν, p, C, «last probe», «last argument»)",
					By(given, nat_order.LessThanSucClause))
				last := b.Have(
					"In particular its cost tends to zero after the prefix",
					"ultra_equal(U, «increment», λi:D. &0)",
					By(
						extends,
						supplied,
						ProbeLimitSuppliedDef.At(
							U,
							K,
							ν,
							p,
							C,
							b.TermAs[Fun[D, ConeProbe[A]]]("«last probe»"),
							b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«last argument»"))))
				split := b.Have(
					"The last seed correction gives exactly this increment",
					"∀i:D. «next cost»(i) = «cost F»(i) + «increment»(i)",
					StripQuant(),
					Simp(
						Fwd(probe_lattice.ProbeListCostDef),
						Fwd(probe_lattice.ProbeListAttachDef),
						Fwd(cone_probe.ProbeCostDef),
						Fwd(real_sum.BelowClauses),
						Fwd(ProbeLimitCarryDef)),
					ByArith())
				b.Show(
					"Add the two costs tending to zero",
					By(
						ultra,
						split,
						prior,
						last,
						At(
							addZero,
							U,
							b.TermAs[Fun[D, Real]]("«cost F»"),
							b.TermAs[Fun[D, Real]]("«increment»"),
							b.TermAs[Fun[D, Real]]("«next cost»"))))
			})
	})
}
