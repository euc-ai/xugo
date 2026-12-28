package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// TermCostConvex passes the chord for the full reading to its additional
// cost when the base lies on or above its chord in the ultrafilter order.
// No limit of the base values is required.
var TermCostConvex = termCostConvexThm{family.Add(registry.ProofEntry{
	Name: "TermCostConvex",
	Key:  "prop_b43062dddd9487bb",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀k:num. " +
			"∀y z:(D → num → num → real). " +
			"∀v w:(D → num → num → real). " +
			"∀a:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"&0 ≤ a",
			"a ≤ &1",
			"probe_limit_context(U, K, ν, «base»(y))",
			"term_list_on(U, K, ν, p, «base»(y), Z, S, l, N, t, «probes»(v), k)",
			"probe_limit_context(U, K, ν, «base»(z))",
			"term_list_on(U, K, ν, p, «base»(z), Z, S, l, N, t, «probes»(w), k)",
			"probe_limit_context(U, K, ν, «base»(«mix»(y, z)))",
			"term_list_on(U, K, ν, p, «base»(«mix»(y, z)), Z, S, l, N, t, «probes»(«mix»(v, w)), k)",
			"ultra_below(U, λi:D. (&1 - a) * «price»(y, i) + a * «price»(z, i), «price»(«mix»(y, z)))",
		},
		Conclusion: "ultra_below(U, " +
			"    «cost»(«mix»(y, z), «mix»(v, w)), " +
			"    λi:D. (&1 - a) * «cost»(y, v, i) + a * «cost»(z, w, i))",
		Abbrev: Abbrev{
			{Name: "base", Text: "λu:(D → num → num → real). λi:D. cone_place(C(i), u(i))"},
			{Name: "probes", Text: "λu:(D → num → num → real). λi:D. λj:num. " +
				"    probe_translate(F(i, j), u(i, j))"},
			{Name: "mix", Text: "λr:(D → num → num → real). λs:(D → num → num → real). λi:D. λj:num. λq:num. " +
				"    (&1 - a) * r(i, j, q) + a * s(i, j, q)"},
			{Name: "price", Text: "λu:(D → num → num → real). λi:D. cone_value(K(i), p(i), «base»(u, i))"},
			{Name: "cost", Text: "λr:(D → num → num → real). λs:(D → num → num → real). " +
				"    term_list_cost(U, K, ν, p, «base»(r), Z, S, l, t, «probes»(s), k)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		difference := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). ∀x y z f g h:(D → real). ∀a:real.",
			Hypotheses: []string{
				"ultra_on(U)",
				"ultra_below(U, λi:D. z(i) + h(i), λi:D. (&1 - a) * (x(i) + f(i)) + a * (y(i) + g(i)))",
				"ultra_below(U, λi:D. (&1 - a) * x(i) + a * y(i), z)",
			},
			Conclusion: "ultra_below(U, h, λi:D. (&1 - a) * f(i) + a * g(i))",
		}, Opening(Unfold(probe_limit.UltraBelowDef), func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			x, y, z, f, g, h *Arrow[D, Real],
			a *Expr[Real],
			filter, full, base Fact,
		) {
			arg.FixAs[Real]("e")
			positive := arg.Assume()
			half := arg.TermAs[Real]("e / &2")
			bounds := arg.Have(
				"Allow half the tolerance on each chord",
				"{i:D | z(i) + h(i) < (&1 - a) * (x(i) + f(i)) + a * (y(i) + g(i)) + e / &2} ∈ U ∧ "+
					"{i:D | (&1 - a) * x(i) + a * y(i) < z(i) + e / &2} ∈ U",
				ByArith(positive, full.At(half), base.At(half)))
			cancel := arg.Have(
				"Subtract the lower bound on the base value",
				Statement{Binders: "∀i:D.", Hypotheses: []string{
					"z(i) + h(i) < (&1 - a) * (x(i) + f(i)) + a * (y(i) + g(i)) + e / &2",
					"(&1 - a) * x(i) + a * y(i) < z(i) + e / &2",
				}, Conclusion: "h(i) < (&1 - a) * f(i) + a * g(i) + e"},
				ByArith())
			within := arg.Have(
				"Both chords hold together on a subset of the desired comparison set",
				"{i:D | z(i) + h(i) < (&1 - a) * (x(i) + f(i)) + a * (y(i) + g(i)) + e / &2} ∩ "+
					"{i:D | (&1 - a) * x(i) + a * y(i) < z(i) + e / &2} ⊆ "+
					"{i:D | h(i) < (&1 - a) * f(i) + a * g(i) + e}",
				BySets(cancel))
			arg.Show(
				"Pass to the larger set",
				By(filter, bounds, within, ultrafilter.UltraOnDef.At(U)))
		}))
		return ctx.Theorem(headline, func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			S *Arrow[Nat, Prod[Real, Real]],
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			N *Expr[Set[Nat]],
			t *Arrow[Nat, GateTerm[D]],
			F *Arrow2[D, Nat, ConeProbe[A]],
			k *Expr[Nat],
			y, z, v, w *Expr[Fun3[D, Nat, Nat, Real]],
			a *Expr[Real],
			system, nonnegative, bounded, first, firstList, last, lastList, middle, middleList, base Fact,
		) {
			filter := arg.Have(
				"The system has an ultrafilter",
				"ultra_on(U)",
				By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
			chord := arg.Simplified(
				GroupPremises(system, nonnegative, bounded, first, firstList, last, lastList, middle, middleList,
					TermValueConvex.At(U, K, ν, p, C, Z, S, l, N, t, F, k, y, z, v, w, a)),
				Fwd(TermListValueDef))
			arg.Show(
				"Subtract the chord of the base at the same three placements",
				By(
					filter,
					chord,
					base,
					At(
						difference,
						U,
						arg.TermAs[Fun[D, Real]]("«price»(y)"),
						arg.TermAs[Fun[D, Real]]("«price»(z)"),
						arg.TermAs[Fun[D, Real]]("«price»(«mix»(y, z))"),
						arg.TermAs[Fun[D, Real]]("«cost»(y, v)"),
						arg.TermAs[Fun[D, Real]]("«cost»(z, w)"),
						arg.TermAs[Fun[D, Real]]("«cost»(«mix»(y, z), «mix»(v, w))"),
						a)))
		})
	}),
})}
