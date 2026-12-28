package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// TermSingleTapCost identifies the cost of a singleton list with the cost
// of tapping its realized output at the endpoint of the evaluation.
// The tap bounds itself at depth h and the output codes its own fibres.
var TermSingleTapCost = termSingleTapCostThm{family.Add(registry.ProofEntry{
	Name: "TermSingleTapCost",
	Key:  "prop_1d8fe9b660dc7e9a",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:gate_term(D). " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀n:num. " +
			"∀r:(gate_term(D) → D → (num → num) → num). " +
			"∀h:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"∀m:num. m ∈ N ⇒ probe_limit_tempered(U, K, ν, p, C, Z(m), S(m), l(m))",
			"term_formed(U, Z, S, N, t)",
			"probe_limit_evaluation(U, K, ν, p, C, P, g, n)",
			"term_realized(U, " +
				"    K, " +
				"    ν, " +
				"    p, " +
				"    «endpoint», " +
				"    Z, " +
				"    S, " +
				"    λm:num. probe_limit_carry(C, λi:D. λj:num. j, l(m)), " +
				"    r, " +
				"    t)",
			"probe_limit_tempered(U, K, ν, p, «endpoint», term_group(Z, t), term_sector(S, t), r(t))",
		},
		Conclusion: "ultra_equal(U, " +
			"    term_list_cost(U, K, ν, p, C, Z, S, l, «singleton», «taps», 1), " +
			"    λi:D. probe_cost(K(i), p(i), «endpoint»(i), «tap»(i), r(t, i)))",
		Abbrev: Abbrev{
			{Name: "endpoint", Text: "λi:D. probe_chain(K(i), C(i), P(i), g(i), n)"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), term_group(Z, t, i), term_sector(S, t), depth_site(h))"},
			{Name: "taps", Text: "λi:D. λj:num. «tap»(i)"},
			{Name: "groups", Text: "{i:D | " +
				"    abelian_group_on(term_group(Z, t, i)) ∧ finite(term_group(Z, t, i).carrier)}"},
			{Name: "arguments", Text: "{i:D | " +
				"    probe_argument(«endpoint»(i), term_group(Z, t, i), term_sector(S, t), r(t, i))}"},
			{Name: "singleton", Text: "λj:num. t"},
			{Name: "valid", Text: "λi:D. " +
				"    abelian_group_on(term_group(Z, t, i)) ∧ " +
				"    finite(term_group(Z, t, i).carrier) ∧ " +
				"    probe_argument(«endpoint»(i), term_group(Z, t, i), term_sector(S, t), r(t, i))"},
			{Name: "common", Text: "{i:D | " +
				"    fst(term_sector(S, t)) < snd(term_sector(S, t)) ∧ " +
				"    depth_site(h) ∈ vec_plane ∧ " +
				"    «valid»(i) ∧ " +
				"    (∀j:num. j < 1 ⇒ «valid»(i)) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(«endpoint»(i)) ∧ y ∈ cone_assignments(«endpoint»(i)) ⇒ " +
				"        (r(t, i, x) = r(t, i, y) ⇔ ∀j:num. j < 1 ⇒ r(t, i, x) = r(t, i, y)))}"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			S *Arrow[Nat, Prod[Real, Real]],
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			N *Expr[Set[Nat]],
			t *Expr[GateTerm[D]],
			P *Arrow2[D, Nat, ConeProbe[A]],
			g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
			n *Expr[Nat],
			r *Expr[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]],
			h *Expr[Real],
			system, context, inputs, formed, evaluation, realized, tempered Fact,
		) {
			output := a.Conjuncts(
				a.Unfolded(tempered, ProbeLimitTemperedDef),
				"The output sector has positive width",
				"The output groups are finite abelian on a large set",
				"The reading is admissible at the endpoint",
				"Some depth supplies the output")
			data := a.Conjuncts(
				a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The indices carry an ultrafilter",
				"A sequence tends to infinity along it",
				"Tensor functionals hold on a large set")
			laws := a.Unfolded(data[0], ultrafilter.UltraOnDef)
			X := a.TermAs[Fun[D, GroupOps[Nat]]]("term_group(Z, t)")
			I := a.TermAs[Prod[Real, Real]]("term_sector(S, t)")
			tap := a.TermAs[Fun[D, ConeProbe[A]]]("«tap»")
			below := a.Have(
				"The tap lies below itself in the limit",
				"probe_limit_below(U, K, p, «tap», «tap»)",
				By(system, output[0], output[1], ProbeLimitDepthTapBelowSelf.At(U, K, ν, p, X, I, h)))
			bounded := a.Have(
				"The depth h supplies both bounds",
				"probe_limit_bounded(U, K, ν, p, term_group(Z, t), term_sector(S, t), «tap»)",
				By(
					system,
					output[0],
					output[1],
					below,
					ProbeLimitDepthTapOn.At(U, K, ν, p, X, I, h),
					ProbeLimitBoundedDef.At(U, K, ν, p, X, I, tap)))
			singleton := a.TermAs[Fun[Nat, GateTerm[D]]]("«singleton»")
			taps := a.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«taps»")
			one := a.TermAs[Nat]("1")
			list := a.Have(
				"The formed term and its bounded tap make an admissible list",
				"term_list_on(U, K, ν, p, C, Z, S, l, N, «singleton», «taps», 1)",
				By(inputs, formed, bounded, TermListOnDef.At(U, K, ν, p, C, Z, S, l, N, singleton, taps, one)))

			hasEntry := a.Have(
				"The list contains the entry at zero",
				"0 < 1",
				ByArith())
			inside := a.Have(
				"The reading codes the joint fibres since every entry reads the same value",
				"«groups» ∩ «arguments» ⊆ «common»",
				BySets(hasEntry, output[0], plane_sector.DepthSiteInPlane))
			arguments := a.Unfolded(output[2], probe_limit.ProbeLimitArgumentDef)
			common := a.Have(
				"The code is valid on a large set",
				"«common» ∈ U",
				By(output[1], inside, laws, arguments))
			a.Show(
				"Use the realized output itself as the code for the singleton",
				By(
					system,
					context,
					list,
					evaluation,
					realized,
					common,
					TermListTapSingle.At(U, K, ν, p, C, Z, S, l, N, singleton, P, g, n, r, X,
						a.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. λj:num. term_group(Z, t, i)"),
						a.TermAs[Fun[D, Prod[Real, Real]]]("λi:D. term_sector(S, t)"),
						a.TermAs[Fun2[D, Nat, Real]]("λi:D. depth_site(h)"),
						a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("r(t)"), one)))
		}),
})}

// TermSingleTapEvaluation evaluates a formed term on inputs tapped at depth a.
// The output inherits the tap at a. The tap at the requested depth h
// computes the singleton list cost at the same endpoint.
var TermSingleTapEvaluation = termSingleTapEvaluationThm{family.Add(registry.ProofEntry{
	Name: "TermSingleTapEvaluation",
	Key:  "prop_d549d1d503a1151f",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:gate_term(D). " +
			"∀a h:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"∀m:num. " +
				"    m ∈ N ⇒ " +
				"    probe_limit_tempered(U, K, ν, p, C, Z(m), S(m), l(m)) ∧ " +
				"    probe_limit_supplied(U, K, ν, p, C, «inputTap»(m), l(m))",
			"term_formed(U, Z, S, N, t)",
		},
		Conclusion: "∃P:(D → num → cone_probe(A)). " +
			"∃g:(D → num → (num → num) → num). " +
			"∃n:num. " +
			"∃r:(gate_term(D) → D → (num → num) → num). " +
			"    probe_limit_evaluation(U, K, ν, p, C, P, g, n) ∧ " +
			"    probe_limit_extension(U, K, ν, C, «endpoint»(P, g, n), «identity») ∧ " +
			"    term_realized(U, K, ν, p, «endpoint»(P, g, n), Z, S, «leaves», r, t) ∧ " +
			"    probe_limit_tempered(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        «endpoint»(P, g, n), " +
			"        term_group(Z, t), " +
			"        term_sector(S, t), " +
			"        r(t)) ∧ " +
			"    probe_limit_supplied(U, " +
			"        K, " +
			"        ν, " +
			"        p, " +
			"        «endpoint»(P, g, n), " +
			"        λi:D. probe_tap(K(i), term_group(Z, t, i), term_sector(S, t), depth_site(a)), " +
			"        r(t)) ∧ " +
			"    ultra_equal(U, " +
			"        term_list_cost(U, K, ν, p, C, Z, S, l, «singleton», «taps», 1), " +
			"        λi:D. probe_cost(K(i), p(i), «endpoint»(P, g, n, i), «tap»(i), r(t, i)))",
		Abbrev: Abbrev{
			{Name: "inputTap", Text: "λm:num. λi:D. probe_tap(K(i), Z(m, i), S(m), depth_site(a))"},
			{Name: "identity", Text: "λi:D. λj:num. j"},
			{Name: "leaves", Text: "λm:num. probe_limit_carry(C, «identity», l(m))"},
			{Name: "endpoint", Text: "λP:(D → num → cone_probe(A)). " +
				"λg:(D → num → (num → num) → num). " +
				"λn:num. " +
				"λi:D. " +
				"    probe_chain(K(i), C(i), P(i), g(i), n)"},
			{Name: "singleton", Text: "λj:num. t"},
			{Name: "tap", Text: "λi:D. probe_tap(K(i), term_group(Z, t, i), term_sector(S, t), depth_site(h))"},
			{Name: "taps", Text: "λi:D. λj:num. «tap»(i)"},
		},
	},
		func(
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
			t *Expr[GateTerm[D]],
			a, h *Expr[Real],
			system, context, inputs, formed Fact,
		) {
			singleton := arg.TermAs[Fun[Nat, GateTerm[D]]]("«singleton»")
			P, g, n, r, evaluated := arg.Obtain4As[
				Fun2[D, Nat, ConeProbe[A]],
				Fun3[D, Nat, Fun[Nat, Nat], Nat],
				Nat,
				Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat],
			](
				"Evaluate the singleton list containing t",
				"∃P:(D → num → cone_probe(A)). "+
					"∃g:(D → num → (num → num) → num). "+
					"∃n:num. "+
					"∃r:(gate_term(D) → D → (num → num) → num). "+
					"    probe_limit_evaluation(U, K, ν, p, C, P, g, n) ∧ "+
					"    (∀j:num. j < 1 ⇒ term_realized(U, K, ν, p, «endpoint»(P, g, n), Z, S, «leaves», r, t))",
				By(
					system,
					context,
					inputs,
					formed,
					TermStandardEvaluation.At(U, K, ν, p, C, Z, S, l, N, singleton, arg.TermAs[Nat]("1"))))
			batch := arg.Conjuncts(
				evaluated,
				"The chain supplies each attachment",
				"The endpoint realizes every listed term")
			realized := arg.Have(
				"The entry at zero realizes t on the carried inputs",
				"term_realized(U, K, ν, p, «endpoint»(P, g, n), Z, S, «leaves», r, t)",
				By(batch[1].At(arg.TermAs[Nat]("0"))))

			data := arg.Conjuncts(
				arg.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The indices carry an ultrafilter",
				"A sequence tends to infinity along it",
				"Tensor functionals hold on a large set")
			laws := arg.Unfolded(data[0], ultrafilter.UltraOnDef)
			subset := arg.Have(
				"Each tensor functional has an ultrametric valuation",
				"{i:D | tensor_functional(K(i), ν(i), p(i))} ⊆ {i:D | ultrametric_log_abs(K(i), ν(i))}",
				BySets(tensor_functional.TensorFunctionalValuation))
			valuations := arg.Have(
				"The valuations hold on a large set",
				"{i:D | ultrametric_log_abs(K(i), ν(i))} ∈ U",
				By(laws, data[2], subset))
			extension := arg.Have(
				"The chain preserves the original variable indices",
				"probe_limit_extension(U, K, ν, C, «endpoint»(P, g, n), «identity»)",
				By(
					data[0],
					valuations,
					context,
					arg.Unfolded(batch[0], ProbeLimitEvaluationDef),
					ProbeLimitChainExtension.At(U, K, ν, C, P, g, n)))
			E := arg.TermAs[Fun[D, ConeContext[A]]]("«endpoint»(P, g, n)")
			u := arg.TermAs[Fun2[D, Nat, Nat]]("«identity»")
			endpoint := arg.Have(
				"The endpoint is a limit context",
				"probe_limit_context(U, K, ν, «endpoint»(P, g, n))",
				By(data[0], extension, probe_limit.ProbeLimitExtensionTarget.At(U, K, ν, C, E, u)))

			tapped := arg.Have(
				"Carry each input tap to the endpoint",
				"∀m:num. m ∈ N ⇒ probe_limit_supplied(U, K, ν, p, «endpoint»(P, g, n), «inputTap»(m), «leaves»(m))",
				Derive(func(b *Argument) {
					m := b.FixAs[Nat]()
					inN := b.Assume()
					tap := b.TermAs[Fun[D, ConeProbe[A]]]("«inputTap»(m)")
					leaf := b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l(m)")
					b.Show(
						"Supply persists along the extension",
						By(
							system,
							inN,
							inputs.At(m),
							extension,
							probe_limit.ProbeLimitSupplyExtension.At(U, K, ν, p, C, E, u, tap, leaf)))
				}))
			leaves := arg.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«leaves»")
			tempered := arg.Have(
				"The realized output inherits the common input tap",
				"probe_limit_tempered(U, "+
					"    K, "+
					"    ν, "+
					"    p, "+
					"    «endpoint»(P, g, n), "+
					"    term_group(Z, t), "+
					"    term_sector(S, t), "+
					"    r(t)) ∧ "+
					"probe_limit_supplied(U, "+
					"    K, "+
					"    ν, "+
					"    p, "+
					"    «endpoint»(P, g, n), "+
					"    λi:D. probe_tap(K(i), term_group(Z, t, i), term_sector(S, t), depth_site(a)), "+
					"    r(t))",
				By(
					system,
					endpoint,
					formed,
					realized,
					tapped,
					TermRealizationTapped.At(U, K, ν, p, E, Z, S, leaves, N, t, r, a)))
			arg.Show(
				"Use the same evaluation to compute the output tap cost at depth h",
				Witness(P),
				Witness(g),
				Witness(n),
				Witness(r),
				By(
					system,
					context,
					inputs,
					formed,
					batch[0],
					extension,
					realized,
					tempered,
					TermSingleTapCost.At(U, K, ν, p, C, Z, S, l, N, t, P, g, n, r, h)))
		}),
})}
