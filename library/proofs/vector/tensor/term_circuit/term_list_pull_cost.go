package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// TermListPullCost computes the cost of pulled probes on a realized term list.
// Attachment gives the ordinary cost at the endpoint, where the supplied
// floor taps let each group map act on the argument instead of the probe.
var TermListPullCost = termListPullCostThm{family.Add(registry.ProofEntry{
	Name: "TermListPullCost",
	Key:  "prop_cee39750bcdf59c2",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C E:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀n:num. " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀b:num. " +
			"∀r:(gate_term(D) → D → (num → num) → num). " +
			"∀X Y:(D → num → group_ops(num)). " +
			"∀I:(D → num → prod(real, real)). " +
			"∀α:(D → num → num → num). " +
			"∀a:(D → num → num → real). " +
			"∀F:(D → num → cone_probe(A)).",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"term_list_on(U, K, ν, p, C, Z, S, l, N, t, «pull», n)",
			"probe_limit_evaluation(U, K, ν, p, C, P, g, b)",
			"E = «endpoint»",
			"∀j:num. " +
				"    j < n ⇒ " +
				"    term_realized(U, K, ν, p, E, Z, S, λm:num. probe_limit_carry(C, «identity», l(m)), r, t(j))",
			"{i:D | " +
				"    ∀j:num. " +
				"        j < n ⇒ " +
				"        abelian_group_on(X(i, j)) ∧ " +
				"        finite(X(i, j).carrier) ∧ " +
				"        group_homomorphism(X(i, j), Y(i, j), α(i, j)) ∧ " +
				"        a(i, j) ∈ vec_plane ∧ " +
				"        probe_on(K(i), ν(i), Y(i, j), I(i, j), F(i, j)) ∧ " +
				"        probe_argument(E(i), X(i, j), I(i, j), «values»(i, j)) ∧ " +
				"        probe_argument(E(i), Y(i, j), I(i, j), «composite»(i, j))} ∈ " +
				"U",
			"∀j:num. " +
				"    j < n ⇒ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        E, " +
				"        λi:D. probe_tap(K(i), X(i, j), I(i, j), a(i, j)), " +
				"        r(t(j)))",
		},
		Conclusion: "ultra_equal(U, «cost», «ordinary»(F, «composite»))",
		Abbrev: Abbrev{
			{Name: "identity", Text: "λi:D. λv:num. v"},
			{Name: "endpoint", Text: "λi:D. probe_chain(K(i), C(i), P(i), g(i), b)"},
			{Name: "pull", Text: "λi:D. λj:num. probe_pull(K(i), α(i, j), X(i, j), a(i, j), F(i, j))"},
			{Name: "values", Text: "λi:D. λj:num. r(t(j), i)"},
			{Name: "composite", Text: "λi:D. λj:num. λx:(num → num). α(i, j, «values»(i, j, x))"},
			{Name: "cost", Text: "term_list_cost(U, K, ν, p, C, Z, S, l, t, «pull», n)"},
			{Name: "ordinary", Text: "λG:(D → num → cone_probe(A)). λf:(D → num → (num → num) → num). λi:D. " +
				"    probe_list_cost(K(i), p(i), E(i), G(i), f(i), n)"},
		},
	},
		func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C, E *Arrow[D, ConeContext[A]],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			S *Arrow[Nat, Prod[Real, Real]],
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			N *Expr[Set[Nat]],
			t *Arrow[Nat, GateTerm[D]],
			n *Expr[Nat],
			P *Arrow2[D, Nat, ConeProbe[A]],
			g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
			b *Expr[Nat],
			r *Expr[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]],
			X, Y *Arrow2[D, Nat, GroupOps[Nat]],
			I *Arrow2[D, Nat, Prod[Real, Real]],
			α *Expr[Fun3[D, Nat, Nat, Nat]],
			a *Expr[Fun3[D, Nat, Nat, Real]],
			F *Arrow2[D, Nat, ConeProbe[A]],
			system, context, list, evaluation, end, realized, data, floors Fact,
		) {
			base := arg.Conjuncts(
				arg.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The indices carry an ultrafilter",
				"A sequence tends to infinity along it",
				"Tensor functionals hold on a large set")
			laws := arg.Unfolded(base[0], ultrafilter.UltraOnDef)
			subset := arg.Have(
				"Each tensor functional carries an ultrametric valuation",
				"{i:D | tensor_functional(K(i), ν(i), p(i))} ⊆ {i:D | ultrametric_log_abs(K(i), ν(i))}",
				BySets(tensor_functional.TensorFunctionalValuation))
			valuations := arg.Have(
				"The valuations hold on a large set",
				"{i:D | ultrametric_log_abs(K(i), ν(i))} ∈ U",
				By(laws, base[2], subset))
			endpoint := arg.TermAs[Fun[D, ConeContext[A]]]("«endpoint»")
			identity := arg.TermAs[Fun2[D, Nat, Nat]]("«identity»")
			target := arg.Have(
				"The evaluation extends C along the identity, so E is a limit context",
				"probe_limit_context(U, K, ν, E)",
				end.Rw(),
				By(
					base[0],
					valuations,
					context,
					evaluation,
					ProbeLimitEvaluationDef.At(U, K, ν, p, C, P, g, b),
					ProbeLimitChainExtension.At(U, K, ν, C, P, g, b),
					probe_limit.ProbeLimitExtensionTarget.At(U, K, ν, C, endpoint, identity)))

			values := arg.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("«values»")
			reading := arg.Have(
				"The supplied floor taps let the maps act on the realized arguments",
				"ultra_equal(U, «ordinary»(«pull», «values»), «ordinary»(F, «composite»))",
				By(
					system,
					target,
					data,
					floors,
					probe_limit.ProbeLimitListPullReading.At(U, K, ν, p, E, X, Y, I, α, a, F, values, n)))
			pull := arg.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«pull»")
			atEnd := arg.Simplified(realized, Fwd(end))
			attached := arg.Have(
				"Attachment computes the term list cost on these same arguments",
				"ultra_equal(U, «ordinary»(«pull», «values»), «cost»)",
				end.Rw(),
				By(
					system,
					context,
					list,
					evaluation,
					atEnd,
					TermAttachmentRule.At(U, K, ν, p, C, Z, S, l, N, t, pull, n)))

			cost := arg.TermAs[Fun[D, Real]]("«cost»")
			ordinary := arg.TermAs[Fun[D, Real]]("«ordinary»(«pull», «values»)")
			composite := arg.TermAs[Fun[D, Real]]("«ordinary»(F, «composite»)")
			arg.Show(
				"The two costs agree through the ordinary cost of the pulled probes",
				By(
					base[0],
					attached,
					reading,
					probe_limit.UltraEqualSym.At(U, ordinary, cost),
					probe_limit.UltraEqualTransitive.At(U, cost, ordinary, composite)))
		}),
})}
