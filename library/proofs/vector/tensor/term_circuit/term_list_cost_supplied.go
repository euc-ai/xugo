package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// TermSuppliedListCostEqual — A supplied list can be evaluated for free.
// The evaluation reaches exactly the attached context.
var TermSuppliedListCostEqual = termSuppliedListCostEqualThm{family.Add(registry.ProofEntry{
	Name: "TermSuppliedListCostEqual",
	Key:  "prop_c728bf35daa32869",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀b:num. " +
			"∀X:(D → num → group_ops(num)). " +
			"∀I:(D → num → prod(real, real)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"∀j:num. " +
				"    j < b ⇒ " +
				"    probe_limit_on(U, K, ν, λi:D. X(i, j), λi:D. I(i, j), λi:D. P(i, j)) ∧ " +
				"    probe_limit_argument(U, C, λi:D. X(i, j), λi:D. I(i, j), λi:D. g(i, j)) ∧ " +
				"    probe_limit_supplied(U, K, ν, p, C, λi:D. P(i, j), λi:D. g(i, j))",
			"term_list_on(U, K, ν, p, C, Z, S, l, N, t, F, n)",
		},
		Conclusion: "term_list_on(U, K, ν, p, «attached», Z, S, «inputs», N, t, F, n) ∧ " +
			"ultra_equal(U, term_list_cost(U, K, ν, p, «attached», Z, S, «inputs», t, F, n), «before»)",
		Abbrev: Abbrev{
			{Name: "attached", Text: "λi:D. probe_list_attach(K(i), C(i), P(i), g(i), b)"},
			{Name: "inputs", Text: "λs:num. probe_limit_carry(C, λi:D. λv:num. v, l(s))"},
			{Name: "before", Text: "term_list_cost(U, K, ν, p, C, Z, S, l, t, F, n)"},
			{Name: "endpoint", Text: "λi:D. probe_chain(K(i), C(i), P(i), w(i), b)"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			P *Arrow2[D, Nat, ConeProbe[A]],
			g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
			b *Expr[Nat],
			X *Arrow2[D, Nat, GroupOps[Nat]],
			I *Arrow2[D, Nat, Prod[Real, Real]],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			S *Arrow[Nat, Prod[Real, Real]],
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			N *Expr[Set[Nat]],
			t *Arrow[Nat, GateTerm[D]],
			F *Arrow2[D, Nat, ConeProbe[A]],
			n *Expr[Nat],

			system, context, supplied, list Fact,
		) {
			w, evaluation := a.ObtainAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]](
				"Evaluate the supplied readings with the same result as attaching them",
				"∃w:(D → num → (num → num) → num). "+
					"    probe_limit_evaluation(U, K, ν, p, C, P, w, b) ∧ "+
					"    (∀i:D. probe_chain(K(i), C(i), P(i), w(i), b) = «attached»(i))",
				By(system, context, supplied, ProbeLimitSuppliedListEvaluation.At(U, K, ν, p, C, P, g, b, X, I)))
			same := a.Have(
				"The attached context agrees with the evaluation at every index",
				"«attached» = «endpoint»",
				Funext(),
				By(evaluation))
			a.Show(
				"The evaluation preserves the cost of the list with its inputs carried along",
				Simp(Fwd(same)),
				By(
					system,
					context,
					evaluation,
					list,
					TermListCostEvaluation.At(U, K, ν, p, C, P, w, b, Z, S, l, N, t, F, n)))
		}),
})}
