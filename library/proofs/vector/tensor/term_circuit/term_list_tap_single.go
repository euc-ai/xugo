package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// TermListTapSingle compares taps at a common site and sector at each
// index with one tap of a code for their joint fibres. Both costs agree
// in the limit with the ordinary list cost after the evaluation.
var TermListTapSingle = termListTapSingleThm{family.Add(registry.ProofEntry{
	Name: "TermListTapSingle",
	Key:  "prop_94d979fd0f3a9c87",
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
			"∀t:(num → gate_term(D)). " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀w:(D → num → (num → num) → num). " +
			"∀b:num. " +
			"∀r:(gate_term(D) → D → (num → num) → num). " +
			"∀X:(D → group_ops(num)). " +
			"∀Y:(D → num → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀d:(D → num → real). " +
			"∀f:(D → (num → num) → num). " +
			"∀n:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"term_list_on(U, K, ν, p, C, Z, S, l, N, t, «taps», n)",
			"probe_limit_evaluation(U, K, ν, p, C, P, w, b)",
			"∀j:num. j < n ⇒ term_realized(U, K, ν, p, «endpoint», Z, S, «inputs», r, t(j))",
			"{i:D | «common»(i)} ∈ U",
		},
		Conclusion: "ultra_equal(U, «term cost», «code cost»)",
		Abbrev: Abbrev{
			{Name: "endpoint", Text: "λi:D. probe_chain(K(i), C(i), P(i), w(i), b)"},
			{Name: "identity", Text: "λi:D. λv:num. v"},
			{Name: "inputs", Text: "λm:num. probe_limit_carry(C, «identity», l(m))"},
			{Name: "taps", Text: "λi:D. λj:num. probe_tap(K(i), Y(i, j), I(i), d(i))"},
			{Name: "readings", Text: "λi:D. λj:num. r(t(j), i)"},
			{Name: "term cost", Text: "term_list_cost(U, K, ν, p, C, Z, S, l, t, «taps», n)"},
			{Name: "list cost", Text: "λi:D. " +
				"    probe_list_cost(K(i), p(i), «endpoint»(i), «taps»(i), «readings»(i), n)"},
			{Name: "code cost", Text: "λi:D. " +
				"    probe_cost(K(i), p(i), «endpoint»(i), probe_tap(K(i), X(i), I(i), d(i)), f(i))"},
			{Name: "valid code", Text: "λi:D. " +
				"    abelian_group_on(X(i)) ∧ " +
				"    finite(X(i).carrier) ∧ " +
				"    probe_argument(«endpoint»(i), X(i), I(i), f(i))"},
			{Name: "valid list", Text: "λi:D. ∀j:num. " +
				"    j < n ⇒ " +
				"    abelian_group_on(Y(i, j)) ∧ " +
				"    finite(Y(i, j).carrier) ∧ " +
				"    probe_argument(«endpoint»(i), Y(i, j), I(i), «readings»(i, j))"},
			{Name: "agree", Text: "λi:D. λx y:(num → num). ∀j:num. " +
				"    j < n ⇒ «readings»(i, j, x) = «readings»(i, j, y)"},
			{Name: "common", Text: "λi:D. " +
				"    fst(I(i)) < snd(I(i)) ∧ " +
				"    d(i) ∈ vec_plane ∧ " +
				"    «valid code»(i) ∧ " +
				"    «valid list»(i) ∧ " +
				"    (∀x y:(num → num). " +
				"        x ∈ cone_assignments(«endpoint»(i)) ∧ y ∈ cone_assignments(«endpoint»(i)) ⇒ " +
				"        (f(i, x) = f(i, y) ⇔ «agree»(i, x, y)))"},
			{Name: "functionals", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))}"},
			{Name: "valuations", Text: "{i:D | ultrametric_log_abs(K(i), ν(i))}"},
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
			t *Arrow[Nat, GateTerm[D]],
			P *Arrow2[D, Nat, ConeProbe[A]],
			w *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
			b *Expr[Nat],
			r *Expr[Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat]],
			X *Arrow[D, GroupOps[Nat]],
			Y *Arrow2[D, Nat, GroupOps[Nat]],
			I *Arrow[D, Prod[Real, Real]],
			d *Arrow2[D, Nat, Real],
			f *Arrow2[D, Fun[Nat, Nat], Nat],
			n *Expr[Nat],
			system, context, list, evaluation, realized, common Fact,
		) {
			taps := a.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«taps»")
			attached := a.Have(
				"Realizing the terms preserves their joint cost in the limit",
				"ultra_equal(U, «list cost», «term cost»)",
				By(
					system,
					context,
					list,
					evaluation,
					realized,
					TermAttachmentRule.At(U, K, ν, p, C, Z, S, l, N, t, taps, n)))

			data := a.Conjuncts(
				a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The ultrafilter on the indices",
				"A sequence tending to infinity along it",
				"The tensor functionals on a large set")
			laws := a.Unfolded(data[0], ultrafilter.UltraOnDef)
			subset := a.Have(
				"Each tensor functional carries an ultrametric valuation",
				"«functionals» ⊆ «valuations»",
				BySets(tensor_functional.TensorFunctionalValuation))
			valuations := a.Have(
				"The valuations hold on a large set",
				"«valuations» ∈ U",
				By(data[2], subset, laws))
			endpoint := a.TermAs[Fun[D, ConeContext[A]]]("«endpoint»")
			identity := a.TermAs[Fun2[D, Nat, Nat]]("«identity»")
			admissible := a.Have(
				"The endpoint is a limit context since the evaluation extends the base along the identity",
				"probe_limit_context(U, K, ν, «endpoint»)",
				By(
					data[0],
					valuations,
					context,
					evaluation,
					ProbeLimitEvaluationDef.At(U, K, ν, p, C, P, w, b),
					ProbeLimitChainExtension.At(U, K, ν, C, P, w, b),
					probe_limit.ProbeLimitExtensionTarget.At(U, K, ν, C, endpoint, identity)))
			readings := a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("«readings»")
			recoded := a.Have(
				"One tap of the code reads exactly the joint fibres at the endpoint",
				"ultra_equal(U, «list cost», «code cost»)",
				By(
					system,
					admissible,
					common,
					probe_limit.ProbeLimitListTapSingle.At(U, K, ν, p, endpoint, X, Y, I, d, f, readings, n)))

			a.Do(Simp(Fwd(probe_limit.UltraEqualDef)))
			a.FixAs[Real]("e")
			positive := a.Have(
				"Half the tolerance is positive",
				"&0 < e / &2",
				ByArith(a.Assume()))
			estimate := a.Have(
				"Two costs within half the tolerance of a common cost differ by less than the tolerance",
				"∀x y z:real. |x - y| < e / &2 ∧ |x - z| < e / &2 ⇒ |y - z| < e",
				ByArith())
			inside := a.Have(
				"Use the ordinary list cost as the common cost",
				"{i:D | |«list cost»(i) - «term cost»(i)| < e / &2} ∩ "+
					"{i:D | |«list cost»(i) - «code cost»(i)| < e / &2} ⊆ "+
					"{i:D | |«term cost»(i) - «code cost»(i)| < e}",
				BySets(estimate))
			half := a.TermAs[Real]("e / &2")
			termError := a.Unfolded(attached, probe_limit.UltraEqualDef)
			codeError := a.Unfolded(recoded, probe_limit.UltraEqualDef)
			a.Show(
				"Both error bounds hold on the intersection of two large sets",
				By(laws, positive, codeError.At(half), termError.At(half), inside))
		}),
})}
