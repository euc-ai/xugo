package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// TermListCostEvaluation preserves the cost of a list when its inputs are
// carried along an evaluation. Realize the list at the new context, then
// prepend the given evaluation. The two chains read the same values in
// the same final context, so one ordinary list cost computes both costs.
var TermListCostEvaluation = termListCostEvaluationThm{family.Add(registry.ProofEntry{
	Name: "TermListCostEvaluation",
	Key:  "prop_892c508c70f75281",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀b:num. " +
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
			"probe_limit_evaluation(U, K, ν, p, C, P, g, b)",
			"term_list_on(U, K, ν, p, C, Z, S, l, N, t, F, n)",
		},
		Conclusion: "term_list_on(U, K, ν, p, «middle», Z, S, «inputs», N, t, F, n) ∧ " +
			"ultra_equal(U, «after», «before»)",
		Abbrev: Abbrev{
			{Name: "middle", Text: "λi:D. probe_chain(K(i), C(i), P(i), g(i), b)"},
			{Name: "identity", Text: "λi:D. λv:num. v"},
			{Name: "inputs", Text: "λs:num. probe_limit_carry(C, «identity», l(s))"},
			{Name: "before", Text: "term_list_cost(U, K, ν, p, C, Z, S, l, t, F, n)"},
			{Name: "after", Text: "term_list_cost(U, K, ν, p, «middle», Z, S, «inputs», t, F, n)"},
			{Name: "end", Text: "λQ:(D → num → cone_probe(A)). " +
				"λw:(D → num → (num → num) → num). " +
				"λm:num. " +
				"λi:D. " +
				"    probe_chain(K(i), «middle»(i), Q(i), w(i), m)"},
			{Name: "combined", Text: "λi:D. probe_chain(K(i), C(i), H(i), v(i), b + m)"},
			{Name: "list cost", Text: "λi:D. " +
				"    probe_list_cost(K(i), p(i), «end»(Q, w, m, i), F(i), λq:num. r(t(q), i), n)"},
			{Name: "twice", Text: "λs:num. probe_limit_carry(«middle», «identity», «inputs»(s))"},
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
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			S *Arrow[Nat, Prod[Real, Real]],
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			N *Expr[Set[Nat]],
			t *Arrow[Nat, GateTerm[D]],
			F *Arrow2[D, Nat, ConeProbe[A]],
			n *Expr[Nat],
			system, context, evaluation, list Fact,
		) {
			data := a.Conjuncts(
				a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The indices carry an ultrafilter",
				"A sequence tends to infinity along it",
				"Tensor functionals hold on a large set")
			laws := a.Unfolded(data[0], ultrafilter.UltraOnDef)
			subset := a.Have(
				"Each tensor functional carries an ultrametric valuation",
				"{i:D | tensor_functional(K(i), ν(i), p(i))} ⊆ {i:D | ultrametric_log_abs(K(i), ν(i))}",
				BySets(tensor_functional.TensorFunctionalValuation))
			valuations := a.Have(
				"The valuations hold on a large set",
				"{i:D | ultrametric_log_abs(K(i), ν(i))} ∈ U",
				By(laws, data[2], subset))
			extension := a.Have(
				"The evaluation extends the context along the identity",
				"probe_limit_extension(U, K, ν, C, «middle», «identity»)",
				By(
					data[0],
					valuations,
					context,
					evaluation,
					ProbeLimitEvaluationDef.At(U, K, ν, p, C, P, g, b),
					ProbeLimitChainExtension.At(U, K, ν, C, P, g, b)))
			E := a.TermAs[Fun[D, ConeContext[A]]]("«middle»")
			identity := a.TermAs[Fun2[D, Nat, Nat]]("«identity»")
			middle := a.Have(
				"The new context is a limit context",
				"probe_limit_context(U, K, ν, «middle»)",
				By(data[0], extension, probe_limit.ProbeLimitExtensionTarget.At(U, K, ν, C, E, identity)))

			requirements := a.Unfolded(list, TermListOnDef)
			tempered := a.Have(
				"Each input stays tempered in the extension",
				"∀s:num. s ∈ N ⇒ probe_limit_tempered(U, K, ν, p, «middle», Z(s), S(s), «inputs»(s))",
				Derive(func(c *Argument) {
					c.FixAs[Nat]("s")
					inN := c.Assume()
					group := c.TermAs[Fun[D, GroupOps[Nat]]]("Z(s)")
					sector := c.TermAs[Prod[Real, Real]]("S(s)")
					leaf := c.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l(s)")
					c.Show(
						"Carry the input along the original variable indices",
						By(
							system,
							extension,
							inN,
							requirements,
							ProbeLimitTemperedCarry.At(U, K, ν, p, C, E, identity, group, sector, leaf)))
				}))
			carried := a.Have(
				"The terms and their bounded probes are unchanged",
				"term_list_on(U, K, ν, p, «middle», Z, S, «inputs», N, t, F, n)",
				Simp(Fwd(TermListOnDef)),
				By(tempered, requirements))

			inputs := a.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«inputs»")
			Q, w, m, _, suffix := a.Obtain4As[
				Fun2[D, Nat, ConeProbe[A]],
				Fun3[D, Nat, Fun[Nat, Nat], Nat],
				Nat,
				Fun3[GateTerm[D], D, Fun[Nat, Nat], Nat],
			](
				"Starting at the new context, realize all terms together",
				"∃Q:(D → num → cone_probe(A)). "+
					"∃w:(D → num → (num → num) → num). "+
					"∃m:num. "+
					"∃r:(gate_term(D) → D → (num → num) → num). "+
					"    probe_limit_evaluation(U, K, ν, p, «middle», Q, w, m) ∧ "+
					"    (∀j:num. j < n ⇒ term_realized(U, K, ν, p, «end»(Q, w, m), Z, S, «twice», r, t(j)))",
				By(
					system,
					middle,
					tempered,
					requirements,
					TermStandardEvaluation.At(U, K, ν, p, E, Z, S, inputs, N, t, n)))
			after := a.Have(
				"The ordinary readings of this realization compute the cost after the evaluation",
				"ultra_equal(U, «list cost», «after»)",
				By(system, middle, carried, suffix, TermAttachmentRule.At(U, K, ν, p, E, Z, S, inputs, N, t, F, n)))
			_, _, joined := a.Obtain2As[Fun2[D, Nat, ConeProbe[A]], Fun3[D, Nat, Fun[Nat, Nat], Nat]](
				"Prepend the given evaluation to reach the same final contexts from C",
				"∃H:(D → num → cone_probe(A)). ∃v:(D → num → (num → num) → num). "+
					"    probe_limit_evaluation(U, K, ν, p, C, H, v, b + m) ∧ "+
					"    (∀i:D. probe_chain(K(i), C(i), H(i), v(i), b + m) = «end»(Q, w, m, i))",
				By(evaluation, suffix, ProbeLimitEvaluationAppend.At(U, K, ν, p, C, P, g, b, Q, w, m)))
			chain := a.Conjuncts(
				joined,
				"The combined chain is an evaluation",
				"Its endpoint agrees at each index")
			sameEnd := a.Have(
				"Both chains finish at the same family of contexts",
				"«combined» = «end»(Q, w, m)",
				Funext(),
				By(chain[1]))
			arity := a.Have(
				"The intermediate context contains every original coordinate",
				"∀i:D. C(i).arity ≤ «middle»(i).arity",
				By(ProbeChainPrefix))
			sameInputs := a.Have(
				"Carrying the inputs through the intermediate context gives the direct carry",
				"«twice» = «inputs»",
				Funext(),
				Derive(func(c *Argument) {
					c.FixAs[Nat]("s")
					c.Show(
						"Restrict to the original prefix for this input",
						By(arity, At(ProbeLimitCarryPrefix, C, E, identity, c.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l(s)"))))
				}))
			realized := a.Have(
				"The same values realize the terms along the combined chain",
				"∀j:num. j < n ⇒ term_realized(U, K, ν, p, «combined», Z, S, «inputs», r, t(j))",
				sameEnd.Rw(),
				sameInputs.Rw(),
				By(suffix))
			before := a.Have(
				"The same ordinary list cost computes the original cost",
				"ultra_equal(U, «list cost», «before»)",
				sameEnd.RwRev(),
				By(
					system,
					context,
					list,
					chain[0],
					realized,
					TermAttachmentRule.At(U, K, ν, p, C, Z, S, l, N, t, F, n)))

			jointCost := a.TermAs[Fun[D, Real]]("«list cost»")
			carriedCost := a.TermAs[Fun[D, Real]]("«after»")
			a.Show(
				"Both lists are priced by the same ordinary reading at the common endpoint",
				By(
					carried,
					data[0],
					before,
					after,
					probe_limit.UltraEqualSym.At(U, jointCost, carriedCost),
					probe_limit.UltraEqualTransitive.At(U, carriedCost, jointCost, a.TermAs[Fun[D, Real]]("«before»"))))
		}),
})}
