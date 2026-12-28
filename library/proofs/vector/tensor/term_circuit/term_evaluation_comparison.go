package term_circuit

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// TermEvaluationComparison compares a term list over two bases of equal
// arity when their evaluations end at parallel contexts. Both evaluations
// preserve cost and restrict inputs to the same prefix. The taps from the
// first base still supply these inputs at its endpoint, so base change there
// identifies the two evaluated costs.
var TermEvaluationComparison = termEvaluationComparisonThm{family.Add(registry.ProofEntry{
	Name: "TermEvaluationComparison",
	Key:  "prop_ee1dae2090ce7a91",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C E V W:(D → cone_context(A)). " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀n:num. " +
			"∀Q:(D → num → cone_probe(A)). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀b:num. " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀J:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀k:num. " +
			"∀a:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"probe_limit_context(U, K, ν, C)",
			"probe_limit_context(U, K, ν, E)",
			"∀i:D. C(i).arity = E(i).arity",
			"term_list_on(U, K, ν, p, C, Z, J, l, N, t, F, k)",
			"term_list_on(U, K, ν, p, E, Z, J, l, N, t, F, k)",
			"∀m:num. m ∈ N ⇒ probe_limit_supplied(U, K, ν, p, C, «tap»(m), l(m))",
			"probe_limit_evaluation(U, K, ν, p, C, P, g, n)",
			"probe_limit_evaluation(U, K, ν, p, E, Q, f, b)",
			"V = λi:D. probe_chain(K(i), C(i), P(i), g(i), n)",
			"W = λi:D. probe_chain(K(i), E(i), Q(i), f(i), b)",
			"∀i:D. V(i).arity = W(i).arity",
			"{i:D | " +
				"    W(i).arity = V(i).arity ∧ " +
				"    W(i).legs = V(i).legs ∧ " +
				"    W(i).site = V(i).site ∧ " +
				"    cone_extension(K(i), ν(i), V(i), W(i), λj:num. j) ∧ " +
				"    (∃S:set(num → real). " +
				"        finite(S) ∧ " +
				"        S ⊆ vec_plane ∧ " +
				"        truncation_restriction(K(i), " +
				"            ν(i), " +
				"            S, " +
				"            cone_assignments(V(i)), " +
				"            λx:(num → num). W(i).body(x), " +
				"            W(i).site, " +
				"            λx:(num → num). V(i).body(x), " +
				"            V(i).site)) ∧ " +
				"    (∃T:set(num → real). " +
				"        finite(T) ∧ " +
				"        T ⊆ vec_plane ∧ " +
				"        truncation_restriction(K(i), " +
				"            ν(i), " +
				"            T, " +
				"            cone_assignments(W(i)), " +
				"            λx:(num → num). V(i).body(x), " +
				"            V(i).site, " +
				"            λx:(num → num). W(i).body(x), " +
				"            W(i).site))} ∈ " +
				"U",
		},
		Conclusion: "ultra_equal(U, «original»(E), «original»(C))",
		Abbrev: Abbrev{
			{Name: "identity", Text: "λi:D. λj:num. j"},
			{Name: "tap", Text: "λm:num. λi:D. probe_tap(K(i), Z(m, i), J(m), depth_site(a))"},
			{Name: "source", Text: "λm:num. probe_limit_carry(C, «identity», l(m))"},
			{Name: "target", Text: "λm:num. probe_limit_carry(E, «identity», l(m))"},
			{Name: "across", Text: "λm:num. probe_limit_carry(V, «identity», «source»(m))"},
			{Name: "original", Text: "λL:(D → cone_context(A)). " +
				"    term_list_cost(U, K, ν, p, L, Z, J, l, t, F, k)"},
			{Name: "evaluated", Text: "λL:(D → cone_context(A)). " +
				"    term_list_cost(U, K, ν, p, L, Z, J, «source», t, F, k)"},
		},
	},
		func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C, E, V, W *Arrow[D, ConeContext[A]],
			P *Arrow2[D, Nat, ConeProbe[A]],
			g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
			n *Expr[Nat],
			Q *Arrow2[D, Nat, ConeProbe[A]],
			f *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
			b *Expr[Nat],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			J *Arrow[Nat, Prod[Real, Real]],
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			N *Expr[Set[Nat]],
			t *Arrow[Nat, GateTerm[D]],
			F *Arrow2[D, Nat, ConeProbe[A]],
			k *Expr[Nat],
			a *Expr[Real],
			system, contextC, contextE, sameArity, listC, listE, taps Fact,
			evaluationC, evaluationE, endV, endW, endpointArity, parallel Fact,
		) {
			atV := arg.Have(
				"The evaluation over C carries the list to V without changing its cost",
				"term_list_on(U, K, ν, p, V, Z, J, «source», N, t, F, k) ∧ "+
					"ultra_equal(U, «evaluated»(V), «original»(C))",
				By(
					system,
					contextC,
					evaluationC,
					listC,
					endV,
					TermListCostEvaluation.At(U, K, ν, p, C, P, g, n, Z, J, l, N, t, F, k)))
			sameInputs := arg.Have(
				"The original arities determine the same restriction of every input",
				"«source» = «target»",
				Simp(Fwd(probe_limit.ProbeLimitCarryDef)),
				By(Normalized, sameArity))
			atW := arg.Have(
				"The evaluation over E computes its cost at W on those same inputs",
				"ultra_equal(U, «evaluated»(W), «original»(E))",
				By(
					system,
					contextE,
					evaluationE,
					listE,
					endW,
					sameInputs,
					TermListCostEvaluation.At(U, K, ν, p, E, Q, f, b, Z, J, l, N, t, F, k)))

			data := arg.Conjuncts(
				arg.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The indices carry an ultrafilter",
				"Some scale tends to infinity",
				"The tensor functionals hold on a large set")
			laws := arg.Unfolded(data[0], ultrafilter.UltraOnDef)
			subset := arg.Have(
				"Tensor functionals carry ultrametric valuations",
				"{i:D | tensor_functional(K(i), ν(i), p(i))} ⊆ {i:D | ultrametric_log_abs(K(i), ν(i))}",
				BySets(tensor_functional.TensorFunctionalValuation))
			valuations := arg.Have(
				"The valuations hold on a large set",
				"{i:D | ultrametric_log_abs(K(i), ν(i))} ∈ U",
				By(laws, data[2], subset))
			extension := arg.Have(
				"The evaluation extends C to V along the identity",
				"probe_limit_extension(U, K, ν, C, V, «identity»)",
				endV.Rw(),
				By(
					data[0],
					valuations,
					contextC,
					evaluationC,
					ProbeLimitEvaluationDef.At(U, K, ν, p, C, P, g, n),
					ProbeLimitChainExtension.At(U, K, ν, C, P, g, n)))
			identity := arg.TermAs[Fun2[D, Nat, Nat]]("«identity»")
			supplied := arg.Have(
				"The taps at depth a still supply the carried inputs at V",
				"∀m:num. m ∈ N ⇒ probe_limit_supplied(U, K, ν, p, V, «tap»(m), «source»(m))",
				Derive(func(d *Argument) {
					m := d.FixAs[Nat]("m")
					inN := d.Assume()
					tap := d.TermAs[Fun[D, ConeProbe[A]]]("«tap»(m)")
					input := d.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l(m)")
					d.Show(
						"Extend the supply of this tap along the evaluation",
						By(
							system,
							inN,
							taps.At(m),
							extension,
							probe_limit.ProbeLimitSupplyExtension.At(U, K, ν, p, C, V, identity, tap, input)))
				}))

			prefix := arg.Have(
				"Every coordinate of C remains in V",
				"∀i:D. C(i).arity ≤ V(i).arity",
				endV.Rw(),
				By(ProbeChainPrefix))
			unchanged := arg.Have(
				"Carrying through V leaves the restricted inputs unchanged",
				"«across» = «source»",
				Funext(),
				Derive(func(d *Argument) {
					d.FixAs[Nat]("m")
					d.Show(
						"The restriction to C already reads only this prefix",
						By(prefix, ProbeLimitCarryPrefix.At(C, V, identity, d.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("l(m)"))))
				}))
			inputs := arg.TermAs[Fun3[Nat, D, Fun[Nat, Nat], Nat]]("«source»")
			across := arg.Have(
				"Change base between the parallel endpoints on the common inputs",
				"ultra_equal(U, «evaluated»(W), «evaluated»(V))",
				By(
					system,
					parallel,
					endpointArity,
					atV,
					supplied,
					unchanged,
					TermBaseChange.At(U, K, ν, p, V, W, Z, J, inputs, N, t, F, k, a)))
			costV := arg.TermAs[Fun[D, Real]]("«evaluated»(V)")
			costW := arg.TermAs[Fun[D, Real]]("«evaluated»(W)")
			costC := arg.TermAs[Fun[D, Real]]("«original»(C)")
			costE := arg.TermAs[Fun[D, Real]]("«original»(E)")
			common := arg.Have(
				"The cost at W also computes the cost over C",
				"ultra_equal(U, «evaluated»(W), «original»(C))",
				By(data[0], across, atV, probe_limit.UltraEqualTransitive.At(U, costW, costV, costC)))
			arg.Show(
				"Both original costs agree with the cost at W",
				By(
					data[0],
					atW,
					common,
					probe_limit.UltraEqualSym.At(U, costW, costE),
					probe_limit.UltraEqualTransitive.At(U, costE, costW, costC)))
		}),
})}
