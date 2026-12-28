package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_translation"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowOriginCost equates the costs of a common term list over two windows
// at depth zero. Each window supplies the other's taps. Evaluating them
// preserves arity everywhere and gives the two orders of the same blocks
// on a large set, where the swap compares the endpoints.
var WindowOriginCost = windowOriginCostThm{family.Add(registry.ProofEntry{
	Name: "WindowOriginCost",
	Key:  "prop_9e745e9474e7884e",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀T R:window_test. " +
			"∀X Y:(num → group_ops(num)). " +
			"∀I L:(num → prod(real, real)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀J:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀N:set(num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:(D → num → cone_probe(A)). " +
			"∀k:num.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"T.arity = R.arity",
			"T.alphabet = R.alphabet",
			"T.sector = R.sector",
			"T.site = λj:num. depth_site(&0)",
			"R.site = λj:num. depth_site(&0)",
			"probe_limit_context(U, K, ν, «C»)",
			"probe_limit_context(U, K, ν, «E»)",
			"∀j:num. " +
				"    j < R.legs ⇒ " +
				"    (∀i:D. image(R.tapped(j), cone_assignments(«C»(i))) = X(j).carrier) ∧ " +
				"    probe_limit_on(U, K, ν, λi:D. X(j), λi:D. I(j), λi:D. «P»(i, j)) ∧ " +
				"    probe_limit_argument(U, «C», λi:D. X(j), λi:D. I(j), λi:D. R.tapped(j)) ∧ " +
				"    probe_limit_supplied(U, K, ν, p, «C», λi:D. «P»(i, j), λi:D. R.tapped(j))",
			"∀j:num. " +
				"    j < T.legs ⇒ " +
				"    (∀i:D. image(T.tapped(j), cone_assignments(«E»(i))) = Y(j).carrier) ∧ " +
				"    probe_limit_on(U, K, ν, λi:D. Y(j), λi:D. L(j), λi:D. «Q»(i, j)) ∧ " +
				"    probe_limit_argument(U, «E», λi:D. Y(j), λi:D. L(j), λi:D. T.tapped(j)) ∧ " +
				"    probe_limit_supplied(U, K, ν, p, «E», λi:D. «Q»(i, j), λi:D. T.tapped(j))",
			"term_list_on(U, K, ν, p, «C», Z, J, l, N, t, F, k)",
			"term_list_on(U, K, ν, p, «E», Z, J, l, N, t, F, k)",
			"∀m:num. " +
				"    m ∈ N ⇒ " +
				"    probe_limit_supplied(U, " +
				"        K, " +
				"        ν, " +
				"        p, " +
				"        «C», " +
				"        λi:D. probe_tap(K(i), Z(m, i), J(m), depth_site(&0)), " +
				"        l(m))",
		},
		Conclusion: "ultra_equal(U, " +
			"    term_list_cost(U, K, ν, p, «E», Z, J, l, t, F, k), " +
			"    term_list_cost(U, K, ν, p, «C», Z, J, l, t, F, k))",
		Abbrev: Abbrev{
			{Name: "C", Text: "λi:D. window_test_body(K(i), T)"},
			{Name: "E", Text: "λi:D. window_test_body(K(i), R)"},
			{Name: "P", Text: "λi:D. λj:num. probe_tap(K(i), X(j), I(j), depth_site(&0))"},
			{Name: "Q", Text: "λi:D. λj:num. probe_tap(K(i), Y(j), L(j), depth_site(&0))"},
			{Name: "V", Text: "λi:D. probe_list_attach(K(i), «C»(i), «P»(i), R.tapped, R.legs)"},
			{Name: "W", Text: "λi:D. probe_list_attach(K(i), «E»(i), «Q»(i), T.tapped, T.legs)"},
			{Name: "valuations", Text: "{i:D | ultrametric_log_abs(K(i), ν(i))}"},
			{Name: "common", Text: "«valuations» ∩ " +
				"{i:D | cone_context_on(K(i), ν(i), «C»(i))} ∩ " +
				"{i:D | cone_context_on(K(i), ν(i), «E»(i))} ∩ " +
				"{i:D | cone_context_on(K(i), ν(i), «V»(i))} ∩ " +
				"{i:D | cone_context_on(K(i), ν(i), «W»(i))}"},
			{Name: "parallel", Text: "λi:D. " +
				"    «W»(i).arity = «V»(i).arity ∧ " +
				"    «W»(i).legs = «V»(i).legs ∧ " +
				"    «W»(i).site = «V»(i).site ∧ " +
				"    cone_extension(K(i), ν(i), «V»(i), «W»(i), λj:num. j) ∧ " +
				"    (∃S:set(num → real). " +
				"        finite(S) ∧ " +
				"        S ⊆ vec_plane ∧ " +
				"        truncation_restriction(K(i), " +
				"            ν(i), " +
				"            S, " +
				"            cone_assignments(«V»(i)), " +
				"            λx:(num → num). «W»(i).body(x), " +
				"            «W»(i).site, " +
				"            λx:(num → num). «V»(i).body(x), " +
				"            «V»(i).site)) ∧ " +
				"    (∃H:set(num → real). " +
				"        finite(H) ∧ " +
				"        H ⊆ vec_plane ∧ " +
				"        truncation_restriction(K(i), " +
				"            ν(i), " +
				"            H, " +
				"            cone_assignments(«W»(i)), " +
				"            λx:(num → num). «V»(i).body(x), " +
				"            «V»(i).site, " +
				"            λx:(num → num). «W»(i).body(x), " +
				"            «W»(i).site))"},
			{Name: "identity", Text: "λi:D. λj:num. j"},
		},
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			T, R *Expr[WindowTest],
			X, Y *Arrow[Nat, GroupOps[Nat]],
			I, L *Arrow[Nat, Prod[Real, Real]],
			Z *Arrow2[Nat, D, GroupOps[Nat]],
			J *Arrow[Nat, Prod[Real, Real]],
			l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
			N *Expr[Set[Nat]],
			t *Arrow[Nat, GateTerm[D]],
			F *Arrow2[D, Nat, ConeProbe[A]],
			k *Expr[Nat],
			system, arity, alphabet, sector, originT, originR, contextC, contextE Fact,
			readingsR, readingsT, listC, listE, supplied Fact,
		) {
			C := a.TermAs[Fun[D, ConeContext[A]]]("«C»")
			E := a.TermAs[Fun[D, ConeContext[A]]]("«E»")
			V := a.TermAs[Fun[D, ConeContext[A]]]("«V»")
			W := a.TermAs[Fun[D, ConeContext[A]]]("«W»")
			P := a.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«P»")
			Q := a.TermAs[Fun2[D, Nat, ConeProbe[A]]]("«Q»")
			n := a.TermAs[Nat]("R.legs")
			b := a.TermAs[Nat]("T.legs")
			base := a.Have(
				"The window bodies use the same number of variables",
				"∀i:D. «C»(i).arity = «E»(i).arity",
				Simp(Fwd(window_product_formula.WindowTestBodyDef)),
				By(arity))
			tapArity := a.Have(
				"A list of tap probes introduces no variables, even outside the large set",
				"∀i:D. "+
					"∀B:cone_context(A). "+
					"∀M:(num → group_ops(num)). "+
					"∀H:(num → prod(real, real)). "+
					"∀f:(num → (num → num) → num). "+
					"∀r:num. "+
					"    probe_list_attach(K(i), "+
					"        B, "+
					"        λj:num. probe_tap(K(i), M(j), H(j), depth_site(&0)), "+
					"        f, "+
					"        r).arity = "+
					"    B.arity",
				Derive(func(d *Argument) {
					d.Induct("r")
					d.Base(
						"The empty list keeps the context",
						Simp(Fwd(probe_lattice.ProbeListAttachDef)),
						Basic())
					d.Step(
						"The sole variable in the next probe is its port",
						func(c *Argument, previous Fact) {
							c.Do(Simp(
								Fwd(probe_lattice.ProbeListAttachDef),
								Fwd(cone_probe.ProbeAttachDef),
								Fwd(cone_probe.ProbeTapDef),
								Fwd(cone_translation.ConeLabelDef)))
							prefix := c.Simplified(previous, Fwd(cone_probe.ProbeTapDef), Fwd(cone_translation.ConeLabelDef))
							c.Show(
								"The arity increment is one minus one",
								ByArith(prefix))
						})
				}))
			ends := a.Have(
				"Both endpoints retain the common arity at every index",
				"∀i:D. «V»(i).arity = «W»(i).arity",
				Derive(func(d *Argument) {
					i := d.FixAs[D]("i")
					d.Show(
						"Apply arity preservation to the two lists",
						By(
							base.At(i),
							tapArity.At(
								i,
								d.TermAs[ConeContext[A]]("«C»(i)"),
								X,
								I,
								d.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("R.tapped"),
								n),
							tapArity.At(
								i,
								d.TermAs[ConeContext[A]]("«E»(i)"),
								Y,
								L,
								d.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("T.tapped"),
								b)))
				}))

			g, evaluatedC := a.ObtainAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]](
				"Evaluate the supplied taps of R on T",
				"∃g:(D → num → (num → num) → num). "+
					"    probe_limit_evaluation(U, K, ν, p, «C», «P», g, R.legs) ∧ "+
					"    (∀i:D. probe_chain(K(i), «C»(i), «P»(i), g(i), R.legs) = «V»(i))",
				By(
					system,
					contextC,
					readingsR,
					term_circuit.ProbeLimitSuppliedListEvaluation.At(U, K, ν, p, C, P,
						a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("λi:D. R.tapped"), n,
						a.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. X"),
						a.TermAs[Fun2[D, Nat, Prod[Real, Real]]]("λi:D. I"))))
			f, evaluatedE := a.ObtainAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]](
				"Evaluate the supplied taps of T on R",
				"∃f:(D → num → (num → num) → num). "+
					"    probe_limit_evaluation(U, K, ν, p, «E», «Q», f, T.legs) ∧ "+
					"    (∀i:D. probe_chain(K(i), «E»(i), «Q»(i), f(i), T.legs) = «W»(i))",
				By(
					system,
					contextE,
					readingsT,
					term_circuit.ProbeLimitSuppliedListEvaluation.At(U, K, ν, p, E, Q,
						a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("λi:D. T.tapped"), b,
						a.TermAs[Fun2[D, Nat, GroupOps[Nat]]]("λi:D. Y"),
						a.TermAs[Fun2[D, Nat, Prod[Real, Real]]]("λi:D. L"))))
			endV := a.Have(
				"The first evaluation ends at the list attached to T",
				"«V» = (λi:D. probe_chain(K(i), «C»(i), «P»(i), g(i), R.legs))",
				Funext(),
				By(evaluatedC))
			endW := a.Have(
				"The second evaluation ends at the list attached to R",
				"«W» = (λi:D. probe_chain(K(i), «E»(i), «Q»(i), f(i), T.legs))",
				Funext(),
				By(evaluatedE))
			data := a.Conjuncts(
				a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The indices carry an ultrafilter",
				"A scale tends to infinity",
				"The functionals hold on a large set")
			laws := a.Unfolded(data[0], ultrafilter.UltraOnDef)
			subset := a.Have(
				"Each tensor functional has an ultrametric valuation",
				"{i:D | tensor_functional(K(i), ν(i), p(i))} ⊆ «valuations»",
				BySets(tensor_functional.TensorFunctionalValuation))
			valuations := a.Have(
				"The valuations hold on a large set",
				"«valuations» ∈ U",
				By(laws, data[2], subset))
			identity := a.TermAs[Fun2[D, Nat, Nat]]("«identity»")
			evaluationC := a.Conjuncts(
				evaluatedC,
				"Evaluation over T",
				"Agreement with V")[0]
			evaluationE := a.Conjuncts(
				evaluatedE,
				"Evaluation over R",
				"Agreement with W")[0]
			contextV := a.Have(
				"The first evaluation extends the context of T along the identity",
				"probe_limit_context(U, K, ν, «V»)",
				endV.Rw(),
				By(
					data[0],
					valuations,
					contextC,
					evaluationC,
					term_circuit.ProbeLimitEvaluationDef.At(U, K, ν, p, C, P, g, n),
					term_circuit.ProbeLimitChainExtension.At(U, K, ν, C, P, g, n),
					probe_limit.ProbeLimitExtensionTarget.At(
						U,
						K,
						ν,
						C,
						a.TermAs[Fun[D, ConeContext[A]]]("λi:D. probe_chain(K(i), «C»(i), «P»(i), g(i), R.legs)"),
						identity)))
			contextW := a.Have(
				"The second evaluation extends the context of R along the identity",
				"probe_limit_context(U, K, ν, «W»)",
				endW.Rw(),
				By(
					data[0],
					valuations,
					contextE,
					evaluationE,
					term_circuit.ProbeLimitEvaluationDef.At(U, K, ν, p, E, Q, f, b),
					term_circuit.ProbeLimitChainExtension.At(U, K, ν, E, Q, f, b),
					probe_limit.ProbeLimitExtensionTarget.At(
						U,
						K,
						ν,
						E,
						a.TermAs[Fun[D, ConeContext[A]]]("λi:D. probe_chain(K(i), «E»(i), «Q»(i), f(i), T.legs)"),
						identity)))

			large := a.Have(
				"The valuation and all four contexts hold on a common large set",
				"«common» ∈ U",
				By(
					laws,
					valuations,
					a.Unfolded(contextC, probe_limit.ProbeLimitContextDef),
					a.Unfolded(contextE, probe_limit.ProbeLimitContextDef),
					a.Unfolded(contextV, probe_limit.ProbeLimitContextDef),
					a.Unfolded(contextW, probe_limit.ProbeLimitContextDef)))
			swap := a.Have(
				"On this set the two lists present the same blocks in opposite orders",
				Statement{
					Binders: "∀i:D.",
					Hypotheses: []string{
						"ultrametric_log_abs(K(i), ν(i))",
						"cone_context_on(K(i), ν(i), «C»(i))",
						"cone_context_on(K(i), ν(i), «E»(i))",
						"cone_context_on(K(i), ν(i), «V»(i))",
						"cone_context_on(K(i), ν(i), «W»(i))",
					},
					Conclusion: "«parallel»(i)",
				},
				Derive(func(d *Argument) {
					i := d.FixAs[D]("i")
					valid := d.Assume()
					valuation := d.Conjuncts(
						valid,
						"The valuation is ultrametric",
						"The body of T is valid",
						"The body of R is valid",
						"The first attachment is valid",
						"The second attachment is valid")[0]
					ontoR := d.Have(
						"The readings of R fill their ports on T",
						"∀j:num. j < R.legs ⇒ image(R.tapped(j), cone_assignments(«C»(i))) = X(j).carrier",
						By(readingsR))
					ontoT := d.Have(
						"The readings of T fill their ports on R",
						"∀j:num. j < T.legs ⇒ image(T.tapped(j), cone_assignments(«E»(i))) = Y(j).carrier",
						By(readingsT))
					unit := d.Have(
						"The unit has nonpositive log absolute value",
						"ν(i, K(i).one) ≤ &0",
						By(ultrametric_log_abs.LogAbsOne.Read(valuation), real_order_ring.LessEqRefl))
					d.Show(
						"Swap the blocks at the origin",
						By(
							valid,
							unit,
							ontoR,
							ontoT,
							arity,
							alphabet,
							sector,
							originT,
							originR,
							ultrametric_log_abs.LogAbsField.Read(valuation),
							WindowOriginPair.At(K.Apply(i), d.TermAs[Fun[A, Real]]("ν(i)"), T, R, X, Y, I, L)))
				}))
			included := a.Have(
				"Every index in the intersection admits the swap",
				"«common» ⊆ {i:D | «parallel»(i)}",
				BySets(swap))
			parallel := a.Have(
				"The two endpoints agree up to finite restrictions on a large set",
				"{i:D | «parallel»(i)} ∈ U",
				By(large, included, laws))
			a.Show(
				"Compare the term lists through the two supplied evaluations at depth zero",
				By(
					system,
					contextC,
					contextE,
					base,
					listC,
					listE,
					supplied,
					evaluationC,
					evaluationE,
					endV,
					endW,
					ends,
					parallel,
					term_circuit.TermEvaluationComparison.At(
						U, K, ν, p, C, E, V, W, P, g, n, Q, f, b, Z, J, l, N, t, F, k, a.TermAs[Real]("&0"))))
		}),
})}
