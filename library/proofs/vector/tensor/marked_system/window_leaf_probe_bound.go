package marked_system

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowLeafProbeExtensions keeps the leaf coordinates fixed through a
// chain and one further probe. On a common large set every assignment
// at the end of the chain reads the original window alphabets there.
var WindowLeafProbeExtensions = windowLeafProbeExtensionsThm{family.Add(registry.ProofEntry{
	Name: "WindowLeafProbeExtensions",
	Key:  "prop_9511e2757c0ab062",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀L T:window_test. " +
			"∀m:num. " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀n:num. " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀F:(D → cone_probe(A)). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"ultra_on(U)",
			"«valuations» ∈ U",
			"probe_limit_context(U, K, ν, «leaf»)",
			"L.arity = m",
			"L.alphabet = T.alphabet",
			"probe_limit_chain(U, K, ν, «leaf», P, g, n)",
			"probe_limit_on(U, K, ν, X, I, F)",
			"probe_limit_argument(U, «chain», X, I, f)",
		},
		Conclusion: "probe_limit_extension(U, K, ν, «leaf», «chain», «identity») ∧ " +
			"probe_limit_extension(U, K, ν, «leaf», «attached», «identity») ∧ " +
			"probe_limit_context(U, K, ν, «chain») ∧ " +
			"«letters» ∈ U",
		Abbrev: Abbrev{
			{Name: "leaf", Text: "λi:D. window_test_body(K(i), L)"},
			{Name: "chain", Text: "λi:D. probe_chain(K(i), «leaf»(i), P(i), g(i), n)"},
			{Name: "identity", Text: "λi:D. λj:num. j"},
			{Name: "attached", Text: "λi:D. probe_attach(K(i), «chain»(i), F(i), f(i))"},
			{Name: "letters", Text: "{i:D | " +
				"    m ≤ «chain»(i).arity ∧ " +
				"    (∀l:num. ∀x:(num → num). l < m ∧ x ∈ cone_assignments(«chain»(i)) ⇒ x(l) ∈ T.alphabet(l))}"},
			{Name: "valuations", Text: "{i:D | ultrametric_log_abs(K(i), ν(i))}"},
			{Name: "good", Text: "(«valuations» ∩ " +
				"    {i:D | cone_extension(K(i), ν(i), «leaf»(i), «chain»(i), «identity»(i))}) ∩ " +
				"({i:D | probe_on(K(i), ν(i), X(i), I(i), F(i))} ∩ " +
				"    {i:D | probe_argument(«chain»(i), X(i), I(i), f(i))})"},
			{Name: "extensions", Text: "{i:D | " +
				"    cone_extension(K(i), ν(i), «leaf»(i), «attached»(i), «identity»(i))}"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			attach := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀L T:window_test. " +
					"∀m:num. " +
					"∀E:cone_context(A). " +
					"∀X:group_ops(num). " +
					"∀I:prod(real, real). " +
					"∀F:cone_probe(A). " +
					"∀f:((num → num) → num).",
				Hypotheses: []string{
					"ultrametric_log_abs(K, ν)",
					"cone_extension(K, ν, window_test_body(K, L), E, λj:num. j)",
					"L.arity = m",
					"L.alphabet = T.alphabet",
					"probe_on(K, ν, X, I, F)",
					"probe_argument(E, X, I, f)",
				},
				Conclusion: "cone_extension(window_test_body(K, L), probe_attach(K, E, F, f), λj:num. j) ∧ " +
					"m ≤ E.arity ∧ " +
					"(∀l:num. ∀x:(num → num). l < m ∧ x ∈ cone_assignments(E) ⇒ x(l) ∈ T.alphabet(l))",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					L, T *Expr[WindowTest],
					m *Expr[Nat],
					E *Expr[ConeContext[A]],
					X *Expr[GroupOps[Nat]],
					I *Expr[Prod[Real, Real]],
					F *Expr[ConeProbe[A]],
					f *Arrow[Fun[Nat, Nat], Nat],
					valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
					extension cone_context.ConeExtensionDefFact[on.K],
					arity, alphabet, probe, argument Fact,
				) {
					leaf := a.TermAs[ConeContext[A]]("window_test_body(K, L)")
					id := a.TermAs[Fun[Nat, Nat]]("λj:num. j")
					a.Show(
						"Compose the inclusions and restrict assignments to the leaf",
						SplitConjAll(
							Case(
								"The additional probe fixes every leaf coordinate",
								Derive(func(b *Argument) {
									next := b.Have(
										"Attaching the probe preserves every variable of E",
										"cone_extension(K, ν, E, probe_attach(K, E, F, f), λj:num. j)",
										By(
											probe,
											argument,
											cone_context.ConeExtensionContext.Read(extension),
											cone_probe.ProbeAttachExtension.Read(valuation).At(X, I, E, F, f)))
									scalar := ultrametric_log_abs.LogAbsField.Read(valuation)
									b.Show(
										"Both inclusions act by the identity on the original variables",
										By(
											extension,
											next,
											cone_context.ConeExtensionCompose.Read(scalar).At(
												ν, leaf, E, b.TermAs[ConeContext[A]]("probe_attach(K, E, F, f)"), id, id)))
								})),
							Case(
								"The m variables of the leaf form a prefix of E",
								By(
									arity,
									extension,
									window_product_formula.WindowTestBodyDef.At(K, L),
									cone_context.ConeExtensionPrefix.At(K, ν, leaf, E))),
							Case(
								"The prefix of any assignment of E uses the alphabets of T",
								Derive(func(b *Argument) {
									l := b.FixAs[Nat]("l")
									x := b.FixAs[Fun[Nat, Nat]]("x")
									active := b.Assume()
									kept := b.Have(
										"Restriction to the leaf keeps the letter at l",
										"cone_assignment_pull(window_test_body(K, L).arity, λj:num. j, x, l) = x(l)",
										Simp(Fwd(window_product_formula.WindowTestBodyDef), Fwd(cone_context.ConeAssignmentPullDef)),
										By(Normalized, arity, active))
									b.Show(
										"Read the letter on the leaf and use the common alphabet",
										By(
											alphabet,
											arity,
											kept,
											active,
											cone_context.ConeExtensionPull.Read(extension).At(x),
											WindowTestVariable.At(K, L, l)))
								}))))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					L, T *Expr[WindowTest],
					m *Expr[Nat],
					P *Arrow2[D, Nat, ConeProbe[A]],
					g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
					n *Expr[Nat],
					X *Arrow[D, GroupOps[Nat]],
					I *Arrow[D, Prod[Real, Real]],
					F *Arrow[D, ConeProbe[A]],
					f *Arrow2[D, Fun[Nat, Nat], Nat],
					ultra, valuations, leafContext, arity, alphabet, readings, probe, argument Fact,
				) {
					laws := a.Conjuncts(
						a.Unfolded(ultra, ultrafilter.UltraOnDef),
						"The empty set is not large",
						"Large sets are closed under intersection",
						"Supersets of large sets are large",
						"The filter decides every set")
					upward, meet := laws[2], laws[1]
					leaf := a.TermAs[Fun[D, ConeContext[A]]]("«leaf»")
					chain := a.TermAs[Fun[D, ConeContext[A]]]("«chain»")
					identity := a.TermAs[Fun2[D, Nat, Nat]]("«identity»")
					extension := a.Have(
						"The chain of readings extends the leaf by the identity",
						"probe_limit_extension(U, K, ν, «leaf», «chain», «identity»)",
						By(
							ultra,
							valuations,
							leafContext,
							readings,
							term_circuit.ProbeLimitChainExtension.At(U, K, ν, leaf, P, g, n)))
					common := a.Have(
						"Intersect the indices for the valuation, extension, probe and argument",
						"«good» ∈ U",
						By(
							meet,
							valuations,
							extension,
							probe,
							argument,
							probe_limit.ProbeLimitExtensionDef.At(U, K, ν, leaf, chain, identity),
							probe_limit.ProbeLimitOnDef.At(U, K, ν, X, I, F),
							probe_limit.ProbeLimitArgumentDef.At(U, chain, X, I, f)))
					pointwise := a.Have(
						"At every common index the probe extends the leaf and the chain retains its letters",
						"∀i:D. i ∈ «good» ⇒ i ∈ «extensions» ∧ i ∈ «letters»",
						Derive(func(b *Argument) {
							i := b.FixAs[D]("i")
							b.Show(
								"Apply the two inclusions at the endpoint of the chain",
								BySets(
									b.Assume(),
									arity,
									alphabet,
									At(attach, K.Apply(i), b.TermAs[Fun[A, Real]]("ν(i)"), L, T, m,
										b.TermAs[ConeContext[A]]("«chain»(i)"), X.Apply(i), I.Apply(i), F.Apply(i),
										b.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(i)"))))
						}))
					inclusions := a.Have(
						"Both sets contain the common domain",
						"«good» ⊆ «extensions» ∧ «good» ⊆ «letters»",
						BySets(pointwise))
					a.Show(
						"The first extension supplies the endpoint context and both conclusions hold on large sets",
						By(
							ultra,
							upward,
							extension,
							common,
							inclusions,
							probe_limit.ProbeLimitExtensionDef.At(U, K, ν, leaf,
								a.TermAs[Fun[D, ConeContext[A]]]("«attached»"), identity),
							probe_limit.ProbeLimitExtensionTarget.At(U, K, ν, leaf, chain, identity)))
				})
		}),
})}

// WindowLeafProbeBound bounds a probe cost by the limiting gain of the tap
// supplying it after the window is adjoined, plus the shadow error. Exchanging
// the two attachments identifies the change of cost with the change of increment.
var WindowLeafProbeBound = windowLeafProbeBoundThm{family.Add(registry.ProofEntry{
	Name: "WindowLeafProbeBound",
	Key:  "prop_4c2389368d6bab62",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀T:window_test. " +
			"∀m:num. " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀F:(D → cone_probe(A)). " +
			"∀f g:(D → (num → num) → num). " +
			"∀b:(D → num → real). " +
			"∀M e:real.",
		Hypotheses: []string{
			"ultra_on(U)",
			"{i:D | tensor_functional(K(i), ν(i), p(i))} ∈ U",
			"probe_limit_context(U, K, ν, C)",
			"probe_limit_context(U, K, ν, «window»)",
			"m ≤ T.arity",
			"«linked» ∈ U",
			"probe_limit_on(U, K, ν, X, I, F)",
			"probe_limit_argument(U, C, X, I, f)",
			"{i:D | b(i) ∈ vec_plane} ∈ U",
			"probe_limit_supplied(U, K, ν, p, «tap», F, «carried»)",
			"ultra_below(U, λi:D. |«framed»(i) - «bare»(i)|, λi:D. e)",
			"ultra_equal(U, «gain», λi:D. M)",
		},
		Conclusion: "ultra_below(U, «cost», λi:D. M + e)",
		Abbrev: Abbrev{
			{Name: "window", Text: "λi:D. window_test_body(K(i), T)"},
			{Name: "linked", Text: "{i:D | " +
				"    m ≤ C(i).arity ∧ " +
				"    (∀l:num. ∀x:(num → num). l < m ∧ x ∈ cone_assignments(C(i)) ⇒ x(l) ∈ T.alphabet(l))}"},
			{Name: "read", Text: "λl:num. λx:(num → num). x(l)"},
			{Name: "identity", Text: "λi:D. λj:num. j"},
			{Name: "carried", Text: "probe_limit_carry(C, «identity», f)"},
			{Name: "attached", Text: "λi:D. probe_attach(K(i), C(i), F(i), f(i))"},
			{Name: "adjoined", Text: "λi:D. cone_adjoin(K(i), C(i), T, m, «read»)"},
			{Name: "probe first", Text: "λi:D. cone_adjoin(K(i), «attached»(i), T, m, «read»)"},
			{Name: "window first", Text: "λi:D. probe_attach(K(i), «adjoined»(i), F(i), «carried»(i))"},
			{Name: "tap", Text: "λi:D. cone_tap(K(i), «adjoined»(i), g(i), b(i))"},
			{Name: "value", Text: "λE:(D → cone_context(A)). λi:D. cone_value(K(i), p(i), E(i))"},
			{Name: "bare", Text: "λi:D. «value»(«attached», i) - «value»(C, i)"},
			{Name: "framed", Text: "λi:D. «value»(«probe first», i) - «value»(«adjoined», i)"},
			{Name: "gain", Text: "λi:D. «value»(«tap», i) - «value»(«adjoined», i)"},
			{Name: "cost", Text: "λi:D. probe_cost(K(i), p(i), C(i), F(i), f(i))"},
			{Name: "framed cost", Text: "λi:D. probe_cost(K(i), p(i), «adjoined»(i), F(i), «carried»(i))"},
			{Name: "base", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ " +
				"{i:D | cone_context_on(K(i), ν(i), C(i))} ∩ " +
				"{i:D | cone_context_on(K(i), ν(i), «window»(i))} ∩ " +
				"«linked»"},
			{Name: "joint", Text: "«base» ∩ " +
				"{i:D | probe_on(K(i), ν(i), X(i), I(i), F(i))} ∩ " +
				"{i:D | probe_argument(C(i), X(i), I(i), f(i))}"},
			{Name: "cancellation", Text: "{i:D | «cost»(i) - «framed cost»(i) = «bare»(i) - «framed»(i)}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		readPrefix := ctx.Lemma(Statement{
			Binders:    "∀K:field_ops(A). ∀C:cone_context(A). ∀T:window_test. ∀m n:num.",
			Hypotheses: []string{"m ≤ n"},
			Conclusion: "cone_adjoin(K, " +
				"    C, " +
				"    T, " +
				"    m, " +
				"    λl:num. λx:(num → num). cone_assignment_pull(n, λj:num. j, x, l)) = " +
				"cone_adjoin(K, C, T, m, «read»)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C *Expr[ConeContext[A]],
			T *Expr[WindowTest],
			m, n *Expr[Nat],
			fits Fact,
		) {
			a.Show(
				"Restriction to n coordinates fixes each of the m inputs used by the window",
				Simp(Fwd(ConeAdjoinDef), Fwd(cone_context.ConeAssignmentPullDef)),
				ByArith(fits))
		})

		combine := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). ∀X Y A B Z:(D → real). ∀M e:real.",
			Hypotheses: []string{
				"ultra_on(U)",
				"{i:D | X(i) - Y(i) = A(i) - B(i)} ∈ U",
				"ultra_below(U, λi:D. |B(i) - A(i)|, λi:D. e)",
				"ultra_below(U, Y, Z)",
				"ultra_equal(U, Z, λi:D. M)",
			},
			Conclusion: "ultra_below(U, X, λi:D. M + e)",
		}, Opening(Unfold(probe_limit.UltraBelowDef), func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			X, Y, A, B, Z *Arrow[D, Real],
			M, e *Expr[Real],
			proper, identity, shadow, comparison, limit Fact,
		) {
			a.FixAs[Real]("ε")
			positive := a.Assume()
			third := a.TermAs[Real]("ε / &3")
			estimates := a.Have(
				"Allow a third of the tolerance for each of the three estimates",
				"{i:D | |B(i) - A(i)| < e + ε / &3} ∈ U ∧ "+
					"{i:D | Y(i) < Z(i) + ε / &3} ∈ U ∧ "+
					"{i:D | |Z(i) - M| < ε / &3} ∈ U",
				ByArith(
					positive,
					shadow.At(third),
					comparison.At(third),
					a.Unfolded(limit, probe_limit.UltraEqualDef).At(third)))
			bound := a.Have(
				"Replace the cost difference by the increment difference and add the estimates",
				Statement{
					Binders: "∀i:D.",
					Hypotheses: []string{
						"X(i) - Y(i) = A(i) - B(i)",
						"|B(i) - A(i)| < e + ε / &3",
						"Y(i) < Z(i) + ε / &3",
						"|Z(i) - M| < ε / &3",
					},
					Conclusion: "X(i) < M + e + ε",
				},
				ByArith())
			within := a.Have(
				"The bound holds wherever the identity and estimates hold together",
				"{i:D | X(i) - Y(i) = A(i) - B(i)} ∩ "+
					"{i:D | |B(i) - A(i)| < e + ε / &3} ∩ "+
					"{i:D | Y(i) < Z(i) + ε / &3} ∩ "+
					"{i:D | |Z(i) - M| < ε / &3} ⊆ "+
					"{i:D | X(i) < M + e + ε}",
				BySets(bound))
			a.Show(
				"The intersection is large for every positive tolerance",
				By(proper, identity, estimates, within, ultrafilter.UltraOnDef.At(U)))
		}))

		return ctx.Theorem(headline, func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			T *Expr[WindowTest],
			m *Expr[Nat],
			X *Arrow[D, GroupOps[Nat]],
			I *Arrow[D, Prod[Real, Real]],
			F *Arrow[D, ConeProbe[A]],
			f, g *Arrow2[D, Fun[Nat, Nat], Nat],
			b *Arrow2[D, Nat, Real],
			M, e *Expr[Real],
			ultra, functionals, context, window, fits, linked, probe, argument, sites, supplied, shadow, limit Fact,
		) {
			filter := a.Conjuncts(
				a.Unfolded(ultra, ultrafilter.UltraOnDef),
				"The empty set is small",
				"Large sets are closed under intersection",
				"Supersets of large sets are large",
				"The filter decides every set")
			meet, upward := filter[1], filter[2]
			base := a.Have(
				"The functional, both contexts and the linked inputs are valid together",
				"«base» ∈ U",
				By(
					meet,
					functionals,
					a.Unfolded(context, probe_limit.ProbeLimitContextDef),
					a.Unfolded(window, probe_limit.ProbeLimitContextDef),
					linked))
			extends := a.Have(
				"Adjoining the window keeps the original variable indices",
				"«base» ⊆ {i:D | cone_extension(K(i), ν(i), C(i), «adjoined»(i), «identity»(i))}",
				BySets(fits, tensor_functional.TensorFunctionalValuation, ConeAdjoinExtension))
			extension := a.Have(
				"The identity gives an extension on a large set",
				"probe_limit_extension(U, K, ν, C, «adjoined», «identity»)",
				Simp(Fwd(probe_limit.ProbeLimitExtensionDef)),
				By(upward, base, extends))

			adjoined := a.TermAs[Fun[D, ConeContext[A]]]("«adjoined»")
			identity := a.TermAs[Fun2[D, Nat, Nat]]("«identity»")
			tapBound := a.Have(
				"Carry the reading to the extended context where the tap supplies it",
				"ultra_below(U, «framed cost», «gain»)",
				By(
					ultra,
					functionals,
					extension,
					probe,
					argument,
					supplied,
					sites,
					probe_limit.ProbeLimitExtensionTarget.At(U, K, ν, C, adjoined, identity),
					probe_limit.ProbeLimitArgumentCarry.At(U, K, ν, C, adjoined, identity, X, I, f),
					probe_limit.ProbeLimitCostBelowTap.At(U, K, ν, p, adjoined, X, I, F,
						a.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«carried»"), g, b)))

			joint := a.Have(
				"Restrict further to valid probes and readings",
				"«joint» ∈ U",
				By(
					meet,
					base,
					a.Unfolded(probe, probe_limit.ProbeLimitOnDef),
					a.Unfolded(argument, probe_limit.ProbeLimitArgumentDef)))
			swap := a.Have(
				"The two orders of attachment have the same value",
				"«joint» ⊆ {i:D | «value»(«probe first», i) = «value»(«window first», i)}",
				Simp(Fwd(probe_limit.ProbeLimitCarryDef), Fwd(set_basic.SubsetDef)),
				Derive(func(d *Argument) {
					i := d.FixAs[D]("i")
					valid := d.Assume()
					d.Show(
						"Exchange the attachments and read the first m coordinates directly",
						BySets(
							fits,
							valid,
							ConeAdjoinProbeSwap.At(K.Apply(i),
								d.TermAs[Fun[A, Real]]("ν(i)"),
								d.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
								C.Apply(i), T, m, d.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«read»"),
								X.Apply(i), I.Apply(i), F.Apply(i), d.TermAs[Fun[Fun[Nat, Nat], Nat]]("f(i)")),
							At(
								readPrefix,
								K.Apply(i),
								d.TermAs[ConeContext[A]]("«attached»(i)"),
								T,
								m,
								d.TermAs[Nat]("C(i).arity"))))
				}))
			cancel := a.Have(
				"Subtracting the two probe costs cancels their common seed value",
				Statement{
					Binders:    "∀i:D.",
					Hypotheses: []string{"«value»(«probe first», i) = «value»(«window first», i)"},
					Conclusion: "«cost»(i) - «framed cost»(i) = «bare»(i) - «framed»(i)",
				},
				Simp(Fwd(cone_probe.ProbeCostDef)),
				ByArith())
			agreement := a.Have(
				"The cost difference agrees with the increment difference throughout the common set",
				"«joint» ⊆ «cancellation»",
				BySets(cancel, swap))
			a.Show(
				"Add the shadow error to the limiting tap gain",
				By(
					ultra,
					upward,
					joint,
					agreement,
					shadow,
					tapBound,
					limit,
					At(combine, U, a.TermAs[Fun[D, Real]]("«cost»"),
						a.TermAs[Fun[D, Real]]("«framed cost»"),
						a.TermAs[Fun[D, Real]]("«bare»"),
						a.TermAs[Fun[D, Real]]("«framed»"),
						a.TermAs[Fun[D, Real]]("«gain»"), M, e)))
		})
	}),
})}
