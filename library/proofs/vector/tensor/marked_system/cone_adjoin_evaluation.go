package marked_system

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeAdjoinSuppliedStep — attaching a supplied probe preserves the limiting
// increment of adjoining a window. Its linked inputs read only the original
// variables, so the probe and window can exchange places on a large set.
var ConeAdjoinSuppliedStep = coneAdjoinSuppliedStepThm{family.Add(registry.ProofEntry{
	Name: "ConeAdjoinSuppliedStep",
	Key:  "prop_c9fa9d9527ccbfab",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀T:(D → window_test). " +
			"∀m:(D → num). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀F:(D → cone_probe(A)). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"ultra_on(U)",
			"{i:D | tensor_functional(K(i), ν(i), p(i))} ∈ U",
			"probe_limit_context(U, K, ν, C)",
			"probe_limit_context(U, K, ν, «window»)",
			"«linked» ∈ U",
			"probe_limit_on(U, K, ν, X, I, F)",
			"probe_limit_argument(U, C, X, I, f)",
			"probe_limit_supplied(U, K, ν, p, C, F, f)",
		},
		Conclusion: "ultra_equal(U, «after», «before»)",
		Abbrev: Abbrev{
			{Name: "window", Text: "λi:D. window_test_body(K(i), T(i))"},
			{Name: "linked", Text: "{i:D | " +
				"    m(i) ≤ T(i).arity ∧ " +
				"    (∀l:num. ∀x:(num → num). " +
				"        l < m(i) ∧ x ∈ cone_assignments(C(i)) ⇒ g(i, l, x) ∈ T(i).alphabet(l))}"},
			{Name: "identity", Text: "λi:D. λj:num. j"},
			{Name: "old", Text: "λi:D. λx:(num → num). cone_assignment_pull(C(i).arity, «identity»(i), x)"},
			{Name: "attached", Text: "λi:D. probe_attach(K(i), C(i), F(i), f(i))"},
			{Name: "adjoined", Text: "λi:D. cone_adjoin(K(i), C(i), T(i), m(i), g(i))"},
			{Name: "probe first", Text: "λi:D. " +
				"    cone_value(K(i), " +
				"        p(i), " +
				"        cone_adjoin(K(i), " +
				"            «attached»(i), " +
				"            T(i), " +
				"            m(i), " +
				"            λl:num. λx:(num → num). g(i, l, «old»(i, x))))"},
			{Name: "window first", Text: "λi:D. " +
				"    cone_value(K(i), " +
				"        p(i), " +
				"        probe_attach(K(i), «adjoined»(i), F(i), λx:(num → num). f(i, «old»(i, x))))"},
			{Name: "after", Text: "λi:D. «probe first»(i) - cone_value(K(i), p(i), «attached»(i))"},
			{Name: "before", Text: "λi:D. " +
				"    cone_value(K(i), p(i), «adjoined»(i)) - cone_value(K(i), p(i), C(i))"},
			{Name: "base", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))} ∩ " +
				"{i:D | cone_context_on(K(i), ν(i), C(i))} ∩ " +
				"{i:D | cone_context_on(K(i), ν(i), «window»(i))} ∩ " +
				"«linked»"},
			{Name: "joint", Text: "«base» ∩ " +
				"{i:D | probe_on(K(i), ν(i), X(i), I(i), F(i))} ∩ " +
				"{i:D | probe_argument(C(i), X(i), I(i), f(i))}"},
		},
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		C *Arrow[D, ConeContext[A]],
		T *Arrow[D, WindowTest],
		m *Arrow[D, Nat],
		g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
		X *Arrow[D, GroupOps[Nat]],
		I *Arrow[D, Prod[Real, Real]],
		F *Arrow[D, ConeProbe[A]],
		f *Arrow2[D, Fun[Nat, Nat], Nat],
		ultra, functional, context, window, linked, probe, argument, supplied Fact,
	) {
		laws := a.Conjuncts(
			a.Unfolded(ultra, ultrafilter.UltraOnDef),
			"The empty set is not large",
			"Large sets are closed under intersection",
			"Supersets of large sets are large",
			"The filter decides every set")
		upward, intersect := laws[2], laws[1]
		base := a.Have(
			"The functional, both contexts and the linked inputs are valid together",
			"«base» ∈ U",
			By(
				intersect,
				functional,
				a.Unfolded(context, probe_limit.ProbeLimitContextDef),
				a.Unfolded(window, probe_limit.ProbeLimitContextDef),
				linked))
		extends := a.Have(
			"Adjoining the window preserves the original variable indices",
			"«base» ⊆ {i:D | cone_extension(K(i), ν(i), C(i), «adjoined»(i), «identity»(i))}",
			BySets(tensor_functional.TensorFunctionalValuation, ConeAdjoinExtension))
		extension := a.Have(
			"The adjoined contexts give an extension along the identity on a large set",
			"probe_limit_extension(U, K, ν, C, «adjoined», «identity»)",
			Simp(Fwd(probe_limit.ProbeLimitExtensionDef)),
			By(upward, base, extends))

		joint := a.Have(
			"Restrict further to indices where the probe and its argument are valid",
			"«joint» ∈ U",
			By(
				intersect,
				base,
				a.Unfolded(probe, probe_limit.ProbeLimitOnDef),
				a.Unfolded(argument, probe_limit.ProbeLimitArgumentDef)))
		swap := a.Have(
			"Both orders give the same value since both readings use only the original variables",
			"«joint» ⊆ {i:D | «probe first»(i) = «window first»(i)}",
			BySets(ConeAdjoinProbeSwap))
		agree := a.Have(
			"The two values agree on a large set",
			"{i:D | «probe first»(i) = «window first»(i)} ∈ U",
			By(upward, joint, swap))
		a.Show(
			"Apply the supplied probe exchange to the window extension",
			By(
				ultra,
				functional,
				probe,
				argument,
				supplied,
				extension,
				agree,
				probe_limit.ProbeLimitSuppliedExchange.At(U, K, ν, p, C,
					a.TermAs[Fun[D, ConeContext[A]]]("«adjoined»"),
					a.TermAs[Fun[D, Real]]("«probe first»"), X, I, F, f)))
	}),
})}

// ConeAdjoinEvaluation — adjoining a window has the same limiting increment
// before and after a supplied evaluation. At each attachment the linked
// inputs still read only the variables of the original context.
var ConeAdjoinEvaluation = coneAdjoinEvaluationThm{family.Add(registry.ProofEntry{
	Name: "ConeAdjoinEvaluation",
	Key:  "prop_1d218549ae6b51c2",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀T:(D → window_test). " +
			"∀m:(D → num). " +
			"∀g:(D → num → (num → num) → num). " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀n:num.",
		Hypotheses: []string{
			"ultra_on(U)",
			"«functionals» ∈ U",
			"probe_limit_context(U, K, ν, C)",
			"probe_limit_context(U, K, ν, λi:D. window_test_body(K(i), T(i)))",
			"«linked» ∈ U",
			"probe_limit_evaluation(U, K, ν, p, C, P, f, n)",
		},
		Conclusion: "ultra_equal(U, «increment», «base»)",
		Abbrev: Abbrev{
			{Name: "functionals", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))}"},
			{Name: "valuations", Text: "{i:D | ultrametric_log_abs(K(i), ν(i))}"},
			{Name: "identity", Text: "λi:D. λj:num. j"},
			{Name: "restrict", Text: "λd:num. λx:(num → num). cone_assignment_pull(d, λj:num. j, x)"},
			{Name: "read", Text: "λd:num. λh:(num → (num → num) → num). λl:num. λx:(num → num). " +
				"    h(l, «restrict»(d, x))"},
			{Name: "linked", Text: "{i:D | " +
				"    m(i) ≤ T(i).arity ∧ " +
				"    (∀l:num. ∀x:(num → num). " +
				"        l < m(i) ∧ x ∈ cone_assignments(C(i)) ⇒ g(i, l, x) ∈ T(i).alphabet(l))}"},
			{Name: "original", Text: "λi:D. «read»(C(i).arity, g(i))"},
			{Name: "prefix", Text: "λi:D. probe_chain(K(i), C(i), P(i), f(i), n)"},
			{Name: "extensions", Text: "{i:D | cone_extension(K(i), ν(i), C(i), «prefix»(i), «identity»(i))}"},
			{Name: "carried", Text: "{i:D | " +
				"    m(i) ≤ T(i).arity ∧ " +
				"    (∀l:num. ∀x:(num → num). " +
				"        l < m(i) ∧ x ∈ cone_assignments(«prefix»(i)) ⇒ «original»(i, l, x) ∈ T(i).alphabet(l))}"},
			{Name: "last probe", Text: "λi:D. P(i, n)"},
			{Name: "last argument", Text: "λi:D. f(i, n)"},
			{Name: "attached", Text: "λi:D. " +
				"    probe_attach(K(i), «prefix»(i), «last probe»(i), «last argument»(i))"},
			{Name: "cost", Text: "λE:(D → cone_context(A)). λh:(D → num → (num → num) → num). λi:D. " +
				"    cone_value(K(i), p(i), cone_adjoin(K(i), E(i), T(i), m(i), h(i))) - " +
				"    cone_value(K(i), p(i), E(i))"},
			{Name: "base", Text: "«cost»(C, g)"},
			{Name: "increment", Text: "«cost»(«prefix», «original»)"},
			{Name: "direct", Text: "«cost»(«attached», «original»)"},
			{Name: "via prefix", Text: "«cost»(«attached», λi:D. «read»(«prefix»(i).arity, «original»(i)))"},
			{Name: "agreement", Text: "{i:D | «direct»(i) = «via prefix»(i)}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		restrictOnce := ctx.Lemma("∀K:field_ops(A). "+
			"∀C:cone_context(A). "+
			"∀T:window_test. "+
			"∀m:num. "+
			"∀g:(num → (num → num) → num). "+
			"    cone_adjoin(K, C, T, m, «read»(C.arity, g)) = cone_adjoin(K, C, T, m, g)", func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C *Expr[ConeContext[A]],
			T *Expr[WindowTest],
			m *Expr[Nat],
			g *Arrow2[Nat, Fun[Nat, Nat], Nat],
		) {
			a.Show(
				"Adjoining already zeros every coordinate beyond the original arity",
				Simp(Fwd(ConeAdjoinDef), Fwd(cone_context.ConeAssignmentPullDef)),
				Basic())
		})
		throughPrefix := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀p:(site_tensor(A, num → real) → real). " +
				"∀C E B:cone_context(A). " +
				"∀T:window_test. " +
				"∀m:num. " +
				"∀g:(num → (num → num) → num).",
			Hypotheses: []string{"cone_extension(K, ν, C, E, λj:num. j)"},
			Conclusion: "cone_value(K, p, cone_adjoin(K, B, T, m, «read»(C.arity, g))) - " +
				"cone_value(K, p, B) = " +
				"cone_value(K, p, cone_adjoin(K, B, T, m, «read»(E.arity, «read»(C.arity, g)))) - " +
				"cone_value(K, p, B)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C, E, B *Expr[ConeContext[A]],
			T *Expr[WindowTest],
			m *Expr[Nat],
			g *Arrow2[Nat, Fun[Nat, Nat], Nat],
			extension cone_context.ConeExtensionDefFact[on.K],
		) {
			same := a.Have(
				"Restricting first to E preserves every coordinate read by C",
				"∀x:(num → num). «restrict»(C.arity, «restrict»(E.arity, x)) = «restrict»(C.arity, x)",
				By(extension, cone_context.ConeExtensionPrefix.At(K, ν, C, E)))
			a.Show(
				"The two sets of linked inputs give the same increment on B",
				Simp(Fwd(same)),
				Basic())
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			C *Arrow[D, ConeContext[A]],
			T *Arrow[D, WindowTest],
			m *Arrow[D, Nat],
			g *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
			P *Arrow2[D, Nat, ConeProbe[A]],
			f *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
			n *Expr[Nat],
		) {
			a.Induct(n)
			a.Base(
				"An empty evaluation leaves the original window increment",
				func(b *Argument) {
					data := b.Conjuncts(
						b.Assume(),
						"The limit is taken along an ultrafilter",
						"The tensor functionals",
						"The original contexts",
						"The window contexts",
						"The linked inputs",
						"The empty evaluation")
					laws := b.Conjuncts(
						b.Unfolded(data[0], ultrafilter.UltraOnDef),
						"The empty set is not large",
						"Large sets are closed under intersection",
						"Supersets of large sets are large",
						"The filter decides every set")
					upward, functional := laws[2], data[1]
					b.Do(Simp(Fwd(term_circuit.ProbeChainDef), Fwd(restrictOnce), Fwd(probe_limit.UltraEqualDef)))
					b.FixAs[Real]("e")
					positive := b.Assume()
					exact := b.Have(
						"The two increments coincide at every index",
						"∀i:D. |«base»(i) - «base»(i)| < e",
						Derive(func(c *Argument) {
							c.FixAs[D]("i")
							c.Show(
								"The error is zero",
								ByArith(positive))
						}))
					inside := b.Have(
						"In particular the bound holds wherever the functional is valid",
						"«functionals» ⊆ {i:D | |«base»(i) - «base»(i)| < e}",
						BySets(exact))
					b.Show(
						"This set contains a large set",
						By(upward, functional, inside))
				})
			a.Step(
				"Remove the last supplied probe and apply induction to the prefix",
				func(b *Argument, ih Fact) {
					data := b.Conjuncts(
						b.Assume(),
						"The limit is taken along an ultrafilter",
						"The tensor functionals",
						"The original contexts",
						"The window contexts",
						"The linked inputs",
						"The supplied evaluation")
					ultra, functional := data[0], data[1]
					context, window, linked, evaluation := data[2], data[3], data[4], data[5]
					laws := b.Conjuncts(
						b.Unfolded(ultra, ultrafilter.UltraOnDef),
						"The empty set is not large",
						"Large sets are closed under intersection",
						"Supersets of large sets are large",
						"The filter decides every set")
					upward, meet := laws[2], laws[1]
					steps := b.Conjuncts(
						b.Unfolded(evaluation, term_circuit.ProbeLimitEvaluationDef),
						"The probe chain is admissible",
						"Each probe is supplied at its attachment")
					parts := b.Conjuncts(
						GroupPremises(steps[0], term_circuit.ProbeLimitChainLast.At(U, K, ν, C, P, f, n)),
						"The prefix is admissible",
						"The last probe has an admissible argument on the prefix")
					shorter := b.Have(
						"The prefix remains a supplied evaluation",
						"probe_limit_evaluation(U, K, ν, p, C, P, f, n)",
						Simp(Fwd(term_circuit.ProbeLimitEvaluationDef)),
						SplitConj(
							Case(
								"The prefix is a probe chain",
								By(parts[0])),
							Case(
								"Each earlier probe retains its supply",
								Derive(func(c *Argument) {
									j := c.FixAs[Nat]("j")
									c.Show(
										"The earlier index also lies in the longer chain",
										ByArith(c.Assume(), steps[1].At(j)))
								}))))
					Y, J, reading := b.Unpack2As[Fun[D, GroupOps[Nat]], Fun[D, Prod[Real, Real]]](parts[1])
					valuationOn := b.Have(
						"Every functional supplies its ultrametric valuation",
						"«functionals» ⊆ «valuations»",
						BySets(tensor_functional.TensorFunctionalValuation))
					valuations := b.Have(
						"The valuations hold on a large set",
						"«valuations» ∈ U",
						By(upward, functional, valuationOn))
					extends := b.Have(
						"The prefix extends C without moving its variables",
						"probe_limit_extension(U, K, ν, C, «prefix», «identity»)",
						By(
							ultra,
							valuations,
							context,
							parts[0],
							term_circuit.ProbeLimitChainExtension.At(U, K, ν, C, P, f, n)))
					valid := b.Have(
						"Each assignment on the extension restricts to an "+
							"assignment on C, so the linked letters remain admissible",
						"«linked» ∩ «extensions» ⊆ «carried»",
						BySets(cone_context.ConeExtensionPull))
					E := b.TermAs[Fun[D, ConeContext[A]]]("«prefix»")
					prefix := b.Have(
						"The prefix gives valid contexts in the limit",
						"probe_limit_context(U, K, ν, «prefix»)",
						By(
							ultra,
							extends,
							probe_limit.ProbeLimitExtensionTarget.At(U, K, ν, C, E, b.TermAs[Fun2[D, Nat, Nat]]("«identity»"))))
					supplied := b.Have(
						"The prefix supplies the final reading",
						"probe_limit_supplied(U, K, ν, p, «prefix», «last probe», «last argument»)",
						ByArith(steps[1].At(n)))
					extensions := b.Unfolded(extends, probe_limit.ProbeLimitExtensionDef)
					carried := b.Have(
						"The linked inputs are valid on a large set of prefix contexts",
						"«carried» ∈ U",
						By(upward, meet, linked, extensions, valid))
					step := b.Have(
						"Attaching the supplied reading preserves the increment for inputs read through the prefix",
						"ultra_equal(U, «via prefix», «increment»)",
						By(
							ultra,
							functional,
							prefix,
							window,
							carried,
							reading,
							supplied,
							ConeAdjoinSuppliedStep.At(
								U,
								K,
								ν,
								p,
								E,
								T,
								m,
								b.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("«original»"),
								Y,
								J,
								b.TermAs[Fun[D, ConeProbe[A]]]("«last probe»"),
								b.TermAs[Fun2[D, Fun[Nat, Nat], Nat]]("«last argument»"))))
					previous := b.Have(
						"By induction the prefix has the original increment",
						"ultra_equal(U, «increment», «base»)",
						By(ultra, functional, context, window, linked, shorter, ih))
					same := b.Have(
						"On each extension the direct reading gives the same increment as the reading through the prefix",
						"«extensions» ⊆ «agreement»",
						BySets(throughPrefix))
					agree := b.Have(
						"The two readings agree on a large set",
						"«agreement» ∈ U",
						By(upward, extensions, same))
					direct := b.TermAs[Fun[D, Real]]("«direct»")
					increment := b.TermAs[Fun[D, Real]]("«increment»")
					attached := b.Have(
						"The direct reading after the last attachment has the increment of the prefix",
						"ultra_equal(U, «direct», «increment»)",
						By(
							ultra,
							agree,
							step,
							probe_limit.UltraEqualTransfer.At(U, direct, b.TermAs[Fun[D, Real]]("«via prefix»"), increment)))
					b.Show(
						"Combine the last attachment with the prefix",
						Simp(Fwd(term_circuit.ProbeChainDef)),
						By(
							ultra,
							attached,
							previous,
							probe_limit.UltraEqualTransitive.At(U, direct, increment, b.TermAs[Fun[D, Real]]("«base»"))))
				})
		})
	}),
})}
