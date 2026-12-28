package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowLeafEvaluationValue gives the limiting cost of adjoining a window
// after evaluating its depth-zero leaf. Transport the increment back to
// the leaf, where the repeated readings leave the window value unchanged.
var WindowLeafEvaluationValue = windowLeafEvaluationValueThm{family.Add(registry.ProofEntry{
	Name: "WindowLeafEvaluationValue",
	Key:  "prop_3b57d3ae9f4d8a9a",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀T L:window_test. " +
			"∀m:num. " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀n:num.",
		Hypotheses: []string{
			"ultra_on(U)",
			"«functionals» ∈ U",
			"probe_limit_context(U, K, ν, «leaf»)",
			"probe_limit_context(U, K, ν, «window»)",
			"0 < m",
			"m ≤ T.legs",
			"m ≤ T.arity",
			"L.arity = m",
			"L.alphabet = T.alphabet",
			"L.sector = T.sector",
			"L.legs = m",
			"L.tapped = «read»",
			"L.site = λj:num. depth_site(&0)",
			"∀l:num. l < m ⇒ T.tapped(l) = «read»(l) ∧ T.site(l) = depth_site(&0)",
			"probe_limit_evaluation(U, K, ν, p, «leaf», P, f, n)",
		},
		Conclusion: "ultra_equal(U, «increment», «gap»)",
		Abbrev: Abbrev{
			{Name: "functionals", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))}"},
			{Name: "read", Text: "λl:num. λx:(num → num). x(l)"},
			{Name: "leaf", Text: "λi:D. window_test_body(K(i), L)"},
			{Name: "window", Text: "λi:D. window_test_body(K(i), T)"},
			{Name: "chain", Text: "λi:D. probe_chain(K(i), «leaf»(i), P(i), f(i), n)"},
			{Name: "cost", Text: "λC:(D → cone_context(A)). λg:(D → num → (num → num) → num). λi:D. " +
				"    cone_value(K(i), p(i), cone_adjoin(K(i), C(i), T, m, g(i))) - cone_value(K(i), p(i), C(i))"},
			{Name: "direct", Text: "λi:D. «read»"},
			{Name: "increment", Text: "«cost»(«chain», «direct»)"},
			{Name: "base", Text: "«cost»(«leaf», «direct»)"},
			{Name: "gap", Text: "λi:D. " +
				"    cone_value(K(i), p(i), «window»(i)) - cone_value(K(i), p(i), «leaf»(i))"},
			{Name: "linked", Text: "{i:D | " +
				"    m ≤ T.arity ∧ " +
				"    (∀l:num. ∀x:(num → num). l < m ∧ x ∈ cone_assignments(«leaf»(i)) ⇒ x(l) ∈ T.alphabet(l))}"},
			{Name: "pulled", Text: "λi:D. λl:num. λx:(num → num). " +
				"    cone_assignment_pull(«leaf»(i).arity, λj:num. j, x, l)"},
			{Name: "leaves", Text: "{i:D | cone_context_on(K(i), ν(i), «leaf»(i))}"},
			{Name: "windows", Text: "{i:D | cone_context_on(K(i), ν(i), «window»(i))}"},
			{Name: "agreement", Text: "{i:D | «base»(i) = «gap»(i)}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		readPrefix := ctx.Lemma("∀K:field_ops(A). ∀C:cone_context(A). ∀T:window_test. ∀m:num. "+
			"    cone_adjoin(K, C, T, m, λl:num. λx:(num → num). cone_assignment_pull(m, λj:num. j, x, l)) = "+
			"    cone_adjoin(K, C, T, m, «read»)", func(
			a *Argument, K *Expr[FieldOps[A]], C *Expr[ConeContext[A]], T *Expr[WindowTest], m *Expr[Nat],
		) {
			a.Show(
				"Only the first m slots use the pullback, which preserves each of them",
				Simp(Fwd(ConeAdjoinDef), Fwd(cone_context.ConeAssignmentPullDef)),
				Basic())
		})
		replaceOnLargeSet := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). ∀X Y Z:(D → real).",
			Hypotheses: []string{
				"ultra_on(U)",
				"ultra_equal(U, X, Y)",
				"{i:D | Y(i) = Z(i)} ∈ U",
			}, Conclusion: "ultra_equal(U, X, Z)",
		}, func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			X, Y, Z *Arrow[D, Real],
			ultra, closeXY, agree Fact,
		) {
			laws := a.Conjuncts(
				a.Unfolded(ultra, ultrafilter.UltraOnDef),
				"The empty set is not large",
				"Large sets are closed under intersection",
				"Supersets of large sets are large",
				"The filter decides every set")
			a.Do(Simp(Fwd(probe_limit.UltraEqualDef)))
			e := a.FixAs[Real]("e")
			positive := a.Assume()
			errors := a.Unfolded(closeXY, probe_limit.UltraEqualDef)
			inside := a.Have(
				"Where Y and Z agree the same tolerance works",
				"{i:D | Y(i) = Z(i)} ∩ {i:D | |X(i) - Y(i)| < e} ⊆ {i:D | |X(i) - Z(i)| < e}",
				BySets())
			a.Show(
				"Intersect the large sets of agreement and small error",
				By(laws[2], laws[1], agree, positive, errors.At(e), inside))
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			K *Arrow[D, FieldOps[A]],
			ν *Arrow2[D, A, Real],
			p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
			T, L *Expr[WindowTest],
			m *Expr[Nat],
			P *Arrow2[D, Nat, ConeProbe[A]],
			f *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
			n *Expr[Nat],
			ultra, functionals, leafContexts, windowContexts Fact,
			positive, enoughLegs, enoughInputs Fact,
			arity, alphabet, sector, legs, taps, sites, prefix, evaluation Fact,
		) {
			laws := a.Conjuncts(
				a.Unfolded(ultra, ultrafilter.UltraOnDef),
				"The empty set is not large",
				"Large sets are closed under intersection",
				"Supersets of large sets are large",
				"The filter decides every set")
			upward, meet := laws[2], laws[1]
			readable := a.Have(
				"The leaf supplies a letter of the window alphabet at every linked input",
				"«functionals» ⊆ «linked»",
				Simp(
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(window_product_formula.WindowTestBodyDef),
					Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets(enoughInputs, arity, alphabet))
			linked := a.Have(
				"The links are valid on a large set",
				"«linked» ∈ U",
				By(upward, functionals, readable))
			transported := a.Have(
				"Pulling the readings back along the evaluation preserves the increment",
				"ultra_equal(U, «cost»(«chain», «pulled»), «base»)",
				By(
					ultra,
					functionals,
					leafContexts,
					windowContexts,
					linked,
					evaluation,
					ConeAdjoinEvaluation.At(U, K, ν, p,
						a.TermAs[Fun[D, ConeContext[A]]]("«leaf»"),
						a.TermAs[Fun[D, WindowTest]]("λi:D. T"),
						a.TermAs[Fun[D, Nat]]("λi:D. m"),
						a.TermAs[Fun3[D, Nat, Fun[Nat, Nat], Nat]]("«direct»"),
						P, f, n)))
			width := a.Have(
				"Each leaf has exactly the m linked inputs",
				"∀i:D. «leaf»(i).arity = m",
				Simp(Fwd(window_product_formula.WindowTestBodyDef)),
				By(arity))
			increment := a.Simplified(transported, Fwd(width), Fwd(readPrefix))

			duplicate := a.Have(
				"At the leaf the extra readings duplicate the first legs of the window",
				Statement{
					Binders: "∀i:D.",
					Hypotheses: []string{
						"tensor_functional(K(i), ν(i), p(i))",
						"cone_context_on(K(i), ν(i), «leaf»(i))",
						"cone_context_on(K(i), ν(i), «window»(i))",
					},
					Conclusion: "cone_value(K(i), p(i), cone_adjoin(K(i), «leaf»(i), T, m, «read»)) = " +
						"cone_value(K(i), p(i), «window»(i))",
				},
				Derive(func(b *Argument) {
					b.FixAs[D]("i")
					valid := b.Assume()
					b.Show(
						"Duplicating the depth-zero readings preserves the cone value",
						By(
							enoughLegs,
							valid,
							enoughInputs,
							arity,
							alphabet,
							sector,
							legs,
							taps,
							sites,
							positive,
							prefix,
							WindowLeafAdjoinZero))
				}))
			inside := a.Have(
				"Subtract the leaf value from both readings on the common domain",
				"«functionals» ∩ «leaves» ∩ «windows» ⊆ «agreement»",
				BySets(duplicate))
			windows := a.Unfolded(windowContexts, probe_limit.ProbeLimitContextDef)
			leaves := a.Unfolded(leafContexts, probe_limit.ProbeLimitContextDef)
			agreement := a.Have(
				"The base increment equals the window value minus the leaf value on a large set",
				"«agreement» ∈ U",
				By(upward, meet, functionals, leaves, windows, inside))
			a.Show(
				"Replace the base increment by this difference in the limit",
				By(ultra, increment, agreement, replaceOnLargeSet))
		})
	}),
})}

// WindowLeafEvaluationTap removes the leaf evaluation from the limiting
// cost of an output tap. Subtract the window increments with and without
// the tap, using the same evaluation for both.
var WindowLeafEvaluationTap = windowLeafEvaluationTapThm{family.Add(registry.ProofEntry{
	Name: "WindowLeafEvaluationTap",
	Key:  "prop_eadd88c8cf0cbd8d",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀T L:window_test. " +
			"∀m:num. " +
			"∀P:(D → num → cone_probe(A)). " +
			"∀f:(D → num → (num → num) → num). " +
			"∀n:num. " +
			"∀r:((num → num) → num). " +
			"∀h:real.",
		Hypotheses: []string{
			"ultra_on(U)",
			"«functionals» ∈ U",
			"probe_limit_context(U, K, ν, «leaf»)",
			"probe_limit_context(U, K, ν, «window»)",
			"0 < m",
			"m ≤ T.legs",
			"m ≤ T.arity",
			"L.arity = m",
			"L.alphabet = T.alphabet",
			"L.sector = T.sector",
			"L.legs = m",
			"L.tapped = «read»",
			"L.site = λj:num. depth_site(&0)",
			"∀l:num. l < m ⇒ T.tapped(l) = «read»(l) ∧ T.site(l) = depth_site(&0)",
			"probe_limit_evaluation(U, K, ν, p, «leaf», P, f, n)",
		},
		Conclusion: "ultra_equal(U, «cost»(«result», «adjoin»(T)), «cost»(«extended», «window»))",
		Abbrev: Abbrev{
			{Name: "functionals", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))}"},
			{Name: "read", Text: "λl:num. λx:(num → num). x(l)"},
			{Name: "leaf", Text: "λi:D. window_test_body(K(i), L)"},
			{Name: "window", Text: "λi:D. window_test_body(K(i), T)"},
			{Name: "tapped", Text: "window_test_taps(T, 1, λj:num. r, λj:num. h)"},
			{Name: "extended", Text: "λi:D. window_test_body(K(i), «tapped»)"},
			{Name: "chain", Text: "λi:D. probe_chain(K(i), «leaf»(i), P(i), f(i), n)"},
			{Name: "adjoin", Text: "λS:window_test. λi:D. cone_adjoin(K(i), «chain»(i), S, m, «read»)"},
			{Name: "output", Text: "λi:D. λx:(num → num). " +
				"    r(λj:num. COND(j < m, x(j), x(«chain»(i).arity + j - m)))"},
			{Name: "result", Text: "λi:D. cone_tap(K(i), «adjoin»(T, i), «output»(i), depth_site(h))"},
			{Name: "value", Text: "λC:(D → cone_context(A)). λi:D. cone_value(K(i), p(i), C(i))"},
			{Name: "cost", Text: "λC E:(D → cone_context(A)). λi:D. «value»(C, i) - «value»(E, i)"},
			{Name: "windows", Text: "{i:D | cone_context_on(K(i), ν(i), «window»(i))}"},
			{Name: "valuations", Text: "{i:D | ultrametric_log_abs(K(i), ν(i))}"},
			{Name: "identity", Text: "λi:D. λj:num. j"},
			{Name: "extensions", Text: "{i:D | " +
				"    cone_extension(K(i), ν(i), «leaf»(i), «chain»(i), «identity»(i))}"},
			{Name: "agreement", Text: "{i:D | «value»(«result», i) = «value»(«adjoin»(«tapped»), i)}"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			subtract := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). ∀output joined augmented chain raised frame leaf:(D → real).",
				Hypotheses: []string{
					"ultra_on(U)",
					"ultra_equal(U, λi:D. joined(i) - chain(i), λi:D. frame(i) - leaf(i))",
					"ultra_equal(U, λi:D. augmented(i) - chain(i), λi:D. raised(i) - leaf(i))",
					"{i:D | output(i) = augmented(i)} ∈ U",
				},
				Conclusion: "ultra_equal(U, λi:D. output(i) - joined(i), λi:D. raised(i) - frame(i))",
			},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					output, joined, augmented, chain, raised, frame, leaf *Arrow[D, Real],
					ultra, original, tapped, agree Fact,
				) {
					laws := a.Conjuncts(
						a.Unfolded(ultra, ultrafilter.UltraOnDef),
						"The empty set is not large",
						"Large sets are closed under intersection",
						"Supersets of large sets are large",
						"The filter decides every set")
					a.Do(Simp(Fwd(probe_limit.UltraEqualDef)))
					a.FixAs[Real]("e")
					positive := a.Have(
						"Half the tolerance is positive",
						"&0 < e / &2",
						ByArith(a.Assume()))
					estimate := a.Have(
						"Where X and Z agree the two errors control the difference",
						Statement{
							Binders: "∀i:D.",
							Hypotheses: []string{
								"output(i) = augmented(i)",
								"|joined(i) - chain(i) - (frame(i) - leaf(i))| < e / &2",
								"|augmented(i) - chain(i) - (raised(i) - leaf(i))| < e / &2",
							},
							Conclusion: "|output(i) - joined(i) - (raised(i) - frame(i))| < e",
						},
						Derive(func(b *Argument) {
							b.FixAs[D]("i")
							b.Show(
								"Cancel the chain and leaf values and add the two error bounds",
								ByArith(b.Assume()))
						}))
					inside := a.Have(
						"The estimate applies on the intersection of the three sets",
						"{i:D | output(i) = augmented(i)} ∩ "+
							"{i:D | |joined(i) - chain(i) - (frame(i) - leaf(i))| < e / &2} ∩ "+
							"{i:D | |augmented(i) - chain(i) - (raised(i) - leaf(i))| < e / &2} ⊆ "+
							"{i:D | |output(i) - joined(i) - (raised(i) - frame(i))| < e}",
						BySets(estimate))
					half := a.TermAs[Real]("e / &2")
					before := a.Unfolded(original, probe_limit.UltraEqualDef)
					after := a.Unfolded(tapped, probe_limit.UltraEqualDef)
					a.Show(
						"Both half-tolerance bounds hold together on a large set of agreement",
						By(laws[2], laws[1], agree, positive, before.At(half), after.At(half), inside))
				})
			return ctx.Theorem(headline, func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				K *Arrow[D, FieldOps[A]],
				ν *Arrow2[D, A, Real],
				p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
				T, L *Expr[WindowTest],
				m *Expr[Nat],
				P *Arrow2[D, Nat, ConeProbe[A]],
				f *Expr[Fun3[D, Nat, Fun[Nat, Nat], Nat]],
				n *Expr[Nat],
				r *Arrow[Fun[Nat, Nat], Nat],
				h *Expr[Real],
				ultra, functionals, leafContexts, windowContexts Fact,
				positive, enoughLegs, enoughInputs Fact,
				arity, alphabet, sector, legs, taps, sites, prefix, evaluation Fact,
			) {
				laws := a.Conjuncts(
					a.Unfolded(ultra, ultrafilter.UltraOnDef),
					"The empty set is not large",
					"Large sets are closed under intersection",
					"Supersets of large sets are large",
					"The filter decides every set")
				upward, meet := laws[2], laws[1]
				common := GroupPremises(
					ultra, functionals, leafContexts, positive, arity, legs, taps, sites, evaluation)
				original := a.Have(
					"Adjoining the original window costs its value above the leaf",
					"ultra_equal(U, «cost»(«adjoin»(T), «chain»), «cost»(«window», «leaf»))",
					By(
						common,
						windowContexts,
						enoughLegs,
						enoughInputs,
						alphabet,
						sector,
						prefix,
						WindowLeafEvaluationValue.At(U, K, ν, p, T, L, m, P, f, n)))
				windows := a.Unfolded(windowContexts, probe_limit.ProbeLimitContextDef)
				valid := a.Have(
					"Appending the output tap gives a valid context at each admissible index",
					Statement{
						Binders: "∀i:D.",
						Hypotheses: []string{
							"tensor_functional(K(i), ν(i), p(i))",
							"cone_context_on(K(i), ν(i), «window»(i))",
						},
						Conclusion: "cone_context_on(K(i), ν(i), «extended»(i))",
					},
					Derive(func(b *Argument) {
						i := b.FixAs[D]("i")
						data := b.Conjuncts(
							b.Assume(),
							"The tensor functional",
							"The original window context")
						scalar := ultrametric_log_abs.LogAbsField.Read(
							tensor_functional.TensorFunctionalValuation.Read(data[0]))
						b.Show(
							"The body gains a single leg at a point of the plane",
							By(
								scalar,
								field.RingOn.Read(scalar),
								data[1],
								plane_sector.DepthSiteInPlane,
								WindowTestTapBody.At(K.Apply(i), T, r, h),
								cone_tap.ConeTapStructure.At(
									K.Apply(i),
									b.TermAs[Fun[A, Real]]("ν(i)"),
									b.TermAs[ConeContext[A]]("«window»(i)"),
									r,
									b.TermAs[Fun[Nat, Real]]("depth_site(h)"))))
					}))
				domain := a.Have(
					"The domain of the new contexts contains the common domain",
					"«functionals» ∩ «windows» ⊆ {i:D | cone_context_on(K(i), ν(i), «extended»(i))}",
					BySets(valid))
				extended := a.Have(
					"The tapped window therefore gives a limit context",
					"probe_limit_context(U, K, ν, «extended»)",
					Simp(Fwd(probe_limit.ProbeLimitContextDef)),
					By(upward, meet, functionals, windows, domain))
				shape := a.Have(
					"The tapped window keeps the linked inputs, alphabet and sector",
					"m ≤ «tapped».legs ∧ "+
						"m ≤ «tapped».arity ∧ "+
						"L.alphabet = «tapped».alphabet ∧ "+
						"L.sector = «tapped».sector",
					Simp(Fwd(WindowTestTapsDef)),
					ByArith(enoughLegs, enoughInputs, alphabet, sector))
				initial := a.Have(
					"The first m legs still read the input letters at depth zero",
					"∀l:num. l < m ⇒ «tapped».tapped(l) = «read»(l) ∧ «tapped».site(l) = depth_site(&0)",
					Simp(Fwd(WindowTestTapsDef)),
					Derive(func(b *Argument) {
						l := b.FixAs[Nat]("l")
						b.Show(
							"Each of these legs precedes the appended one",
							ByArith(b.Assume(), enoughLegs, prefix.At(l)))
					}))
				tapped := a.Have(
					"The same evaluation transports the increment of the tapped window",
					"ultra_equal(U, «cost»(«adjoin»(«tapped»), «chain»), «cost»(«extended», «leaf»))",
					By(
						common,
						extended,
						shape,
						initial,
						WindowLeafEvaluationValue.At(U, K, ν, p, a.TermAs[WindowTest]("«tapped»"), L, m, P, f, n)))

				valuationOn := a.Have(
					"Every tensor functional supplies an ultrametric valuation",
					"«functionals» ⊆ «valuations»",
					BySets(tensor_functional.TensorFunctionalValuation))
				valuations := a.Have(
					"These valuations are valid on a large set",
					"«valuations» ∈ U",
					By(upward, functionals, valuationOn))
				chain := a.Unfolded(evaluation, term_circuit.ProbeLimitEvaluationDef)
				extension := a.Have(
					"The probe chain extends the leaf without moving its inputs",
					"probe_limit_extension(U, K, ν, «leaf», «chain», «identity»)",
					By(
						ultra,
						valuations,
						leafContexts,
						chain,
						term_circuit.ProbeLimitChainExtension.At(
							U, K, ν, a.TermAs[Fun[D, ConeContext[A]]]("«leaf»"), P, f, n)))
				extensions := a.Unfolded(extension, probe_limit.ProbeLimitExtensionDef)
				swap := a.Have(
					"Tapping the output after adjoining the window gives the value of adjoining the tapped window",
					Statement{
						Binders: "∀i:D.",
						Hypotheses: []string{
							"ultrametric_log_abs(K(i), ν(i))",
							"cone_context_on(K(i), ν(i), «window»(i))",
							"cone_extension(K(i), ν(i), «leaf»(i), «chain»(i), «identity»(i))",
						},
						Conclusion: "«value»(«result», i) = «value»(«adjoin»(«tapped»), i)",
					},
					Derive(func(b *Argument) {
						i := b.FixAs[D]("i")
						data := b.Conjuncts(
							b.Assume(),
							"The valuation",
							"The window context",
							"The extension of the leaf")
						b.Show(
							"Read the output through the unchanged leaf inputs and the appended window inputs",
							By(
								ultrametric_log_abs.LogAbsField.Read(data[0]),
								data[1],
								enoughInputs,
								arity,
								alphabet,
								data[2],
								WindowLeafAdjoinTap.At(
									K.Apply(i),
									b.TermAs[Fun[A, Real]]("ν(i)"),
									b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
									T,
									L,
									m,
									b.TermAs[ConeContext[A]]("«chain»(i)"),
									r,
									h)))
					}))
				inside := a.Have(
					"The two values agree wherever all three conditions hold",
					"«valuations» ∩ «windows» ∩ «extensions» ⊆ «agreement»",
					BySets(swap))
				agreement := a.Have(
					"The two ways of adding the tap agree on a large set",
					"«agreement» ∈ U",
					By(upward, meet, valuations, windows, extensions, inside))
				a.Show(
					"Subtract the two increments to cancel both the probe chain and the leaf",
					By(
						ultra,
						original,
						tapped,
						agreement,
						At(subtract, U,
							a.TermAs[Fun[D, Real]]("«value»(«result»)"),
							a.TermAs[Fun[D, Real]]("«value»(«adjoin»(T))"),
							a.TermAs[Fun[D, Real]]("«value»(«adjoin»(«tapped»))"),
							a.TermAs[Fun[D, Real]]("«value»(«chain»)"),
							a.TermAs[Fun[D, Real]]("«value»(«extended»)"),
							a.TermAs[Fun[D, Real]]("«value»(«window»)"),
							a.TermAs[Fun[D, Real]]("«value»(«leaf»)"))))
			})
		}),
})}
