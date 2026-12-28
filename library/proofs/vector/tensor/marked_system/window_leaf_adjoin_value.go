package marked_system

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap_bound"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowLeafAdjoinValue places the m coordinate readings at depth h either
// before or after the frame without changing the cone value. The prefix and
// the full assignment supply the same two words in the two orders.
var WindowLeafAdjoinValue = windowLeafAdjoinValueThm{family.Add(registry.ProofEntry{
	Name: "WindowLeafAdjoinValue",
	Key:  "prop_4d582c8e6ec3ac36",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀T P:window_test. " +
			"∀m:num. " +
			"∀h:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, window_test_body(K, T))",
			"cone_context_on(K, ν, window_test_body(K, P))",
			"m ≤ T.arity",
			"P.arity = m",
			"P.alphabet = T.alphabet",
			"P.sector = T.sector",
			"P.legs = m",
			"P.tapped = «read»",
			"P.site = λj:num. depth_site(h)",
			"cone_context_on(K, ν, «after»)",
		},
		Conclusion: "cone_value(K, p, «before») = cone_value(K, p, «after»)",
		Abbrev: Abbrev{
			{Name: "read", Text: "λl:num. λx:(num → num). x(l)"},
			{Name: "raised", Text: "window_test_taps(T, m, «read», λj:num. h)"},
			{Name: "before", Text: "cone_adjoin(K, window_test_body(K, P), T, m, «read»)"},
			{Name: "after", Text: "window_test_body(K, «raised»)"},
			{Name: "prefix", Text: "λx:(num → num). λi:num. COND(i < m, x(i), 0)"},
			{Name: "assign", Text: "λW:window_test. " +
				"    indexed_functions({i:num | i < W.arity}, λi:num. 0, W.alphabet)"},
			{Name: "labels", Text: "λW:window_test. λj:num. " +
				"    COND(j < W.legs, {number_label(W.tapped(j, y)) | y | y ∈ «assign»(W)}, {λk:num. 0})"},
			{Name: "word", Text: "λW:window_test. λx:(num → num). λj:num. " +
				"    COND(j < W.legs, number_label(W.tapped(j, x)), λk:num. 0)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		labelSets := ctx.Lemma(Statement{
			Binders: "∀T P:window_test. ∀m:num. ∀h:real.",
			Hypotheses: []string{
				"m ≤ T.arity",
				"∀i:num. i < T.arity ⇒ T.alphabet(i) ≠ ∅",
				"P.arity = m",
				"P.alphabet = T.alphabet",
				"P.legs = m",
				"P.tapped = «read»",
			},
			Conclusion: "«labels»(«raised») = " +
				"λj:num. COND(j < T.legs, «labels»(T, j), «labels»(P, j - T.legs))",
		}, func(
			a *Argument,
			T, P *Expr[WindowTest],
			m *Expr[Nat],
			h *Expr[Real],
			fits, nonempty, pArity, pAlphabet, pLegs, pTaps Fact,
		) {
			a.Show(
				"Compare the ranges at each leg",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.Fix()
					b.Do(Simp(Fwd(WindowTestTapsDef), Fwd(pTaps), Fwd(pLegs)))
					active := b.Have(
						"Split the active legs at the end of T",
						"j < T.legs + m ⇔ j < T.legs ∨ j - T.legs < m",
						ByArith())
					past := b.Unless(
						b.TermAs[Bool]("j < T.legs"),
						"Each original leg keeps its label set",
						Given(func(c *Argument, old Fact) { c.Do(By(old, active)) }))
					coordinate := b.Assuming(
						b.TermAs[Bool]("j - T.legs < m"),
						"Past both blocks the only label is the padding",
						Given(func(c *Argument, outside Fact) { c.Do(By(past, outside, active)) }))
					prefixNonempty := b.Have(
						"Every prefix alphabet is nonempty",
						"∀i:num. i < P.arity ⇒ P.alphabet(i) ≠ ∅",
						ByArith(nonempty, fits, pAlphabet, pArity))
					shared := b.Have(
						"Both assignments include the selected coordinate",
						"j - T.legs < P.arity ∧ j - T.legs < T.arity",
						ByArith(coordinate, fits, pArity))
					i := b.TermAs[Nat]("j - T.legs")
					b.Show(
						"Both ranges consist of the number labels of the same alphabet",
						By(
							prefixNonempty,
							nonempty,
							past,
							coordinate,
							active,
							pAlphabet,
							shared,
							WindowLeafLabels.At(P, i),
							WindowLeafLabels.At(T, i)))
				}))
		})
		letters := ctx.Lemma(Statement{
			Binders:    "∀T P:window_test. ∀m:num. ∀h:real. ∀x:(num → num).",
			Hypotheses: []string{"P.legs = m", "P.tapped = «read»"},
			Conclusion: "«word»(«raised», x) = " +
				"λj:num. COND(j < T.legs, «word»(T, x, j), «word»(P, «prefix»(x), j - T.legs))",
		}, func(
			a *Argument,
			T, P *Expr[WindowTest],
			m *Expr[Nat],
			h *Expr[Real],
			x *Arrow[Nat, Nat],
			pLegs, pTaps Fact,
		) {
			a.Show(
				"Append the prefix readings to the word of T",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.Fix()
					active := b.Have(
						"Split the active legs at the end of T",
						"j < T.legs + m ⇔ j < T.legs ∨ j - T.legs < m",
						ByArith())
					b.Show(
						"Each appended leg reads the corresponding coordinate of x",
						Simp(Fwd(WindowTestTapsDef), Fwd(pTaps), Fwd(pLegs)),
						By(Normalized, active))
				}))
		})
		return ctx.Theorem(headline, func(
			a *Argument, K *Expr[FieldOps[A]], ν *Arrow[A, Real], p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			T, P *Expr[WindowTest], m *Expr[Nat], h *Expr[Real],
			functional tensor_functional.TensorFunctionalFact[on.K],
			frame, leaf cone_context.ConeContextFact[on.K],
			fits, pArity, pAlphabet, pSector, pLegs, pTaps, pSite Fact,
			raised cone_context.ConeContextFact[on.K],
		) {
			valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
			ring := field.RingOn.Read(ultrametric_log_abs.LogAbsField.Read(valuation))
			prefixTest := a.TermAs[ConeContext[A]]("window_test_body(K, P)")
			frameTest := a.TermAs[ConeContext[A]]("window_test_body(K, T)")
			read := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«read»")
			values := a.Have(
				"The prefix readings are letters of the frame",
				Statement{
					Binders:    "∀i:num. ∀x:(num → num).",
					Hypotheses: []string{"i < m", "x ∈ cone_assignments(window_test_body(K, P))"},
					Conclusion: "x(i) ∈ T.alphabet(i)",
				},
				Simp(
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(window_product_formula.WindowTestBodyDef),
					Fwd(pArity),
					Fwd(pAlphabet),
					Fwd(indexed_functions.IndexedFunctionsDef)),
				BySets())
			extension := a.Have(
				"Adjoining the other variables extends the prefix context",
				"cone_extension(K, ν, window_test_body(K, P), «before», λi:num. i)",
				By(valuation, leaf, frame, fits, values, ConeAdjoinExtension.At(K, ν, prefixTest, T, m, read)))
			count := a.Have(
				"The two parts account for all variables of T",
				"m + (T.arity - m) = T.arity",
				ByArith(fits))
			index := a.Have(
				"Outside the prefix, subtracting m and adding it back preserves the index",
				"∀i:num. i < m ∨ i - m + m = i",
				ByArith())
			alphabet := a.Have(
				"Splitting the alphabet at m and shifting the suffix back preserves it, tail included",
				"(λi:num. COND(i < m, T.alphabet(i), T.alphabet(i - m + m))) = T.alphabet",
				Funext(),
				By(Normalized, index))
			sector := a.Have(
				"Splitting the sector function at m and shifting the suffix back preserves it, tail included",
				"(λi:num. COND(i < m, T.sector(i), T.sector(i - m + m))) = T.sector",
				Funext(),
				By(Normalized, index))
			positions := a.Have(
				"Exchanging the leg blocks preserves the variables and carries each site with its leg",
				"«after».arity = «before».arity ∧ "+
					"(∀i:num. "+
					"    i < «before».arity ⇒ "+
					"    «after».alphabet(i) = «before».alphabet(i) ∧ «after».sector(i) = «before».sector(i)) ∧ "+
					"«before».legs = window_test_body(K, P).legs + window_test_body(K, T).legs ∧ "+
					"«after».legs = window_test_body(K, T).legs + window_test_body(K, P).legs ∧ "+
					"(∀j:num. "+
					"    «before».site(j) = "+
					"    COND(j < window_test_body(K, P).legs, "+
					"        window_test_body(K, P).site(j), "+
					"        window_test_body(K, T).site(j - window_test_body(K, P).legs))) ∧ "+
					"(∀j:num. "+
					"    «after».site(j) = "+
					"    COND(j < window_test_body(K, T).legs, "+
					"        window_test_body(K, T).site(j), "+
					"        window_test_body(K, P).site(j - window_test_body(K, T).legs)))",
				Simp(
					Fwd(ConeAdjoinDef),
					Fwd(window_product_formula.WindowTestBodyDef),
					Fwd(WindowTestTapsDef),
					Fwd(pArity),
					Fwd(pAlphabet),
					Fwd(pSector),
					Fwd(pLegs),
					Fwd(pSite)),
				By(Normalized, count, alphabet, sector))
			arity := a.Have(
				"The prefix context has exactly m variables",
				"window_test_body(K, P).arity = m",
				Simp(Fwd(window_product_formula.WindowTestBodyDef)),
				By(pArity))
			recover := a.Have(
				"Filling the prefix and reading the remaining variables recovers x",
				"∀x:(num → num). (λi:num. COND(i < m, «prefix»(x, i), x(m + i - m))) = x",
				ByArith())
			parts := a.Conjuncts(
				GroupPremises(fits, values, ConeAdjoinAssignments.At(K, prefixTest, T, m, read)),
				"The prefix and the filled frame are admissible",
				"The two parts determine the assignment")
			admissible := a.Simplified(
				parts[0],
				Fwd(cone_context.ConeAssignmentPullDef),
				Fwd(arity),
				Fwd(recover))
			first := a.Have(
				"The adjoined body puts the prefix first",
				"∀x:(num → num). "+
					"    «before».body(x) = "+
					"    site_juxtapose(field_ring(K), "+
					"        window_test_body(K, P).legs, "+
					"        window_test_body(K, P).body(«prefix»(x)), "+
					"        window_test_body(K, T).body(x))",
				Simp(Fwd(ConeAdjoinDef), Fwd(arity), Fwd(recover)),
				Basic())
			nonempty := a.Have(
				"Every active variable has an available letter",
				"∀i:num. i < T.arity ⇒ T.alphabet(i) ≠ ∅",
				By(cone_context.ConeAlphabets.Read(frame)))
			last := a.Have(
				"The tapped body puts the prefix last",
				"∀x:(num → num). "+
					"    «after».body(x) = "+
					"    site_juxtapose(field_ring(K), "+
					"        window_test_body(K, T).legs, "+
					"        window_test_body(K, T).body(x), "+
					"        window_test_body(K, P).body(«prefix»(x)))",
				Simp(Fwd(window_product_formula.WindowTestBodyDef)),
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					padded := b.Have(
						"The frame word vanishes past its last leg",
						"∀j:num. T.legs ≤ j ⇒ «word»(T, x, j) = λk:num. 0",
						ByArith())
					b.Show(
						"Concatenate the ranges and the chosen letters at the same leg",
						By(
							ring,
							padded,
							fits,
							nonempty,
							pArity,
							pAlphabet,
							pLegs,
							pTaps,
							At(labelSets, T, P, m, h),
							At(letters, T, P, m, h, x),
							tensor_family.SiteJuxtaposeWords.At(
								b.TermAs[RingOps[A]]("field_ring(K)"), b.TermAs[Nat]("T.legs"),
								b.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("«labels»(T)"),
								b.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("«labels»(P)"),
								b.TermAs[Op[Nat]]("«word»(T, x)"),
								b.TermAs[Op[Nat]]("«word»(P, «prefix»(x))"))))
				}))
			a.Show(
				"Exchange the prefix and frame blocks at their original sites",
				By(
					functional,
					cone_context.ConeExtensionContext.Read(extension),
					raised,
					leaf,
					frame,
					positions,
					admissible,
					first,
					last,
					cone_restriction.ConeSwapValue.At(K, ν, p,
						a.TermAs[ConeContext[A]]("«before»"), a.TermAs[ConeContext[A]]("«after»"),
						prefixTest, frameTest, a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«prefix»"),
						a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("λx:(num → num). x"))))
		})
	}),
})}

// WindowLeafAdjoinTap moves a tap from an adjoined window to the window before
// adjoining it, preserving the cone value. The first m coordinates come from
// the leaf. Every window assignment restricts to that leaf and lifts to E.
var WindowLeafAdjoinTap = windowLeafAdjoinTapThm{family.Add(registry.ProofEntry{
	Name: "WindowLeafAdjoinTap",
	Key:  "prop_7add275cc893b89a",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀T L:window_test. " +
			"∀m:num. " +
			"∀E:cone_context(A). " +
			"∀r:((num → num) → num). " +
			"∀h:real.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, window_test_body(K, T))",
			"m ≤ T.arity",
			"L.arity = m",
			"L.alphabet = T.alphabet",
			"cone_extension(K, ν, window_test_body(K, L), E, λj:num. j)",
		},
		Conclusion: "cone_value(K, " +
			"    p, " +
			"    cone_tap(K, " +
			"        cone_adjoin(K, E, T, m, «ports»), " +
			"        λx:(num → num). r(«window»(x)), " +
			"        depth_site(h))) = " +
			"cone_value(K, p, cone_adjoin(K, E, «tapped», m, «ports»))",
		Abbrev: Abbrev{
			{Name: "ports", Text: "λl:num. λx:(num → num). x(l)"},
			{Name: "old", Text: "λx:(num → num). cone_assignment_pull(E.arity, λj:num. j, x)"},
			{Name: "copy", Text: "λj:num. E.arity + j - m"},
			{Name: "window", Text: "λx:(num → num). λj:num. COND(j < m, x(j), x(«copy»(j)))"},
			{Name: "pulled", Text: "λx:(num → num). λj:num. COND(j < m, «old»(x, j), x(«copy»(j)))"},
			{Name: "prefix", Text: "λy:(num → num). λi:num. COND(i < m, y(i), 0)"},
			{Name: "tapped", Text: "window_test_taps(T, 1, λj:num. r, λj:num. h)"},
		},
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			T, L *Expr[WindowTest],
			m *Expr[Nat],
			E *Expr[ConeContext[A]],
			r *Arrow[Fun[Nat, Nat], Nat],
			h *Expr[Real],
			scalar field.FieldFact[on.K],
			window cone_context.ConeContextFact[on.K],
			fits, arity, alphabet Fact,
			extension cone_context.ConeExtensionDefFact[on.K],
		) {
			leaf := a.TermAs[ConeContext[A]]("window_test_body(K, L)")
			prefix := a.Conjuncts(
				GroupPremises(extension, cone_context.ConeExtensionPrefix.At(K, ν, leaf, E)),
				"The leaf fits inside E",
				"Restriction to E preserves the leaf coordinates",
				"Every leaf assignment lifts to E")
			valid := a.Have(
				"The first m coordinates of an assignment of E belong to the window alphabets",
				"∀i:num. ∀x:(num → num). i < m ∧ x ∈ cone_assignments(E) ⇒ x(i) ∈ T.alphabet(i)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("i")
					x := b.FixAs[Fun[Nat, Nat]]("x")
					given := b.Conjuncts(
						b.Assume(),
						"The index is in the leaf",
						"The assignment is valid on E")
					restricted := b.Simplified(
						GroupPremises(given[1], cone_context.ConeExtensionPull.Read(extension).At(x)),
						Fwd(cone_context.ConeAssignmentsDef),
						Fwd(window_product_formula.WindowTestBodyDef),
						Fwd(cone_context.ConeAssignmentPullDef),
						Fwd(indexed_functions.IndexedFunctionsDef))
					b.Show(
						"Restriction keeps this coordinate and the alphabets agree",
						By(given[0], alphabet, arity, restricted))
				}))
			covers := a.Have(
				"All m coordinates of a window assignment can be realized together in E",
				Statement{
					Binders:    "∀y:(num → num).",
					Hypotheses: []string{"y ∈ cone_assignments(window_test_body(K, T))"},
					Conclusion: "∃x:(num → num). x ∈ cone_assignments(E) ∧ (∀i:num. i < m ⇒ x(i) = y(i))",
				},
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Nat]]("y")
					assigned := b.Simplified(
						b.Assume(),
						Fwd(cone_context.ConeAssignmentsDef),
						Fwd(window_product_formula.WindowTestBodyDef),
						Fwd(indexed_functions.IndexedFunctionsDef))
					onLeaf := b.Have(
						"Keeping the first m coordinates and setting the rest to zero gives a leaf assignment",
						"«prefix»(y) ∈ cone_assignments(window_test_body(K, L))",
						Simp(
							Fwd(cone_context.ConeAssignmentsDef),
							Fwd(window_product_formula.WindowTestBodyDef),
							Fwd(indexed_functions.IndexedFunctionsDef)),
						ByArith(fits, alphabet, arity, assigned))
					x, lift := b.UnpackAs[Fun[Nat, Nat]](
						GroupPremises(onLeaf, prefix[2].At(b.TermAs[Fun[Nat, Nat]]("«prefix»(y)"))))
					b.Take(x)
					b.Show(
						"The lift agrees with the window throughout the leaf",
						By(Normalized, arity, b.Simplified(lift, Fwd(cone_context.ConeAssignmentPullDef))))
				}))
			frame := a.Have(
				"Restricting to E before reading the first m coordinates leaves the window unchanged",
				"«window» = «pulled»",
				Funext(),
				Simp(Fwd(cone_context.ConeAssignmentPullDef)),
				ByArith(prefix[0], arity))
			ports := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«ports»")
			a.Show(
				"Move the tap across the adjoining along these coordinate projections",
				frame.Rw(),
				By(
					cone_context.ConeExtensionContext.Read(extension),
					covers,
					valid,
					fits,
					window,
					scalar,
					ConeAdjoinTapValue.At(K, ν, p, E, T, m, ports, r, h)))
		}),
})}

// WindowLeafAdjoinZero preserves the cone value when the prefix reads
// coordinates already tapped at depth zero by the first legs of the frame.
// Move the prefix to the end and copy those readings one at a time.
var WindowLeafAdjoinZero = windowLeafAdjoinZeroThm{family.Add(registry.ProofEntry{
	Name: "WindowLeafAdjoinZero",
	Key:  "prop_7e91ac3ca5e3a0a8",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀T P:window_test. " +
			"∀m:num.",
		Hypotheses: []string{
			"m ≤ T.legs",
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, window_test_body(K, T))",
			"cone_context_on(K, ν, window_test_body(K, P))",
			"m ≤ T.arity",
			"P.arity = m",
			"P.alphabet = T.alphabet",
			"P.sector = T.sector",
			"P.legs = m",
			"P.tapped = «read»",
			"P.site = λj:num. depth_site(&0)",
			"0 < m",
			"∀l:num. l < m ⇒ T.tapped(l) = «read»(l) ∧ T.site(l) = depth_site(&0)",
		},
		Conclusion: "cone_value(K, p, cone_adjoin(K, window_test_body(K, P), T, m, «read»)) = " +
			"cone_value(K, p, window_test_body(K, T))",
		Abbrev: Abbrev{
			{Name: "read", Text: "λl:num. λx:(num → num). x(l)"},
			{Name: "copies", Text: "λk:num. window_test_taps(T, k, «read», λj:num. &0)"},
			{Name: "D", Text: "λk:num. window_test_body(K, COND(k = 0, T, «copies»(k)))"},
			{Name: "ready", Text: "λC:cone_context(A). ∀i:num. " +
				"    i < m ⇒ " +
				"    fst(T.sector(i)) < snd(T.sector(i)) ∧ " +
				"    cone_type(C, T.sector(i), «read»(i)) ∧ " +
				"    cone_explicit_tap(K, C, «read»(i), depth_site(&0))"},
			{Name: "prefix", Text: "λk:num. " +
				"    «ready»(«D»(k)) ∧ " +
				"    cone_context_on(K, ν, «D»(k)) ∧ " +
				"    cone_value(K, p, «D»(k)) = cone_value(K, p, window_test_body(K, T))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			copyReadings := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀p:(site_tensor(A, num → real) → real). " +
					"∀T:window_test. " +
					"∀m:num.",
				Hypotheses: []string{
					"tensor_functional(K, ν, p)",
					"cone_context_on(K, ν, window_test_body(K, T))",
					"«ready»(window_test_body(K, T))",
					"0 < m",
				},
				Conclusion: "cone_context_on(K, ν, window_test_body(K, «copies»(m))) ∧ " +
					"cone_value(K, p, window_test_body(K, «copies»(m))) = cone_value(K, p, window_test_body(K, T))",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					T *Expr[WindowTest],
					m *Expr[Nat],

					functional tensor_functional.TensorFunctionalFact[on.K],
					frame cone_context.ConeContextFact[on.K],
					readings, positive Fact,
				) {
					scalar := ultrametric_log_abs.LogAbsField.Read(
						tensor_functional.TensorFunctionalValuation.Read(functional))
					zero := a.TermAs[Real]("&0")
					site := a.TermAs[Fun[Nat, Real]]("depth_site(&0)")
					inPlane := plane_sector.DepthSiteInPlane.At(zero)
					read := a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«read»")
					stationary := a.Have(
						"Copying at the same site gives zero displacement in every rear cone",
						"∀I:prod(real, real). (λj:num. depth_site(&0, j) - depth_site(&0, j)) ∈ sector_rear_cone(I)",
						Simp(
							Fwd(plane_sector.SectorRearConeDef),
							Fwd(finite_polyhedra.PlaneDotCoordinates),
							Fwd(euclidean.VecPlaneDef),
							Fwd(vec_space.VecDef)),
						ByArith())
					prefixes := a.Have(
						"Each prefix keeps all original readings available and preserves the value",
						"∀k:num. k ≤ m ⇒ «prefix»(k)",
						Derive(func(b *Argument) {
							b.Induct("k")
							b.Base(
								"The empty prefix uses the original frame",
								By(readings, frame))
							b.Step(
								"Copy coordinate k at its original site",
								func(c *Argument, previous Fact) {
									k := c.TermAs[Nat]("k")
									within := c.Assume()
									prefix := c.Have(
										"The preceding k copies preserve the readings and the value",
										"«prefix»(k)",
										ByArith(within, previous))
									parts := c.Conjuncts(
										prefix,
										"The original readings remain explicit",
										"The prefix is a context",
										"The prefix has the value of the frame")
									available, context, value := parts[0], parts[1], parts[2]
									appendTap := c.Have(
										"The next body adds one coordinate reading at depth zero",
										"«D»(suc(k)) = cone_tap(K, «D»(k), «read»(k), depth_site(&0))",
										ByArith(field.RingOn.Read(scalar), WindowTestTapsStep.At(K, T, read, zero, k)))
									U, _ := c.LetAs[ConeContext[A]]("U", "«D»(k)")
									next := c.TermAs[Fun[Fun[Nat, Nat], Nat]]("«read»(k)")
									sector := c.TermAs[Prod[Real, Real]]("T.sector(k)")
									c.Show(
										"Append the copy without changing the value",
										appendTap.Rw(),
										SplitConjAll(
											Case(
												"The assignments and sectors stay fixed and each old tap survives",
												Derive(func(d *Argument) {
													i := d.FixAs[Nat]("i")
													active := d.Assume()
													reading := d.TermAs[Fun[Fun[Nat, Nat], Nat]]("«read»(i)")
													d.Show(
														"Keep the type and the explicit tap of coordinate i",
														Simp(Fwd(cone_context.ConeTypeDef), Fwd(cone_tap.ConeTapFields)),
														By(
															active,
															available.At(i),
															context,
															scalar,
															inPlane,
															cone_tap.ConeTapKeepsExplicitTap.At(K, ν, U, reading, next, site, site),
															cone_context.ConeTypeDef.At(U, d.TermAs[Prod[Real, Real]]("T.sector(i)"), reading)))
												})),
											Case(
												"A tap at the origin gives another context",
												By(context, scalar, inPlane, cone_tap.ConeTapStructure.At(K, ν, U, next, site))),
											Case(
												"The explicit tap at the same site makes the copy free",
												ByArith(
													functional,
													context,
													within,
													available.At(k),
													stationary.At(sector),
													value,
													cone_tap_bound.ConeTapCopyFree.At(K, ν, p, U, sector, next, site, site)))))
								})
						}))
					a.Show(
						"The nonempty full prefix is the test with all m copies appended",
						ByArith(positive, prefixes.At(m)))
				})
			return ctx.Theorem(headline, func(
				a *Argument,
				K *Expr[FieldOps[A]],
				ν *Arrow[A, Real],
				p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
				T, P *Expr[WindowTest],
				m *Expr[Nat],
				legs Fact,
				functional tensor_functional.TensorFunctionalFact[on.K],
				frame, leaf cone_context.ConeContextFact[on.K],
				arity, pArity, pAlphabet, pSector, pLegs, pTaps, pSite, positive, leaves Fact,
			) {
				readings := a.Have(
					"Each coordinate in the prefix has its own sector and a tap at depth zero",
					"«ready»(window_test_body(K, T))",
					Derive(func(b *Argument) {
						i := b.FixAs[Nat]("i")
						active := b.Assume()
						indices := b.Have(
							"The index selects both a variable and a leg",
							"i < T.arity ∧ i < T.legs",
							ByArith(active, arity, legs))
						b.Show(
							"Use the variable for the type and the matching leg for the tap",
							By(
								indices,
								active,
								leaves.At(i),
								cone_context.ConeAlphabets.Read(frame).At(i),
								WindowTestVariable.At(K, T, i),
								WindowTestLegExplicit.At(K, T, i)))
					}))
				a.Show(
					"Exchange the prefix with the frame and apply the value identity for the copies",
					By(
						functional,
						frame,
						leaf,
						arity,
						pArity,
						pAlphabet,
						pSector,
						pLegs,
						pTaps,
						pSite,
						readings,
						positive,
						At(copyReadings, K, ν, p, T, m),
						WindowLeafAdjoinValue.At(K, ν, p, T, P, m, a.TermAs[Real]("&0"))))
			})
		}),
})}
