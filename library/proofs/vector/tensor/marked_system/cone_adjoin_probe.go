package marked_system

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_reindex"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_restriction"

	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeAdjoinProbeRotation — interchanging a probe attachment and a window
// adjunction gives a triangular change of variables. Both read their ports
// from C, so only the two blocks of fresh variables change places.
var ConeAdjoinProbeRotation = coneAdjoinProbeRotationThm{family.Add(registry.ProofEntry{
	Name: "ConeAdjoinProbeRotation",
	Key:  "prop_10ce003d576c0b65",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀T:window_test. " +
			"∀m:num. " +
			"∀g:(num → (num → num) → num). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num).",
		Conclusion: "∃σ:((num → num) → num → num). " +
			"    cone_triangular(«probe then window», «window then probe», σ) ∧ " +
			"    (∀x:(num → num). " +
			"        (∀i:num. i < C.arity ⇒ σ(x, i) = x(i)) ∧ " +
			"        (∀i:num. " +
			"            i < F.context.arity - 1 ⇒ σ(x, C.arity + i) = x(C.arity + (T.arity - m) + i)) ∧ " +
			"        (∀i:num. i < T.arity - m ⇒ σ(x, C.arity + (F.context.arity - 1) + i) = x(C.arity + i)))",
		Abbrev: Abbrev{
			{Name: "old", Text: "λx:(num → num). cone_assignment_pull(C.arity, λj:num. j, x)"},
			{Name: "probe", Text: "probe_attach(K, C, F, f)"},
			{Name: "window", Text: "cone_adjoin(K, C, T, m, g)"},
			{Name: "probe then window", Text: "cone_adjoin(K, " +
				"    «probe», " +
				"    T, " +
				"    m, " +
				"    λl:num. λx:(num → num). g(l, «old»(x)))"},
			{Name: "window then probe", Text: "probe_attach(K, «window», F, λx:(num → num). f(«old»(x)))"},
			{Name: "match", Text: "λu v:num. " +
				"    «probe then window».alphabet(u) = «window then probe».alphabet(v) ∧ " +
				"    «probe then window».sector(u) = «window then probe».sector(v)"},
		},
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C *Expr[ConeContext[A]],
			T *Expr[WindowTest],
			m *Expr[Nat],
			g *Arrow2[Nat, Fun[Nat, Nat], Nat],
			F *Expr[cone_probe.ConeProbe[A]],
			f *Arrow[Fun[Nat, Nat], Nat],
		) {
			blocks := a.Have(
				"the original variables, the seeds and the free window variables keep their alphabets and sectors",
				"«probe then window».arity = C.arity + (F.context.arity - 1) + (T.arity - m) ∧ "+
					"«window then probe».arity = C.arity + (T.arity - m) + (F.context.arity - 1) ∧ "+
					"(∀i:num. i < C.arity ⇒ «match»(i, i)) ∧ "+
					"(∀i:num. i < F.context.arity - 1 ⇒ «match»(C.arity + i, C.arity + (T.arity - m) + i)) ∧ "+
					"(∀i:num. i < T.arity - m ⇒ «match»(C.arity + (F.context.arity - 1) + i, C.arity + i))",
				ByArith(ConeAdjoinDef, cone_probe.ProbeAttachData))
			a.Show(
				"rotate the seeds past the free window variables while fixing the original variables",
				By(blocks, cone_reindex.ConeBlockRotation))
		}),
})}

// ConeAdjoinProbeInputs — exchanging the frame variables with the probe seeds
// preserves the old assignment and the inputs to both constructions. After
// the linked inputs, each block agrees through its last variable and both
// readings give zero beyond it.
var ConeAdjoinProbeInputs = coneAdjoinProbeInputsThm{family.Add(registry.ProofEntry{
	Name: "ConeAdjoinProbeInputs",
	Key:  "prop_e4fa25b2a829ec94",
	Build: family.Sections(Statement{
		Binders: "∀c n m b:num. ∀x y:(num → num). ∀f:((num → num) → num). ∀g:(num → (num → num) → num).",
		Hypotheses: []string{
			"∀i:num. ¬(i < c + m + n) ⇒ x(i) = 0",
			"∀i:num. ¬(i < c + n + m) ⇒ y(i) = 0",
			"∀i:num. i < c ⇒ y(i) = x(i)",
			"∀i:num. i < n ⇒ y(c + i) = x(c + m + i)",
			"∀i:num. i < m ⇒ y(c + n + i) = x(c + i)",
		},
		Conclusion: "«old in y» = «old in x» ∧ " +
			"(λi:num. COND(i = 0, f(«old in y»), «old and probe»(c + i - 1))) = " +
			"(λi:num. COND(i = 0, f(«old in x»), x(c + m + i - 1))) ∧ " +
			"(λi:num. COND(i < b, g(i, «old in x»), «old and frame»(c + i - b))) = " +
			"λi:num. COND(i < b, g(i, «old in y»), y(c + n + i - b))",
		Abbrev: Abbrev{
			{Name: "old and probe", Text: "cone_assignment_pull(c + n, λi:num. i, y)"},
			{Name: "old and frame", Text: "cone_assignment_pull(c + m, λi:num. i, x)"},
			{Name: "old in y", Text: "cone_assignment_pull(c, λi:num. i, «old and probe»)"},
			{Name: "old in x", Text: "cone_assignment_pull(c, λi:num. i, «old and frame»)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		paddedBlock := ctx.Lemma(Statement{
			Binders: "∀c d n b i:num. ∀u v:(num → num).",
			Hypotheses: []string{
				"∀j:num. j < n ⇒ u(c + j) = v(d + j)",
				"∀j:num. ¬(j < d + n) ⇒ v(j) = 0",
				"¬(i < b)",
			},
			Conclusion: "cone_assignment_pull(c + n, λj:num. j, u, c + i - b) = v(d + i - b)",
		}, func(
			a *Argument,
			c, d, n, b, i *Expr[Nat],
			u, v *Arrow[Nat, Nat],
			agree, padded, pastLinks Fact,
		) {
			a.Do(Simp(Fwd(cone_context.ConeAssignmentPullDef)))
			a.Cases(a.TermAs[Bool]("i - b < n"))
			a.When(
				"The two blocks agree at offset i − b",
				func(a *Argument, inside Fact) {
					a.Do(ByArith(pastLinks, inside, agree.At(a.TermAs[Nat]("i - b"))))
				})
			a.Otherwise(
				"The pull and the final block both give zero",
				func(a *Argument, outside Fact) {
					a.Do(ByArith(pastLinks, outside, padded.At(a.TermAs[Nat]("d + i - b"))))
				})
		})

		return ctx.Theorem(headline, func(a *Argument, c, n, m, b *Expr[Nat], x, y *Arrow[Nat, Nat],
			f *Arrow[Fun[Nat, Nat], Nat], g *Arrow2[Nat, Fun[Nat, Nat], Nat],
			xPadded, yPadded, old, probe, frame Fact) {
			common := a.Have(
				"Restricting either prefix to the old variables gives the same assignment",
				"«old in y» = «old in x»",
				Funext(),
				Derive(func(a *Argument) {
					i := a.FixAs[Nat]("i")
					a.Do(Simp(Fwd(cone_context.ConeAssignmentPullDef)))
					a.Show(
						"Each prefix retains all c old coordinates",
						ByArith(old.At(i)))
				}))
			a.Show(
				"Use this common assignment in every linked input and compare the remaining coordinates",
				common.Rw(),
				Funext(),
				SplitConj(
					Case(
						"The probe inputs agree",
						Derive(func(a *Argument) {
							i := a.FixAs[Nat]("i")
							a.Cases(a.TermAs[Bool]("i < 1"))
							a.When(
								"The first input is f of the old assignment",
								func(a *Argument, first Fact) {
									a.Do(ByArith(first))
								})
							a.Otherwise(
								"The probe seeds start at c in y and at c + m in x",
								func(a *Argument, seed Fact) {
									a.Do(By(
										probe,
										xPadded,
										seed,
										At(paddedBlock, c, a.TermAs[Nat]("c + m"), n, a.TermAs[Nat]("1"), i, y, x)))
								})
						})),
					Case(
						"The frame inputs agree",
						Derive(func(a *Argument) {
							i := a.FixAs[Nat]("i")
							a.Cases(a.TermAs[Bool]("i < b"))
							a.When(
								"Each linked input reads g on the old assignment",
								func(a *Argument, linked Fact) {
									a.Do(By(linked))
								})
							a.Otherwise(
								"The frame variables start at c in x and at c + n in y",
								func(a *Argument, extra Fact) {
									a.Do(By(frame, yPadded, extra, At(paddedBlock, c, a.TermAs[Nat]("c + n"), m, b, i, x, y)))
								})
						})),
				))
		})
	}),
})}

// ConeAdjoinProbeReadings — adjoining a window and attaching a probe in
// either order reads the same three assignments after the two fresh blocks
// are exchanged. The body puts the three tensors in the order of attachment.
var ConeAdjoinProbeReadings = coneAdjoinProbeReadingsThm{family.Add(registry.ProofEntry{
	Name: "ConeAdjoinProbeReadings",
	Key:  "prop_377267dd4fed6ec8",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀T:window_test. " +
			"∀m:num. " +
			"∀g:(num → (num → num) → num). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num). " +
			"∀x y:(num → num).",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, window_test_body(K, T))",
			"m ≤ T.arity",
			"∀i:num. ∀z:(num → num). i < m ∧ z ∈ cone_assignments(C) ⇒ g(i, z) ∈ T.alphabet(i)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
			"x ∈ cone_assignments(«window then probe»)",
			"∀i:num. ¬(i < C.arity + (F.context.arity - 1) + (T.arity - m)) ⇒ y(i) = 0",
			"∀i:num. i < C.arity ⇒ y(i) = x(i)",
			"∀i:num. i < F.context.arity - 1 ⇒ y(C.arity + i) = x(C.arity + (T.arity - m) + i)",
			"∀i:num. i < T.arity - m ⇒ y(C.arity + (F.context.arity - 1) + i) = x(C.arity + i)",
		},
		Conclusion: "«old» ∈ cone_assignments(C) ∧ " +
			"«window» ∈ cone_assignments(window_test_body(K, T)) ∧ " +
			"«probe» ∈ cone_assignments(F.context) ∧ " +
			"«window then probe».body(x) = " +
			"site_juxtapose(field_ring(K), " +
			"    C.legs + window_test_body(K, T).legs, " +
			"    site_juxtapose(field_ring(K), " +
			"        C.legs, " +
			"        C.body(«old»), " +
			"        window_test_body(K, T).body(«window»)), " +
			"    F.context.body(«probe»)) ∧ " +
			"«probe then window».body(y) = " +
			"site_juxtapose(field_ring(K), " +
			"    C.legs + F.context.legs, " +
			"    site_juxtapose(field_ring(K), C.legs, C.body(«old»), F.context.body(«probe»)), " +
			"    window_test_body(K, T).body(«window»))",
		Abbrev: Abbrev{
			{Name: "with window", Text: "cone_adjoin(K, C, T, m, g)"},
			{Name: "with probe", Text: "probe_attach(K, C, F, f)"},
			{Name: "pulled probe", Text: "λz:(num → num). f(cone_assignment_pull(C.arity, λj:num. j, z))"},
			{Name: "pulled window", Text: "λl:num. λz:(num → num). " +
				"    g(l, cone_assignment_pull(C.arity, λj:num. j, z))"},
			{Name: "window then probe", Text: "probe_attach(K, «with window», F, «pulled probe»)"},
			{Name: "probe then window", Text: "cone_adjoin(K, «with probe», T, m, «pulled window»)"},
			{Name: "old and window", Text: "cone_assignment_pull(«with window».arity, λi:num. i, x)"},
			{Name: "old", Text: "cone_assignment_pull(C.arity, λi:num. i, «old and window»)"},
			{Name: "window", Text: "λi:num. COND(i < m, g(i, «old»), «old and window»(C.arity + i - m))"},
			{Name: "probe", Text: "λi:num. COND(i = 0, f(«old»), x(«with window».arity + i - 1))"},
			{Name: "old and probe", Text: "cone_assignment_pull(«with probe».arity, λi:num. i, y)"},
			{Name: "old in y", Text: "cone_assignment_pull(C.arity, λi:num. i, «old and probe»)"},
			{Name: "probe in y", Text: "λi:num. COND(i = 0, f(«old in y»), «old and probe»(C.arity + i - 1))"},
			{Name: "window in y", Text: "λi:num. COND(i < m, g(i, «old in y»), y(«with probe».arity + i - m))"},
		},
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			T *Expr[WindowTest],
			m *Expr[Nat],
			g *Arrow2[Nat, Fun[Nat, Nat], Nat],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			F *Expr[cone_probe.ConeProbe[A]],
			f *Arrow[Fun[Nat, Nat], Nat],
			x, y *Arrow[Nat, Nat],
			valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
			source, window cone_context.ConeContextFact[on.K],
			fits, values Fact,
			probe, argument, xIn, yTail, sameOld, sameSeeds, sameWindow Fact,
		) {
			admissible := Derive(func(b *Argument) {
				extended := b.Have(
					"Adjoining the window preserves the original variables",
					"cone_extension(K, ν, C, «with window», λi:num. i)",
					By(valuation, source, window, fits, values, ConeAdjoinExtension))
				carried := b.Have(
					"The probe can still read f on the original variables",
					"probe_argument(«with window», X, I, «pulled probe»)",
					By(extended, argument, cone_probe.ProbeArgumentExtension))
				parts := b.Have(
					"Split x into an assignment of the enlarged context and one of the probe",
					"«old and window» ∈ cone_assignments(«with window») ∧ «probe» ∈ cone_assignments(F.context)",
					By(
						carried,
						xIn,
						cone_probe.ProbeAttachParts.Read(probe).At(
							b.TermAs[ConeContext[A]]("«with window»"),
							b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«pulled probe»"), x)))
				b.Show(
					"Restrict the remaining assignment to C and fill the linked window inputs",
					By(parts, fits, values, ConeAdjoinAssignments.At(K, C, T, m, g)))
			})

			probeFirst := Derive(func(b *Argument) {
				xCoordinates := b.Simplified(
					xIn,
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(cone_probe.ProbeAttachData),
					Fwd(ConeAdjoinDef),
					Fwd(indexed_functions.IndexedFunctionsDef))

				matched := b.Have(
					"Matching blocks and zero tails give identical inputs in both orders",
					"«old in y» = «old» ∧ «probe in y» = «probe» ∧ «window» = «window in y»",
					Simp(Fwd(cone_probe.ProbeAttachData), Fwd(ConeAdjoinDef)),
					By(
						xCoordinates,
						yTail,
						sameOld,
						sameSeeds,
						sameWindow,
						ConeAdjoinProbeInputs.At(b.TermAs[Nat]("C.arity"),
							b.TermAs[Nat]("F.context.arity - 1"), b.TermAs[Nat]("T.arity - m"),
							m, x, y, f, g)))
				inputs := b.Conjuncts(
					matched,
					"The old assignment is unchanged",
					"The probe sees the same port and seeds",
					"The window sees the same linked and fresh variables")
				old, probeInput, windowInput := inputs[0], inputs[1], inputs[2]
				b.Show(
					"Read the probe beside C and place the window after both",
					probeInput.RwRev(),
					windowInput.Rw(),
					old.RwRev(),
					Simp(Fwd(ConeAdjoinDef), Fwd(cone_probe.ProbeAttachData), Fwd(cone_context.ConeAssignmentPullDef)),
					Basic())
			})

			a.Show(
				"Compare the two orders of attachment",
				SplitConj(
					Case(
						"Read the assignments and the body from x",
						SplitConj(
							Case(
								"All three inputs are admissible",
								admissible),
							Case(
								"The probe follows C and the window",
								Simp(
									Fwd(cone_probe.ProbeAttachData),
									Fwd(ConeAdjoinDef),
									Fwd(cone_context.ConeAssignmentPullDef),
									Fwd(window_product_formula.WindowTestBodyDef)),
								Basic()))),
					Case(
						"Read the body from y at the same three inputs",
						probeFirst)))
		}),
})}

// ConeAdjoinProbeSwap — a window and a probe whose inputs come from C can
// be attached in either order without changing the cone value. Rotate the
// fresh variables to align the assignments, then exchange the last two
// blocks of tensor legs.
var ConeAdjoinProbeSwap = coneAdjoinProbeSwapThm{family.Add(registry.ProofEntry{
	Name: "ConeAdjoinProbeSwap",
	Key:  "prop_b11f75a3e942929",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀T:window_test. " +
			"∀m:num. " +
			"∀g:(num → (num → num) → num). " +
			"∀X:group_ops(num). " +
			"∀I:prod(real, real). " +
			"∀F:cone_probe(A). " +
			"∀f:((num → num) → num).",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, window_test_body(K, T))",
			"m ≤ T.arity",
			"∀i:num. ∀x:(num → num). i < m ∧ x ∈ cone_assignments(C) ⇒ g(i, x) ∈ T.alphabet(i)",
			"probe_on(K, ν, X, I, F)",
			"probe_argument(C, X, I, f)",
		},
		Conclusion: "cone_value(K, p, «probe then window») = cone_value(K, p, «window then probe»)",
		Abbrev: Abbrev{
			{Name: "with window", Text: "cone_adjoin(K, C, T, m, g)"},
			{Name: "with probe", Text: "probe_attach(K, C, F, f)"},
			{Name: "pulled probe", Text: "λx:(num → num). f(cone_assignment_pull(C.arity, λj:num. j, x))"},
			{Name: "pulled window", Text: "λl:num. λx:(num → num). " +
				"    g(l, cone_assignment_pull(C.arity, λj:num. j, x))"},
			{Name: "window then probe", Text: "probe_attach(K, «with window», F, «pulled probe»)"},
			{Name: "probe then window", Text: "cone_adjoin(K, «with probe», T, m, «pulled window»)"},
			{Name: "old and window", Text: "λx:(num → num). " +
				"    cone_assignment_pull(«with window».arity, λi:num. i, x)"},
			{Name: "old", Text: "λx:(num → num). " +
				"    cone_assignment_pull(C.arity, λi:num. i, «old and window»(x))"},
			{Name: "window", Text: "λx:(num → num). λi:num. " +
				"    COND(i < m, g(i, «old»(x)), «old and window»(x, C.arity + i - m))"},
			{Name: "probe", Text: "λx:(num → num). λi:num. " +
				"    COND(i = 0, f(«old»(x)), x(«with window».arity + i - 1))"},
			{Name: "R", Text: "cone_context_of(«window then probe».arity, " +
				"    «window then probe».alphabet, " +
				"    «window then probe».sector, " +
				"    «probe then window».legs, " +
				"    «probe then window».site, " +
				"    λx:(num → num). «probe then window».body(σ(x)))"},
		},
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
			C *Expr[ConeContext[A]],
			T *Expr[WindowTest],
			m *Expr[Nat],
			g *Arrow2[Nat, Fun[Nat, Nat], Nat],
			X *Expr[GroupOps[Nat]],
			I *Expr[Prod[Real, Real]],
			F *Expr[ConeProbe[A]],
			f *Arrow[Fun[Nat, Nat], Nat],
			functional tensor_functional.TensorFunctionalFact[on.K],
			source, window cone_context.ConeContextFact[on.K],
			fits, values, probe, argument Fact,
		) {
			valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
			adjoined := a.Have(
				"Adjoining the window preserves the original variables",
				"cone_extension(K, ν, C, «with window», λi:num. i)",
				By(valuation, source, window, fits, values, ConeAdjoinExtension))
			attached := a.Have(
				"Attaching the probe also preserves the original variables",
				"cone_extension(K, ν, C, «with probe», λi:num. i)",
				By(valuation, source, probe, argument, cone_probe.ProbeAttachExtension.At(K, ν, X, I, C, F, f)))

			carried := a.Have(
				"The probe reads f on the old part of the enlarged assignment",
				"probe_argument(«with window», X, I, «pulled probe»)",
				By(adjoined, argument, cone_probe.ProbeArgumentExtension))
			windowFirst := a.Have(
				"The probe therefore extends the context with the window",
				"cone_extension(K, ν, «with window», «window then probe», λi:num. i)",
				By(
					valuation,
					cone_context.ConeExtensionContext.Read(adjoined),
					probe,
					carried,
					cone_probe.ProbeAttachExtension.At(
						K,
						ν,
						X,
						I,
						a.TermAs[ConeContext[A]]("«with window»"),
						F,
						a.TermAs[Fun[Fun[Nat, Nat], Nat]]("«pulled probe»"))))
			validB := cone_context.ConeExtensionContext.Read(windowFirst)

			pulled := a.Have(
				"After attaching the probe, restriction to C still gives admissible window inputs",
				Statement{
					Binders: "∀i:num. ∀x:(num → num).",
					Hypotheses: []string{
						"i < m",
						"x ∈ cone_assignments(«with probe»)",
					},
					Conclusion: "«pulled window»(i, x) ∈ T.alphabet(i)",
				},
				By(values, cone_context.ConeExtensionPull.Read(attached)))
			probeFirst := a.Have(
				"The window therefore extends the context with the probe",
				"cone_extension(K, ν, «with probe», «probe then window», λi:num. i)",
				By(
					valuation,
					cone_context.ConeExtensionContext.Read(attached),
					window,
					fits,
					pulled,
					ConeAdjoinExtension))

			σ, rotation := a.UnpackAs[Fun2[Fun[Nat, Nat], Nat, Nat]](
				ConeAdjoinProbeRotation.At(K, C, T, m, g, F, f), "σ")
			parts := a.Conjuncts(
				rotation,
				"The rotation puts the probe before the window and preserves the old variables",
				"The old coordinates stay fixed while the two fresh blocks trade places")
			triangular, coordinates := parts[0], parts[1]
			probeThenWindow := a.TermAs[ConeContext[A]]("«probe then window»")
			windowThenProbe := a.TermAs[ConeContext[A]]("«window then probe»")
			reindexed := a.Have(
				"Reindex the probe-first context on the variables of the window-first context",
				"cone_context_on(K, ν, «R») ∧ "+
					"cone_value(K, p, «R») = cone_value(K, p, «probe then window») ∧ "+
					"«R».arity = «window then probe».arity ∧ "+
					"«R».alphabet = «window then probe».alphabet ∧ "+
					"«R».sector = «window then probe».sector ∧ "+
					"«R».legs = «probe then window».legs ∧ "+
					"«R».site = «probe then window».site ∧ "+
					"(∀x:(num → num). «R».body(x) = «probe then window».body(σ(x)))",
				By(
					functional,
					cone_context.ConeAlphabets.Read(validB),
					cone_context.ConeExtensionContext.Read(probeFirst),
					triangular,
					cone_reindex.ConeReindexedBody.At(K, ν, p, probeThenWindow, windowThenProbe, σ)))

			sites := a.Have(
				"The original sites come first in both orders, followed by the two new blocks in opposite orders",
				"«window then probe».legs = C.legs + window_test_body(K, T).legs + F.context.legs ∧ "+
					"(∀j:num. "+
					"    «window then probe».site(j) = "+
					"    COND(j < C.legs + window_test_body(K, T).legs, "+
					"        COND(j < C.legs, C.site(j), window_test_body(K, T).site(j - C.legs)), "+
					"        F.context.site(j - (C.legs + window_test_body(K, T).legs)))) ∧ "+
					"«R».legs = C.legs + F.context.legs + window_test_body(K, T).legs ∧ "+
					"(∀j:num. "+
					"    «R».site(j) = "+
					"    COND(j < C.legs + F.context.legs, "+
					"        COND(j < C.legs, C.site(j), F.context.site(j - C.legs)), "+
					"        window_test_body(K, T).site(j - (C.legs + F.context.legs))))",
				Simp(
					Fwd(cone_probe.ProbeAttachData),
					Fwd(ConeAdjoinDef),
					Fwd(window_product_formula.WindowTestBodyDef)),
				Basic())
			readings := a.Have(
				"The three assignments agree, and only the order of their tensors changes",
				Statement{
					Binders:    "∀x:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«window then probe»)"},
					Conclusion: "«old»(x) ∈ cone_assignments(C) ∧ " +
						"«window»(x) ∈ cone_assignments(window_test_body(K, T)) ∧ " +
						"«probe»(x) ∈ cone_assignments(F.context) ∧ " +
						"(«window then probe».body(x) = " +
						"    site_juxtapose(field_ring(K), " +
						"        C.legs + window_test_body(K, T).legs, " +
						"        site_juxtapose(field_ring(K), " +
						"            C.legs, " +
						"            C.body(«old»(x)), " +
						"            window_test_body(K, T).body(«window»(x))), " +
						"        F.context.body(«probe»(x))) ∧ " +
						"    «R».body(x) = " +
						"    site_juxtapose(field_ring(K), " +
						"        C.legs + F.context.legs, " +
						"        site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), F.context.body(«probe»(x))), " +
						"        window_test_body(K, T).body(«window»(x))))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]("x")
					admissible := b.Assume()
					into := b.Have(
						"The rotation gives an assignment for the opposite order",
						"σ(x) ∈ cone_assignments(«probe then window»)",
						By(admissible, cone_reindex.ConeTriangularInto.Read(triangular).At(x)))
					padding := b.Simplified(
						into,
						Fwd(cone_context.ConeAssignmentsDef),
						Fwd(cone_probe.ProbeAttachData),
						Fwd(ConeAdjoinDef),
						Fwd(indexed_functions.IndexedFunctionsDef))
					b.Show(
						"Read the window first at x and the probe first at the rotated assignment",
						By(
							valuation,
							source,
							window,
							fits,
							values,
							probe,
							argument,
							admissible,
							coordinates.At(x),
							padding,
							ConeAdjoinProbeReadings.At(K, ν, C, T, m, g, X, I, F, f, x, b.TermAs[Fun[Nat, Nat]]("σ(x)"))))
				}))

			exchange := a.Have(
				"Exchanging the window and probe legs preserves the value on these common variables",
				"cone_value(K, p, «R») = cone_value(K, p, «window then probe»)",
				By(
					functional,
					source,
					window,
					cone_probe.ProbeContextOn.Read(probe),
					validB,
					reindexed,
					sites,
					readings,
					cone_restriction.ConeSwapReadings.At(
						K,
						ν,
						p,
						C,
						a.TermAs[ConeContext[A]]("window_test_body(K, T)"),
						a.TermAs[ConeContext[A]]("F.context"),
						windowThenProbe,
						a.TermAs[ConeContext[A]]("«R»"),
						a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«old»"),
						a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«window»"),
						a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«probe»"))))
			a.Show(
				"Undo the rotation to compare the two orders of attachment",
				By(reindexed, exchange))
		}),
})}
