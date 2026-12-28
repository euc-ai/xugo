package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap_bound"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTestTapBody identifies a test with one extra leg with the same
// tap on its cone context. Both the label sets and the chosen words
// concatenate, with a single new letter at the prescribed depth.
var WindowTestTapBody = windowTestTapBodyThm{family.Add(registry.ProofEntry{
	Name: "WindowTestTapBody",
	Key:  "prop_8c46911bcd251031",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). ∀T:window_test. ∀f:((num → num) → num). ∀h:real.",
		Hypotheses: []string{
			"comm_ring_on(field_ring(K))",
		},
		Conclusion: "window_test_body(K, «tap») = cone_tap(K, window_test_body(K, T), f, depth_site(h))",
		Abbrev: Abbrev{
			{Name: "tap", Text: "window_test_taps(T, 1, λj:num. f, λj:num. h)"},
			{Name: "labels", Text: "λW:window_test. λj:num. " +
				"    COND(j < W.legs, " +
				"        {number_label(W.tapped(j, y)) | y | y ∈ cone_assignments(window_test_body(K, W))}, " +
				"        {λk:num. 0})"},
			{Name: "range", Text: "λj:num. " +
				"    COND(j = 0, " +
				"        {number_label(f(y)) | y | y ∈ cone_assignments(window_test_body(K, T))}, " +
				"        {λk:num. 0})"},
			{Name: "word", Text: "λW:window_test. λx:(num → num). λj:num. " +
				"    COND(j < W.legs, number_label(W.tapped(j, x)), λk:num. 0)"},
			{Name: "letter", Text: "λx:(num → num). λj:num. COND(j = 0, number_label(f(x)), λk:num. 0)"},
			{Name: "body", Text: "λW:window_test. λx:(num → num). " +
				"    site_word(field_ring(K), «labels»(W), «word»(W, x))"},
			{Name: "single", Text: "λx:(num → num). site_word(field_ring(K), «range», «letter»(x))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			labelSets := ctx.Lemma("∀K:field_ops(A). ∀T:window_test. ∀f:((num → num) → num). ∀h:real. "+
				"    «labels»(«tap») = λj:num. COND(j < T.legs, «labels»(T, j), «range»(j - T.legs))",
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					T *Expr[WindowTest],
					f *Arrow[Fun[Nat, Nat], Nat],
					h *Expr[Real],
				) {
					a.Show(
						"The last label set is the range of the new tap",
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[Nat]("j")
							b.Fix()
							active := b.Have(
								"Split the active legs at the end of T",
								"j < T.legs + 1 ⇔ j < T.legs ∨ j - T.legs = 0",
								ByArith())
							b.Do(Simp(
								Fwd(cone_context.ConeAssignmentsDef),
								Fwd(window_product_formula.WindowTestBodyDef),
								Fwd(WindowTestTapsDef)))
							b.Cases(b.TermAs[Bool]("j < T.legs"))
							b.When(
								"An original leg keeps its label set",
								func(c *Argument, old Fact) { c.Do(By(old, active)) })
							b.Otherwise(
								"The new leg reads f and subsequent legs are padded",
								func(c *Argument, past Fact) { c.Do(By(past, active)) })
						}))
				})

			letters := ctx.Lemma("∀T:window_test. ∀f:((num → num) → num). ∀h:real. ∀x:(num → num). "+
				"    «word»(«tap», x) = λj:num. COND(j < T.legs, «word»(T, x, j), «letter»(x, j - T.legs))",
				func(
					a *Argument,
					T *Expr[WindowTest],
					f *Arrow[Fun[Nat, Nat], Nat],
					h *Expr[Real],
					x *Arrow[Nat, Nat],
				) {
					a.Show(
						"Append the new letter to the word at each assignment",
						Funext(),
						Derive(func(b *Argument) {
							b.FixAs[Nat]("j")
							b.Fix()
							active := b.Have(
								"Split the active legs at the end of T",
								"j < T.legs + 1 ⇔ j < T.legs ∨ j - T.legs = 0",
								ByArith())
							b.Show(
								"The last active leg carries the label of f",
								Simp(Fwd(WindowTestTapsDef)),
								By(Normalized, active))
						}))
				})

			return ctx.Theorem(headline, func(
				a *Argument,
				K *Expr[FieldOps[A]],
				T *Expr[WindowTest],
				f *Arrow[Fun[Nat, Nat], Nat],
				h *Expr[Real],
				ring Fact) {
				words := a.Have(
					"Adjoining a tap juxtaposes the old word and a single letter",
					"∀x:(num → num). "+
						"    «body»(«tap», x) = site_juxtapose(field_ring(K), T.legs, «body»(T, x), «single»(x))",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						padded := b.Have(
							"The original word is zero past its last leg",
							"∀j:num. T.legs ≤ j ⇒ «word»(T, x, j) = λk:num. 0",
							ByArith())
						b.Show(
							"Concatenate the label sets and the letters",
							By(
								padded,
								ring,
								At(labelSets, K, T, f, h),
								At(letters, T, f, h, x),
								tensor_family.SiteJuxtaposeWords.At(
									b.TermAs[RingOps[A]]("field_ring(K)"),
									b.TermAs[Nat]("T.legs"),
									b.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("«labels»(T)"),
									b.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("«range»"),
									b.TermAs[Op[Nat]]("«word»(T, x)"),
									b.TermAs[Op[Nat]]("«letter»(x)"))))
					}))
				bodies := a.Simplified(
					words,
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(window_product_formula.WindowTestBodyDef),
					Fwd(WindowTestTapsDef))
				a.Show(
					"The variables, sites and words give exactly the tapped context",
					Simp(
						Fwd(cone_tap.ConeTapDef),
						Fwd(cone_context.ConeAssignmentsDef),
						Fwd(window_product_formula.WindowTestBodyDef),
						Fwd(WindowTestTapsDef)),
					By(bodies))
			})

		}),
})}

// WindowTapOrder compares two labels read at the same depth. If g determines
// f on assignments, the leg for g supplies the tap of f for free. Interchanging
// the two taps then bounds the value of the coarser test.
var WindowTapOrder = windowTapOrderThm{family.Add(registry.ProofEntry{
	Name: "WindowTapOrder",
	Key:  "prop_c0a150ccfafcd987",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀T:window_test. " +
			"∀f g:((num → num) → num). " +
			"∀h:real.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, window_test_body(K, T))",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(window_test_body(K, T)) ∧ " +
				"    y ∈ cone_assignments(window_test_body(K, T)) ∧ " +
				"    g(x) = g(y) ⇒ " +
				"    f(x) = f(y)",
		},
		Conclusion: "cone_value(K, p, window_test_body(K, «test»(f))) ≤ " +
			"cone_value(K, p, window_test_body(K, «test»(g)))",
		Abbrev: Abbrev{
			{Name: "leg", Text: "λi:num. C.legs"},
			{Name: "read", Text: "λi:num. λx:(num → num). number_label(g(x))"},
			{Name: "coarse", Text: "cone_tap(K, C, f, b)"},
			{Name: "fine", Text: "cone_tap(K, C, g, b)"},
			{Name: "test", Text: "λu:((num → num) → num). window_test_taps(T, 1, λj:num. u, λj:num. h)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			coneOrder := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀p:(site_tensor(A, num → real) → real). " +
					"∀C:cone_context(A). " +
					"∀f g:((num → num) → num). " +
					"∀b:(num → real).",
				Hypotheses: []string{
					"tensor_functional(K, ν, p)",
					"cone_context_on(K, ν, C)",
					"b ∈ vec_plane",
					"∀x y:(num → num). x ∈ cone_assignments(C) ∧ y ∈ cone_assignments(C) ∧ g(x) = g(y) ⇒ f(x) = f(y)",
				},
				Conclusion: "cone_value(K, p, «coarse») ≤ cone_value(K, p, «fine»)",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					C *Expr[ConeContext[A]],
					f, g *Arrow[Fun[Nat, Nat], Nat],
					b *Arrow[Nat, Real],
					functional, context, plane, determines Fact) {
					scalar := ultrametric_log_abs.LogAbsField.Read(
						tensor_functional.TensorFunctionalValuation.Read(functional))
					fields := cone_tap.TapFieldClauses(a, cone_tap.ConeTapFields.At(K, C, g, b))
					structure := a.Conjuncts(
						GroupPremises(scalar, context, plane, cone_tap.ConeTapStructure.At(K, ν, C, g, b)),
						"The tap of g gives a context",
						"The labels of the values of g form a finite set",
						"Each supported word reads g at the new leg")
					fine, values, supported := structure[0], structure[1], structure[2]
					site := a.Have(
						"Use the new leg as a one-element list at b",
						"∀i:num. i < 1 ⇒ «leg»(i) < «fine».legs ∧ «fine».site(«leg»(i)) = b",
						ByArith(fields.Legs, fields.Sites))
					finite := a.Have(
						"The new leg has a finite label set",
						Statement{
							Binders:    "∀i:num. ∀x:(num → num).",
							Hypotheses: []string{"i < 1", "x ∈ cone_assignments(«fine»)"},
							Conclusion: "finite(«fine».body(x).labels(«leg»(i)))",
						},
						Simp(Fwd(cone_tap.ConeTapLabels)),
						ByArith(values))
					carrier := a.Have(
						"Each supported word carries the number label of g on this leg",
						Statement{
							Binders:    "∀i:num. ∀x:(num → num). ∀y:(num → num → num).",
							Hypotheses: []string{"i < 1", "x ∈ cone_assignments(«fine»)", "«fine».body(x).coeff(y) ≠ K.zero"},
							Conclusion: "y(«leg»(i)) = «read»(i, x)",
						},
						fields.Assignments.Rw(),
						By(supported))
					unique := a.Have(
						"The singleton list has no repetitions",
						"injective_on({i:num | i < 1}, «leg»)",
						Simp(Fwd(functions.InjectiveOnDef)),
						ByArith())
					recover := a.Have(
						"The label determines g and hence f",
						Statement{
							Binders: "∀x y:(num → num).",
							Hypotheses: []string{
								"x ∈ cone_assignments(«fine»)",
								"y ∈ cone_assignments(«fine»)",
								"∀i:num. i < 1 ⇒ «read»(i, x) = «read»(i, y)",
							},
							Conclusion: "f(x) = f(y)",
						},
						fields.Assignments.Rw(),
						Derive(func(c *Argument) {
							x := c.FixAs[Fun[Nat, Nat]]("x")
							y := c.FixAs[Fun[Nat, Nat]]("y")
							pair := c.Conjuncts(
								c.Assume(),
								"The first assignment of C",
								"The second assignment of C",
								"The readings agree on the singleton list")
							c.Show(
								"At index zero, injectivity of the number labels gives equal values of g",
								ByArith(
									pair[0],
									pair[1],
									pair[2].At(c.TermAs[Nat]("0")),
									determines.At(x, y),
									site_tensor.NumberLabelInjective.At(c.TermAs[Nat]("g(x)"), c.TermAs[Nat]("g(y)"))))
						}))
					free := a.Have(
						"Reading f from the new leg adds no value",
						"cone_value(K, p, cone_tap(K, «fine», f, b)) = cone_value(K, p, «fine»)",
						By(
							functional,
							fine,
							plane,
							unique,
							site,
							carrier,
							finite,
							recover,
							cone_tap_bound.ConeSiteReadTapFree.At(
								K,
								ν,
								p,
								a.TermAs[ConeContext[A]]("«fine»"),
								a.TermAs[Nat]("1"),
								a.TermAs[Fun[Nat, Nat]]("«leg»"),
								a.TermAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]]("«read»"),
								f,
								b)))
					coarse := a.Have(
						"The tap of f also gives a context",
						"cone_context_on(K, ν, «coarse»)",
						By(scalar, context, plane, cone_tap.ConeTapStructure.At(K, ν, C, f, b)))
					a.Show(
						"Add g to the tap of f and exchange the two legs",
						By(
							functional,
							context,
							coarse,
							plane,
							free,
							cone_tap.ConeTapMonotone.At(K, ν, p, a.TermAs[ConeContext[A]]("«coarse»"), g, b),
							cone_tap.ConeTapsCommute.At(K, ν, p, C, f, g, b, b)))
				})

			return ctx.Theorem(headline,
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
					T *Expr[WindowTest],
					f, g *Arrow[Fun[Nat, Nat], Nat],
					h *Expr[Real],
					functional, context, determines Fact) {
					ring := a.Have(
						"The scalar field supplies a commutative ring",
						"comm_ring_on(field_ring(K))",
						By(
							functional,
							tensor_functional.TensorFunctionalValuation.At(K, ν, p),
							ultrametric_log_abs.UltrametricLogAbs.At(K, ν),
							field.RingOn.At(K)))
					a.Show(
						"Apply the comparison to the two taps at the same depth",
						By(
							functional,
							context,
							determines,
							ring,
							plane_sector.DepthSiteInPlane.At(h),
							WindowTestTapBody.At(K, T, f, h),
							WindowTestTapBody.At(K, T, g, h),
							At(
								coneOrder,
								K,
								ν,
								p,
								a.TermAs[ConeContext[A]]("window_test_body(K, T)"),
								f,
								g,
								a.TermAs[Fun[Nat, Real]]("depth_site(h)"))))
				})
		}),
})}
