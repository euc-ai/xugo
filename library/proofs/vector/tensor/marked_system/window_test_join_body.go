package marked_system

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTestLabelsFinite bounds the labels using only the alphabets.
// On an active leg the labels form an image of the assignments.
var WindowTestLabelsFinite = windowTestLabelsFiniteThm{family.Add(registry.ProofEntry{
	Name: "WindowTestLabelsFinite",
	Key:  "prop_603f43f2d797fec4",
	Build: family.Theorem(Statement{
		Binders:    "∀T:window_test. ∀j:num.",
		Hypotheses: []string{"∀i:num. i < T.arity ⇒ finite(T.alphabet(i))"},
		Conclusion: "finite(«labels»(j))",
		Abbrev: Abbrev{
			{Name: "assign", Text: "indexed_functions({i:num | i < T.arity}, λi:num. 0, T.alphabet)"},
			{Name: "labels", Text: "λj:num. " +
				"    COND(j < T.legs, " +
				"        {number_label(T.tapped(j, y)):num → num | y:num → num | y ∈ «assign»}, " +
				"        {λn:num. 0})"},
		},
	}, func(a *Argument, T *Expr[WindowTest], j *Expr[Nat], alphabets Fact) {
		assigned := a.Have(
			"There are finitely many assignments",
			"finite(«assign»)",
			By(
				alphabets,
				indexed_functions.IndexedFunctionsFinite.At(
					a.TermAs[Set[Nat]]("{i:num | i < T.arity}"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
					a.TermAs[Fun2[Nat, Nat, Bool]]("T.alphabet")),
				num_segment.FiniteBelowStrict))
		image := a.Have(
			"The taps give the image of the assignments",
			"{number_label(T.tapped(j, y)) | y | y ∈ «assign»} = "+
				"image(λy:(num → num). number_label(T.tapped(j, y)), «assign»)",
			BySets())
		a.Show(
			"The image and the padding singleton are both finite",
			By(assigned, image, finite_set.FiniteImage, finite_set.FiniteSing))
	}),
})}

// WindowTestLegExplicit reads a leg at its own site. At each assignment a
// nonzero coefficient forces the word to carry the prescribed labels.
var WindowTestLegExplicit = windowTestLegExplicitThm{family.Add(registry.ProofEntry{
	Name: "WindowTestLegExplicit",
	Key:  "prop_8b403f38984d0ef5",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀T:window_test. ∀j:num.",
		Hypotheses: []string{"j < T.legs"},
		Conclusion: "cone_explicit_tap(K, window_test_body(K, T), T.tapped(j), T.site(j))",
	}, func(a *Argument, K *Expr[FieldOps[A]], T *Expr[WindowTest], j *Expr[Nat], leg Fact) {
		a.Show(
			"Use the given leg of the word",
			Unfold(cone_tap.ConeExplicitTapDef),
			Witness(j),
			Simp(
				Fwd(window_product_formula.WindowTestBodyDef),
				Fwd(site_tensor.SiteWordDef),
				Fwd(site_tensor.SiteCoeffDef)),
			By(leg))
	}),
})}

// WindowTestBodyOn — the body of an admissible test is a context over any
// field. Admissibility over the number field says of the test that its
// alphabets are finite and nonempty with sectors of positive length, that its
// legs stand in the plane and that its taps tell its assignments apart, and
// these three, read over K, make the body a context: the field enters the body
// only through the coefficients and the assignments not at all.
var WindowTestBodyOn = windowTestBodyOnThm{family.Add(registry.ProofEntry{
	Name: "WindowTestBodyOn",
	Key:  "prop_7ecbed4cb7af2512",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀E:field_ops(complex). ∀Θ:set(real). ∀T:window_test.",
		Hypotheses: []string{
			"field_on(K)",
			"window_test_on(E, Θ, T)",
		},
		Conclusion: "cone_context_on(K, ν, window_test_body(K, T))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		E *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		T *Expr[WindowTest],
		test Fact,
	) {
		clauses := a.Conjuncts(
			a.Unfolded(test, window_product_formula.WindowTestOnDef),
			"the alphabets are finite and nonempty, the sectors of positive length with ends in Θ",
			"the legs stand in the plane",
			"the taps tell the assignments apart",
			"the masks are admissible",
			"the windows are admissible")
		separated := a.Simplified(
			clauses[2],
			Fwd(cone_context.ConeAssignmentsDef),
			Fwd(window_product_formula.WindowTestBodyDef))
		a.Show(
			"the body over K is a context once its alphabets, legs and taps are admissible",
			By(
				isField,
				clauses[0],
				clauses[1],
				separated,
				window_product_formula.WindowTestBodyContext.At(K, ν, T)))
	}),
})}

// WindowTestJoinBody — the body of two tests on disjoint variables
// is the product of their bodies. A leg has the same range of labels
// after joining because each assignment extends along the other block.
// This is where both sets of assignments must be nonempty.
var WindowTestJoinBody = windowTestJoinBodyThm{family.Add(registry.ProofEntry{
	Name: "WindowTestJoinBody",
	Key:  "prop_3f63f31d90ccaf5e",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). ∀T U:window_test.",
		Hypotheses: []string{
			"comm_ring_on(field_ring(K))",
			"cone_assignments(window_test_body(K, T)) ≠ ∅",
			"cone_assignments(window_test_body(K, U)) ≠ ∅",
		},
		Conclusion: "window_test_body(K, window_test_join(T, U)) = " +
			"cone_product(K, window_test_body(K, T), window_test_body(K, U))",

		Abbrev: Abbrev{
			{Name: "left", Text: "λx:(num → num). λi:num. COND(i < T.arity, x(i), 0)"},
			{Name: "right", Text: "λx:(num → num). λi:num. x(T.arity + i)"},
			{Name: "labels", Text: "λW:window_test. λj:num. " +
				"    COND(j < W.legs, " +
				"        {number_label(W.tapped(j, y)) | y | y ∈ cone_assignments(window_test_body(K, W))}, " +
				"        {λk:num. 0})"},
			{Name: "word", Text: "λW:window_test. λx:(num → num). λj:num. " +
				"    COND(j < W.legs, number_label(W.tapped(j, x)), λk:num. 0)"},
			{Name: "body", Text: "λW:window_test. λx:(num → num). " +
				"    site_word(field_ring(K), «labels»(W), «word»(W, x))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			extend := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). ∀T U:window_test. ∀u v:(num → num).",
				Hypotheses: []string{
					"u ∈ cone_assignments(window_test_body(K, T))",
					"v ∈ cone_assignments(window_test_body(K, U))",
				},
				Conclusion: "∃x:(num → num). " +
					"    x ∈ cone_assignments(window_test_body(K, window_test_join(T, U))) ∧ " +
					"    (λi:num. COND(i < T.arity, x(i), 0)) = u ∧ " +
					"    (λi:num. x(T.arity + i)) = v",
			},

				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					T, U *Expr[WindowTest],
					u, v *Arrow[Nat, Nat],
					first, second Fact,
				) {
					cut := a.Have(
						"the first block ends at the arity of T",
						"window_test_body(K, T).arity = T.arity",
						Simp(Fwd(window_product_formula.WindowTestBodyDef)),
						Refl())
					a.Show(
						"concatenate the assignments and recover each on its block",
						Witness(a.TermAs[Fun[Nat, Nat]]("λi:num. COND(i < T.arity, u(i), v(i - T.arity))")),
						By(
							WindowTestJoinAssignments.At(K, T, U),
							cut,
							first,
							second,
							cone_product.ConeProductAssignmentJoin.At(
								K,
								a.TermAs[ConeContext[A]]("window_test_body(K, T)"),
								a.TermAs[ConeContext[A]]("window_test_body(K, U)"),
								u,
								v)))
				})

			leftLabels := ctx.Lemma(Statement{
				Binders:    "∀K:field_ops(A). ∀T U:window_test. ∀j:num.",
				Hypotheses: []string{"cone_assignments(window_test_body(K, U)) ≠ ∅", "j < T.legs"},
				Conclusion: "{number_label(window_test_join(T, U).tapped(j, y)) | y | y ∈ «joined»} = " +
					"{number_label(T.tapped(j, y)) | y | y ∈ «block»}",
				Abbrev: Abbrev{
					{Name: "joined", Text: "cone_assignments(window_test_body(K, window_test_join(T, U)))"},
					{Name: "block", Text: "cone_assignments(window_test_body(K, T))"},
				},
			}, func(
				a *Argument,
				K *Expr[FieldOps[A]],
				T, U *Expr[WindowTest],
				j *Expr[Nat],
				nonempty, inBlock Fact,
			) {
				read := a.Have(
					"this leg reads only the first block",
					"∀x:(num → num). "+
						"    window_test_join(T, U).tapped(j, x) = T.tapped(j, λi:num. COND(i < T.arity, x(i), 0))",
					Simp(Fwd(WindowTestJoinDef)),
					By(inBlock))
				restrict := a.Have(
					"each joined assignment gives a value attained in the first block",
					Statement{
						Binders: "∀x:(num → num).",
						Hypotheses: []string{
							"x ∈ «joined»",
						},
						Conclusion: "∃u:(num → num). u ∈ «block» ∧ window_test_join(T, U).tapped(j, x) = T.tapped(j, u)",
					},
					By(read, At(WindowTestJoinAssignmentParts.Inst[A](), K, T, U)))
				v, other := a.ObtainAs[Fun[Nat, Nat]](
					"fix an assignment for the unused block",
					"∃v:(num → num). v ∈ cone_assignments(window_test_body(K, U))",
					BySets(nonempty))
				lift := a.Have(
					"extend every assignment of the first block without changing the tap",
					Statement{
						Binders: "∀u:(num → num).",
						Hypotheses: []string{
							"u ∈ «block»",
						},
						Conclusion: "∃x:(num → num). x ∈ «joined» ∧ window_test_join(T, U).tapped(j, x) = T.tapped(j, u)",
					},
					Derive(func(b *Argument) {
						u := b.FixAs[Fun[Nat, Nat]]("u")
						member := b.Assume()
						b.Show(
							"pair the two assignments",
							By(read, member, other, At(extend, K, T, U, u, v)))
					}))
				a.Show(
					"both taps range over the same labels",
					BySets(lift, restrict))
			})

			rightLabels := ctx.Lemma(Statement{
				Binders:    "∀K:field_ops(A). ∀T U:window_test. ∀j:num.",
				Hypotheses: []string{"cone_assignments(window_test_body(K, T)) ≠ ∅", "¬(j < T.legs)"},
				Conclusion: "{number_label(window_test_join(T, U).tapped(j, y)) | y | y ∈ «joined»} = " +
					"{number_label(U.tapped(j - T.legs, y)) | y | y ∈ «block»}",
				Abbrev: Abbrev{
					{Name: "joined", Text: "cone_assignments(window_test_body(K, window_test_join(T, U)))"},
					{Name: "block", Text: "cone_assignments(window_test_body(K, U))"},
				},
			}, func(
				a *Argument,
				K *Expr[FieldOps[A]],
				T, U *Expr[WindowTest],
				j *Expr[Nat],
				nonempty, inBlock Fact,
			) {
				read := a.Have(
					"this leg reads only the second block",
					"∀x:(num → num). "+
						"    window_test_join(T, U).tapped(j, x) = U.tapped(j - T.legs, λi:num. x(T.arity + i))",
					Simp(Fwd(WindowTestJoinDef)),
					By(inBlock))
				restrict := a.Have(
					"each joined assignment gives a value attained in the second block",
					Statement{
						Binders: "∀x:(num → num).",
						Hypotheses: []string{
							"x ∈ «joined»",
						},
						Conclusion: "∃u:(num → num). " +
							"    u ∈ «block» ∧ window_test_join(T, U).tapped(j, x) = U.tapped(j - T.legs, u)",
					},
					By(read, At(WindowTestJoinAssignmentParts.Inst[A](), K, T, U)))
				v, other := a.ObtainAs[Fun[Nat, Nat]](
					"fix an assignment for the unused block",
					"∃v:(num → num). v ∈ cone_assignments(window_test_body(K, T))",
					BySets(nonempty))
				lift := a.Have(
					"extend every assignment of the second block without changing the tap",
					Statement{
						Binders: "∀u:(num → num).",
						Hypotheses: []string{
							"u ∈ «block»",
						},
						Conclusion: "∃x:(num → num). " +
							"    x ∈ «joined» ∧ window_test_join(T, U).tapped(j, x) = U.tapped(j - T.legs, u)",
					},
					Derive(func(b *Argument) {
						u := b.FixAs[Fun[Nat, Nat]]("u")
						member := b.Assume()
						b.Show(
							"pair the two assignments",
							By(read, member, other, At(extend, K, T, U, v, u)))
					}))
				a.Show(
					"both taps range over the same labels",
					BySets(lift, restrict))
			})

			labels := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). ∀T U:window_test.",
				Hypotheses: []string{
					"cone_assignments(window_test_body(K, T)) ≠ ∅",
					"cone_assignments(window_test_body(K, U)) ≠ ∅",
				},
				Conclusion: "«labels»(window_test_join(T, U)) = " +
					"λj:num. COND(j < T.legs, «labels»(T, j), «labels»(U, j - T.legs))",
			}, func(a *Argument, K *Expr[FieldOps[A]], T, U *Expr[WindowTest], first, second Fact) {
				a.Show(
					"on each leg the joined test has the labels of its block",
					Funext(),
					Derive(func(b *Argument) {
						j := b.FixAs[Nat]("j")
						b.Fix()
						size := b.Have(
							"the join has the two lists of legs in succession",
							"window_test_join(T, U).legs = T.legs + U.legs",
							Simp(Fwd(WindowTestJoinDef)),
							Refl())
						active := b.Have(
							"a leg is active in the first block or after shifting into the second",
							"j < T.legs + U.legs ⇔ j < T.legs ∨ j - T.legs < U.legs",
							ByArith())
						b.Show(
							"outside both blocks only the zero label remains",
							By(active, size, first, second, At(leftLabels, K, T, U, j), At(rightLabels, K, T, U, j)))
					}))
			})
			letters := ctx.Lemma(Statement{
				Binders: "∀T U:window_test. ∀x:(num → num).",
				Conclusion: "«word»(window_test_join(T, U), x) = " +
					"λj:num. COND(j < T.legs, «word»(T, «left»(x), j), «word»(U, «right»(x), j - T.legs))",
			}, func(a *Argument, T, U *Expr[WindowTest], x *Arrow[Nat, Nat]) {
				a.Show(
					"the chosen labels concatenate, with zero labels after the last leg",
					Funext(),
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						b.Fix()
						active := b.Have(
							"split the leg index at the end of T",
							"j < T.legs + U.legs ⇔ j < T.legs ∨ j - T.legs < U.legs",
							ByArith())
						b.Show(
							"each block reads the corresponding part of the assignment",
							Simp(Fwd(WindowTestJoinDef)),
							By(active))
					}))
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				K *Expr[FieldOps[A]],
				T, U *Expr[WindowTest],
				ring, first, second Fact,
			) {
				words := a.Have(
					"the joined body word is the juxtaposition of the two body words",
					"∀x:(num → num). "+
						"    «body»(window_test_join(T, U), x) = "+
						"    site_juxtapose(field_ring(K), T.legs, «body»(T, «left»(x)), «body»(U, «right»(x)))",
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						padded := b.Have(
							"the first word vanishes beyond its block",
							"∀j:num. T.legs ≤ j ⇒ «word»(T, «left»(x), j) = λk:num. 0",
							ByArith())
						b.Show(
							"juxtapose the two choices in their full label sets",
							By(
								padded,
								ring,
								first,
								second,
								At(labels, K, T, U),
								At(letters, T, U, x),
								At(
									tensor_family.SiteJuxtaposeWords.Inst[A](),
									b.Term("field_ring(K)"),
									b.TermAs[Nat]("T.legs"),
									b.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("«labels»(T)"),
									b.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("«labels»(U)"),
									b.TermAs[Fun2[Nat, Nat, Nat]]("«word»(T, «left»(x))"),
									b.TermAs[Fun2[Nat, Nat, Nat]]("«word»(U, «right»(x))"))))
					}))
				bodies := a.Simplified(
					words,
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(window_product_formula.WindowTestBodyDef),
					Fwd(WindowTestJoinDef))
				a.Show(
					"the other fields of the product are the concatenated variables, sectors and sites",
					Simp(
						Fwd(cone_product.ConeProductDef),
						Fwd(window_product_formula.WindowTestBodyDef),
						Fwd(WindowTestJoinDef)),
					By(bodies))
			})
		}),
})}
