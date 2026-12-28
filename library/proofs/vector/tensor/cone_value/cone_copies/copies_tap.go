// copies_tap.go — copies of a context with a tap each, against the copies with one tap that codes
// the values of the taps.

package cone_copies

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeCopiesTap — N copies of a context with a tap of f at b have the cone value of the N copies with
// one tap at b of a value F that tells apart exactly the assignments the N values of f tell apart. By
// induction on N, for every such F. With no copy both sides are worth nothing: on the one assignment
// F and the zero value tell nothing apart (cone_tap.ConeTapsMerge), and the zero value's tap is the unit. One
// more copy adds the tap's value (cone_product.ConeValueProduct); by induction, read at the value of G at the
// join with a fixed assignment z of C, the first n copies are worth their copies with the tap of that
// value, beside which C with its tap stands; the two taps are gathered after both blocks
// (cone_tap.ConeTapsGather) and merged into the tap of G (cone_tap.ConeTapsMerge), G telling apart the values of the
// last copy and of the first n.
var ConeCopiesTap = coneCopiesTapThm{family.Add(registry.ProofEntry{
	Name: "ConeCopiesTap",
	Key:  "prop_a2a9cede06dbda8f",
	Reading: "N copies of a context, each with a tap of f at b, have " +
		"the cone value of the N copies with one tap at b of a value F that " +
		"tells apart exactly the assignments the N values of f tell apart.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀F:((num → num) → num). " +
			"∀b:(num → real). " +
			"∀N:num.",
		Hypotheses: []string{
			"tensor_functional(K, ν, p)",
			"cone_context_on(K, ν, C)",
			"b ∈ vec_plane",
			"∀x y:(num → num). " +
				"    x ∈ cone_assignments(cone_copies(K, C, N)) ∧ y ∈ cone_assignments(cone_copies(K, C, N)) ⇒ " +
				"    (F(x) = F(y) ⇔ ∀i:num. i < N ⇒ f(«part»(i, x)) = f(«part»(i, y)))",
		},
		Conclusion: "cone_value(K, p, cone_copies(K, cone_tap(K, C, f, b), N)) = " +
			"cone_value(K, p, cone_tap(K, cone_copies(K, C, N), F, b))",
		Abbrev: Abbrev{
			// The values of f on the copies below n agree at x and at y.
			{Name: "agree", Text: "λn:num. λx:(num → num). λy:(num → num). ∀i:num. " +
				"    i < n ⇒ f(«part»(i, x)) = f(«part»(i, y))"},
			// G tells apart the assignments of n copies exactly as the values of f on the copies do.
			{Name: "codes", Text: "λn:num. λG:((num → num) → num). ∀x y:(num → num). " +
				"    x ∈ cone_assignments(cone_copies(K, C, n)) ∧ y ∈ cone_assignments(cone_copies(K, C, n)) ⇒ " +
				"    (G(x) = G(y) ⇔ «agree»(n, x, y))"},
			// An assignment x of n copies joined to an assignment z of C.
			{Name: "join", Text: "λn:num. λx:(num → num). λz:(num → num). λi:num. " +
				"    COND(i < cone_copies(K, C, n).arity, x(i), z(i - cone_copies(K, C, n).arity))"},
			// The part of an assignment of n + 1 copies that the first n copies read.
			{Name: "first", Text: "λn:num. λx:(num → num). λi:num. " +
				"    COND(i < cone_copies(K, C, n).arity, x(i), 0)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
		C *Expr[ConeContext[A]],
		f, F *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		N *Expr[Nat],
		functional tensor_functional.TensorFunctionalFact[on.K],
		context cone_context.ConeContextFact[on.K],
		inPlane, coding Fact,
	) {
		valuation := tensor_functional.TensorFunctionalValuation.Read(functional)
		isField := ultrametric_log_abs.LogAbsField.Read(valuation)
		ring := field.RingOn.Read(isField)
		tapped := a.Have(
			"C with the tap of f is a context",
			"cone_context_on(K, ν, cone_tap(K, C, f, b))",
			By(isField, context, inPlane, cone_tap.ConeTapStructure.At(K, ν, C, f, b)))
		tap := a.TermAs[ConeContext[A]]("cone_tap(K, C, f, b)")
		copies := a.Have(
			"copies of C and of its tap are contexts, the latter valued at the number of copies times the tap",
			"∀n:num. "+
				"    cone_context_on(K, ν, cone_copies(K, C, n)) ∧ "+
				"    cone_context_on(K, ν, cone_copies(K, cone_tap(K, C, f, b), n)) ∧ "+
				"    cone_value(K, p, cone_copies(K, cone_tap(K, C, f, b), n)) = "+
				"    &n * cone_value(K, p, cone_tap(K, C, f, b))",
			Derive(func(d *Argument) {
				n := d.FixAs[Nat]("n")
				d.Show(
					"n copies of a context form a context",
					By(
						functional,
						context,
						tapped,
						At(ConeCopiesValue, K, ν, p, C, n),
						At(ConeCopiesValue, K, ν, p, tap, n)))
			}))
		arity := a.Have(
			"n copies of C have n times its variables",
			"∀n:num. cone_copies(K, C, n).arity = n * C.arity",
			By(ConeCopiesFields))
		someC := a.Have(
			"C has an assignment",
			"∃z:(num → num). z ∈ cone_assignments(C)",
			BySets(cone_context.ConeAssignmentsFinite.Read(context)))
		z, inC := a.Unpack(someC, "z")
		blocks := a.Have(
			"a copy below n reads variables within the first n copies",
			"∀n i j:num. i < n ∧ j < C.arity ⇒ i * C.arity + j < n * C.arity",
			Derive(func(d *Argument) {
				n := d.FixAs[Nat]("n")
				d.FixAs[Nat]("i")
				d.FixAs[Nat]("j")
				below := d.Assume()
				d.Show(
					"the variable j of the copy i is one of the n copies' variables",
					By(below, ConeCopiesFields.At(K, C, n)))
			}))
		joinIn := a.Have(
			"an assignment of n copies joined to z is one of n + 1 copies",
			Statement{
				Binders:    "∀n:num. ∀u:(num → num).",
				Hypotheses: []string{"u ∈ cone_assignments(cone_copies(K, C, n))"},
				Conclusion: "«join»(n, u, z) ∈ cone_assignments(cone_copies(K, C, suc(n)))",
			},
			Derive(func(d *Argument) {
				d.FixAs[Nat]("n")
				u := d.FixAs[Fun[Nat, Nat]]("u")
				inCopies := d.Assume()
				d.Show(
					"n + 1 copies are n copies beside C",
					By(
						inCopies,
						inC,
						ConeCopiesDef,
						At(
							cone_product.ConeProductAssignmentJoin,
							K,
							d.TermAs[ConeContext[A]]("cone_copies(K, C, n)"),
							C,
							u,
							z)))
			}))
		joinEarly := a.Have(
			"below n the join reads the copies of u",
			"∀n:num. ∀u:(num → num). ∀i:num. i < n ⇒ «part»(i, «join»(n, u, z)) = «part»(i, u)",
			Derive(func(d *Argument) {
				n := d.FixAs[Nat]("n")
				d.FixAs[Fun[Nat, Nat]]("u")
				i := d.FixAs[Nat]("i")
				early := d.Assume()
				d.Show(
					"its variables lie below n·C.arity",
					Funext(),
					ByArith(Normalized, early, arity.At(n), blocks.At(n, i)))
			}))
		joinLast := a.Have(
			"and its copy n is z",
			"∀n:num. ∀u:(num → num). «part»(n, «join»(n, u, z)) = (λj:num. COND(j < C.arity, z(j), 0))",
			Derive(func(d *Argument) {
				n := d.FixAs[Nat]("n")
				d.FixAs[Fun[Nat, Nat]]("u")
				d.Show(
					"its variables lie past n·C.arity",
					Funext(),
					ByArith(Normalized, arity.At(n)))
			}))
		split := a.Have(
			"an assignment of n + 1 copies splits: its first part is an assignment "+
				"of n copies with its copies below n, and its second part is its copy n",
			Statement{
				Binders:    "∀n:num. ∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(cone_copies(K, C, suc(n)))"},
				Conclusion: "«first»(n, x) ∈ cone_assignments(cone_copies(K, C, n)) ∧ " +
					"(λi:num. x(cone_copies(K, C, n).arity + i)) = «part»(n, x) ∧ " +
					"(∀i:num. i < n ⇒ «part»(i, «first»(n, x)) = «part»(i, x))",
			},
			Derive(func(d *Argument) {
				n := d.FixAs[Nat]("n")
				x := d.FixAs[Fun[Nat, Nat]]("x")
				inMore := d.Assume()
				d.Show(
					"n copies have n·C.arity variables",
					arity.At(n).Rw(),
					By(inMore, ConeCopiesAssignmentSplit.At(K, C, n, x)))
			}))
		sameBelow := a.Have(
			"assignments reading the copies of x and y below n agree there as x and y do",
			Statement{
				Binders: "∀n:num. ∀u v x y:(num → num).",
				Hypotheses: []string{
					"∀i:num. i < n ⇒ «part»(i, u) = «part»(i, x)",
					"∀i:num. i < n ⇒ «part»(i, v) = «part»(i, y)",
				},
				Conclusion: "«agree»(n, u, v) ⇔ «agree»(n, x, y)",
			},
			Derive(func(d *Argument) {
				d.FixAs[Nat]("n")
				d.FixAs[Fun[Nat, Nat]]("u")
				d.FixAs[Fun[Nat, Nat]]("v")
				d.FixAs[Fun[Nat, Nat]]("x")
				d.FixAs[Fun[Nat, Nat]]("y")
				same := d.Assume()
				reads := d.Conjuncts(
					same,
					"u reads the copies of x below n",
					"v those of y")
				uReads, vReads := reads[0], reads[1]
				d.Iff()
				d.Forward(
					"where u and v agree, x and y do",
					func(e *Argument, agreeing Fact) {
						e.Show(
							"read at each copy below n",
							Derive(func(g *Argument) {
								i := g.FixAs[Nat]("i")
								early := g.Assume()
								g.Show(
									"the copies i are the same",
									By(early, agreeing.At(i), uReads.At(i), vReads.At(i)))
							}))
					})
				d.Backward(
					"where x and y agree, u and v do",
					func(e *Argument, agreeing Fact) {
						e.Show(
							"read at each copy below n",
							Derive(func(g *Argument) {
								i := g.FixAs[Nat]("i")
								early := g.Assume()
								g.Show(
									"the copies i are the same",
									By(early, agreeing.At(i), uReads.At(i), vReads.At(i)))
							}))
					})
			}))
		lastCopy := a.Have(
			"values agree on n + 1 copies when they agree on the first n and on the copy n",
			"∀n:num. ∀x y:(num → num). "+
				"    «agree»(suc(n), x, y) ⇔ «agree»(n, x, y) ∧ f(«part»(n, x)) = f(«part»(n, y))",
			Derive(func(d *Argument) {
				n := d.FixAs[Nat]("n")
				d.FixAs[Fun[Nat, Nat]]("x")
				d.FixAs[Fun[Nat, Nat]]("y")
				d.Iff()
				d.Forward(
					"the first n and n itself lie below n + 1",
					func(e *Argument, all Fact) {
						last := e.Have(
							"n lies below n + 1",
							"n < suc(n)",
							ByArith())
						e.Show(
							"read at each",
							SplitConjAll(
								Case(
									"at the first n",
									Derive(func(g *Argument) {
										i := g.FixAs[Nat]("i")
										early := g.Assume()
										within := g.Have(
											"i lies below n + 1",
											"i < suc(n)",
											ByArith(early))
										g.Show(
											"read at i",
											By(within, all.At(i)))
									})),
								Case(
									"at n",
									By(last, all.At(n)))))
					})
				d.Backward(
					"a number below n + 1 lies below n or is n",
					func(e *Argument, both Fact) {
						pieces := e.Conjuncts(
							both,
							"the first n agree",
							"the copy n agrees")
						firstAgree, lastAgrees := pieces[0], pieces[1]
						e.Show(
							"read at each",
							Derive(func(g *Argument) {
								i := g.FixAs[Nat]("i")
								within := g.Assume()
								g.Cases(g.TermAs[Bool]("i < n"))
								g.When(
									"below n",
									func(h *Argument, early Fact) {
										h.Show(
											"as the first n agree",
											By(early, firstAgree.At(i)))
									})
								g.Otherwise(
									"at n",
									func(h *Argument, notEarly Fact) {
										isLast := h.Have(
											"i is n",
											"i = n",
											ByArith(within, notEarly))
										h.Show(
											"as the copy n agrees",
											isLast.Rw(),
											By(lastAgrees))
									})
							}))
					})
			}))
		general := a.Have(
			"for every number of copies, a value telling apart the copies' values gives the copies' cone value",
			Statement{
				Binders:    "∀n:num. ∀G:((num → num) → num).",
				Hypotheses: []string{"«codes»(n, G)"},
				Conclusion: "cone_value(K, p, cone_copies(K, cone_tap(K, C, f, b), n)) = " +
					"cone_value(K, p, cone_tap(K, cone_copies(K, C, n), G, b))",
			},
			Derive(func(d *Argument) {
				n := d.FixAs[Nat]("n")
				d.Induct(n)
				d.Base(
					"with zero copies both sides are worth nothing",
					func(e *Argument) {
						G := e.FixAs[Fun[Fun[Nat, Nat], Nat]]("G")
						e.Assume()
						none := e.TermAs[ConeContext[A]]("cone_copies(K, C, 0)")
						zero := e.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). 0")
						zeroTap := e.TermAs[ConeContext[A]]("cone_tap(K, cone_copies(K, C, 0), λx:(num → num). 0, b)")
						single := e.Have(
							"zero copies have the one assignment λi. 0",
							"∀x:(num → num). x ∈ cone_assignments(cone_copies(K, C, 0)) ⇒ x = (λi:num. 0)",
							Derive(func(g *Argument) {
								x := g.FixAs[Fun[Nat, Nat]]("x")
								inNone := g.Assume()
								indexed := g.Simplified(
									inNone,
									Fwd(cone_context.ConeAssignmentsDef),
									Fwd(ConeCopiesDef),
									Fwd(cone_context.ConeArityDef),
									Fwd(cone_context.ConeAlphabetDef))
								g.Show(
									"x takes the default 0 at every number, none lying below 0",
									Funext(),
									Derive(func(h *Argument) {
										i := h.FixAs[Nat]("i")
										notBelow := h.Have(
											"no number lies below 0",
											"i ∉ {j:num | j < 0}",
											ByArith())
										h.Show(
											"x is 0 off its variables",
											By(
												notBelow,
												indexed,
												At(
													indexed_functions.IndexedFunctionsInactive,
													h.TermAs[Set[Nat]]("{i:num | i < 0}"),
													h.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
													h.TermAs[Fun2[Nat, Nat, Bool]]("C.alphabet"),
													i,
													x)))
									}))
							}))
						noneContexts := e.Have(
							"zero copies form a context, and so do their taps of G and of the zero value",
							"cone_context_on(K, ν, cone_copies(K, C, 0)) ∧ "+
								"cone_context_on(K, ν, cone_tap(K, cone_copies(K, C, 0), G, b)) ∧ "+
								"cone_context_on(K, ν, cone_tap(K, cone_copies(K, C, 0), λx:(num → num). 0, b))",
							By(
								isField,
								inPlane,
								copies.At(e.TermAs[Nat]("0")),
								cone_tap.ConeTapStructure.At(K, ν, none, G, b),
								cone_tap.ConeTapStructure.At(K, ν, none, zero, b)))
						tapContexts := e.Conjuncts(
							noneContexts,
							"zero copies form a context",
							"so does their tap of G",
							"and their tap of the zero value")
						noneContext, zeroTapContext := tapContexts[0], tapContexts[2]
						codings := e.Have(
							"the conditions of merging the taps of G and of the zero value "+
								"into either: the one assignment is told apart from nothing",
							"(∀x y:(num → num). "+
								"    x ∈ cone_assignments(cone_copies(K, C, 0)) ∧ y ∈ cone_assignments(cone_copies(K, C, 0)) ⇒ "+
								"    (G(x) = G(y) ⇔ G(x) = G(y) ∧ 0 = 0)) ∧ "+
								"(∀x y:(num → num). "+
								"    x ∈ cone_assignments(cone_copies(K, C, 0)) ∧ y ∈ cone_assignments(cone_copies(K, C, 0)) ⇒ "+
								"    (0 = 0 ⇔ G(x) = G(y) ∧ 0 = 0))",
							By(single))
						recode := e.Have(
							"so the tap of G is worth the tap of the zero value",
							"cone_value(K, p, cone_tap(K, cone_copies(K, C, 0), G, b)) = "+
								"cone_value(K, p, cone_tap(K, cone_copies(K, C, 0), λx:(num → num). 0, b))",
							ByArith(
								functional,
								noneContext,
								inPlane,
								codings,
								At(cone_tap.ConeTapsMerge, K, ν, p, none, G, zero, G, b),
								At(cone_tap.ConeTapsMerge, K, ν, p, none, G, zero, zero, b)))
						someNone := e.Have(
							"λi. 0 is the assignment",
							"(λi:num. 0) ∈ cone_assignments(cone_copies(K, C, 0))",
							BySets(single, cone_context.ConeAssignmentsFinite.Read(noneContext)))
						zeroLabel := e.Have(
							"the label of the number 0 is the empty label",
							"number_label(0) = (λk:num. 0)",
							Funext(),
							ByArith(site_tensor.NumberLabelDef))
						zeroLetters := e.Have(
							"so the zero value takes the empty label alone",
							"{number_label(0) | y | y ∈ cone_assignments(cone_copies(K, C, 0))} = {λk:num. 0}",
							BySets(zeroLabel, someNone))
						zeroWord := e.Have(
							"and its word is the unit",
							"site_word(field_ring(K), "+
								"    λj:num. "+
								"        COND(j = 0, "+
								"            {number_label(0) | y | y ∈ cone_assignments(cone_copies(K, C, 0))}, "+
								"            {λk:num. 0}), "+
								"    λj:num. COND(j = 0, number_label(0), λk:num. 0)) = "+
								"site_unit⟨A:A, B:num⟩(field_ring(K))",
							zeroLetters.Rw(),
							zeroLabel.Rw(),
							By(site_tensor.SiteUnitDef, site_tensor.SiteWordDef))
						emptyChoice := e.Have(
							"past no legs a choice reads the empty label",
							"∀y:(num → num → num). (λj:num. COND(j < 0, y(j), λk:num. 0)) = (λs:num. λk:num. 0)",
							Derive(func(g *Argument) {
								g.FixAs[Fun[Nat, Fun[Nat, Nat]]]("y")
								g.Show(
									"no number lies below 0",
									Funext(),
									ByArith())
							}))
						noShift := e.Have(
							"and shifting a choice by none keeps it",
							"∀y:(num → num → num). (λj:num. y(0 + j)) = y",
							Derive(func(g *Argument) {
								g.FixAs[Fun[Nat, Fun[Nat, Nat]]]("y")
								g.Show(
									"0 + j is j",
									Funext(),
									ByArith())
							}))
						unitIn := e.Have(
							"a coefficient of the unit lies in K",
							"∀y:(num → num → num). COND(y = (λs:num. λk:num. 0), K.one, K.zero) ∈ K.carrier",
							By(comm_ring.OneIn.Read(ring), comm_ring.ZeroIn.Read(ring), field.FieldRingDef))
						unitLabels := e.Have(
							"the unit beside the unit on no legs carries the empty label alone",
							"∀j:num. "+
								"    site_juxtapose(field_ring(K), "+
								"        0, "+
								"        site_unit(field_ring(K)), "+
								"        site_unit(field_ring(K))).labels(j) = "+
								"    site_unit⟨A:A, B:num⟩(field_ring(K)).labels(j)",
							Derive(func(g *Argument) {
								g.FixAs[Nat]("j")
								g.Show(
									"no leg lies below 0",
									Simp(
										Fwd(tensor_family.SiteJuxtaposeDef),
										Fwd(site_tensor.SiteUnitDef),
										Fwd(site_tensor.SiteLabelsDef)),
									ByArith())
							}))
						unitCoeffs := e.Have(
							"and its coefficients are the unit's",
							"∀y:(num → num → num). "+
								"    site_juxtapose(field_ring(K), 0, site_unit(field_ring(K)), site_unit(field_ring(K))).coeff( "+
								"        y) = "+
								"    site_unit⟨A:A, B:num⟩(field_ring(K)).coeff(y)",
							Derive(func(g *Argument) {
								y := g.FixAs[Fun[Nat, Fun[Nat, Nat]]]("y")
								g.Show(
									"one times the unit's coefficient",
									Simp(
										Fwd(tensor_family.SiteJuxtaposeDef),
										Fwd(site_tensor.SiteUnitDef),
										Fwd(site_tensor.SiteCoeffDef),
										Fwd(field.FieldRingDef)),
									emptyChoice.At(y).Rw(),
									noShift.At(y).Rw(),
									ByArith(isField, unitIn.At(y)))
							}))
						unit := e.Have(
							"so the unit beside the unit on no legs is the unit",
							"site_juxtapose(field_ring(K), 0, site_unit(field_ring(K)), site_unit(field_ring(K))) = "+
								"site_unit⟨A:A, B:num⟩(field_ring(K))",
							By(unitLabels, unitCoeffs, site_tensor.SiteTensorData.Ext))
						zeroBody := e.Have(
							"at its assignment the zero tap's body is the unit beside the zero word on no legs",
							"cone_tap(K, cone_copies(K, C, 0), λx:(num → num). 0, b).body(λi:num. 0) = "+
								"site_juxtapose(field_ring(K), "+
								"    0, "+
								"    site_unit(field_ring(K)), "+
								"    site_word(field_ring(K), "+
								"        λj:num. "+
								"            COND(j = 0, "+
								"                {number_label(0) | y | y ∈ cone_assignments(cone_copies(K, C, 0))}, "+
								"                {λk:num. 0}), "+
								"        λj:num. COND(j = 0, number_label(0), λk:num. 0)))",
							Simp(
								Fwd(cone_tap.ConeTapDef),
								Fwd(cone_context.ConeBodyDef),
								Fwd(ConeCopiesDef),
								Fwd(cone_context.ConeLegsDef)),
							Refl())
						bodyUnit := e.Have(
							"so it is the unit",
							"cone_tap(K, cone_copies(K, C, 0), λx:(num → num). 0, b).body(λi:num. 0) = "+
								"site_unit⟨A:A, B:num⟩(field_ring(K))",
							zeroBody.Rw(),
							zeroWord.Rw(),
							By(unit))
						termDef := e.Have(
							"its term there is its body grouped at its sites",
							"cone_term(K, cone_tap(K, cone_copies(K, C, 0), λx:(num → num). 0, b), λi:num. 0) = "+
								"site_group(field_ring(K), "+
								"    cone_tap(K, cone_copies(K, C, 0), λx:(num → num). 0, b).body(λi:num. 0), "+
								"    cone_tap(K, cone_copies(K, C, 0), λx:(num → num). 0, b).site)",
							By(cone_context.ConeTermDef))
						term := e.Have(
							"the tap of the zero value has no variable, the unit "+
								"for term, and the functional prices the unit at zero",
							"cone_tap(K, cone_copies(K, C, 0), λx:(num → num). 0, b).arity = 0 ∧ "+
								"(∀j:num. "+
								"    finite( "+
								"        cone_tap(K, cone_copies(K, C, 0), λx:(num → num). 0, b).body(λi:num. 0).labels(j))) ∧ "+
								"cone_term(K, cone_tap(K, cone_copies(K, C, 0), λx:(num → num). 0, b), λi:num. 0) = "+
								"site_unit(field_ring(K)) ∧ "+
								"p(site_unit(field_ring(K))) = &0",
							SplitConjAll(
								Case(
									"it keeps no copy's variables",
									By(cone_tap.ConeTapDef, ConeCopiesDef, cone_context.ConeArityDef)),
								Case(
									"the unit carries the empty label alone",
									bodyUnit.Rw(),
									By(
										site_tensor.SiteUnitDef,
										site_tensor.SiteLabelsDef,
										finite_set.FiniteSing.At(e.TermAs[Fun[Nat, Nat]]("λk:num. 0")))),
								Case(
									"grouped at its sites the unit stays the unit",
									termDef.Rw(),
									bodyUnit.Rw(),
									By(
										index_placement.GroupUnit.At(
											e.TermAs[RingOps[A]]("field_ring(K)"),
											e.TermAs[Fun[Nat, Fun[Nat, Real]]](
												"cone_tap(K, cone_copies(K, C, 0), λx:(num → num). 0, b).site")))),
								Case(
									"the functional prices the unit at zero",
									BySets(
										functional,
										inPlane,
										tensor_functional.TensorFunctionalDiagonal.At(K, ν, p, e.TermAs[Set[Fun[Nat, Real]]]("{b}")),
										finite_set.FiniteSing.At(b)))))
						e.Show(
							"the tap of the zero value is priced at its unit term, and zero copies are worth nothing",
							ByArith(
								recode,
								term,
								functional,
								zeroTapContext,
								copies.At(e.TermAs[Nat]("0")),
								cone_value.ConeValueNoVariables.At(K, ν, p, zeroTap)))
					})
				d.Step(
					"one more copy: its tap is moved after the others' and merged with the tap coding them",
					func(e *Argument, fewer Fact) {
						G := e.FixAs[Fun[Fun[Nat, Nat], Nat]]("G")
						codesMore := e.Assume()
						copiesN := e.TermAs[ConeContext[A]]("cone_copies(K, C, n)")
						product := e.TermAs[ConeContext[A]]("cone_product(K, cone_copies(K, C, n), C)")
						joinedG := e.TermAs[Fun[Fun[Nat, Nat], Nat]]("λu:(num → num). G(«join»(n, u, z))")
						codesFewer := e.Have(
							"G read at the joins with z tells apart the values of the first n copies",
							"«codes»(n, λu:(num → num). G(«join»(n, u, z)))",
							Derive(func(g *Argument) {
								x := g.FixAs[Fun[Nat, Nat]]("x")
								y := g.FixAs[Fun[Nat, Nat]]("y")
								both := g.Assume()
								jx := g.TermAs[Fun[Nat, Nat]]("«join»(n, x, z)")
								jy := g.TermAs[Fun[Nat, Nat]]("«join»(n, y, z)")
								below := g.Have(
									"below n the joins agree where x and y do",
									"«agree»(n, «join»(n, x, z), «join»(n, y, z)) ⇔ «agree»(n, x, y)",
									By(joinEarly.At(n, x), joinEarly.At(n, y), sameBelow.At(n, jx, jy, x, y)))
								atZ := g.Have(
									"their copies n are both z",
									"f(«part»(n, «join»(n, x, z))) = f(«part»(n, «join»(n, y, z)))",
									By(joinLast.At(n, x), joinLast.At(n, y)))
								whole := g.Have(
									"so on all n + 1 copies the joins agree where x and y agree below n",
									"«agree»(suc(n), «join»(n, x, z), «join»(n, y, z)) ⇔ «agree»(n, x, y)",
									By(below, atZ, lastCopy.At(n, jx, jy)))
								g.Show(
									"the joins are assignments of n + 1 copies, which G tells apart as their values do",
									By(both, whole, codesMore.At(jx, jy), joinIn.At(n, x), joinIn.At(n, y)))
							}))
						equal := e.Have(
							"so n copies of the tap are worth n copies with the tap of G read at the joins",
							"cone_value(K, p, cone_copies(K, cone_tap(K, C, f, b), n)) = "+
								"cone_value(K, p, cone_tap(K, cone_copies(K, C, n), λu:(num → num). G(«join»(n, u, z)), b))",
							By(codesFewer, fewer.At(joinedG)))
						merged := e.Have(
							"G tells apart the assignments of n + 1 copies as f on "+
								"their copy n and G at the join of their first part do",
							Statement{
								Binders: "∀x y:(num → num).",
								Hypotheses: []string{
									"x ∈ cone_assignments(cone_product(K, cone_copies(K, C, n), C))",
									"y ∈ cone_assignments(cone_product(K, cone_copies(K, C, n), C))",
								},
								Conclusion: "G(x) = G(y) ⇔ " +
									"f(λi:num. x(cone_copies(K, C, n).arity + i)) = f(λi:num. y(cone_copies(K, C, n).arity + i)) ∧ " +
									"G(«join»(n, «first»(n, x), z)) = G(«join»(n, «first»(n, y), z))",
							},
							Derive(func(g *Argument) {
								x := g.FixAs[Fun[Nat, Nat]]("x")
								y := g.FixAs[Fun[Nat, Nat]]("y")
								both := g.Assume()
								inMore := g.Have(
									"both are assignments of n + 1 copies",
									"x ∈ cone_assignments(cone_copies(K, C, suc(n))) ∧ y ∈ cone_assignments(cone_copies(K, C, suc(n)))",
									By(both, ConeCopiesDef))
								lx := g.TermAs[Fun[Nat, Nat]]("«first»(n, x)")
								ly := g.TermAs[Fun[Nat, Nat]]("«first»(n, y)")
								firstParts := g.Have(
									"their first parts are assignments of n copies, agreeing below n where x and y do",
									"«first»(n, x) ∈ cone_assignments(cone_copies(K, C, n)) ∧ "+
										"«first»(n, y) ∈ cone_assignments(cone_copies(K, C, n)) ∧ "+
										"(«agree»(n, «first»(n, x), «first»(n, y)) ⇔ «agree»(n, x, y))",
									By(inMore, split.At(n, x), split.At(n, y), sameBelow.At(n, lx, ly, x, y)))
								secondX := g.Have(
									"the second part of x is its copy n",
									"(λi:num. x(cone_copies(K, C, n).arity + i)) = «part»(n, x)",
									By(inMore, split.At(n, x)))
								secondY := g.Have(
									"and that of y is its",
									"(λi:num. y(cone_copies(K, C, n).arity + i)) = «part»(n, y)",
									By(inMore, split.At(n, y)))
								fewerParts := g.Have(
									"G at the joins of the first parts tells apart what the values below n do",
									"G(«join»(n, «first»(n, x), z)) = G(«join»(n, «first»(n, y), z)) ⇔ «agree»(n, x, y)",
									By(firstParts, codesFewer.At(lx, ly)))
								whole := g.Have(
									"on all n + 1 copies x and y agree where they agree below n and their second parts' values do",
									"«agree»(suc(n), x, y) ⇔ "+
										"«agree»(n, x, y) ∧ "+
										"f(λi:num. x(cone_copies(K, C, n).arity + i)) = f(λi:num. y(cone_copies(K, C, n).arity + i))",
									secondX.Rw(),
									secondY.Rw(),
									By(lastCopy.At(n, x, y)))
								g.Show(
									"G tells apart what the values on all n + 1 copies tell apart",
									By(inMore, codesMore.At(x, y), whole, fewerParts))
							}))
						contexts := e.Have(
							"the copies with their taps are contexts",
							"cone_context_on(K, ν, cone_copies(K, C, n)) ∧ "+
								"cone_context_on(K, ν, cone_copies(K, cone_tap(K, C, f, b), n)) ∧ "+
								"cone_context_on(K, "+
								"    ν, "+
								"    cone_tap(K, cone_copies(K, C, n), λu:(num → num). G(«join»(n, u, z)), b)) ∧ "+
								"cone_context_on(K, ν, cone_product(K, cone_copies(K, C, n), C))",
							By(
								isField,
								inPlane,
								copies.At(n),
								copies.At(e.TermAs[Nat]("suc(n)")),
								ConeCopiesDef,
								cone_tap.ConeTapStructure.At(K, ν, copiesN, joinedG, b)))
						tapCopies := e.TermAs[ConeContext[A]](
							"cone_tap(K, cone_copies(K, C, n), λu:(num → num). G(«join»(n, u, z)), b)")
						nextCopies := e.Have(
							"one more copy of the tap adds the tap's value",
							"cone_value(K, p, cone_copies(K, cone_tap(K, C, f, b), suc(n))) = "+
								"cone_value(K, p, cone_copies(K, cone_tap(K, C, f, b), n)) + "+
								"cone_value(K, p, cone_tap(K, C, f, b))",
							By(
								contexts,
								tapped,
								functional,
								ConeCopiesDef,
								cone_product.ConeValueProduct.At(
									K, ν, p, e.TermAs[ConeContext[A]]("cone_copies(K, cone_tap(K, C, f, b), n)"), tap)))
						beside := e.Have(
							"so does the tap beside the tapped n copies",
							"cone_value(K, "+
								"    p, "+
								"    cone_product(K, "+
								"        cone_tap(K, cone_copies(K, C, n), λu:(num → num). G(«join»(n, u, z)), b), "+
								"        cone_tap(K, C, f, b))) = "+
								"cone_value(K, p, cone_tap(K, cone_copies(K, C, n), λu:(num → num). G(«join»(n, u, z)), b)) + "+
								"cone_value(K, p, cone_tap(K, C, f, b))",
							By(contexts, tapped, functional, cone_product.ConeValueProduct.At(K, ν, p, tapCopies, tap)))
						gathered := e.Have(
							"the two taps gathered after both blocks",
							"cone_value(K, "+
								"    p, "+
								"    cone_product(K, "+
								"        cone_tap(K, cone_copies(K, C, n), λu:(num → num). G(«join»(n, u, z)), b), "+
								"        cone_tap(K, C, f, b))) = "+
								"cone_value(K, "+
								"    p, "+
								"    cone_tap(K, "+
								"        cone_tap(K, "+
								"            cone_product(K, cone_copies(K, C, n), C), "+
								"            λx:(num → num). f(λi:num. x(cone_copies(K, C, n).arity + i)), "+
								"            b), "+
								"        λx:(num → num). G(«join»(n, «first»(n, x), z)), "+
								"        b))",
							By(
								contexts,
								functional,
								context,
								inPlane,
								At(cone_tap.ConeTapsGather, K, ν, p, copiesN, C, joinedG, f, b)))
						mergedTaps := e.Have(
							"merge into the tap of G, which tells apart what the two tell apart",
							"cone_value(K, "+
								"    p, "+
								"    cone_tap(K, "+
								"        cone_tap(K, "+
								"            cone_product(K, cone_copies(K, C, n), C), "+
								"            λx:(num → num). f(λi:num. x(cone_copies(K, C, n).arity + i)), "+
								"            b), "+
								"        λx:(num → num). G(«join»(n, «first»(n, x), z)), "+
								"        b)) = "+
								"cone_value(K, p, cone_tap(K, cone_product(K, cone_copies(K, C, n), C), G, b))",
							By(
								contexts,
								functional,
								inPlane,
								merged,
								At(
									cone_tap.ConeTapsMerge,
									K,
									ν,
									p,
									product,
									e.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). f(λi:num. x(cone_copies(K, C, n).arity + i))"),
									e.TermAs[Fun[Fun[Nat, Nat], Nat]]("λx:(num → num). G(«join»(n, «first»(n, x), z))"),
									G,
									b)))
						e.Show(
							"one more copy adds the tap's value, which gathering the two taps and merging them does too",
							ByArith(equal, nextCopies, beside, gathered, mergedTaps, ConeCopiesDef))
					})
			}))
		a.Show(
			"at N copies and F",
			By(general.At(N, F), coding))
	}),
})}
