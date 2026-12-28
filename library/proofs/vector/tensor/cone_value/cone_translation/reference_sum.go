package cone_translation

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/index_placement"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeReferenceSumAssignments — beside the summed bodies of C, which have no variable, the reference
// context of C's variables has the assignments of C: the product has the variables of C with their
// alphabets, as many as C has.
var ConeReferenceSumAssignments = coneReferenceSumAssignmentsThm{family.Add(registry.ProofEntry{
	Name: "ConeReferenceSumAssignments",
	Key:  "prop_1f8d09e37e33a427",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀C:cone_context(A). ∀u:(num → real).",
		Conclusion: "cone_assignments(«product») = cone_assignments(C)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		u *Arrow[Nat, Real],
	) {
		variables := a.Have(
			"the product has as many variables as C",
			"{i:num | i < C.arity + 0} = {i:num | i < C.arity}",
			ByArith())
		alphabets := a.Have(
			"and on them the alphabets of C",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i ∈ {i:num | i < C.arity}"},
				Conclusion: "COND(i < C.arity, C.alphabet(i), C.alphabet(i - C.arity)) = C.alphabet(i)",
			},
			ByArith())
		a.Show(
			"so a letter for each variable is an assignment of either",
			Simp(
				Fwd(cone_product.ConeProductDef),
				Fwd(ConeReferenceDef),
				Fwd(ConeSumDef),
				Fwd(cone_context.ConeAssignmentsDef)),
			variables.Rw(),
			By(
				alphabets,
				indexed_functions.IndexedFunctionsCongruence.At(
					a.TermAs[Set[Nat]]("{i:num | i < C.arity}"),
					a.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
					a.TermAs[Fun2[Nat, Nat, Bool]]("λi:num. COND(i < C.arity, C.alphabet(i), C.alphabet(i - C.arity))"),
					a.TermAs[Fun2[Nat, Nat, Bool]]("C.alphabet"))))
	}),
})}

// ConeReferenceSumLift — a choice t of the labels of the body of C at e truncated at N lifts to a
// choice of the labels of the product's body at e truncated at N + 1 with the same coefficient: on
// the taps it reads the letters of the owner of t, the one assignment whose truncated body is not
// zero at t if there is one, and on the legs of C it reads t. Truncated, the product's body at e is
// the word of e's letters beside the sum of the truncated bodies (cone_product.ConeProductTruncatedBody), so at
// the lift its coefficient is the word's at the owner's letters times the sum's at t. Where the
// body at e is not zero at t the owner is e, the word reads one and the sum, of which every other
// term vanishes at t, the body at e (tensor_family.SiteFamilySumOneTerm); where it is zero either
// the owner is e and every truncated body
// vanishes at t, or it is another assignment, whose letters the word does not read, the letters on
// the taps telling the assignments apart.
var ConeReferenceSumLift = coneReferenceSumLiftThm{family.Add(registry.ProofEntry{
	Name: "ConeReferenceSumLift",
	Key:  "prop_a01b87682ad43a49",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀u:(num → real). " +
			"∀N:num. " +
			"∀e:(num → num). " +
			"∀t:(num → num → num).",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"cone_context_on(K, ν, C)",
			"u ∈ vec_plane",
			"e ∈ cone_assignments(C)",
			"t ∈ indexed_functions({j:num | j < C.legs}, λi:num. λk:num. 0, «truncated»(N, e).labels)",
		},
		Conclusion: "«lifted»(«owner»(N, t), t) ∈ " +
			"indexed_functions({j:num | j < C.arity + C.legs}, λi:num. λk:num. 0, «source»(N, e).labels) ∧ " +
			"«truncated»(N, e).coeff(t) = «source»(N, e).coeff(«lifted»(«owner»(N, t), t))",
		Abbrev: Abbrev{
			// One tap of each variable of C, the leg j carrying the letter of the variable j, and the
			// word of an assignment x on those taps.
			{Name: "taps", Text: "λj:num. " +
				"    COND(j < C.arity, {number_label(c) | c | c ∈ C.alphabet(j)}, {λk:num. 0})"},
			{Name: "tapped", Text: "λx:(num → num). λj:num. COND(j < C.arity, number_label(x(j)), λk:num. 0)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Truncated at N + 1, the body at e of the reference beside the summed bodies is the word of
		// e's letters beside the sum of the truncated bodies of C: the truncation of a product's body
		// is the two truncated bodies side by side, the word is its own truncation, its legs having
		// finitely many labels, and truncating a sum of one format is summing the truncations.
		truncatedProduct := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C:cone_context(A). " +
				"∀u:(num → real). " +
				"∀N:num. " +
				"∀e:(num → num).",
			Hypotheses: []string{
				"ultrametric_log_abs(K, ν)",
				"cone_context_on(K, ν, C)",
				"u ∈ vec_plane",
				"e ∈ cone_assignments(C)",
			},
			Conclusion: "«source»(N, e) = " +
				"site_juxtapose(field_ring(K), " +
				"    C.arity, " +
				"    site_word(field_ring(K), «taps», «tapped»(e)), " +
				"    site_family_sum(field_ring(K), cone_assignments(C), λy:(num → num). «truncated»(N + 1, y)))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			u *Arrow[Nat, Real],
			N *Expr[Nat],
			e *Arrow[Nat, Nat],
			valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
			context cone_context.ConeContextFact[on.K],
			inPlane, inE Fact,
		) {
			R := a.TermAs[RingOps[A]]("field_ring(K)")
			next := a.TermAs[Nat]("N + 1")
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			ring := field.RingOn.Read(isField)
			finitelyMany := a.Have(
				"the assignments are finitely many, and there is one",
				"finite(cone_assignments(C)) ∧ cone_assignments(C) ≠ ∅",
				By(cone_context.ConeAssignmentsFinite.Read(context)))
			reference := a.Have(
				"the reference is a context",
				"cone_context_on(K, ν, «reference»)",
				By(
					valuation,
					inPlane,
					cone_context.ConeAlphabets.Read(context),
					At(
						ConeReferenceContext,
						K,
						ν,
						a.TermAs[Fun2[Nat, Nat, Bool]]("C.alphabet"),
						a.TermAs[Fun[Nat, Prod[Real, Real]]]("C.sector"),
						u,
						a.TermAs[Nat]("C.arity"))))
			summed := a.Have(
				"and so are the summed bodies gathered at u",
				"cone_context_on(K, ν, cone_sum(K, C, u))",
				By(isField, context, inPlane, At(ConeSumContext, K, ν, C, u)))
			inProduct := a.Have(
				"e is an assignment of the product",
				"e ∈ cone_assignments(«product»)",
				By(inE, At(ConeReferenceSumAssignments, K, C, u)))

			juxtaposed := a.Have(
				"truncated at N + 1, the product's body at e is the "+
					"reference's body at e's first part beside the summed bodies",
				"«source»(N, e) = "+
					"site_juxtapose(field_ring(K), "+
					"    C.arity, "+
					"    site_truncate(field_ring(K), N + 1, «reference».body(λi:num. COND(i < C.arity, e(i), 0))), "+
					"    site_truncate(field_ring(K), N + 1, cone_sum(K, C, u).body(λi:num. e(C.arity + i))))",
				By(
					isField,
					reference,
					summed,
					inProduct,
					At(
						cone_product.ConeProductTruncatedBody,
						K,
						ν,
						a.TermAs[ConeContext[A]]("«reference»"),
						a.TermAs[ConeContext[A]]("cone_sum(K, C, u)"),
						next,
						e),
					ConeReferenceDef))
			firstPart := a.Have(
				"e's first part has e's letters",
				"«tapped»(λi:num. COND(i < C.arity, e(i), 0)) = «tapped»(e)",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.Fix()
					b.Cases(b.TermAs[Bool]("j < C.arity"))
					b.When(
						"on a tap both read the letter e gives the variable j",
						func(c *Argument, early Fact) {
							c.Show(
								"the first part agrees with e there",
								By(early))
						})
					b.Otherwise(
						"past the taps both are the empty label",
						func(c *Argument, late Fact) {
							c.Show(
								"as no variable is read there",
								By(late))
						})
				}))
			word := a.Have(
				"so the reference's body there is the word of e's letters",
				"«reference».body(λi:num. COND(i < C.arity, e(i), 0)) = "+
					"site_word(field_ring(K), «taps», «tapped»(e))",
				By(firstPart, ConeReferenceDef))
			finiteTaps := a.Have(
				"every tap carries finitely many labels",
				"∀j:num. finite(«taps»(j))",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Cases(b.TermAs[Bool]("j < C.arity"))
					b.When(
						"a tap carries the labels of the letters of its variable",
						func(c *Argument, early Fact) {
							labelOf := c.TermAs[Fun2[Nat, Nat, Nat]]("number_label")
							alphabet := c.TermAs[Set[Nat]]("C.alphabet(j)")
							c.Show(
								"an image of the variable's finite alphabet",
								By(
									early,
									cone_context.ConeAlphabets.Read(context).At(j),
									set_image.SimpleImage.At(labelOf, alphabet),
									finite_set.FiniteImage.At(labelOf, alphabet)))
						})
					b.Otherwise(
						"a leg past the taps carries the empty label alone",
						func(c *Argument, late Fact) {
							c.Show(
								"a singleton",
								By(late, finite_set.FiniteSing))
						})
				}))
			wordKept := a.Have(
				"truncating the word changes nothing, its legs having finitely many labels",
				"site_truncate(field_ring(K), N + 1, site_word(field_ring(K), «taps», «tapped»(e))) = "+
					"site_word(field_ring(K), «taps», «tapped»(e))",
				By(
					finiteTaps,
					At(
						tensor_family.SiteTruncateFinite,
						R,
						next,
						a.TermAs[SiteTensor[A, Nat]]("site_word(field_ring(K), «taps», «tapped»(e))")),
					site_tensor.SiteWordDef))
			sumTruncated := a.Have(
				"and truncating the summed bodies is summing the truncated bodies",
				"site_truncate(field_ring(K), N + 1, cone_sum(K, C, u).body(λi:num. e(C.arity + i))) = "+
					"site_family_sum(field_ring(K), cone_assignments(C), λy:(num → num). «truncated»(N + 1, y))",
				By(
					ConeSumDef,
					finitelyMany,
					cone_context.ConeOneFormat.Read(context),
					Read(tensor_family.SiteTruncateFamilySum, ring)))
			a.Show(
				"so truncated at N + 1 the product's body at e is the "+
					"word of e's letters beside the sum of the truncated bodies",
				By(juxtaposed, word, wordKept, sumTruncated))
		})

		// The letters on the taps of the reference tell the assignments apart: the labels of two
		// letters agree only where the letters do, and an assignment is its letters on the variables.
		lettersApart := ctx.Lemma(Statement{
			Binders: "∀C:cone_context(A). ∀x y:(num → num).",
			Hypotheses: []string{
				"x ∈ cone_assignments(C)",
				"y ∈ cone_assignments(C)",
				"«tapped»(x) = «tapped»(y)",
			},
			Conclusion: "x = y",
		}, func(a *Argument, C *Expr[ConeContext[A]], x, y *Arrow[Nat, Nat], inX, inY, sameLetters Fact) {
			letters := a.Have(
				"x and y give every variable the same letter",
				"∀i:num. i < C.arity ⇒ x(i) = y(i)",
				By(
					sameLetters,
					index_placement.PackedLetters.At(a.TermAs[Fun[Nat, Bool]]("λi:num. i < C.arity"), x, y)))
			words := a.Have(
				"both are choices of letters for the variables",
				"x ∈ indexed_functions({i:num | i < C.arity}, λi:num. 0, C.alphabet) ∧ "+
					"y ∈ indexed_functions({i:num | i < C.arity}, λi:num. 0, C.alphabet)",
				By(inX, inY, cone_context.ConeAssignmentsDef.At(C)))
			a.Show(
				"so they are the same",
				By(
					letters,
					words,
					indexed_functions.IndexedFunctionsExtensional.At(
						a.TermAs[Set[Nat]]("{i:num | i < C.arity}"),
						a.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
						a.TermAs[Fun2[Nat, Nat, Bool]]("C.alphabet"),
						x,
						y)))
		})

		// A choice t of labels has an owner at the level N: an assignment that every assignment
		// whose body truncated at N + 1 is not zero at t is. If some truncated body is not zero at t
		// the taps make its assignment the only such one (cone_context.ConeTapsSeparate); if none is, any
		// assignment serves.
		ownerExists := ctx.Lemma(Statement{
			Binders:    "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀N:num. ∀t:(num → num → num).",
			Hypotheses: []string{"cone_context_on(K, ν, C)"},
			Conclusion: "∃y:(num → num). " +
				"    y ∈ cone_assignments(C) ∧ " +
				"    (∀z:(num → num). z ∈ cone_assignments(C) ∧ «truncated»(N + 1, z).coeff(t) ≠ K.zero ⇒ z = y)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			N *Expr[Nat],
			t *Arrow2[Nat, Nat, Nat],
			context cone_context.ConeContextFact[on.K],
		) {
			next := a.TermAs[Nat]("N + 1")
			finitelyMany := a.Have(
				"the assignments are finitely many, and there is one",
				"finite(cone_assignments(C)) ∧ cone_assignments(C) ≠ ∅",
				By(cone_context.ConeAssignmentsFinite.Read(context)))
			a.Cases(a.TermAs[Bool](
				"∃z:(num → num). z ∈ cone_assignments(C) ∧ «truncated»(N + 1, z).coeff(t) ≠ K.zero"))
			a.When(
				"some truncated body is not zero at t",
				func(c *Argument, some Fact) {
					z, nonzero := c.UnpackAs[Fun[Nat, Nat]](some, "z")
					parts := c.Conjuncts(
						nonzero,
						"z is an assignment",
						"whose truncated body is not zero at t")
					inZ, nonzeroZ := parts[0], parts[1]
					c.Take(z)
					c.Show(
						"the taps tell any other such assignment from z",
						SplitConjAll(
							Case(
								"z is an assignment",
								By(inZ)),
							Case(
								"every assignment whose truncated body is not zero at t is z",
								Derive(func(d *Argument) {
									y := d.FixAs[Fun[Nat, Nat]]("y")
									d.Show(
										"two assignments nonzero at one choice are the same",
										By(d.Assume(), inZ, nonzeroZ, context, cone_context.ConeTapsSeparate.At(K, ν, C, next, y, z, t)))
								}))))
				})
			a.Otherwise(
				"no truncated body is nonzero at t, and any assignment serves",
				func(c *Argument, none Fact) {
					x, isAssignment := c.ObtainAs[Fun[Nat, Nat]](
						"take any assignment x",
						"∃x:(num → num). x ∈ cone_assignments(C)",
						BySets(finitelyMany))
					c.Take(x)
					c.Show(
						"no assignment has a nonzero truncated body at t",
						By(isAssignment, none))
				})
		})

		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			u *Arrow[Nat, Real],
			N *Expr[Nat],
			e *Arrow[Nat, Nat],
			t *Arrow2[Nat, Nat, Nat],
			valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
			context cone_context.ConeContextFact[on.K],
			inPlane, inE, choice Fact,
		) {
			R := a.TermAs[RingOps[A]]("field_ring(K)")
			next := a.TermAs[Nat]("N + 1")
			legs := a.TermAs[Set[Nat]]("{j:num | j < C.legs}")
			noLabel := a.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. λk:num. 0")
			truncatedLabels := a.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«truncated»(N, e).labels")
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			ring := field.RingOn.Read(isField)
			finitelyMany := a.Have(
				"the assignments are finitely many, and there is one",
				"finite(cone_assignments(C)) ∧ cone_assignments(C) ≠ ∅",
				By(cone_context.ConeAssignmentsFinite.Read(context)))
			body := a.Have(
				"truncated at N + 1 the product's body at e is the word "+
					"of e's letters beside the sum of the truncated bodies",
				"«source»(N, e) = "+
					"site_juxtapose(field_ring(K), "+
					"    C.arity, "+
					"    site_word(field_ring(K), «taps», «tapped»(e)), "+
					"    site_family_sum(field_ring(K), cone_assignments(C), λy:(num → num). «truncated»(N + 1, y)))",
				By(valuation, context, inPlane, inE, At(truncatedProduct, K, ν, C, u, N, e)))
			owned := a.Have(
				"t has an owner: an assignment that every assignment "+
					"whose body truncated at N + 1 is not zero at t is",
				"∃y:(num → num). "+
					"    y ∈ cone_assignments(C) ∧ "+
					"    (∀z:(num → num). z ∈ cone_assignments(C) ∧ «truncated»(N + 1, z).coeff(t) ≠ K.zero ⇒ z = y)",
				By(context, At(ownerExists, K, ν, C, N, t)))
			o, oDef := a.LetAs[Fun[Nat, Nat]]("o", "«owner»(N, t)")
			owner := a.Conjuncts(
				a.Have(
					"the owner o is such an assignment",
					"o ∈ cone_assignments(C) ∧ "+
						"(∀z:(num → num). z ∈ cone_assignments(C) ∧ «truncated»(N + 1, z).coeff(t) ≠ K.zero ⇒ z = o)",
					By(owned, oDef)),
				"o is an assignment",
				"every assignment whose truncated body is not zero at t is o")
			isAssignment, ownsAll := owner[0], owner[1]
			onLegs := a.Have(
				"the body at e truncated at N is a tensor on the legs",
				"site_tensor_on(field_ring(K), {j:num | j < C.legs}, «truncated»(N, e))",
				By(context, inE, At(cone_context.ConeTruncateOnLegs, K, ν, C, N, e)))
			offLegs := a.Have(
				"past the legs it carries the empty label alone",
				"∀j:num. j ∉ {j:num | j < C.legs} ⇒ «truncated»(N, e).labels(j) = {λk:num. 0}",
				By(onLegs, site_tensor.SiteTensorOnDef))
			outside := a.Have(
				"past the legs t reads the empty label",
				"∀j:num. ¬(j < C.legs) ⇒ t(j) = λk:num. 0",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					off := b.Assume()
					b.Show(
						"t is a choice on the legs",
						By(
							off,
							choice,
							indexed_functions.IndexedFunctionsInactive.At(legs, noLabel, truncatedLabels, j, t)))
				}))
			everyLeg := a.Have(
				"so t reads a label of the truncated body at e on every leg",
				"∀j:num. t(j) ∈ «truncated»(N, e).labels(j)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Cases(b.TermAs[Bool]("j ∈ {j:num | j < C.legs}"))
					b.When(
						"on a leg t reads one of its labels",
						func(c *Argument, onLeg Fact) {
							c.Show(
								"t is a choice of the labels",
								BySets(
									onLeg,
									choice,
									indexed_functions.IndexedFunctionsCoordinate.At(legs, noLabel, truncatedLabels, j, t)))
						})
					b.Otherwise(
						"past the legs t reads the empty label, the one label there",
						func(c *Argument, offLeg Fact) {
							c.Show(
								"t is the empty label off the legs",
								BySets(offLeg, outside.At(j), offLegs.At(j)))
						})
				}))
			oneFormat := a.Have(
				"the bodies of C truncated at one level carry the same labels",
				Statement{
					Binders:    "∀n:num. ∀y:(num → num).",
					Hypotheses: []string{"y ∈ cone_assignments(C)"},
					Conclusion: "«truncated»(n, y).labels = «truncated»(n, e).labels",
				},
				Derive(func(b *Argument) {
					b.FixAs[Nat]("n")
					y := b.FixAs[Fun[Nat, Nat]]("y")
					inY := b.Assume()
					bodies := b.Have(
						"the bodies at y and at e carry the same labels",
						"C.body(y).labels = C.body(e).labels",
						By(inY, inE, cone_context.ConeOneFormat.Read(context).At(y, e)))
					b.Show(
						"the labels of a truncation are read off the labels of the body",
						Simp(Fwd(tensor_family.SiteTruncateDef), Fwd(site_tensor.SiteLabelsDef)),
						bodies.Rw(),
						Basic())
				}))
			below := a.Have(
				"N is below N + 1",
				"N ≤ N + 1",
				ByArith())
			cut := a.Have(
				"at t every body truncated at N + 1 has the coefficient it has truncated at N",
				Statement{
					Binders:    "∀y:(num → num).",
					Hypotheses: []string{"y ∈ cone_assignments(C)"},
					Conclusion: "«truncated»(N + 1, y).coeff(t) = «truncated»(N, y).coeff(t)",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun[Nat, Nat]]("y")
					inY := b.Assume()
					kept := b.Conjuncts(
						b.Unfolded(
							GroupPremises(
								below,
								At(tensor_family.SiteTruncateCut, R, N, next, b.TermAs[SiteTensor[A, Nat]]("C.body(y)"))),
							site_tensor.SiteCutDef),
						"truncated at N + 1 the body at y keeps the labels it has truncated at N",
						"and at a choice of those labels it has the coefficient it has truncated at N")
					sameCoefficients := kept[1]
					sameLabels := b.Have(
						"truncated at N, the bodies at y and at e carry the same labels",
						"«truncated»(N, y).labels = «truncated»(N, e).labels",
						By(inY, oneFormat.At(N, y)))
					reads := b.Have(
						"so t reads a label of the body at y truncated at N on every leg",
						"∀s:num. t(s) ∈ «truncated»(N, y).labels(s)",
						sameLabels.Rw(),
						By(everyLeg))
					b.Show(
						"t reads labels of the truncation at N, which the truncation at N + 1 keeps",
						By(reads, sameCoefficients.At(t)))
				}))
			grow := a.Conjuncts(
				a.Unfolded(
					GroupPremises(
						below,
						At(tensor_family.SiteTruncateCut, R, N, next, a.TermAs[SiteTensor[A, Nat]]("C.body(e)"))),
					site_tensor.SiteCutDef),
				"truncated at N + 1 the body at e keeps the labels it has truncated at N",
				"and at a choice of those labels it has the coefficient it has truncated at N")[0]
			tail := a.Have(
				"after the taps the lift reads t",
				"(λj:num. «lifted»(o, t, C.arity + j)) = t",
				Funext(),
				ByArith())
			head := a.Have(
				"on the taps it reads the owner's letters",
				"(λj:num. COND(j < C.arity, «lifted»(o, t, j), λk:num. 0)) = «tapped»(o)",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.Fix()
					b.Cases(b.TermAs[Bool]("j < C.arity"))
					b.When(
						"on a tap the lift reads the owner's letter",
						func(c *Argument, early Fact) {
							c.Show(
								"as the letters of o do",
								By(early))
						})
					b.Otherwise(
						"past the taps both are the empty label",
						func(c *Argument, late Fact) {
							c.Show(
								"as no tap is read there",
								By(late))
						})
				}))
			wordCoefficient := a.Have(
				"the word of e's letters reads one at e's letters and zero elsewhere",
				"∀w:(num → num → num). "+
					"    site_word(field_ring(K), «taps», «tapped»(e)).coeff(w) = COND(w = «tapped»(e), K.one, K.zero)",
				By(
					site_tensor.SiteWordDef,
					site_tensor.SiteCoeffDef,
					field.FieldRingDef,
					module_record.RingOneDef,
					module_record.RingZeroDef))
			atLift := a.Have(
				"so at the lift the product's truncated body is the word at the owner's letters times the sum at t",
				"«source»(N, e).coeff(«lifted»(o, t)) = "+
					"site_word(field_ring(K), «taps», «tapped»(e)).coeff(«tapped»(o)) * "+
					"site_family_sum(field_ring(K), "+
					"    cone_assignments(C), "+
					"    λy:(num → num). «truncated»(N + 1, y)).coeff(t)",
				body.Rw(),
				Simp(Fwd(tensor_family.SiteJuxtaposeDef), Fwd(site_tensor.SiteCoeffDef)),
				By(tail, head))
			tapsApart := a.Have(
				"the letters on the taps tell the assignments apart",
				Statement{
					Binders: "∀x y:(num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(C)",
						"y ∈ cone_assignments(C)",
						"«tapped»(x) = «tapped»(y)",
					},
					Conclusion: "x = y",
				},
				By(lettersApart))
			sumIn := a.Have(
				"the sum of the truncated bodies has its coefficient at t in K",
				"site_family_sum(field_ring(K), "+
					"    cone_assignments(C), "+
					"    λy:(num → num). «truncated»(N + 1, y)).coeff(t) ∈ "+
					"K.carrier",
				By(
					ring,
					finitelyMany,
					context,
					Read(tensor_family.SiteFamilySumOn, ring).At(
						legs,
						a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λy:(num → num). «truncated»(N + 1, y)")),
					At(cone_context.ConeTruncateOnLegs, K, ν, C, next),
					site_tensor.OnCoeffIn.Read(ring),
					field.FieldRingDef,
					module_record.RingCarrierDef))
			coefficient := a.Have(
				"the lift has the coefficient of t",
				"«truncated»(N, e).coeff(t) = «source»(N, e).coeff(«lifted»(o, t))",
				Derive(func(b *Argument) {
					b.Cases(b.TermAs[Bool]("«truncated»(N, e).coeff(t) = K.zero"))
					b.When(
						"where the body at e is zero at t",
						func(c *Argument, zero Fact) {
							c.Cases(c.TermAs[Bool]("o = e"))
							c.When(
								"if e owns t, every truncated body vanishes at t",
								func(d *Argument, isOwner Fact) {
									kept := d.Have(
										"truncated at N + 1 the body at e is zero at t too",
										"«truncated»(N + 1, e).coeff(t) = K.zero",
										By(cut.At(e), inE, zero))
									vanish := d.Have(
										"so every truncated body vanishes at t, a nonzero one being the owner's",
										"∀y:(num → num). y ∈ cone_assignments(C) ⇒ «truncated»(N + 1, y).coeff(t) = K.zero",
										Derive(func(f *Argument) {
											y := f.FixAs[Fun[Nat, Nat]]("y")
											inY := f.Assume()
											nonzero := f.SupposeNot()
											isO := f.Have(
												"y would be the owner",
												"y = o",
												By(ownsAll.At(y), inY, nonzero))
											isE := f.Have(
												"and so e",
												"y = e",
												isO.Rw(),
												By(isOwner))
											f.Show(
												"whose truncated body is zero at t",
												isE.Rw(),
												By(kept, nonzero))
										}))
									sumZero := d.Have(
										"so their sum is zero at t",
										"site_family_sum(field_ring(K), "+
											"    cone_assignments(C), "+
											"    λy:(num → num). «truncated»(N + 1, y)).coeff(t) = "+
											"K.zero",
										By(
											vanish,
											finitelyMany,
											At(
												tensor_family.SiteFamilySumDef,
												R,
												d.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"),
												d.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λy:(num → num). «truncated»(N + 1, y)")),
											site_tensor.SiteCoeffDef,
											finite_sum.ModuleSumIdentity.Read(comm_ring.AddMonoidOn.Read(ring)).At(
												d.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"),
												d.TermAs[Fun[Fun[Nat, Nat], A]]("λy:(num → num). «truncated»(N + 1, y).coeff(t)")),
											field.FieldRingDef,
											module_record.RingZeroDef))
									one := d.Have(
										"the word reads one at e's letters",
										"site_word(field_ring(K), «taps», «tapped»(e)).coeff(«tapped»(o)) = K.one",
										By(wordCoefficient, isOwner))
									d.Show(
										"so the lift's coefficient is zero",
										ByArith(isField, atLift, one, sumZero, zero))
								})
							c.Otherwise(
								"if another assignment owns t, the word does not read its letters",
								func(d *Argument, other Fact) {
									apart := d.Have(
										"the owner's letters are not e's",
										"«tapped»(o) ≠ «tapped»(e)",
										By(tapsApart, isAssignment, inE, other))
									none := d.Have(
										"so the word reads zero there",
										"site_word(field_ring(K), «taps», «tapped»(e)).coeff(«tapped»(o)) = K.zero",
										By(wordCoefficient, apart))
									d.Show(
										"and the lift's coefficient is zero",
										ByArith(isField, atLift, none, sumIn, zero))
								})
						})
					b.Otherwise(
						"where the body at e is not zero at t, e owns t",
						func(c *Argument, nonzero Fact) {
							kept := c.Have(
								"truncated at N + 1 it keeps that coefficient",
								"«truncated»(N + 1, e).coeff(t) = «truncated»(N, e).coeff(t)",
								By(cut.At(e), inE))
							isOwner := c.Have(
								"so e is the owner",
								"o = e",
								By(ownsAll.At(e), inE, kept, nonzero))
							alone := c.Have(
								"every body truncated at N + 1 has its coefficient at "+
									"t in K, and only e's, the owner's, is not zero there",
								Statement{
									Binders:    "∀y:(num → num).",
									Hypotheses: []string{"y ∈ cone_assignments(C)"},
									Conclusion: "«truncated»(N + 1, y).coeff(t) ∈ K.carrier ∧ " +
										"(y ≠ e ⇒ «truncated»(N + 1, y).coeff(t) = K.zero)",
								},
								Derive(func(d *Argument) {
									y := d.FixAs[Fun[Nat, Nat]]("y")
									inY := d.Assume()
									d.Show(
										"a truncated body is a tensor on the legs, and one not zero at t is the owner's",
										By(
											inY,
											ownsAll.At(y),
											isOwner,
											ring,
											context,
											At(cone_context.ConeTruncateOnLegs, K, ν, C, next, y),
											site_tensor.OnCoeffIn.Read(ring),
											field.FieldRingDef,
											module_record.RingCarrierDef))
								}))
							sumAtE := c.Have(
								"so the sum of the truncated bodies is the body at e there",
								"site_family_sum(field_ring(K), "+
									"    cone_assignments(C), "+
									"    λy:(num → num). «truncated»(N + 1, y)).coeff(t) = "+
									"«truncated»(N + 1, e).coeff(t)",
								By(
									alone,
									inE,
									finitelyMany,
									Read(tensor_family.SiteFamilySumOneTerm, ring).At(
										c.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"),
										c.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λy:(num → num). «truncated»(N + 1, y)"),
										e,
										t),
									field.FieldRingDef,
									module_record.RingCarrierDef,
									module_record.RingZeroDef))
							inK := c.Have(
								"which lies in K",
								"«truncated»(N, e).coeff(t) ∈ K.carrier",
								By(onLegs, site_tensor.OnCoeffIn.Read(ring), field.FieldRingDef, module_record.RingCarrierDef))
							c.Show(
								"the word reads one at e's letters",
								ByArith(isField, atLift, wordCoefficient, isOwner, sumAtE, kept, inK))
						})
				}))
			nextFormat := a.Have(
				"in particular truncated at N + 1",
				Statement{
					Binders:    "∀y:(num → num).",
					Hypotheses: []string{"y ∈ cone_assignments(C)"},
					Conclusion: "«truncated»(N + 1, y).labels = «truncated»(N + 1, e).labels",
				},
				By(oneFormat.At(next)))
			sumFormat := a.Have(
				"the sum of the truncated bodies carries the labels of the body at e truncated at N + 1",
				"site_family_sum(field_ring(K), "+
					"    cone_assignments(C), "+
					"    λy:(num → num). «truncated»(N + 1, y)).labels = "+
					"«truncated»(N + 1, e).labels",
				By(
					inE,
					nextFormat,
					tensor_family.SiteFamilySumLabels.At(
						R,
						a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"),
						a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λy:(num → num). «truncated»(N + 1, y)"),
						e)))
			sumLabels := a.Have(
				"leg by leg",
				"∀j:num. "+
					"    site_family_sum(field_ring(K), "+
					"        cone_assignments(C), "+
					"        λy:(num → num). «truncated»(N + 1, y)).labels(j) = "+
					"    «truncated»(N + 1, e).labels(j)",
				By(sumFormat))
			sourceLabels := a.Have(
				"so the product's truncated body carries the taps and, after them, the labels of the body at e",
				"«source»(N, e).labels = "+
					"(λj:num. COND(j < C.arity, «taps»(j), «truncated»(N + 1, e).labels(j - C.arity)))",
				Funext(),
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					b.Show(
						"by the labels of a juxtaposition",
						body.Rw(),
						Simp(
							Fwd(tensor_family.SiteJuxtaposeDef),
							Fwd(site_tensor.SiteWordDef),
							Fwd(site_tensor.SiteLabelsDef)),
						By(sumLabels.At(b.TermAs[Nat]("j - C.arity"))))
				}))
			ownerLetters := a.Have(
				"the owner gives each variable a letter of its alphabet",
				"∀j:num. j < C.arity ⇒ o(j) ∈ C.alphabet(j)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					variable := b.Assume()
					ownerWord := b.Have(
						"the owner is a choice of letters",
						"o ∈ indexed_functions({i:num | i < C.arity}, λi:num. 0, C.alphabet)",
						By(isAssignment, cone_context.ConeAssignmentsDef.At(C)))
					b.Show(
						"at the variable j",
						By(
							ownerWord,
							variable,
							indexed_functions.IndexedFunctionsCoordinate.At(
								b.TermAs[Set[Nat]]("{i:num | i < C.arity}"),
								b.TermAs[Fun[Nat, Nat]]("λi:num. 0"),
								b.TermAs[Fun2[Nat, Nat, Bool]]("C.alphabet"),
								j,
								o)))
				}))
			pointwise := a.Have(
				"leg by leg the lift reads a label of the product's truncated body, and past them the empty label",
				"∀j:num. "+
					"    (j < C.arity + C.legs ⇒ "+
					"        «lifted»(o, t, j) ∈ "+
					"        COND(j < C.arity, «taps»(j), «truncated»(N + 1, e).labels(j - C.arity))) ∧ "+
					"    (¬(j < C.arity + C.legs) ⇒ «lifted»(o, t, j) = λk:num. 0)",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]("j")
					b.Cases(b.TermAs[Bool]("j < C.arity"))
					b.When(
						"on a tap the lift reads the owner's letter, a label of the tap",
						func(c *Argument, early Fact) {
							letter := c.Have(
								"the lift reads the owner's letter",
								"«lifted»(o, t, j) = number_label(o(j))",
								ByArith(early))
							tap := c.Have(
								"which is a label of the tap",
								"number_label(o(j)) ∈ {number_label(c) | c | c ∈ C.alphabet(j)}",
								BySets(ownerLetters.At(j), early))
							tapLabels := c.Have(
								"the tap reads the labels of the letters",
								"COND(j < C.arity, «taps»(j), «truncated»(N + 1, e).labels(j - C.arity)) = "+
									"{number_label(c) | c | c ∈ C.alphabet(j)}",
								ByArith(early))
							c.Show(
								"so on the tap the lift reads one of them, a tap not being past the legs",
								SplitConjAll(
									Case(
										"on the tap the lift reads the label of a letter",
										Derive(func(d *Argument) {
											d.Assume()
											d.Show(
												"one of the tap's labels",
												letter.Rw(),
												tapLabels.Rw(),
												By(tap))
										})),
									Case(
										"a tap is not past the legs",
										ByArith(early))))
						})
					b.Otherwise(
						"on a leg of C the lift reads t",
						func(c *Argument, late Fact) {
							reads := c.Have(
								"the lift reads t shifted back past the taps",
								"«lifted»(o, t, j) = t(j - C.arity)",
								ByArith(late))
							legLabels := c.Have(
								"and the product's truncated body carries there the labels of the body at e",
								"COND(j < C.arity, «taps»(j), «truncated»(N + 1, e).labels(j - C.arity)) = "+
									"«truncated»(N + 1, e).labels(j - C.arity)",
								ByArith(late))
							c.Show(
								"a label of the body at e there, the empty label past the legs",
								reads.Rw(),
								SplitConjAll(
									Case(
										"on a leg t reads a label the truncation at N + 1 keeps",
										Derive(func(d *Argument) {
											d.Assume()
											d.Show(
												"the leg j - C.arity",
												legLabels.Rw(),
												BySets(everyLeg.At(d.TermAs[Nat]("j - C.arity")), grow.At(d.TermAs[Nat]("j - C.arity"))))
										})),
									Case(
										"past the legs t reads the empty label",
										Derive(func(d *Argument) {
											past := d.Assume()
											beyond := d.Have(
												"j - C.arity is past the legs of C",
												"¬(j - C.arity < C.legs)",
												ByArith(late, past))
											d.Show(
												"as t is zero there",
												By(outside.At(d.TermAs[Nat]("j - C.arity")), beyond))
										}))))
						})
				}))
			membership := a.Have(
				"so the lift is a choice of the labels of the product's truncated body",
				"«lifted»(o, t) ∈ "+
					"indexed_functions({j:num | j < C.arity + C.legs}, λi:num. λk:num. 0, «source»(N, e).labels)",
				sourceLabels.Rw(),
				BySets(
					pointwise,
					indexed_functions.IndexedFunctionsDef.At(
						a.TermAs[Set[Nat]]("{j:num | j < C.arity + C.legs}"),
						noLabel,
						a.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]](
							"λj:num. COND(j < C.arity, «taps»(j), «truncated»(N + 1, e).labels(j - C.arity))"))))
			a.Show(
				"the lift is a choice of the product's labels with the coefficient of t",
				By(membership, coefficient))

		})
	}),
})}
