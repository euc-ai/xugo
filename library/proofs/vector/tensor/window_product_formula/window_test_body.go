// window_test_body.go — the body of a test: its shape and its word at every
// field, the context it is, over a field and in the limit of a rescaled
// system; what a move of a test keeps; and an argument carried between two
// tests with the same variables.

package window_product_formula

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_image"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTestBodyShape — the body of a test over a field K has the arity, the
// alphabets, the sectors, the legs and the sites of the test, whatever the
// field, and its assignments are the choices of a letter of its alphabet at
// each variable of the test, which do not depend on K.
var WindowTestBodyShape = windowTestBodyShapeThm{family.Add(registry.ProofEntry{
	Name: "WindowTestBodyShape",
	Key:  "prop_68510864b0ea9ecc",
	Build: family.Theorem(
		"∀K:field_ops(A). ∀T:window_test. "+
			"    window_test_body(K, T).arity = T.arity ∧ "+
			"    window_test_body(K, T).alphabet = T.alphabet ∧ "+
			"    window_test_body(K, T).sector = T.sector ∧ "+
			"    window_test_body(K, T).legs = T.legs ∧ "+
			"    window_test_body(K, T).site = T.site ∧ "+
			"    cone_assignments(window_test_body(K, T)) = "+
			"    indexed_functions({i:num | i < T.arity}, λi:num. 0, T.alphabet)",
		func(a *Argument, K *Expr[FieldOps[A]], T *Expr[WindowTest]) {
			a.Show(
				"each field is read off the context the definition builds, and "+
					"the assignments are the choices of letters at its variables",
				Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(WindowTestBodyDef)),
				Basic())
		}),
})}

// bodyShape holds the clauses of WindowTestBodyShape at a field and a test.
type bodyShape struct {
	arity             Fact // the body has the arity of the test
	alphabet          Fact // its alphabets
	sector            Fact // its sectors
	legs              Fact // its legs
	site              Fact // its sites
	assignmentsOfTest Fact // and its assignments are those of the test
}

// bodyShapeClauses reads apart the clauses of WindowTestBodyShape at a field and a test.
func bodyShapeClauses(a *Argument, shape Fact) bodyShape {
	c := a.Conjuncts(
		shape,
		"the body has the arity of the test",
		"its alphabets",
		"its sectors",
		"its legs",
		"its sites",
		"and the assignments of the test")
	return bodyShape{
		arity:             c[0],
		alphabet:          c[1],
		sector:            c[2],
		legs:              c[3],
		site:              c[4],
		assignmentsOfTest: c[5],
	}
}

// WindowTestBodyWord — at each assignment the body of a test over a field K
// is a word on its legs: the leg j carries the label of the value it taps,
// in the format whose labels on that leg are those of the values the leg
// taps at the assignments of the test. Beyond the legs the format is the one
// zero label and the letters vanish, so every letter of the word lies in the
// format; and the format is finite on each leg when the test has finitely
// many assignments, the labels of a leg being an image of them.
var WindowTestBodyWord = windowTestBodyWordThm{family.Add(registry.ProofEntry{
	Name: "WindowTestBodyWord",
	Key:  "prop_7392482effd45c8e",
	Reading: "The body at an assignment is a word in the form the laws of words take one: " +
		"its format is the zero label beyond the legs, where its letters vanish, and holds " +
		"every letter. The first and the third clause hold at every x and are stated at the " +
		"assignments. Only the last clause asks that the test have finitely many assignments.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀T:window_test.",
		Conclusion: "(∀x:(num → num). " +
			"    x ∈ cone_assignments(window_test_body(K, T)) ⇒ " +
			"    window_test_body(K, T).body(x) = site_word(field_ring(K), «labels», «letters»(x))) ∧ " +
			"(∀j:num. window_test_body(K, T).legs ≤ j ⇒ «labels»(j) = {λk:num. 0}) ∧ " +
			"(∀x:(num → num). ∀j:num. " +
			"    x ∈ cone_assignments(window_test_body(K, T)) ∧ window_test_body(K, T).legs ≤ j ⇒ " +
			"    «letters»(x, j) = λk:num. 0) ∧ " +
			"(∀x:(num → num). ∀j:num. " +
			"    x ∈ cone_assignments(window_test_body(K, T)) ⇒ «letters»(x, j) ∈ «labels»(j)) ∧ " +
			"(finite(cone_assignments(window_test_body(K, T))) ⇒ " +
			"    ∀j:num. j < window_test_body(K, T).legs ⇒ finite(«labels»(j)))",
		Abbrev: Abbrev{
			// The assignments of the test; the labels of the leg j, those of the values the
			// leg taps at the assignments; and the letters of the word at the assignment x.
			{Name: "assignments", Text: "indexed_functions({i:num | i < T.arity}, λi:num. 0, T.alphabet)"},
			{Name: "labels", Text: "λj:num. " +
				"    COND(j < T.legs, {number_label(T.tapped(j, y)) | y | y ∈ «assignments»}, {λk:num. 0})"},
			{Name: "letters", Text: "λx:(num → num). λj:num. " +
				"    COND(j < T.legs, number_label(T.tapped(j, x)), λk:num. 0)"},
		},
	}, func(a *Argument, K *Expr[FieldOps[A]], T *Expr[WindowTest]) {
		// An assignment, and a label: each a function on the numbers.
		type assignment = Fun[Nat, Nat]
		type label = Fun[Nat, Nat]

		shape := bodyShapeClauses(a, At(WindowTestBodyShape, K, T))
		a.Do(SplitConjAll(
			Case(
				"at an assignment the body is the word of its letters, as its definition builds it",
				Simp(Fwd(WindowTestBodyDef)),
				Basic()),
			Case(
				"beyond the legs the format is the one zero label",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("j")
					beyond := b.Assume()
					b.Show(
						"the legs of the body are those of the test, and the condition of the leg fails there",
						ByArith(beyond, shape.legs))
				})),
			Case(
				"and the letters vanish",
				Derive(func(b *Argument) {
					b.FixAs[assignment]("x")
					b.FixAs[Nat]("j")
					beyond := b.Assume()
					b.Show(
						"the legs of the body are those of the test, and the condition of the leg fails there",
						ByArith(beyond, shape.legs))
				})),
			Case(
				"every letter of the word lies in the format",
				Derive(func(b *Argument) {
					b.FixAs[assignment]("x")
					b.FixAs[Nat]("j")
					inside := b.Assume()
					b.Cases(b.TermAs[Bool]("j < T.legs"))
					b.When(
						"on a leg the letter is the label of the value tapped at x, an assignment of the test",
						func(c *Argument, leg Fact) {
							inTest := c.Have(
								"x is an assignment of the test",
								"x ∈ «assignments»",
								By(inside, shape.assignmentsOfTest))
							letter := c.Have(
								"the letter there",
								"«letters»(x, j) = number_label(T.tapped(j, x))",
								ByArith(leg))
							format := c.Have(
								"and the format there",
								"«labels»(j) = {number_label(T.tapped(j, y)) | y | y ∈ «assignments»}",
								ByArith(leg))
							c.Show(
								"x is one of those assignments",
								letter.Rw(),
								format.Rw(),
								BySets(inTest))
						})
					b.Otherwise(
						"beyond the legs the letter is the zero label, the one label of the format there",
						func(c *Argument, beyond Fact) {
							letter := c.Have(
								"the letter there",
								"«letters»(x, j) = λk:num. 0",
								ByArith(beyond))
							format := c.Have(
								"and the format there",
								"«labels»(j) = {λk:num. 0}",
								ByArith(beyond))
							c.Show(
								"the zero label is the one label of the format",
								letter.Rw(),
								format.Rw(),
								BySets())
						})
				})),
			Case(
				"with finitely many assignments, a leg carries finitely many labels",
				Derive(func(b *Argument) {
					finiteBody := b.Assume()
					b.FixAs[Nat]("j")
					leg := b.Assume()
					finiteTest := b.Have(
						"the test has finitely many assignments",
						"finite(«assignments»)",
						By(finiteBody, shape.assignmentsOfTest))
					legOfTest := b.Have(
						"the leg is a leg of the test",
						"j < T.legs",
						ByArith(leg, shape.legs))
					b.Show(
						"the labels of the values tapped there, the image of the assignments",
						By(
							legOfTest,
							finiteTest,
							At(set_image.SimpleImage.Inst(TypeBinder.BindA[assignment](), TypeBinder.BindB[label]()),
								b.TermAs[Fun[assignment, label]]("λy:(num → num). number_label(T.tapped(j, y))"),
								b.TermAs[Set[assignment]]("«assignments»")),
							At(
								finite_set.FiniteImage.Inst(TypeBinder.BindA[assignment](), TypeBinder.BindB[label]()),
								b.TermAs[Fun[assignment, label]]("λy:(num → num). number_label(T.tapped(j, y))"),
								b.TermAs[Set[assignment]]("«assignments»"))))
				}))))
	}),
})}

// bodyWord holds the clauses of WindowTestBodyWord at a field and a test.
type bodyWord struct {
	word      Fact // at an assignment the body is the word of its letters
	zeroLabel Fact // beyond the legs the format is the one zero label
	vanish    Fact // and the letters vanish
	holds     Fact // the format holds every letter of the word
	finite    Fact // and is finite on each leg when the test has finitely many assignments
}

// bodyWordClauses reads apart the clauses of WindowTestBodyWord at a field and a test.
func bodyWordClauses(a *Argument, word Fact) bodyWord {
	c := a.Conjuncts(
		word,
		"at an assignment the body is the word of its letters",
		"beyond its legs the format is the one zero label",
		"and the letters vanish",
		"the format holds every letter of the word",
		"and is finite on each leg when the test has finitely many assignments")
	return bodyWord{
		word:      c[0],
		zeroLabel: c[1],
		vanish:    c[2],
		holds:     c[3],
		finite:    c[4],
	}
}

// WindowTestBodyNonzeroCoefficient — a nonzero coefficient of the body of a
// test sits at the word of its letters: at x the body is the word whose letter
// on the leg j is the label of the value the leg taps at x and whose letters
// beyond the legs vanish, and the coefficient of a word is one at the word and
// zero elsewhere.
var WindowTestBodyNonzeroCoefficient = windowTestBodyNonzeroCoefficientThm{family.Add(registry.ProofEntry{
	Name: "WindowTestBodyNonzeroCoefficient",
	Key:  "prop_5c79f460e23f6fcd",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀T:window_test. ∀x:(num → num). ∀y:(num → num → num).",
		Hypotheses: []string{"window_test_body(K, T).body(x).coeff(y) ≠ K.zero"},
		Conclusion: "y = «letters»(x)",
		Abbrev: Abbrev{
			// The letters of the word of the body at the assignment x.
			{Name: "letters", Text: "λx:(num → num). λj:num. " +
				"    COND(j < T.legs, number_label(T.tapped(j, x)), λk:num. 0)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		T *Expr[WindowTest],
		x *Expr[Fun[Nat, Nat]],
		y *Expr[Fun2[Nat, Nat, Nat]],
		nonzero Fact,
	) {
		atWord := a.Simplified(nonzero, Fwd(WindowTestBodyDef), Fwd(site_tensor.SiteWordDef))
		a.Show(
			"the body at x is the word of the letters, whose coefficient is zero off the word",
			By(atWord))
	}),
})}

// WindowTestBodyContext — the body of a test, read over any field, is a cone
// context once each variable of the test has a finite nonempty alphabet and a
// sector of positive length, its legs stand in the plane and the values it taps
// tell its assignments apart. At an assignment the body is the word of the labels
// of the tapped values, in a format with finitely many labels on each leg, the
// assignments being finitely many; so every truncation is the body itself and
// every n is a level, the legs are separating taps, and the one nonzero
// coefficient, which is one, decays at any rate, no leg being infinite.
var WindowTestBodyContext = windowTestBodyContextThm{family.Add(registry.ProofEntry{
	Name: "WindowTestBodyContext",
	Key:  "prop_41b5a7c50994db05",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀T:window_test.",
		Hypotheses: []string{
			"field_on(K)",
			"∀i:num. " +
				"    i < T.arity ⇒ finite(T.alphabet(i)) ∧ T.alphabet(i) ≠ ∅ ∧ fst(T.sector(i)) < snd(T.sector(i))",
			"∀j:num. j < T.legs ⇒ T.site(j) ∈ vec_plane",
			"∀x y:(num → num). " +
				"    x ∈ «assignments» ∧ " +
				"    y ∈ «assignments» ∧ " +
				"    (∀j:num. j < T.legs ⇒ T.tapped(j, x) = T.tapped(j, y)) ⇒ " +
				"    x = y",
		},
		Conclusion: "cone_context_on(K, ν, window_test_body(K, T))",
		Abbrev: Abbrev{
			// The assignments of the test; the labels of the leg j, those of the values the
			// leg taps at the assignments; and the letters of the word at the assignment x.
			{Name: "assignments", Text: "indexed_functions({i:num | i < T.arity}, λi:num. 0, T.alphabet)"},
			{Name: "labels", Text: "λj:num. " +
				"    COND(j < T.legs, {number_label(T.tapped(j, y)) | y | y ∈ «assignments»}, {λk:num. 0})"},
			{Name: "letters", Text: "λx:(num → num). λj:num. " +
				"    COND(j < T.legs, number_label(T.tapped(j, x)), λk:num. 0)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		T *Expr[WindowTest],
		alphabets, sites, separated Fact,
	) {
		legs := a.TermAs[Set[Nat]]("{j:num | j < T.legs}")
		labels := a.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«labels»")
		shape := bodyShapeClauses(a, At(WindowTestBodyShape, K, T))
		word := bodyWordClauses(a, At(WindowTestBodyWord, K, T))
		finiteAssignments := a.Have(
			"the body has finitely many assignments, a letter of "+
				"a finite alphabet at each of finitely many variables",
			"finite(cone_assignments(window_test_body(K, T)))",
			BySets(
				alphabets,
				shape.assignmentsOfTest,
				indexed_functions.IndexedFunctionsFinite,
				num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("T.arity"))))
		finiteLabels := a.Have(
			"so each leg carries finitely many labels, and past the legs the format is the one zero label",
			"∀j:num. finite(«labels»(j))",
			By(finiteAssignments, word.finite, finite_set.FiniteSing))
		bodies := a.Have(
			"at an assignment the body is the word of its letters, a nonzero tensor on the legs",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(window_test_body(K, T))"},
				Conclusion: "site_tensor_on(field_ring(K), " +
					"    {j:num | j < T.legs}, " +
					"    window_test_body(K, T).body(x)) ∧ " +
					"site_nonzero(field_ring(K), window_test_body(K, T).body(x))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				assignment := b.Assume()
				onLegs := b.Have(
					"on a leg the letter of x is a label of the leg, the format holding every letter of the word",
					"∀i:num. i ∈ {j:num | j < T.legs} ⇒ «letters»(x, i) ∈ «labels»(i)",
					By(assignment, word.holds))
				offLegs := b.Have(
					"off the legs the letter is the zero label",
					"∀i:num. i ∉ {j:num | j < T.legs} ⇒ «letters»(x, i) = λm:num. 0",
					BySets())
				choice := b.Have(
					"so the letters of x are a choice of the legs' labels",
					"«letters»(x) ∈ indexed_functions({j:num | j < T.legs}, λs:num. λm:num. 0, «labels»)",
					BySets(
						onLegs,
						offLegs,
						indexed_functions.IndexedFunctionsDef.At(
							legs, b.TermAs[Fun[Nat, Fun[Nat, Nat]]]("λs:num. λm:num. 0"), labels)))
				one := b.Have(
					"the word's coefficient at its letters is one, which is not zero",
					"site_word(field_ring(K), «labels», «letters»(x)).coeff(«letters»(x)) ≠ K.zero",
					By(site_tensor.SiteWordDef, site_tensor.SiteCoeffDef, field.OneNotZeroOn.Read(isField)))
				b.Show(
					"the body at x is that word, which is on the legs and nonzero there",
					By(
						finiteLabels,
						choice,
						one,
						site_tensor.SiteNonzeroDef,
						num_segment.FiniteBelowStrict.At(b.TermAs[Nat]("T.legs")),
						site_tensor.SiteWordOn.Read(field.RingOn.Read(isField)).At(
							legs, labels, b.TermAs[Fun2[Nat, Nat, Nat]]("«letters»(x)"))))
			}))
		truncations := a.Have(
			"with finitely many labels on every leg, every truncation of the body is the body",
			"∀n:num. ∀x:(num → num). "+
				"    site_truncate(field_ring(K), n, window_test_body(K, T).body(x)) = "+
				"    window_test_body(K, T).body(x)",
			By(finiteLabels, tensor_family.SiteTruncateFinite))
		levels := a.Have(
			"so every n is a level of the body, its truncations being the body itself",
			"∀n:num. cone_level(K, window_test_body(K, T), n)",
			Simp(Fwd(cone_context.ConeLevelDef), Fwd(truncations)),
			By(bodies))
		vanishing := a.Have(
			"the decay of a context sums the indices a coefficient "+
				"shows on the infinite legs: with no such leg the sum is zero",
			"∀y:(num → num → num). Σ_{j<T.legs} COND(finite(«labels»(j)), &0, &y(j, 0)) = &0",
			By(finiteLabels, real_sum.EqZero))
		a.Show(
			"the clauses of a context, read off the body",
			Unfold(cone_context.ConeContextOn),
			SplitConjAll(
				Case(
					"the variables have finite nonempty alphabets and sectors of positive length",
					By(alphabets)),
				Case(
					"the legs stand in the plane",
					By(sites)),
				Case(
					"no leg carries infinitely many labels",
					By(finiteLabels)),
				Case(
					"from 0 on every n is a level",
					Derive(func(b *Argument) {
						b.Take(b.TermAs[Nat]("0"))
						b.Show(
							"every n is a level, the truncations of the body being the body",
							By(levels))
					})),
				Case(
					"the legs read the tapped numbers, which tell the assignments apart",
					Derive(func(b *Argument) {
						b.Take(legs)
						b.Take(b.TermAs[Fun3[Nat, Fun[Nat, Nat], Nat, Nat]](
							"λj:num. λx:(num → num). number_label(T.tapped(j, x))"))
						b.Do(Unfold(cone_context.ConeSeparatingDef), SplitConjAll(
							Case(
								"they are legs",
								BySets()),
							Case(
								"they carry finitely many labels",
								By(finiteLabels)),
							Case(
								"a nonzero coefficient sits at the letters of the "+
									"assignment, which read the tapped number on each leg",
								Derive(func(c *Argument) {
									c.FixAs[Nat]("j")
									c.FixAs[Fun[Nat, Nat]]("x")
									c.FixAs[Fun2[Nat, Nat, Nat]]("y")
									given := c.Assume()
									atLetters := c.Have(
										"the body at x is the word of its letters, whose coefficient is zero at every other word",
										"y = «letters»(x)",
										By(given))
									leg := c.Have(
										"j is a leg",
										"j < T.legs",
										BySets(given))
									c.Show(
										"so y reads the tapped number on it",
										By(leg, atLetters))
								})),
							Case(
								"the labels of the tapped numbers tell the assignments apart",
								Derive(func(c *Argument) {
									x := c.FixAs[Fun[Nat, Nat]]("x")
									y := c.FixAs[Fun[Nat, Nat]]("y")
									given := c.Assume()
									agree := c.Have(
										"the tapped numbers agree on every leg",
										"∀j:num. j < T.legs ⇒ T.tapped(j, x) = T.tapped(j, y)",
										BySets(given, site_tensor.NumberLabelDef))
									c.Show(
										"so x and y, two assignments of the test, are one",
										By(separated.At(x, y), shape.assignmentsOfTest, agree, given))
								}))))
					})),
				Case(
					"the coefficients decay at the rate 1 with the constant ν(one): "+
						"no leg is infinite, and the one nonzero coefficient is one",
					Derive(func(b *Argument) {
						b.Take(b.TermAs[Real]("&1"))
						b.Take(b.TermAs[Real]("ν(K.one)"))
						b.Do(Unfold(cone_context.ConeDecaysDef), SplitConj(
							Case(
								"the rate is positive",
								ByArith()),
							Case(
								"the coefficient is one at the letters and the decay sums nothing",
								Derive(func(c *Argument) {
									c.FixAs[Fun[Nat, Nat]]("x")
									y := c.FixAs[Fun2[Nat, Nat, Nat]]("y")
									given := c.Assume()
									atLetters := c.Have(
										"a coefficient of the word that is not zero is the one at its letters",
										"y = «letters»(x)",
										By(given))
									c.Show(
										"so the coefficient is one and the bound is ν(one)",
										ByArith(vanishing.At(y), finiteLabels, atLetters))
								}))))
					}))))
	}),
})}

// WindowTestBodyLimitContext — in a rescaled limit system the body of a test is a
// context in the limit: on the large set where the price of an index is a tensor
// functional, its valuation is ultrametric on the field of the index, and the body
// read over that field is a context.
var WindowTestBodyLimitContext = windowTestBodyLimitContextThm{family.Add(registry.ProofEntry{
	Name: "WindowTestBodyLimitContext",
	Key:  "prop_47e07cd8e5ef00bf",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀T:window_test.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"window_test_on(K, Θ, T)",
		},
		Conclusion: "probe_limit_context(rescaled_system(V, Z).filter, " +
			"    «field», " +
			"    «valuation», " +
			"    λz:prod(num, D). window_test_body(«field»(z), T))",
		Abbrev: Abbrev{
			// The assignments of the test.
			{Name: "assignments", Text: "indexed_functions({i:num | i < T.arity}, λi:num. 0, T.alphabet)"},
		},
	}, func(
		a *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		t *Arrow[Nat, Real],
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		K *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		T *Expr[WindowTest],
		rescaled, test Fact,
	) {
		// The scalars of the field of an index.
		type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]

		limit := a.Have(
			"the rescaled system is a limit system of its fields, valuations and prices",
			"probe_limit_system(rescaled_system(V, Z).filter, «field», «valuation», «price»)",
			By(rescaled, tensor_window.RescaledSystemOn, tensor_window.WindowSystemLimit))
		parts := a.Conjuncts(
			a.Unfolded(limit, probe_limit.ProbeLimitSystemDef),
			"its filter is an ultrafilter",
			"its levels grow without bound",
			"on a large set of indices the price is a tensor functional")
		ultra, functionals := parts[0], parts[2]
		clauses := a.Conjuncts(
			a.Unfolded(test, WindowTestOnDef),
			"the variables have finite nonempty alphabets and sectors of positive length with ends in Θ",
			"the legs stand in the plane",
			"the taps tell apart the assignments of the body over K",
			"the masks are read on legs of the test",
			"the windows are read on legs of the test")
		sites := clauses[1]
		variables := a.Have(
			"each variable has a finite nonempty alphabet and a sector of positive length",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < T.arity"},
				Conclusion: "finite(T.alphabet(i)) ∧ T.alphabet(i) ≠ ∅ ∧ fst(T.sector(i)) < snd(T.sector(i))",
			},
			By(clauses[0]))
		separated := a.Have(
			"the taps tell apart the assignments of the test, those of its body over every field",
			Statement{
				Binders: "∀x y:(num → num).",
				Hypotheses: []string{
					"x ∈ «assignments»",
					"y ∈ «assignments»",
					"∀j:num. j < T.legs ⇒ T.tapped(j, x) = T.tapped(j, y)",
				},
				Conclusion: "x = y",
			},
			BySets(clauses[2], At(WindowTestBodyShape, K, T)))
		contexts := a.Have(
			"where the price is a tensor functional the body is a context",
			Statement{
				Binders:    "∀z:prod(num, D).",
				Hypotheses: []string{"tensor_functional(«field»(z), «valuation»(z), «price»(z))"},
				Conclusion: "cone_context_on(«field»(z), «valuation»(z), window_test_body(«field»(z), T))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Prod[Nat, D]]("z")
				functional := b.Assume()
				isField := ultrametric_log_abs.LogAbsField.Read(
					tensor_functional.TensorFunctionalValuation.Read(functional))
				b.Show(
					"the valuation of a tensor functional lives on a field, "+
						"and over a field the body of the test is a context",
					By(
						variables,
						sites,
						separated,
						Read(WindowTestBodyContext, isField).At(b.TermAs[Fun[scalar, Real]]("«valuation»(z)"), T)))
			}))
		wider := a.Have(
			"so the body is a context wherever the price is a tensor functional",
			"{z:prod(num, D) | tensor_functional(«field»(z), «valuation»(z), «price»(z))} ⊆ "+
				"{z:prod(num, D) | cone_context_on(«field»(z), «valuation»(z), window_test_body(«field»(z), T))}",
			BySets(contexts))
		large := a.Have(
			"which is a large set",
			"{z:prod(num, D) | "+
				"    cone_context_on(«field»(z), «valuation»(z), window_test_body(«field»(z), T))} ∈ "+
				"rescaled_system(V, Z).filter",
			By(ultra, functionals, wider, ultrafilter.UltraOnDef))
		a.Show(
			"the body is a context in the limit",
			By(large, probe_limit.ProbeLimitContextDef))
	}),
})}

// WindowTestMoveFields — a test moved to the sites z, the mask tops g and the
// tops h has those for its sites, mask tops and tops, and every other field of
// the test it moves.
var WindowTestMoveFields = windowTestMoveFieldsThm{family.Add(registry.ProofEntry{
	Name: "WindowTestMoveFields",
	Key:  "prop_9322b0a9afb0ff18",
	Build: family.Theorem(Statement{
		Binders: "∀T:window_test. " +
			"∀z:(num → num → real). " +
			"∀g:(num → real). " +
			"∀h:(num → (num → real) → real).",
		Conclusion: "«moved».arity = T.arity ∧ " +
			"«moved».alphabet = T.alphabet ∧ " +
			"«moved».sector = T.sector ∧ " +
			"«moved».legs = T.legs ∧ " +
			"«moved».tapped = T.tapped ∧ " +
			"«moved».site = z ∧ " +
			"«moved».masks = T.masks ∧ " +
			"«moved».mask_leg = T.mask_leg ∧ " +
			"«moved».mask_group = T.mask_group ∧ " +
			"«moved».mask_type = T.mask_type ∧ " +
			"«moved».mask_across = T.mask_across ∧ " +
			"«moved».mask_top = g ∧ " +
			"«moved».windows = T.windows ∧ " +
			"«moved».window_leg = T.window_leg ∧ " +
			"«moved».number = T.number ∧ " +
			"«moved».denominator = T.denominator ∧ " +
			"«moved».window_type = T.window_type ∧ " +
			"«moved».window_across = T.window_across ∧ " +
			"«moved».band = T.band ∧ " +
			"«moved».top = h",
		Abbrev: Abbrev{
			{Name: "moved", Text: "window_test_move(T, z, g, h)"},
		},
	}, func(
		arg *Argument,
		T *Expr[WindowTest],
		z *Arrow2[Nat, Nat, Real],
		g *Arrow[Nat, Real],
		h *Arrow2[Nat, Fun[Nat, Real], Real],
	) {
		arg.Show(
			"each field is read off the record the move builds",
			Simp(Fwd(WindowTestMoveDef)),
			Basic())
	}),
})}

// WindowTestSameVariablesLimitArgument — along an ultrafilter, an admissible
// argument of the bodies of a test T over a family of fields is one of the
// bodies of every test U with the variables of T. Over each field the body of
// U has the variables of the body of T, a body having the arity, the alphabets
// and the sectors of its test, so at every index the argument carries over
// (ProbeArgumentSameVariables); the indices where it is admissible for T are
// then among those where it is for U, and a set that holds a large set is
// large.
var WindowTestSameVariablesLimitArgument = windowTestSameVariablesLimitArgumentThm{family.Add(registry.ProofEntry{
	Name: "WindowTestSameVariablesLimitArgument",
	Key:  "prop_fc6a56bd328ce93c",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀T U:window_test. " +
			"∀X:(D → group_ops(num)). " +
			"∀I:(D → prod(real, real)). " +
			"∀f:(D → (num → num) → num).",
		Hypotheses: []string{
			"ultra_on(V)",
			"window_test_same_variables(T, U)",
			"probe_limit_argument(V, λi:D. window_test_body(K(i), T), X, I, f)",
		},
		Conclusion: "probe_limit_argument(V, λi:D. window_test_body(K(i), U), X, I, f)",
	}, func(
		a *Argument,
		V *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		T, U *Expr[WindowTest],
		X *Arrow[D, GroupOps[Nat]],
		I *Arrow[D, Prod[Real, Real]],
		f *Arrow2[D, Fun[Nat, Nat], Nat],
		ultra, same, limitArgument Fact,
	) {
		variables := a.Simplified(same, Fwd(WindowTestSameVariablesDef))
		bodies := a.Have(
			"over every field the body of U has the variables of the body of T",
			"∀E:field_ops(A). cone_same_variables(window_test_body(E, T), window_test_body(E, U))",
			Derive(func(b *Argument) {
				b.Fix("E")
				b.Show(
					"a body has the arity, the alphabets and the sectors of its test",
					Simp(Fwd(cone_context.ConeSameVariablesDef), Fwd(WindowTestBodyDef)),
					By(variables))
			}))
		pointwise := a.Have(
			"at every index the argument carries over, the bodies having the same variables",
			Statement{
				Binders:    "∀i:D.",
				Hypotheses: []string{"probe_argument(window_test_body(K(i), T), X(i), I(i), f(i))"},
				Conclusion: "probe_argument(window_test_body(K(i), U), X(i), I(i), f(i))",
			},
			Derive(func(b *Argument) {
				b.Fix("i")
				admissible := b.Assume()
				b.Show(
					"an admissible argument of a context is one of every context with the same variables",
					By(bodies, admissible, cone_probe.ProbeArgumentSameVariables))
			}))
		inside := a.Have(
			"so the indices where the argument is admissible for T are among those where it is for U",
			"{i:D | probe_argument(window_test_body(K(i), T), X(i), I(i), f(i))} ⊆ "+
				"{i:D | probe_argument(window_test_body(K(i), U), X(i), I(i), f(i))}",
			BySets(pointwise))
		large := a.Unfolded(limitArgument, probe_limit.ProbeLimitArgumentDef)
		a.Show(
			"a large set is contained in the latter, which is then large",
			Simp(Fwd(probe_limit.ProbeLimitArgumentDef)),
			By(large, inside, ultra, ultrafilter.UltraOnDef))
	}),
})}
