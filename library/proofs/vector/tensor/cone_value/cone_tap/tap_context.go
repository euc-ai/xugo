// tap_context.go — what one more tap of a context is: the word a tap puts beside the body is a
// nonzero tensor on one leg; the tapped context keeps the variables, alphabets, sectors and
// assignments and has one more leg at the tap's site; its coefficient at a choice of labels is the
// context's where the new leg reads the value and zero elsewhere; it is a context that extends the
// old one, with an explicit tap of the value; and finitely many labels on every leg stay so.

package cone_tap

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeTapWord — the word a tap of the value f puts beside the body of a context C at an assignment
// x: the basis tensor on one leg whose format carries the labels of the values of f on the leg 0
// and the empty label elsewhere, read at the label of f(x). The labels of the values are the image
// of the assignments, finitely many, so the format has finitely many labels on every leg. At an
// assignment the word reads one of them on its leg, so it is a choice of the format's labels and the
// word a tensor on the leg (SiteWordOn), whose coefficient at that choice is one, not zero. And a
// tensor with finitely many labels on every leg is its own truncation (SiteTruncateFinite).
var ConeTapWord = coneTapWordThm{family.Add(registry.ProofEntry{
	Name: "ConeTapWord",
	Key:  "prop_560c1e15100d8c0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C:cone_context(A). ∀f:((num → num) → num).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
		},
		Conclusion: "(∀j:num. finite(«tapLabels»(C, f, j))) ∧ " +
			"(∀x:(num → num). " +
			"    x ∈ cone_assignments(C) ⇒ " +
			"    site_tensor_on(field_ring(K), {j:num | j < 1}, «tapWord»(C, f, x)) ∧ " +
			"    site_nonzero(field_ring(K), «tapWord»(C, f, x))) ∧ " +
			"(∀x:(num → num). ∀n:num. " +
			"    site_truncate(field_ring(K), n, «tapWord»(C, f, x)) = «tapWord»(C, f, x))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		context cone_context.ConeContextFact[on.K],
		f *Arrow[Fun[Nat, Nat], Nat],
	) {
		ring := field.RingOn.Read(isField)
		fieldRing := a.TermAs[RingOps[A]]("field_ring(K)")
		values := a.Have(
			"the labels of the values of f are the image of the assignments",
			"{number_label(f(y)) | y | y ∈ cone_assignments(C)} = "+
				"image(λy:(num → num). number_label(f(y)), cone_assignments(C))",
			BySets())
		finiteValues := a.Have(
			"so they are finitely many, the assignments being so",
			"finite({number_label(f(y)) | y | y ∈ cone_assignments(C)})",
			By(
				values,
				context,
				cone_context.ConeAssignmentsFinite.At(K, ν, C),
				finite_set.FiniteImage.At(
					a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λy:(num → num). number_label(f(y))"),
					a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)"))))
		labels := a.Have(
			"the word's format has finitely many labels on every leg",
			"∀j:num. finite(«tapLabels»(C, f, j))",
			By(finiteValues, finite_set.FiniteSing.At(a.TermAs[Fun[Nat, Nat]]("λk:num. 0"))))
		outside := a.Have(
			"off the one leg the format has the empty label alone",
			"∀s:num. s ∉ {j:num | j < 1} ⇒ «tapLabels»(C, f, s) = {λk:num. 0}",
			ByArith())
		words := a.Have(
			"at each assignment the word is a nonzero tensor on the one leg",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(C)"},
				Conclusion: "site_tensor_on(field_ring(K), {j:num | j < 1}, «tapWord»(C, f, x)) ∧ " +
					"site_nonzero(field_ring(K), «tapWord»(C, f, x))",
			},
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Nat]]("x")
				assignment := c.Assume()
				onLeg := c.Have(
					"on the leg the word reads the label of f(x), one of the labels of the values of f",
					"∀i:num. i ∈ {j:num | j < 1} ⇒ COND(i = 0, number_label(f(x)), λk:num. 0) ∈ «tapLabels»(C, f, i)",
					Derive(func(d *Argument) {
						d.FixAs[Nat]("i")
						below := d.Assume()
						first := d.Have(
							"the one leg below 1 is the leg 0",
							"i = 0",
							ByArith(below))
						d.Show(
							"where the word reads the label of f(x)",
							first.Rw(),
							By(assignment))
					}))
				offLeg := c.Have(
					"off the leg it reads the empty label",
					"∀i:num. i ∉ {j:num | j < 1} ⇒ COND(i = 0, number_label(f(x)), λk:num. 0) = (λk:num. 0)",
					ByArith())
				choice := c.Have(
					"so the word is a choice of the format's labels",
					"(λj:num. COND(j = 0, number_label(f(x)), λk:num. 0)) ∈ "+
						"indexed_functions({j:num | j < 1}, λs:num. λk:num. 0, «tapLabels»(C, f))",
					Simp(Fwd(indexed_functions.IndexedFunctionsDef)),
					By(onLeg, offLeg))
				onOneLeg := c.Have(
					"a basis tensor at a choice of a finite format is a tensor on the leg",
					"site_tensor_on(field_ring(K), {j:num | j < 1}, «tapWord»(C, f, x))",
					By(
						site_tensor.SiteWordOn.At(
							fieldRing,
							c.TermAs[Set[Nat]]("{j:num | j < 1}"),
							c.TermAs[Fun[Nat, Set[Fun[Nat, Nat]]]]("«tapLabels»(C, f)"),
							c.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j = 0, number_label(f(x)), λk:num. 0)")),
						ring,
						num_segment.FiniteBelowStrict.At(c.TermAs[Nat]("1")),
						labels,
						outside,
						choice))
				c.Show(
					"and its coefficient at the word is one, not zero",
					By(
						onOneLeg,
						site_tensor.SiteNonzeroDef,
						site_tensor.SiteWordDef,
						site_tensor.SiteCoeffDef,
						field.OneNotZeroOn.Read(isField)))
			}))
		uncut := a.Have(
			"and, its labels finitely many, every truncation leaves it",
			"∀x:(num → num). ∀n:num. site_truncate(field_ring(K), n, «tapWord»(C, f, x)) = «tapWord»(C, f, x)",
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Nat]]("x")
				n := c.FixAs[Nat]("n")
				c.Show(
					"a tensor with finitely many labels on every leg is its own truncation",
					By(
						labels,
						tensor_family.SiteTruncateFinite.At(
							fieldRing,
							n,
							c.TermAs[SiteTensor[A, Nat]]("«tapWord»(C, f, x)"))))
			}))
		a.Show(
			"the format, the word on its leg and its truncations",
			By(labels, words, uncut))
	}),
})}

// ConeTapStructure — a tap of f at a point b of the plane is a context (ConeTapContext), the labels of
// f's values on the assignments of C are finitely many, as the assignments are, and where the tapped
// body is not zero neither is C's at the labels cut back to C's legs, and the new leg reads f's value.
// At an assignment the tapped body is C's body beside the word of f's value (ConeTapFields), so its
// coefficient at a choice of labels is C's at the cut labels times one where the labels past C's legs
// read f's value and zero elsewhere.
var ConeTapStructure = coneTapStructureThm{family.Add(registry.ProofEntry{
	Name: "ConeTapStructure",
	Key:  "prop_218260810d4b9949",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"b ∈ vec_plane",
		},
		Conclusion: "cone_context_on(K, ν, «tap») ∧ " +
			"finite(«values») ∧ " +
			"(∀x:(num → num). ∀y:(num → num → num). " +
			"    x ∈ cone_assignments(C) ∧ «tap».body(x).coeff(y) ≠ K.zero ⇒ " +
			"    C.body(x).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) ≠ K.zero ∧ " +
			"    y(C.legs) = number_label(f(x)))",
		Abbrev: Abbrev{
			// C with f tapped at b.
			{Name: "tap", Text: "cone_tap(K, C, f, b)"},
			// The labels of f's values on the assignments of C.
			{Name: "values", Text: "{number_label(f(z)) | z | z ∈ cone_assignments(C)}"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		isField, context, bPlane Fact,
	) {
		tappedContext := a.Have(
			"the identity on the variables extends C to its tap, which is so a context",
			"cone_context_on(K, ν, «tap»)",
			By(isField, bPlane, context, ConeTapContext.At(K, ν, C, f, b), cone_context.ConeExtensionContext))
		fields := TapFieldClauses(a, At(ConeTapFields, K, C, f, b))
		finiteValues := a.Have(
			"the labels of f's values are finitely many, the tap's labels on its leg",
			"finite(«values»)",
			By(isField, context, At(ConeTapWord, K, ν, C, f)))
		coefficients := a.Have(
			"a coefficient of the tapped body is C's at the labels "+
				"cut back to C's legs times the word's at the rest",
			"∀x:(num → num). ∀y:(num → num → num). "+
				"    «tap».body(x).coeff(y) = "+
				"    C.body(x).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) * "+
				"    COND((λj:num. y(C.legs + j)) = λj:num. COND(j = 0, number_label(f(x)), λk:num. 0), "+
				"        K.one, "+
				"        K.zero)",
			By(
				fields.Body,
				tensor_family.SiteJuxtaposeDef,
				site_tensor.SiteWordDef,
				site_tensor.SiteCoeffDef,
				field.FieldRingDef,
				module_record.RingOneDef,
				module_record.RingZeroDef))
		nonzero := a.Have(
			"where the tapped body is not zero, neither is C's "+
				"at the cut labels, and the new leg reads f's value",
			Statement{
				Binders: "∀x:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{
					"x ∈ cone_assignments(C)",
					"«tap».body(x).coeff(y) ≠ K.zero",
				},
				Conclusion: "C.body(x).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) ≠ K.zero ∧ " +
					"y(C.legs) = number_label(f(x))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Nat]]("x")
				y := c.FixAs[Fun2[Nat, Nat, Nat]]("y")
				given := c.Assume()
				cut := c.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < C.legs, y(j), λk:num. 0)")
				word := c.Have(
					"the labels past C's legs read f's value, the coefficient being no product with zero",
					"(λj:num. y(C.legs + j)) = λj:num. COND(j = 0, number_label(f(x)), λk:num. 0)",
					Derive(func(d *Argument) {
						off := d.SupposeNot()
						zero := d.Have(
							"else the tapped coefficient is C's times zero",
							"«tap».body(x).coeff(y) = K.zero",
							ByArith(
								isField,
								off,
								coefficients.At(x, y),
								given,
								context,
								cone_context.ConeCoeffInField.At(K, ν, C, x, cut)))
						d.Show(
							"which it is not",
							By(zero, given))
					}))
				cutNonzero := c.Have(
					"so the tapped coefficient is C's at the cut labels, not zero",
					"C.body(x).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) ≠ K.zero",
					ByArith(
						isField,
						word,
						coefficients.At(x, y),
						given,
						context,
						cone_context.ConeCoeffInField.At(K, ν, C, x, cut)))
				newLeg := c.Have(
					"and the labels past C's legs are the word's",
					"∀j:num. y(C.legs + j) = COND(j = 0, number_label(f(x)), λk:num. 0)",
					By(word))
				c.Show(
					"the first of them reads f's value",
					ByArith(cutNonzero, newLeg.At(c.TermAs[Nat]("0"))))
			}))
		a.Show(
			"a context, finitely many labels on the new leg, and what a nonzero coefficient reads",
			By(tappedContext, finiteValues, nonzero))
	}),
})}

// ConeTapFields — a context with one more tap keeps the variables with their alphabets and sectors
// and has one more leg, at b, after the legs of the context at their sites; at an assignment its body
// is the body of the context beside the tap's word, the basis tensor on one leg that carries the label
// of the tapped value among the labels of its values. So it has the assignments of the context and,
// at every radius, its rear words and its rear reference: each is read off the definition of the tap.
var ConeTapFields = coneTapFieldsThm{family.Add(registry.ProofEntry{
	Name: "ConeTapFields",
	Key:  "prop_eb2b5ded3a1ad6d5",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀C:cone_context(A). ∀f:((num → num) → num). ∀b:(num → real).",
		Conclusion: "«tap».arity = C.arity ∧ " +
			"«tap».alphabet = C.alphabet ∧ " +
			"«tap».sector = C.sector ∧ " +
			"«tap».legs = C.legs + 1 ∧ " +
			"«tap».site = (λj:num. COND(j < C.legs, C.site(j), b)) ∧ " +
			"(∀x:(num → num). " +
			"    «tap».body(x) = site_juxtapose(field_ring(K), C.legs, C.body(x), «tapWord»(C, f, x))) ∧ " +
			"cone_assignments(«tap») = cone_assignments(C) ∧ " +
			"(∀r:real. cone_rear_word(«tap», r) = cone_rear_word(C, r)) ∧ " +
			"(∀r:real. cone_rear_reference(«tap», r) = cone_rear_reference(C, r))",
		Abbrev: Abbrev{
			{Name: "tap", Text: "cone_tap(K, C, f, b)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
	) {
		fields := a.Have(
			"the tap keeps the variables with their alphabets and sectors, and adds the leg at b",
			"«tap».arity = C.arity ∧ "+
				"«tap».alphabet = C.alphabet ∧ "+
				"«tap».sector = C.sector ∧ "+
				"«tap».legs = C.legs + 1 ∧ "+
				"«tap».site = (λj:num. COND(j < C.legs, C.site(j), b))",
			Simp(
				Fwd(ConeTapDef),
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeAlphabetDef),
				Fwd(cone_context.ConeSectorDef),
				Fwd(cone_context.ConeLegsDef),
				Fwd(cone_context.ConeSiteDef)),
			Basic())
		body := a.Have(
			"at an assignment its body is the body of the context beside the word",
			"∀x:(num → num). "+
				"    «tap».body(x) = site_juxtapose(field_ring(K), C.legs, C.body(x), «tapWord»(C, f, x))",
			Simp(Fwd(ConeTapDef), Fwd(cone_context.ConeBodyDef)),
			Basic())
		assignments := a.Have(
			"so it has the assignments of the context",
			"cone_assignments(«tap») = cone_assignments(C)",
			Simp(
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(ConeTapDef),
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeAlphabetDef)),
			Basic())
		rearWords := a.Have(
			"its rear words, which read the variables and their sectors",
			"∀r:real. cone_rear_word(«tap», r) = cone_rear_word(C, r)",
			Derive(func(c *Argument) {
				c.FixAs[Real]("r")
				c.Show(
					"assignment by assignment and point by point",
					Funext(),
					Simp(
						Fwd(cone_value.ConeRearWordDef),
						Fwd(ConeTapDef),
						Fwd(cone_context.ConeArityDef),
						Fwd(cone_context.ConeSectorDef)),
					Basic())
			}))
		rearReference := a.Have(
			"and its rear reference, which reads the alphabets and the sectors",
			"∀r:real. cone_rear_reference(«tap», r) = cone_rear_reference(C, r)",
			Simp(
				Fwd(cone_value.ConeRearReferenceDef),
				Fwd(ConeTapDef),
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeAlphabetDef),
				Fwd(cone_context.ConeSectorDef)),
			Basic())
		a.Show(
			"the nine equations together",
			By(fields, body, assignments, rearWords, rearReference))
	}),
})}

// tapFieldsData holds the nine clauses of the fields of a context with one more tap.
type TapFieldsData struct {
	Arity         Fact // the tap has the variables of the context
	Alphabets     Fact // their alphabets
	Sectors       Fact // their sectors
	Legs          Fact // one more leg
	Sites         Fact // at b, after the legs of the context at their sites
	Body          Fact // at an assignment the body of the context beside the tap's word
	Assignments   Fact // the assignments of the context
	RearWords     Fact // its rear words at every radius
	RearReference Fact // and its rear reference there
}

// tapFieldClauses reads the clauses of ConeTapFields at a given tap apart.
func TapFieldClauses(a *Argument, data Fact) TapFieldsData {
	c := a.Conjuncts(
		data,
		"the tap has the variables of the context",
		"their alphabets",
		"their sectors",
		"one more leg",
		"at b, after the legs of the context at their sites",
		"at an assignment the body of the context beside the tap's word",
		"the assignments of the context",
		"its rear words at every radius",
		"and its rear reference there")
	return TapFieldsData{
		Arity:         c[0],
		Alphabets:     c[1],
		Sectors:       c[2],
		Legs:          c[3],
		Sites:         c[4],
		Body:          c[5],
		Assignments:   c[6],
		RearWords:     c[7],
		RearReference: c[8],
	}
}

// ConeTapLabels — the labels of the body of a context with one more tap: at an assignment it carries
// the context's labels on the context's legs, the labels of the tapped value's values on the new leg
// and the empty label past it. The body is the context's beside the tap's word (ConeTapFields), and
// the juxtaposition reads the word's labels past the old legs.
var ConeTapLabels = coneTapLabelsThm{family.Add(registry.ProofEntry{
	Name: "ConeTapLabels",
	Key:  "prop_d6e0ddeca9513bef",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀b:(num → real). " +
			"∀x:(num → num). " +
			"∀j:num.",
		Conclusion: "cone_tap(K, C, f, b).body(x).labels(j) = " +
			"COND(j < C.legs, C.body(x).labels(j), «tapLabels»(C, f, j - C.legs))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		x *Arrow[Nat, Nat],
		j *Expr[Nat],
	) {
		a.Show(
			"the juxtaposition reads the word's labels past the old legs",
			Simp(
				Fwd(TapFieldClauses(a, At(ConeTapFields, K, C, f, b)).Body),
				Fwd(tensor_family.SiteJuxtaposeDef),
				Fwd(site_tensor.SiteWordDef),
				Fwd(site_tensor.SiteLabelsDef)),
			Basic())
	}),
})}

// ConeTapContext — one more tap of the value f at the site b gives a context that extends the old one
// along the identity, with an explicit tap of f at b. At an assignment x the new body is the old body
// beside the word: the basis tensor on one new leg, at b, that carries the label of f(x) among the
// labels of the values of f, finitely many (ConeTapWord). A nonzero coefficient of the new body is the old body's
// coefficient at the old legs, the word's coefficient being one, and the new leg then carries the label
// of f(x): so the new leg is an explicit tap of f at b, the separating taps and the decay are the old
// ones, and the factor of the extension is the word's coefficient, which reads the new leg only. A
// level of the old context is a level of the new one (ConeTapLevel).
var ConeTapContext = coneTapContextThm{family.Add(registry.ProofEntry{
	Name: "ConeTapContext",
	Key:  "prop_3a727a27b3f0fcbd",
	Reading: "Adding a tap of a value to a context gives a context that extends " +
		"it along the identity and has an explicit tap of the value at the new site.",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"b ∈ vec_plane",
		},
		Conclusion: "cone_extension(K, ν, C, cone_tap(K, C, f, b), λi:num. i) ∧ " +
			"cone_explicit_tap(K, cone_tap(K, C, f, b), f, b)",
		Abbrev: Abbrev{
			{Name: "tap", Text: "cone_tap(K, C, f, b)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		tapData := ctx.Lemma(Statement{
			Binders:    "∀K:field_ops(A). ∀C:cone_context(A). ∀f:((num → num) → num). ∀b:(num → real).",
			Hypotheses: []string{"field_on(K)"},
			Conclusion: "cone_assignments(«tap») = cone_assignments(C) ∧ " +
				"«tap».legs = C.legs + 1 ∧ " +
				"(∀j:num. «tap».site(j) = COND(j < C.legs, C.site(j), b)) ∧ " +
				"(∀x:(num → num). ∀j:num. " +
				"    «tap».body(x).labels(j) = " +
				"    COND(j < C.legs, C.body(x).labels(j), «tapLabels»(C, f, j - C.legs))) ∧ " +
				"(∀x:(num → num). ∀y:(num → num → num). " +
				"    «tap».body(x).coeff(y) = " +
				"    C.body(x).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) * " +
				"    «tapWord»(C, f, x).coeff(λj:num. y(C.legs + j))) ∧ " +
				"(∀x:(num → num). ∀z:(num → num → num). «tapWord»(C, f, x).coeff(z) ∈ K.carrier)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			C *Expr[ConeContext[A]],
			f *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
		) {
			fieldRing := field.RingOn.Read(isField)
			fields := TapFieldClauses(a, At(ConeTapFields, K, C, f, b))
			legs := a.Have(
				"it has one more leg, at b, and the old legs at their sites",
				"«tap».legs = C.legs + 1 ∧ (∀j:num. «tap».site(j) = COND(j < C.legs, C.site(j), b))",
				By(fields.Legs, fields.Sites))
			body := a.Have(
				"its body is the old body beside the word, leg by leg and coefficient by coefficient",
				"(∀x:(num → num). ∀j:num. "+
					"    «tap».body(x).labels(j) = "+
					"    COND(j < C.legs, C.body(x).labels(j), «tapLabels»(C, f, j - C.legs))) ∧ "+
					"(∀x:(num → num). ∀y:(num → num → num). "+
					"    «tap».body(x).coeff(y) = "+
					"    C.body(x).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) * "+
					"    «tapWord»(C, f, x).coeff(λj:num. y(C.legs + j)))",
				By(
					fields.Body,
					tensor_family.SiteJuxtaposeDef,
					site_tensor.SiteWordDef,
					site_tensor.SiteLabelsDef,
					site_tensor.SiteCoeffDef))
			word := a.Have(
				"the word's coefficients are one and zero, in K",
				"∀x:(num → num). ∀z:(num → num → num). «tapWord»(C, f, x).coeff(z) ∈ K.carrier",
				By(
					site_tensor.SiteWordDef,
					site_tensor.SiteCoeffDef,
					comm_ring.OneIn.Read(fieldRing),
					comm_ring.ZeroIn.Read(fieldRing)))
			a.Show(
				"the tap read off its fields",
				By(fields.Assignments, legs, body, word))
		})
		coefficient := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C:cone_context(A). " +
				"∀f:((num → num) → num). " +
				"∀b:(num → real). " +
				"∀x:(num → num). " +
				"∀y:(num → num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"x ∈ cone_assignments(C)",
				"«tap».body(x).coeff(y) ≠ K.zero",
			},
			Conclusion: "«tap».body(x).coeff(y) = " +
				"C.body(x).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) ∧ " +
				"C.body(x).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) ≠ K.zero ∧ " +
				"y(C.legs) = number_label(f(x))",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			context Fact,
			f *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			x *Arrow[Nat, Nat],
			assignment Fact,
			y *Arrow2[Nat, Nat, Nat],
			nonzero Fact,
		) {
			tap := tapClauses(a, GroupPremises(isField, At(tapData, K, C, f, b)))
			old := a.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < C.legs, y(j), λk:num. 0)")
			fresh := a.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. y(C.legs + j)")
			oldCoefficient := a.TermAs[A]("C.body(x).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0))")
			wordCoefficient := a.TermAs[A]("«tapWord»(C, f, x).coeff(λj:num. y(C.legs + j))")
			oldIn := a.Have(
				"the old coefficient lies in K",
				"C.body(x).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) ∈ K.carrier",
				By(cone_context.ConeCoeffInField.At(K, ν, C, x, old), isField, context, assignment))
			factors := a.Have(
				"a nonzero product of two elements of K has both factors nonzero",
				"C.body(x).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0)) ≠ K.zero ∧ "+
					"«tapWord»(C, f, x).coeff(λj:num. y(C.legs + j)) ≠ K.zero",
				By(
					nonzero,
					tap.coeff.At(x, y),
					oldIn,
					tap.inField.At(x, fresh),
					At(field.MulEqZeroOn.Read(isField), oldCoefficient, wordCoefficient)))
			ones := a.Have(
				"the word's coefficient is one at the word and zero elsewhere",
				"«tapWord»(C, f, x).coeff(λj:num. y(C.legs + j)) = "+
					"COND((λj:num. y(C.legs + j)) = (λj:num. COND(j = 0, number_label(f(x)), λk:num. 0)), "+
					"    K.one, "+
					"    K.zero)",
				By(site_tensor.SiteWordDef, site_tensor.SiteCoeffDef))
			reads := a.Have(
				"so y reads the word from the new leg on",
				"∀j:num. y(C.legs + j) = COND(j = 0, number_label(f(x)), λk:num. 0)",
				By(factors, ones))
			newLeg := a.Have(
				"at the new leg itself, y carries the label of f(x)",
				"y(C.legs) = number_label(f(x))",
				ByArith(reads.At(a.TermAs[Nat]("0"))))
			a.Show(
				"the word's coefficient is one, so the coefficient is the old one",
				By(
					tap.coeff.At(x, y),
					ones,
					reads,
					factors,
					newLeg,
					oldIn,
					At(ring.MulOneOn.Read(comm_ring.RingOn.Read(field.RingOn.Read(isField))), oldCoefficient)))
		})
		// The decay constants of C serve for the tap. A nonzero coefficient of the tap is the old one
		// at the labels cut back to the old legs; the new leg carries finitely many labels, so the
		// infinite legs of the tap are the infinite old legs, where the labels are the cut ones, and
		// the sum of the indices on them is the old sum.
		tapDecay := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C:cone_context(A). " +
				"∀f:((num → num) → num). " +
				"∀b:(num → real). " +
				"∀e M:real.",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"cone_decays(K, ν, C, e, M)",
			},
			Conclusion: "cone_decays(K, ν, «tap», e, M)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			context Fact,
			f *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			e, M *Expr[Real],
			old Fact,
		) {
			tap := tapClauses(a, GroupPremises(isField, At(tapData, K, C, f, b)))
			legsC := a.TermAs[Nat]("C.legs")
			wordFacts := a.Conjuncts(
				GroupPremises(isField, context, At(ConeTapWord, K, ν, C, f)),
				"the word's format has finitely many labels on every leg",
				"at each assignment the word is a nonzero tensor on the one new leg",
				"and every truncation leaves it")
			newLabels := wordFacts[0]
			bound := a.Have(
				"a nonzero coefficient of the tap sits at labels of numbers on its infinite legs and decays as C's",
				Statement{
					Binders: "∀x:(num → num). ∀y:(num → num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(«tap»)",
						"«tap».body(x).coeff(y) ≠ K.zero",
					},
					Conclusion: "(∀j:num. ¬finite(«tap».body(x).labels(j)) ⇒ y(j) = number_label(y(j, 0))) ∧ " +
						"ν(«tap».body(x).coeff(y)) ≤ " +
						"M - e * Σ_{j<«tap».legs} COND(finite(«tap».body(x).labels(j)), &0, &y(j, 0))",
				},
				Derive(func(d *Argument) {
					x := d.FixAs[Fun[Nat, Nat]]()
					y := d.FixAs[Fun2[Nat, Nat, Nat]]()
					given := d.Assume()
					oldPart := d.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(i < C.legs, y(i), λk:num. 0)")
					below := d.TermAs[Set[Nat]]("{i:num | i < C.legs}")
					assignment := d.Have(
						"x is an assignment of C",
						"x ∈ cone_assignments(C)",
						By(Normalized, given, tap.assignments))
					oldCoefficient := d.Have(
						"the coefficient is the old one at the old part of y, which is not zero",
						"«tap».body(x).coeff(y) = C.body(x).coeff(λi:num. COND(i < C.legs, y(i), λk:num. 0)) ∧ "+
							"C.body(x).coeff(λi:num. COND(i < C.legs, y(i), λk:num. 0)) ≠ K.zero",
						By(At(coefficient, K, ν, C, f, b, x, y), isField, context, assignment, given))
					oldDecay := d.Conjuncts(
						GroupPremises(assignment, oldCoefficient, Read(cone_context.ConeDecaysBound, old).At(x, oldPart)),
						"on an infinite old leg the old part of y carries the label of a number",
						"and the old coefficient decays")
					infiniteOld := d.Have(
						"an infinite leg of the tap is an infinite old leg",
						"∀j:num. ¬finite(«tap».body(x).labels(j)) ⇒ j < C.legs ∧ ¬finite(C.body(x).labels(j))",
						By(tap.labels, newLabels))
					numbers := d.Have(
						"on an infinite leg of the tap, an old leg, y carries the label of a number",
						"∀j:num. ¬finite(«tap».body(x).labels(j)) ⇒ y(j) = number_label(y(j, 0))",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]()
							infiniteLeg := c.Assume()
							oldLeg := c.Have(
								"an infinite old leg",
								"j < C.legs ∧ ¬finite(C.body(x).labels(j))",
								By(infiniteLeg, infiniteOld.At(j)))
							c.Show(
								"where y is its old part",
								By(oldLeg, oldDecay[0].At(j)))
						}))
					oldSum := d.Have(
						"on the old legs the old part of y is y",
						"Σ_{j<C.legs} COND(finite(C.body(x).labels(j)), &0, &COND(j < C.legs, y(j), λk:num. 0, 0)) = "+
							"Σ_{j<C.legs} COND(finite(C.body(x).labels(j)), &0, &y(j, 0))",
						By(real_sum.Congruence.At(
							below,
							d.TermAs[Fun[Nat, Real]](
								"λj:num. COND(finite(C.body(x).labels(j)), &0, &COND(j < C.legs, y(j), λk:num. 0, 0))"),
							d.TermAs[Fun[Nat, Real]]("λj:num. COND(finite(C.body(x).labels(j)), &0, &y(j, 0))"))))
					lastLeg := d.Have(
						"the new leg C.legs comes after the old legs",
						"¬(C.legs < C.legs) ∧ C.legs - C.legs = 0",
						ByArith())
					last := d.Have(
						"the new leg adds nothing, its labels being finitely many",
						"COND(finite(«tap».body(x).labels(C.legs)), &0, &y(C.legs, 0)) = &0",
						By(tap.labels.At(x, legsC), newLabels.At(d.TermAs[Nat]("0")), lastLeg))
					peel := d.Have(
						"the sum over the legs of the tap is the sum over the old legs and the new leg",
						"Σ_{j<C.legs + 1} COND(finite(«tap».body(x).labels(j)), &0, &y(j, 0)) = "+
							"Σ_{j<C.legs} COND(finite(«tap».body(x).labels(j)), &0, &y(j, 0)) + "+
							"COND(finite(«tap».body(x).labels(C.legs)), &0, &y(C.legs, 0))",
						ByArith(real_sum.BelowClauses.At(
							d.TermAs[Fun[Nat, Real]]("λj:num. COND(finite(«tap».body(x).labels(j)), &0, &y(j, 0))"))))
					oldLabels := d.Have(
						"on the old legs the tap carries the old labels",
						"Σ_{j<C.legs} COND(finite(«tap».body(x).labels(j)), &0, &y(j, 0)) = "+
							"Σ_{j<C.legs} COND(finite(C.body(x).labels(j)), &0, &y(j, 0))",
						By(
							tap.labels,
							real_sum.Congruence.At(
								below,
								d.TermAs[Fun[Nat, Real]]("λj:num. COND(finite(«tap».body(x).labels(j)), &0, &y(j, 0))"),
								d.TermAs[Fun[Nat, Real]]("λj:num. COND(finite(C.body(x).labels(j)), &0, &y(j, 0))"))))
					sum := d.Have(
						"so the tap's sum of the indices is the old one",
						"Σ_{j<«tap».legs} COND(finite(«tap».body(x).labels(j)), &0, &y(j, 0)) = "+
							"Σ_{j<C.legs} COND(finite(C.body(x).labels(j)), &0, &y(j, 0))",
						ByArith(tap.legs, peel, oldLabels, last))
					d.Show(
						"the coefficient and its labels on the infinite legs are the old ones, and so is the sum",
						By(numbers, oldDecay[1], oldCoefficient, oldSum, sum))
				}))
			a.Show(
				"the rate is C's, and so is the bound",
				Simp(Fwd(cone_context.ConeDecaysDef)),
				By(Read(cone_context.ConeDecaysRate, old), bound))
		})
		tapIsContext := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). " +
				"∀ν:(A → real). " +
				"∀C:cone_context(A). " +
				"∀f:((num → num) → num). " +
				"∀b:(num → real).",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"b ∈ vec_plane",
			},
			Conclusion: "cone_context_on(K, ν, «tap»)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			context cone_context.ConeContextFact[on.K],
			f *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			plane Fact,
		) {
			tap := tapClauses(a, GroupPremises(isField, At(tapData, K, C, f, b)))
			newLabels := a.Conjuncts(
				GroupPremises(isField, context, At(ConeTapWord, K, ν, C, f)),
				"the word's format has finitely many labels on every leg",
				"at each assignment the word is a nonzero tensor on the one new leg",
				"and every truncation leaves it")[0]
			variables := a.Have(
				"the tap has the variables of C, with their alphabets and sectors",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < «tap».arity"},
					Conclusion: "finite(«tap».alphabet(i)) ∧ " +
						"«tap».alphabet(i) ≠ ∅ ∧ " +
						"fst(«tap».sector(i)) < snd(«tap».sector(i))",
				},
				By(cone_context.ConeAlphabets.Read(context), At(ConeTapFields, K, C, f, b)))
			sites := a.Have(
				"its legs stand in the plane: the old legs at their sites, the new leg at b",
				"∀j:num. j < «tap».legs ⇒ «tap».site(j) ∈ vec_plane",
				Derive(func(c *Argument) {
					j := c.FixAs[Nat]()
					c.Assume()
					c.Cases(c.TermAs[Bool]("j < C.legs"))
					c.When(
						"an old leg stands at its old site",
						func(d *Argument, below Fact) {
							d.Show(
								"in the plane",
								By(tap.sites.At(j), below, cone_context.ConeLegsInPlane.Read(context).At(j)))
						})
					c.Otherwise(
						"the new leg stands at b",
						func(d *Argument, notBelow Fact) {
							d.Show(
								"in the plane",
								By(tap.sites.At(j), notBelow, plane))
						})
				}))
			formats := a.Have(
				"its terms share one format: the old one on the old legs, the word's on the new leg",
				Statement{
					Binders:    "∀x y:(num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«tap»)", "y ∈ cone_assignments(«tap»)"},
					Conclusion: "«tap».body(x).labels = «tap».body(y).labels",
				},
				By(tap.assignments, tap.labels, cone_context.ConeOneFormat.Read(context)))
			infinite := a.Have(
				"an infinite leg of the tap is an old leg, the new leg's labels being finitely many",
				Statement{
					Binders:    "∀x:(num → num). ∀j:num.",
					Hypotheses: []string{"x ∈ cone_assignments(«tap»)", "¬finite(«tap».body(x).labels(j))"},
					Conclusion: "j < «tap».legs",
				},
				Derive(func(c *Argument) {
					x := c.FixAs[Fun[Nat, Nat]]()
					j := c.FixAs[Nat]()
					given := c.Assume()
					below := c.Have(
						"j is an old leg",
						"j < C.legs",
						By(tap.labels.At(x, j), newLabels.At(c.TermAs[Nat]("j - C.legs")), given))
					c.Show(
						"so a leg of the tap",
						ByArith(below, tap.legs))
				}))
			N, level := a.UnpackAs[Nat](cone_context.ConeEventualLevel.Read(context), "N")
			levels := a.Have(
				"every level of C from N on is a level of the tap",
				"∃N:num. ∀n:num. N ≤ n ⇒ cone_level(K, «tap», n)",
				Derive(func(c *Argument) {
					c.Take(N)
					n := c.FixAs[Nat]()
					above := c.Assume()
					c.Show(
						"a level of C is a level of C with one more tap",
						By(isField, context, level.At(n), above, At(ConeTapLevel, K, ν, C, f, b, n)))
				}))
			_, _, taps := a.Unpack2(cone_context.ConeSeparatingTaps.Read(context), "J", "l")
			tapsAreLegs := Read(cone_context.ConeSeparatingLegs, taps)
			separating := a.Have(
				"J and l are separating taps of the tapped context too",
				"cone_separating(K, «tap», J, l)",
				Simp(Fwd(cone_context.ConeSeparatingDef)),
				Derive(func(c *Argument) {
					tapLegs := c.Have(
						"a tap is an old leg, so a leg of the tap",
						"∀j:num. j ∈ J ⇒ j < «tap».legs",
						ByArith(tapsAreLegs, tap.legs))
					finiteTaps := c.Have(
						"on a tap the tap carries the old labels, finitely many",
						"∀j:num. ∀x:(num → num). j ∈ J ∧ x ∈ cone_assignments(«tap») ⇒ finite(«tap».body(x).labels(j))",
						By(tap.assignments, tap.labels, tapsAreLegs, Read(cone_context.ConeSeparatingFinite, taps)))
					tapReads := c.Have(
						"a nonzero coefficient of the tap is an old one at "+
							"the same labels on the old legs, a tap among them",
						Statement{
							Binders: "∀j:num. ∀x:(num → num). ∀y:(num → num → num).",
							Hypotheses: []string{
								"j ∈ J",
								"x ∈ cone_assignments(«tap»)",
								"«tap».body(x).coeff(y) ≠ K.zero",
							},
							Conclusion: "y(j) = l(j, x)",
						},
						Derive(func(d *Argument) {
							j := d.FixAs[Nat]()
							x := d.FixAs[Fun[Nat, Nat]]()
							y := d.FixAs[Fun2[Nat, Nat, Nat]]()
							given := d.Assume()
							assignment := d.Have(
								"x is an assignment of C",
								"x ∈ cone_assignments(C)",
								By(Normalized, given, tap.assignments))
							d.Show(
								"the old coefficient at the old part of y is not zero, and on the tap j that part is y",
								By(
									At(coefficient, K, ν, C, f, b, x, y),
									isField,
									context,
									assignment,
									given,
									tapsAreLegs.At(j),
									Read(cone_context.ConeSeparatingLabel, taps).At(
										j, x, d.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(i < C.legs, y(i), λk:num. 0)"))))
						}))
					c.Show(
						"and the labels on the taps still tell the assignments apart",
						By(tapLegs, finiteTaps, tapReads, Read(cone_context.ConeSeparatingApart, taps), tap.assignments))
				}))
			e, M, decay := a.Unpack2(cone_context.ConeDecay.Read(context), "e", "M")
			a.Show(
				"the seven clauses of a context",
				cone_context.ConeContextOn.Intro(
					Case(
						"the alphabets of the tap are finite",
						By(variables)),
					Case(
						"and not empty",
						By(variables)),
					Case(
						"its sectors have positive length",
						By(variables)),
					Case(
						"its legs stand in the plane",
						By(sites)),
					Case(
						"its terms share one format",
						By(formats)),
					Case(
						"its infinite legs are legs",
						By(infinite)),
					Case(
						"every level of C from N on is a level of it",
						By(levels)),
					Case(
						"J and l are separating taps of it",
						By(Normalized, separating)),
					Case(
						"and e and M are decay constants of it",
						Derive(func(c *Argument) {
							c.Take(e)
							c.Take(M)
							c.Show(
								"the decay of C's coefficients carries to the tap's",
								By(isField, context, decay, At(tapDecay, K, ν, C, f, b, e, M)))
						}))))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			context Fact,
			f *Arrow[Fun[Nat, Nat], Nat],
			b *Arrow[Nat, Real],
			plane Fact,
		) {
			tap := tapClauses(a, GroupPremises(isField, At(tapData, K, C, f, b)))
			tapContext := a.Have(
				"the tap is a context",
				"cone_context_on(K, ν, «tap»)",
				By(At(tapIsContext, K, ν, C, f, b), isField, context, plane))
			variables := a.Have(
				"the tap keeps the variables of C, with their alphabets and sectors",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < C.arity"},
					Conclusion: "i < «tap».arity ∧ «tap».alphabet(i) = C.alphabet(i) ∧ «tap».sector(i) = C.sector(i)",
				},
				By(At(ConeTapFields, K, C, f, b)))
			identity := a.Have(
				"the identity is one-to-one",
				"∀s:set(num). injective_on(s, λi:num. i)",
				By(functions.InjectiveOnDef))
			oldLegs := a.Have(
				"an old leg is a leg of the tap, at its old site",
				"∀j:num. j < C.legs ⇒ j < «tap».legs ∧ «tap».site(j) = C.site(j)",
				Derive(func(c *Argument) {
					j := c.FixAs[Nat]()
					below := c.Assume()
					c.Show(
						"the tap has C.legs + 1 legs, and the old site below C.legs",
						ByArith(below, tap.legs, tap.sites.At(j)))
				}))
			newOnly := a.Have(
				"the word's coefficient reads only the new leg",
				Statement{
					Binders:    "∀x:(num → num). ∀y z:(num → num → num).",
					Hypotheses: []string{"∀j:num. (∀k:num. k < C.legs ⇒ j ≠ k) ⇒ y(j) = z(j)"},
					Conclusion: "«tapWord»(C, f, x).coeff(λj:num. y(C.legs + j)) = " +
						"«tapWord»(C, f, x).coeff(λj:num. z(C.legs + j))",
				},
				Derive(func(c *Argument) {
					c.FixAs[Fun[Nat, Nat]]()
					c.FixAs[Fun2[Nat, Nat, Nat]]()
					c.FixAs[Fun2[Nat, Nat, Nat]]()
					agree := c.Assume()
					shifted := c.Have(
						"y and z agree on the new leg and past it, which are no old legs",
						"∀j:num. y(C.legs + j) = z(C.legs + j)",
						Derive(func(d *Argument) {
							d.FixAs[Nat]()
							apart := d.Have(
								"C.legs + j is no old leg",
								"∀k:num. k < C.legs ⇒ C.legs + j ≠ k",
								ByArith())
							d.Show(
								"so y and z agree there",
								By(agree.At(d.TermAs[Nat]("C.legs + j")), apart))
						}))
					c.Show(
						"so the word's coefficient reads the same",
						By(shifted))
				}))
			body := a.Have(
				"on the old legs the tap carries the old labels, "+
					"and its coefficient is the old one times the word's",
				Statement{
					Binders:    "∀x:(num → num). ∀y:(num → num → num).",
					Hypotheses: []string{"x ∈ cone_assignments(«tap»)"},
					Conclusion: "(∀j:num. " +
						"    j < C.legs ⇒ " +
						"    «tap».body(x).labels(j) = C.body(cone_assignment_pull(C.arity, λi:num. i, x)).labels(j)) ∧ " +
						"«tap».body(x).coeff(y) = " +
						"C.body(cone_assignment_pull(C.arity, λi:num. i, x)).coeff( " +
						"    λj:num. COND(j < C.legs, y(j), λk:num. 0)) * " +
						"«tapWord»(C, f, x).coeff(λj:num. y(C.legs + j))",
				},
				By(tap.assignments, tap.labels, tap.coeff, At(cone_context.ConeAssignmentPullIdentity, C)))
			factor := a.Have(
				"the identity on the old legs and the word's coefficient "+
					"embed the old legs into the tap with a factor",
				"∃w:(num → num). ∃g:((num → num) → (num → num → num) → A). "+
					"    cone_leg_embedding(K, C, «tap», λi:num. i, w, g)",
				Derive(func(c *Argument) {
					c.Take(c.TermAs[Fun[Nat, Nat]]("λj:num. j"))
					c.Take(c.TermAs[Fun2[Fun[Nat, Nat], Fun2[Nat, Nat, Nat], A]](
						"λx:(num → num). λy:(num → num → num). «tapWord»(C, f, x).coeff(λj:num. y(C.legs + j))"))
					c.Show(
						"one-to-one, at the old sites, a factor in K reading "+
							"the new leg only, and the body as the old one times it",
						Simp(Fwd(cone_context.ConeLegEmbeddingDef)),
						By(identity, oldLegs, tap.inField, newOnly, body))
				}))
			extension := a.Have(
				"so the tap extends C along the identity",
				"cone_extension(K, ν, C, «tap», λi:num. i)",
				By(cone_context.ConeExtensionDef, context, tapContext, identity, variables, factor))
			newLeg := a.Have(
				"a nonzero coefficient of the tap carries the label of f(x) on the new leg",
				Statement{
					Binders: "∀x:(num → num). ∀y:(num → num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(«tap»)",
						"«tap».body(x).coeff(y) ≠ K.zero",
					},
					Conclusion: "y(C.legs) = number_label(f(x))",
				},
				Derive(func(c *Argument) {
					x := c.FixAs[Fun[Nat, Nat]]()
					y := c.FixAs[Fun2[Nat, Nat, Nat]]()
					given := c.Assume()
					assignment := c.Have(
						"x is an assignment of C",
						"x ∈ cone_assignments(C)",
						By(Normalized, given, tap.assignments))
					c.Show(
						"a nonzero coefficient of the tap reads the label of f(x) on the new leg",
						By(At(coefficient, K, ν, C, f, b, x, y), isField, context, assignment, given))
				}))
			lastLeg := a.Have(
				"the new leg C.legs is the last leg of the tap, past the old ones",
				"C.legs < C.legs + 1 ∧ ¬(C.legs < C.legs)",
				ByArith())
			explicit := a.Have(
				"the new leg, at b, is an explicit tap of f",
				"cone_explicit_tap(K, «tap», f, b)",
				Simp(Fwd(ConeExplicitTapDef)),
				Derive(func(c *Argument) {
					c.Take(c.TermAs[Nat]("C.legs"))
					c.Show(
						"a leg of the tap at b carrying the label of f(x)",
						By(tap.legs, tap.sites, lastLeg, newLeg))
				}))
			a.Show(
				"an extension along the identity, with an explicit tap of f at the new leg",
				By(extension, explicit))
		})
	}),
})}

// tapDataFacts holds the six clauses of the tap's data, in the order its section in ConeTapContext
// states them.
type tapDataFacts struct {
	assignments Fact // the tap has the assignments of C
	legs        Fact // one more leg
	sites       Fact // at b, the old legs at their sites
	labels      Fact // the old labels on the old legs and the word's on the new leg
	coeff       Fact // a coefficient is the old body's times the word's
	inField     Fact // the word's coefficients lie in K
}

// tapClauses reads the six clauses of the tap's data apart.
func tapClauses(a *Argument, data Fact) tapDataFacts {
	c := a.Conjuncts(
		data,
		"the tap has the assignments of C",
		"one more leg",
		"at b, the old legs at their sites",
		"the old labels on the old legs and the word's on the new leg",
		"a coefficient is the old body's times the word's",
		"the word's coefficients lie in K")
	return tapDataFacts{
		assignments: c[0],
		legs:        c[1],
		sites:       c[2],
		labels:      c[3],
		coeff:       c[4],
		inField:     c[5],
	}
}

// ConeTapFiniteLegs — the legs of a context C with finitely many labels keep finitely many with one more
// tap: the tapped body carries C's labels on C's legs and, on the tap, the labels of the values the
// tapped value takes, finitely many as there are finitely many assignments.
var ConeTapFiniteLegs = coneTapFiniteLegsThm{family.Add(registry.ProofEntry{
	Name: "ConeTapFiniteLegs",
	Key:  "prop_52985320302b684e",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀f:((num → num) → num). " +
			"∀b:(num → real).",
		Hypotheses: []string{
			"cone_context_on(K, ν, C)",
			"cone_finite_legs(C)",
		},
		Conclusion: "cone_finite_legs(cone_tap(K, C, f, b))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		f *Arrow[Fun[Nat, Nat], Nat],
		b *Arrow[Nat, Real],
		context, finiteLegs Fact,
	) {
		fields := TapFieldClauses(a, At(ConeTapFields, K, C, f, b))
		sameAssignments := fields.Assignments
		values := a.Have(
			"the labels of the values of f are the image of the assignments",
			"{number_label(f(y)) | y | y ∈ cone_assignments(C)} = "+
				"image(λy:(num → num). number_label(f(y)), cone_assignments(C))",
			BySets())
		tapLabelsFinite := a.Have(
			"so they are finitely many, the assignments being so",
			"∀j:num. finite(COND(j = 0, {number_label(f(y)) | y | y ∈ cone_assignments(C)}, {λk:num. 0}))",
			By(
				values,
				context,
				At(cone_context.ConeAssignmentsFinite, K, ν, C),
				finite_set.FiniteImage.At(
					a.TermAs[Fun[Fun[Nat, Nat], Fun[Nat, Nat]]]("λy:(num → num). number_label(f(y))"),
					a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(C)")),
				finite_set.FiniteSing.At(a.TermAs[Fun[Nat, Nat]]("λk:num. 0"))))
		tapBody := At(ConeTapLabels, K, C, f, b)
		a.Show(
			"on C's legs C's labels, on the tap the values of f",
			Unfold(cone_context.ConeFiniteLegsDef),
			Derive(func(c *Argument) {
				c.FixAs[Fun[Nat, Nat]]("x")
				c.FixAs[Nat]("j")
				assignment := c.Assume()
				c.Cases(c.TermAs[Bool]("j < C.legs"))
				c.When(
					"on a leg of C, C's finitely many labels",
					func(d *Argument, leg Fact) {
						d.Show(
							"C's legs have finitely many labels",
							By(leg, tapBody, sameAssignments, assignment, finiteLegs, cone_context.ConeFiniteLegsDef))
					})
				c.Otherwise(
					"on the tap, the labels of the values of f",
					func(d *Argument, onTap Fact) {
						d.Show(
							"finitely many",
							By(onTap, tapBody, tapLabelsFinite))
					})
			}))
	}),
})}
