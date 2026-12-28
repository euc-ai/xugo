package marked_system

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeAdjoinAssignments separates an assignment into its restriction to C and the
// assignment of T obtained by filling the first m variables with f. These parts
// determine the original assignment since each remaining variable of T reads a
// distinct new coordinate after those of C.
var ConeAdjoinAssignments = coneAdjoinAssignmentsThm{family.Add(registry.ProofEntry{
	Name: "ConeAdjoinAssignments",
	Key:  "prop_618b2efaa43a6fa8",

	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀T:window_test. " +
			"∀m:num. " +
			"∀f:(num → (num → num) → num).",
		Hypotheses: []string{
			"m ≤ T.arity",
			"∀i:num. ∀x:(num → num). i < m ∧ x ∈ cone_assignments(C) ⇒ f(i, x) ∈ T.alphabet(i)",
		},
		Conclusion: "(∀x:(num → num). " +
			"    x ∈ cone_assignments(«adjoined») ⇒ " +
			"    «old»(x) ∈ cone_assignments(C) ∧ «window»(x) ∈ cone_assignments(window_test_body(K, T))) ∧ " +
			"(∀x y:(num → num). «old»(x) = «old»(y) ∧ «window»(x) = «window»(y) ⇒ x = y)",
		Abbrev: Abbrev{
			{Name: "adjoined", Text: "cone_adjoin(K, C, T, m, f)"},
			{Name: "old", Text: "λx:(num → num). cone_assignment_pull(C.arity, λj:num. j, x)"},
			{Name: "copy", Text: "λi:num. C.arity + i - m"},
			{Name: "window", Text: "λx:(num → num). λi:num. COND(i < m, f(i, «old»(x)), x(«copy»(i)))"},
		},
	},
		func(
			a *Argument,
			K *Expr[FieldOps[A]],
			C *Expr[ConeContext[A]],
			T *Expr[WindowTest],
			m *Expr[Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Nat],
			fits, values Fact,
		) {
			admissible := Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				assignment := b.Assume()
				letters := b.Conjuncts(
					b.Simplified(
						assignment,
						Fwd(cone_context.ConeAssignmentsDef),
						Fwd(ConeAdjoinDef),
						Fwd(indexed_functions.IndexedFunctionsDef)),
					"Each variable of the adjoined context receives a letter of its alphabet",
					"All later coordinates are zero")
				oldLetters := b.Have(
					"The variables of C keep their alphabets",
					"∀i:num. i < C.arity ⇒ x(i) ∈ C.alphabet(i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						inside := c.Assume()
						c.Show(
							"Read the letter at the same index",
							ByArith(inside, letters[0].At(i)))
					}))
				old := b.Have(
					"Restricting x and padding by zero gives an assignment of C",
					"«old»(x) ∈ cone_assignments(C)",
					Simp(
						Fwd(cone_context.ConeAssignmentsDef),
						Fwd(cone_context.ConeAssignmentPullDef),
						Fwd(indexed_functions.IndexedFunctionsDef)),
					BySets(Normalized, oldLetters))
				windowLetters := b.Have(
					"Each window variable receives a letter of its alphabet",
					"∀i:num. i < T.arity ⇒ «window»(x, i) ∈ T.alphabet(i)",
					Derive(func(c *Argument) {
						i := c.FixAs[Nat]("i")
						inside := c.Assume()
						c.Cases(c.TermAs[Bool]("i < m"))
						c.When(
							"The prefix reads f on the restriction to C",
							func(d *Argument, prefix Fact) {
								d.Show(
									"Apply the alphabet condition on f",
									By(prefix, old, values.At(i, d.TermAs[Fun[Nat, Nat]]("«old»(x)"))))
							})
						c.Otherwise(
							"The remaining variables have fresh copies",
							func(d *Argument, fresh Fact) {
								position := d.Have(
									"The copy lies after C's variables and has window index i",
									"«copy»(i) < C.arity + (T.arity - m) ∧ ¬(«copy»(i) < C.arity) ∧ «copy»(i) - C.arity + m = i",
									ByArith(fresh, inside))
								d.Show(
									"Read x at the copy",
									By(fresh, position, letters[0].At(d.TermAs[Nat]("«copy»(i)"))))
							})
					}))
				padding := b.Have(
					"The window assignment vanishes past T's variables",
					"∀i:num. ¬(i < T.arity) ⇒ «window»(x, i) = 0",
					Derive(func(c *Argument) {
						c.FixAs[Nat]("i")
						outside := c.Assume()
						c.Show(
							"Since the prefix fits in T, this index reads the zero padding of x",
							ByArith(outside, fits, letters[1].At(c.TermAs[Nat]("«copy»(i)"))))
					}))
				b.Show(
					"Both parts respect their alphabets and padding",
					SplitConj(
						Case(
							"The restriction to C",
							By(old)),
						Case(
							"The assignment of the window body",
							Simp(
								Fwd(cone_context.ConeAssignmentsDef),
								Fwd(window_product_formula.WindowTestBodyDef),
								Fwd(indexed_functions.IndexedFunctionsDef)),
							BySets(Normalized, windowLetters, padding))))
			})
			unique := Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Nat]]("x")
				b.FixAs[Fun[Nat, Nat]]("y")
				parts := b.Conjuncts(
					b.Assume(),
					"The restrictions to C agree",
					"The window assignments agree")
				b.Show(
					"Recover every coordinate v",
					Funext(),
					Derive(func(c *Argument) {
						c.FixAs[Nat]("v")
						c.Cases(c.TermAs[Bool]("v < C.arity"))
						c.When(
							"On C's variables the pullback reads v",
							func(d *Argument, inside Fact) {
								d.Show(
									"Use equality of the restrictions",
									By(inside, parts[0], cone_context.ConeAssignmentPullDef))
							})
						c.Otherwise(
							"Every later coordinate is read by the window",
							func(d *Argument, later Fact) {
								_, index := d.LetAs[Nat]("i", "m + (v - C.arity)")
								back := d.Have(
									"The window reads v at i beyond its prefix",
									"¬(i < m) ∧ «copy»(i) = v",
									ByArith(later, index))
								d.Show(
									"Use equality of the window assignments at i",
									By(parts[1], back))
							})
					}))
			})
			a.Show(
				"Separate assignments and recover them from their parts",
				SplitConj(
					Case(
						"Both parts are assignments",
						admissible),
					Case(
						"Their values determine the original assignment",
						unique)))
		}),
})}

// ConeAdjoinOnto — lift a window assignment whose prefix is realized on C.
// Keep the chosen assignment of C and append the prescribed suffix.
var ConeAdjoinOnto = coneAdjoinOntoThm{family.Add(registry.ProofEntry{
	Name: "ConeAdjoinOnto",
	Key:  "prop_12b7c19a6a44d173",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀C:cone_context(A). " +
			"∀T:window_test. " +
			"∀m:num. " +
			"∀f:(num → (num → num) → num). " +
			"∀y:(num → num).",
		Hypotheses: []string{
			"∃z:(num → num). z ∈ cone_assignments(C) ∧ (∀i:num. i < m ⇒ f(i, z) = y(i))",
			"y ∈ «outputs»",
		},
		Conclusion: "∃x:(num → num). " +
			"    x ∈ cone_assignments(cone_adjoin(K, C, T, m, f)) ∧ " +
			"    (λi:num. COND(i < m, f(i, «old»(x)), x(C.arity + i - m))) = y",
		Abbrev: Abbrev{
			{Name: "outputs", Text: "cone_assignments(window_test_body(K, T))"},
			{Name: "old", Text: "cone_assignment_pull(C.arity, λj:num. j)"},
			{Name: "lift", Text: "λz:(num → num). λi:num. COND(i < C.arity, z(i), y(i - C.arity + m))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		C *Expr[ConeContext[A]],
		T *Expr[WindowTest],
		m *Expr[Nat],
		f *Arrow2[Nat, Fun[Nat, Nat], Nat],
		y *Arrow[Nat, Nat],
		witness, assignment Fact,
	) {
		_, realization := a.UnpackAs[Fun[Nat, Nat]](witness, "z")
		prefix := a.Conjuncts(
			realization,
			"z is an assignment of C",
			"f on z gives the first m letters of y")
		oldLetters := a.Conjuncts(
			a.Simplified(
				prefix[0],
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(indexed_functions.IndexedFunctionsDef)),
			"z uses the alphabets of C",
			"z vanishes beyond the variables of C")
		testLetters := a.Conjuncts(
			a.Simplified(
				assignment,
				Fwd(cone_context.ConeAssignmentsDef),
				Fwd(indexed_functions.IndexedFunctionsDef),
				Fwd(window_product_formula.WindowTestBodyDef),
				Fwd(cone_context.ConeArityDef),
				Fwd(cone_context.ConeAlphabetDef)),
			"y uses the alphabets of T",
			"y vanishes beyond the variables of T")
		letters := a.Have(
			"each variable of the enlarged context receives a letter of its alphabet",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < C.arity + (T.arity - m)"},
				Conclusion: "«lift»(z, i) ∈ COND(i < C.arity, C.alphabet(i), T.alphabet(i - C.arity + m))",
			},
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				active := b.Assume()
				b.Cases(b.TermAs[Bool]("i < C.arity"))
				b.When(
					"an old variable keeps its letter",
					func(c *Argument, old Fact) {
						c.Show(
							"use the letter of z at i",
							By(old, oldLetters[0].At(i)))
					})
				b.Otherwise(
					"an appended variable reads the suffix of y",
					func(c *Argument, added Fact) {
						c.Show(
							"the shifted index lies below the arity of T",
							ByArith(added, active, testLetters[0].At(c.TermAs[Nat]("i - C.arity + m"))))
					})
			}))
		padding := a.Have(
			"the lift vanishes beyond the enlarged context",
			"∀i:num. ¬(i < C.arity + (T.arity - m)) ⇒ «lift»(z, i) = 0",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("i")
				outside := b.Assume()
				b.Show(
					"the shifted index reaches the zero padding of y",
					ByArith(outside, testLetters[1].At(b.TermAs[Nat]("i - C.arity + m"))))
			}))
		projection := a.Have(
			"restricting the lift to C restores z including its zero padding",
			"«old»(«lift»(z)) = z",
			Simp(Fwd(cone_context.ConeAssignmentPullDef)),
			Funext(),
			a.ForEach(func(i *Expr[Nat]) Action { return By(oldLetters[1].At(i)) }))
		a.Take(a.TermAs[Fun[Nat, Nat]]("«lift»(z)"))
		a.Do(SplitConj(
			Case(
				"the lift is an assignment of the enlarged context",
				Simp(
					Fwd(cone_context.ConeAssignmentsDef),
					Fwd(indexed_functions.IndexedFunctionsDef),
					Fwd(ConeAdjoinDef),
					Fwd(cone_context.ConeArityDef),
					Fwd(cone_context.ConeAlphabetDef)),
				By(letters, padding)),
			Case(
				"the test reads y at every index",
				projection.Rw(),
				Funext(),
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]("i")
					b.Cases(b.TermAs[Bool]("i < m"))
					b.When(
						"on the prefix the test reads f on z",
						func(c *Argument, early Fact) {
							c.Show(
								"z realizes the prescribed letter",
								By(early, prefix[1].At(i)))
						})
					b.Otherwise(
						"on the suffix the test reads the appended coordinates",
						func(c *Argument, late Fact) {
							c.Show(
								"the two index shifts cancel",
								ByArith(late))
						})
				}))))
	}),
})}

// ConeAdjoinExtension — filling the first m variables of T with readings of C
// and adjoining the rest extends C along the identity. Joining the two
// assignments embeds the result in the product, where the body of T supplies
// the extra tensor beside the original body.
var ConeAdjoinExtension = coneAdjoinExtensionThm{family.Add(registry.ProofEntry{
	Name: "ConeAdjoinExtension",
	Key:  "prop_7e785fdcd72e20f7",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀C:cone_context(A). " +
			"∀T:window_test. " +
			"∀m:num. " +
			"∀f:(num → (num → num) → num).",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, window_test_body(K, T))",
			"m ≤ T.arity",
			"∀i:num. ∀x:(num → num). i < m ∧ x ∈ cone_assignments(C) ⇒ f(i, x) ∈ T.alphabet(i)",
		},
		Conclusion: "cone_extension(K, ν, C, «adjoined», λi:num. i)",
		Abbrev: Abbrev{
			{Name: "adjoined", Text: "cone_adjoin(K, C, T, m, f)"},
			{Name: "old", Text: "λx:(num → num). cone_assignment_pull(C.arity, λj:num. j, x)"},
			{Name: "copy", Text: "λi:num. C.arity + i - m"},
			{Name: "window", Text: "λx:(num → num). λi:num. COND(i < m, f(i, «old»(x)), x(«copy»(i)))"},
			{Name: "product", Text: "cone_product(K, C, window_test_body(K, T))"},
			{Name: "left", Text: "λx:(num → num). λi:num. COND(i < C.arity, x(i), 0)"},
			{Name: "right", Text: "λx:(num → num). λi:num. x(C.arity + i)"},
			{Name: "body", Text: "λx:(num → num). window_test_body(K, T).body(«window»(x))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		T *Expr[WindowTest],
		m *Expr[Nat],
		f *Arrow2[Nat, Fun[Nat, Nat], Nat],
		valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
		source, frame cone_context.ConeContextFact[on.K],
		fits, values Fact,
	) {
		window := a.TermAs[ConeContext[A]]("window_test_body(K, T)")
		adjoined := a.TermAs[ConeContext[A]]("«adjoined»")
		parts := a.Conjuncts(
			GroupPremises(fits, values, ConeAdjoinAssignments.At(K, C, T, m, f)),
			"The restriction to C and the filled window are admissible",
			"Together they determine the assignment")
		admissible, unique := parts[0], parts[1]
		σ, join := a.LetAs[Fun2[Fun[Nat, Nat], Nat, Nat]](
			"σ", "λx:(num → num). λi:num. COND(i < C.arity, «old»(x, i), «window»(x, i - C.arity))")
		embedded := a.Have(
			"Joining the assignments gives a product assignment with the prescribed projections",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(«adjoined»)"},
				Conclusion: "σ(x) ∈ cone_assignments(«product») ∧ " +
					"«left»(σ(x)) = «old»(x) ∧ " +
					"«right»(σ(x)) = «window»(x)",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				in := b.Assume()
				b.Show(
					"Place the filled window after the variables of C",
					join.Rw(),
					By(
						in,
						admissible.At(x),
						cone_product.ConeProductAssignmentJoin.At(
							K, C, window, b.TermAs[Fun[Nat, Nat]]("«old»(x)"), b.TermAs[Fun[Nat, Nat]]("«window»(x)"))))
			}))
		injective := a.Have(
			"Equal joins give equal assignments",
			"injective_on(cone_assignments(«adjoined»), σ)",
			Unfold(functions.InjectiveOnDef),
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Fun[Nat, Nat]]("y")
				pair := b.Assume()
				b.Show(
					"Both projections agree, so uniqueness applies",
					By(pair, embedded.At(x), embedded.At(y), unique.At(x, y)))
			}))
		bodies := a.Have(
			"The filled window contributes the second tensor",
			"∀x:(num → num). "+
				"    «adjoined».body(x) = site_juxtapose(field_ring(K), C.legs, C.body(«old»(x)), «body»(x))",
			Simp(Fwd(ConeAdjoinDef), Fwd(cone_context.ConeAssignmentPullDef)),
			Basic())
		along := a.Have(
			"The legs and sites agree with the product and the bodies agree along σ",
			"cone_reads_along(«product», «adjoined», σ)",
			Unfold(cone_context.ConeReadsAlongDef),
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				in := b.Assume()
				projections := b.Simplified(embedded, Fwd(cone_context.ConeAssignmentPullDef))
				b.Show(
					"The product reads each tensor at its prescribed assignment",
					By(in, projections.At(x)))
			}))
		alphabets := a.Have(
			"Every variable inherits a finite nonempty alphabet and an ordered sector",
			Statement{
				Binders:    "∀i:num.",
				Hypotheses: []string{"i < «adjoined».arity"},
				Conclusion: "finite(«adjoined».alphabet(i)) ∧ " +
					"«adjoined».alphabet(i) ≠ ∅ ∧ " +
					"fst(«adjoined».sector(i)) < snd(«adjoined».sector(i))",
			},
			Simp(Fwd(ConeAdjoinDef)),
			Derive(func(b *Argument) {
				i := b.FixAs[Nat]("i")
				inside := b.Assume()
				b.Cases(b.TermAs[Bool]("i < C.arity"))
				b.When(
					"An original variable of C",
					func(c *Argument, old Fact) {
						c.Show(
							"Read its data in C",
							By(Normalized, old, cone_context.ConeAlphabets.Read(source).At(i)))
					})
				b.Otherwise(
					"A variable past the filled prefix of T",
					func(c *Argument, fresh Fact) {
						c.Show(
							"Skip the m filled positions in the window",
							ByArith(fresh, inside, cone_context.ConeAlphabets.Read(frame).At(c.TermAs[Nat]("i - C.arity + m"))))
					})
			}))
		context := a.Have(
			"The embedding into the product makes the adjoined object a context",
			"cone_context_on(K, ν, «adjoined»)",
			By(
				valuation,
				source,
				frame,
				cone_product.ConeProductContext.At(K, ν, C, window),
				alphabets,
				embedded,
				injective,
				along,
				cone_context.ConeEmbeddedContext.At(K, ν, a.TermAs[ConeContext[A]]("«product»"), adjoined, σ)))
		prefix := a.Have(
			"The original variables and legs keep their indices and data",
			"C.arity ≤ «adjoined».arity ∧ "+
				"(∀i:num. "+
				"    i < C.arity ⇒ "+
				"    «adjoined».alphabet(i) = C.alphabet(i) ∧ «adjoined».sector(i) = C.sector(i)) ∧ "+
				"C.legs ≤ «adjoined».legs ∧ "+
				"(∀j:num. j < C.legs ⇒ «adjoined».site(j) = C.site(j))",
			Simp(Fwd(ConeAdjoinDef)),
			ByArith())
		coefficients := a.Have(
			"The appended tensor has coefficients in K",
			Statement{
				Binders:    "∀x:(num → num). ∀y:(num → num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(«adjoined»)"},
				Conclusion: "«body»(x).coeff(y) ∈ K.carrier",
			},
			Derive(func(b *Argument) {
				x := b.FixAs[Fun[Nat, Nat]]("x")
				y := b.FixAs[Op[Nat]]("y")
				in := b.Assume()
				b.Show(
					"Use the window context at the filled assignment",
					By(
						in,
						admissible.At(x),
						ultrametric_log_abs.LogAbsField.Read(valuation),
						frame,
						cone_context.ConeCoeffInField.At(K, ν, window, b.TermAs[Fun[Nat, Nat]]("«window»(x)"), y)))
			}))
		a.Show(
			"Juxtaposing the window tensor extends C along the identity",
			By(
				source,
				context,
				prefix,
				bodies,
				coefficients,
				cone_context.ConeJuxtaposeExtension.At(
					K, ν, C, adjoined, a.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("«body»"))))
	}),
})}

// ConeAdjoinTapValue — a tap of a window output has the same value whether
// it is added to the test or read from the recovered window after adjoining.
// Every window assignment lifts, so both taps use the same labels. The two
// bodies then differ only in the grouping of the three tensor factors.
var ConeAdjoinTapValue = coneAdjoinTapValueThm{family.Add(registry.ProofEntry{
	Name: "ConeAdjoinTapValue",
	Key:  "prop_f4bdccfe7d7085c2",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). " +
			"∀ν:(A → real). " +
			"∀p:(site_tensor(A, num → real) → real). " +
			"∀C:cone_context(A). " +
			"∀T:window_test. " +
			"∀m:num. " +
			"∀f:(num → (num → num) → num). " +
			"∀r:((num → num) → num). " +
			"∀h:real.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, window_test_body(K, T))",
			"m ≤ T.arity",
			"∀i:num. ∀x:(num → num). i < m ∧ x ∈ cone_assignments(C) ⇒ f(i, x) ∈ T.alphabet(i)",
			"∀y:(num → num). " +
				"    y ∈ cone_assignments(window_test_body(K, T)) ⇒ " +
				"    ∃z:(num → num). z ∈ cone_assignments(C) ∧ (∀i:num. i < m ⇒ f(i, z) = y(i))",
		},
		Conclusion: "cone_value(K, p, «before») = cone_value(K, p, «after»)",
		Abbrev: Abbrev{
			{Name: "trim", Text: "λx:(num → num). λi:num. COND(i < C.arity, x(i), 0)"},
			{Name: "tapLabels", Text: "λX:cone_context(A). λf:((num → num) → num). λj:num. " +
				"    COND(j = 0, {number_label(f(y)) | y | y ∈ cone_assignments(X)}, {λk:num. 0})"},
			{Name: "tapWord", Text: "λX:cone_context(A). λf:((num → num) → num). λx:(num → num). " +
				"    site_word(field_ring(K), " +
				"        «tapLabels»(X, f), " +
				"        λj:num. COND(j = 0, number_label(f(x)), λk:num. 0))"},
			{Name: "adjoined", Text: "cone_adjoin(K, C, T, m, f)"},
			{Name: "old", Text: "λx:(num → num). cone_assignment_pull(C.arity, λj:num. j, x)"},
			{Name: "copy", Text: "λi:num. C.arity + i - m"},
			{Name: "window", Text: "λx:(num → num). λi:num. COND(i < m, f(i, «old»(x)), x(«copy»(i)))"},
			{Name: "read", Text: "λx:(num → num). r(«window»(x))"},
			{Name: "tapped", Text: "window_test_taps(T, 1, λj:num. r, λj:num. h)"},
			{Name: "before", Text: "cone_adjoin(K, C, «tapped», m, f)"},
			{Name: "after", Text: "cone_tap(K, «adjoined», «read», depth_site(h))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			sameLabels := ctx.Lemma(Statement{
				Binders: "∀X Y:set(num → num). ∀v:((num → num) → num → num). ∀r:((num → num) → num).",
				Hypotheses: []string{
					"∀x:(num → num). x ∈ X ⇒ v(x) ∈ Y",
					"∀y:(num → num). y ∈ Y ⇒ ∃x:(num → num). x ∈ X ∧ v(x) = y",
				},
				Conclusion: "{number_label(r(v(x))) | x | x ∈ X} = {number_label(r(y)) | y | y ∈ Y}",
			},
				func(
					a *Argument,
					X, Y *Expr[Set[Fun[Nat, Nat]]],
					v *Arrow2[Fun[Nat, Nat], Nat, Nat],
					r *Arrow[Fun[Nat, Nat], Nat],
					covers Fact,
				) {
					a.Show(
						"The image of the reading is unchanged under a surjective parametrization",
						BySets(covers))
				})

			associateTap := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(A). " +
					"∀ν:(A → real). " +
					"∀C W:cone_context(A). " +
					"∀u v:(num → num). " +
					"∀r:((num → num) → num). " +
					"∀b:(num → real).",
				Hypotheses: []string{
					"field_on(K)",
					"cone_context_on(K, ν, C)",
					"cone_context_on(K, ν, W)",
					"u ∈ cone_assignments(C)",
					"v ∈ cone_assignments(W)",
				},
				Conclusion: "site_juxtapose(field_ring(K), C.legs, C.body(u), cone_tap(K, W, r, b).body(v)) = " +
					"site_juxtapose(field_ring(K), " +
					"    C.legs + W.legs, " +
					"    site_juxtapose(field_ring(K), C.legs, C.body(u), W.body(v)), " +
					"    «tapWord»(W, r, v))",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[A]],
					ν *Arrow[A, Real],
					C, W *Expr[ConeContext[A]],
					u, v *Arrow[Nat, Nat],
					r *Arrow[Fun[Nat, Nat], Nat],
					b *Arrow[Nat, Real],
					scalar field.FieldFact[on.K],
					source, frame cone_context.ConeContextFact[on.K],
					inC, inW Fact,
				) {
					ring := field.RingOn.Read(scalar)
					R := a.TermAs[RingOps[A]]("field_ring(K)")
					word := a.TermAs[SiteTensor[A, Nat]]("«tapWord»(W, r, v)")
					onLeg := a.Have(
						"The tap contributes a tensor on one leg",
						"site_tensor_on(field_ring(K), {j:num | j < 1}, «tapWord»(W, r, v))",
						By(scalar, frame, inW, cone_tap.ConeTapWord.At(K, ν, W, r)))
					coefficients := a.Have(
						"The two bodies and the tap word have coefficients in the scalar ring",
						"∀y:(num → num → num). "+
							"    C.body(u).coeff(y) ∈ field_ring(K).carrier ∧ "+
							"    W.body(v).coeff(y) ∈ field_ring(K).carrier ∧ "+
							"    «tapWord»(W, r, v).coeff(y) ∈ field_ring(K).carrier",
						Derive(func(c *Argument) {
							y := c.FixAs[Op[Nat]]("y")
							c.Show(
								"Read the body coefficients at the given assignments and the word on its leg",
								By(
									scalar,
									inC,
									inW,
									source,
									frame,
									onLeg,
									cone_context.ConeCoeffInField.At(K, ν, C, u, y),
									cone_context.ConeCoeffInField.At(K, ν, W, v, y),
									ring,
									site_tensor.OnCoeffIn.At(R, c.TermAs[Set[Nat]]("{j:num | j < 1}"), word, y)))
						}))
					a.Show(
						"Regroup the two bodies before appending the tap word",
						Simp(Fwd(cone_tap.ConeTapDef)),
						By(
							coefficients,
							ring,
							tensor_family.SiteJuxtaposeAssoc.At(R, a.TermAs[Nat]("C.legs"), a.TermAs[Nat]("W.legs"),
								a.TermAs[SiteTensor[A, Nat]]("C.body(u)"), a.TermAs[SiteTensor[A, Nat]]("W.body(v)"), word)))
				})

			return ctx.Theorem(headline, func(
				a *Argument,
				K *Expr[FieldOps[A]],
				ν *Arrow[A, Real],
				p *Arrow[SiteTensor[A, Fun[Nat, Real]], Real],
				C *Expr[ConeContext[A]],
				T *Expr[WindowTest],
				m *Expr[Nat],
				f *Arrow2[Nat, Fun[Nat, Nat], Nat],
				r *Arrow[Fun[Nat, Nat], Nat],
				h *Expr[Real],
				scalar field.FieldFact[on.K],
				source, frame cone_context.ConeContextFact[on.K],
				fits, values, prefix Fact,
			) {
				W := a.TermAs[ConeContext[A]]("window_test_body(K, T)")
				depth := a.TermAs[Fun[Nat, Real]]("depth_site(h)")
				variables := a.Have(
					"A tap leaves the variables, alphabets and sectors unchanged",
					"«before».arity = «after».arity ∧ "+
						"«before».alphabet = «after».alphabet ∧ "+
						"«before».sector = «after».sector",
					Simp(Fwd(cone_tap.ConeTapDef), Fwd(ConeAdjoinDef), Fwd(WindowTestTapsDef)),
					Basic())
				sites := a.Have(
					"The two site maps agree even past the last leg, where both return depth h",
					"«before».site = «after».site",
					Funext(),
					Simp(Fwd(cone_tap.ConeTapDef), Fwd(ConeAdjoinDef), Fwd(WindowTestTapsDef)),
					Derive(func(b *Argument) {
						b.FixAs[Nat]("j")
						original := b.Have(
							"The original legs belong to C or to the shifted block of T",
							"j < C.legs + T.legs ⇔ j < C.legs ∨ j - C.legs < T.legs",
							ByArith())
						b.Show(
							"Both site maps split at the same two boundaries",
							By(Normalized, original))
					}))
				parts := a.Have(
					"Each adjoined assignment restricts to C and fills a window assignment",
					Statement{
						Binders:    "∀x:(num → num).",
						Hypotheses: []string{"x ∈ cone_assignments(«adjoined»)"},
						Conclusion: "«old»(x) ∈ cone_assignments(C) ∧ " +
							"«window»(x) ∈ cone_assignments(window_test_body(K, T))",
					},
					By(fits, values, ConeAdjoinAssignments.At(K, C, T, m, f)))
				onto := a.Have(
					"Every window assignment lifts because its prefix is attained",
					Statement{
						Binders:    "∀y:(num → num).",
						Hypotheses: []string{"y ∈ cone_assignments(window_test_body(K, T))"},
						Conclusion: "∃x:(num → num). x ∈ cone_assignments(«adjoined») ∧ «window»(x) = y",
					},
					Derive(func(b *Argument) {
						y := b.FixAs[Fun[Nat, Nat]]("y")
						in := b.Assume()
						b.Show(
							"Lift the prefix and copy the rest of the assignment",
							By(prefix.At(y), in, ConeAdjoinOnto.At(K, C, T, m, f, y)))
					}))
				labels := a.Have(
					"The tap on the recovered window uses exactly the labels of the tap on T",
					"{number_label(«read»(x)) | x | x ∈ cone_assignments(«adjoined»)} = "+
						"{number_label(r(y)) | y | y ∈ cone_assignments(window_test_body(K, T))}",
					By(
						onto,
						parts,
						At(sameLabels, a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(«adjoined»)"),
							a.TermAs[Set[Fun[Nat, Nat]]]("cone_assignments(window_test_body(K, T))"),
							a.TermAs[Fun2[Fun[Nat, Nat], Nat, Nat]]("«window»"), r)))
				before := a.Have(
					"Tapping the test first groups the tap with the window body",
					"∀x:(num → num). "+
						"    «before».body(x) = "+
						"    site_juxtapose(field_ring(K), "+
						"        C.legs, "+
						"        C.body(«old»(x)), "+
						"        cone_tap(K, window_test_body(K, T), r, depth_site(h)).body(«window»(x)))",
					Derive(func(b *Argument) {
						windowTap := b.Have(
							"The body of the augmented test is the tapped window",
							"window_test_body(K, «tapped») = cone_tap(K, window_test_body(K, T), r, depth_site(h))",
							By(field.RingOn.Read(scalar), WindowTestTapBody.At(K, T, r, h)))
						b.Show(
							"Adjoin this body beside the restriction to C",
							windowTap.RwRev(),
							Simp(Fwd(ConeAdjoinDef), Fwd(cone_context.ConeAssignmentPullDef)),
							Basic())
					}))
				after := a.Have(
					"Tapping after adjoining puts the same word beside the two bodies",
					"∀x:(num → num). "+
						"    «after».body(x) = "+
						"    site_juxtapose(field_ring(K), "+
						"        C.legs + window_test_body(K, T).legs, "+
						"        site_juxtapose(field_ring(K), "+
						"            C.legs, "+
						"            C.body(«old»(x)), "+
						"            window_test_body(K, T).body(«window»(x))), "+
						"        «tapWord»(window_test_body(K, T), r, «window»(x)))",
					Simp(Fwd(cone_tap.ConeTapDef)),
					labels.Rw(),
					Simp(Fwd(cone_context.ConeAssignmentPullDef)),
					Basic())
				assignments := a.Have(
					"The extra leg of the test imposes no condition on assignments",
					"cone_assignments(«before») = cone_assignments(«adjoined»)",
					Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(ConeAdjoinDef), Fwd(WindowTestTapsDef)),
					Basic())
				bodies := a.Have(
					"On every assignment the three tensor factors agree up to association",
					"∀x:(num → num). x ∈ cone_assignments(«before») ⇒ «before».body(x) = «after».body(x)",
					assignments.Rw(),
					Derive(func(b *Argument) {
						x := b.FixAs[Fun[Nat, Nat]]("x")
						in := b.Assume()
						b.Show(
							"Regroup at the restriction to C and the filled assignment of T",
							By(
								in,
								parts.At(x),
								source,
								frame,
								before.At(x),
								after.At(x),
								scalar,
								At(associateTap, K, ν, C, W,
									b.TermAs[Fun[Nat, Nat]]("«old»(x)"), b.TermAs[Fun[Nat, Nat]]("«window»(x)"), r, depth)))
					}))
				a.Show(
					"The identity on the common variables identifies the cone values",
					By(
						variables,
						sites,
						bodies,
						cone_value.ConeValueCongruence.At(
							K, p, a.TermAs[ConeContext[A]]("«before»"), a.TermAs[ConeContext[A]]("«after»"))))
			})
		}),
})}
