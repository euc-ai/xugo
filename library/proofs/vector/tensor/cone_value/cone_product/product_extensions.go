package cone_product

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeProductExtensions — each factor extends into the product. The first keeps its
// variables and legs. The second shifts past them. Its extra factor is the
// first coefficient on product assignments with empty labels beyond both
// blocks, and zero otherwise.
var ConeProductExtensions = coneProductExtensionsThm{family.Add(registry.ProofEntry{
	Name: "ConeProductExtensions",
	Key:  "prop_bfaad966df969834",
	Build: family.Theorem(Statement{
		Abbrev: Abbrev{
			{Name: "emptyTail", Text: "λy:(num → num → num). ∀j:num. C.legs + D.legs ≤ j ⇒ y(j) = (λk:num. 0)"},
			{Name: "rightCut", Text: "λx:(num → num). λy:(num → num → num). " +
				"    D.body(«right»(x)).coeff(λj:num. COND(j < D.legs, y(C.legs + j), λk:num. 0))"},
		},
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C D:cone_context(A).",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
		},
		Conclusion: "cone_extension(C, cone_product(K, C, D), λi:num. i) ∧ " +
			"cone_extension(D, cone_product(K, C, D), λi:num. C.arity + i)",
	},
		func(a *Argument,
			K *Expr[FieldOps[A]], ν *Arrow[A, Real],
			valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
			C *Expr[ConeContext[A]], left cone_context.ConeContextFact[on.K],
			D *Expr[ConeContext[A]], right cone_context.ConeContextFact[on.K]) {
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			ring := field.RingOn.Read(isField)
			d := productClauses(a, At(ConeProductFields, K, C, D))
			product := a.Have(
				"The product is a context",
				"cone_context_on(K, ν, cone_product(K, C, D))",
				By(valuation, left, right, ConeProductContext))
			a.Do(SplitConj(
				Case(
					"Append D's body to C's body",
					Derive(func(b *Argument) {
						bounds := b.Have(
							"The variables and legs of C fit in the product",
							"C.arity ≤ cone_product(K, C, D).arity ∧ C.legs ≤ cone_product(K, C, D).legs",
							ByArith(d.arity, d.legs))
						variables := b.Have(
							"C's variables retain their alphabets and sectors",
							Statement{
								Binders:    "∀i:num.",
								Hypotheses: []string{"i < C.arity"},
								Conclusion: "cone_product(K, C, D).alphabet(i) = C.alphabet(i) ∧ " +
									"cone_product(K, C, D).sector(i) = C.sector(i)",
							},
							By(d.alphabet, d.sector))
						sites := b.Have(
							"C's legs retain their sites",
							"∀j:num. j < C.legs ⇒ cone_product(K, C, D).site(j) = C.site(j)",
							By(d.site))
						bodies := b.Have(
							"Pulling back along the identity reads exactly the first block",
							Statement{
								Binders:    "∀x:(num → num).",
								Hypotheses: []string{"x ∈ cone_assignments(cone_product(K, C, D))"},
								Conclusion: "cone_product(K, C, D).body(x) = " +
									"site_juxtapose(field_ring(K), " +
									"    C.legs, " +
									"    C.body(cone_assignment_pull(C.arity, λi:num. i, x)), " +
									"    D.body(«right»(x)))",
							},
							Simp(Fwd(cone_context.ConeAssignmentPullDef)),
							By(d.body))
						coefficients := b.Have(
							"The second block is an assignment of D, so the appended coefficients belong to K",
							Statement{
								Binders:    "∀x:(num → num). ∀y:(num → num → num).",
								Hypotheses: []string{"x ∈ cone_assignments(cone_product(K, C, D))"},
								Conclusion: "D.body(«right»(x)).coeff(y) ∈ K.carrier",
							},
							Derive(func(c *Argument) {
								x := c.FixAs[Fun[Nat, Nat]]("x")
								c.FixAs[Op[Nat]]("y")
								given := c.Assume()
								c.Show(
									"Read the coefficient at the second assignment",
									By(given, ConeProductAssignmentParts.At(K, C, D, x), isField, right, cone_context.ConeCoeffInField))
							}))
						b.Show(
							"Juxtaposition gives the extension fixing C's variables",
							By(
								left,
								product,
								bounds,
								variables,
								sites,
								bodies,
								coefficients,
								cone_context.ConeJuxtaposeExtension.At(
									K,
									ν,
									C,
									b.TermAs[ConeContext[A]]("cone_product(K, C, D)"),
									b.TermAs[Fun[Fun[Nat, Nat], SiteTensor[A, Nat]]]("λx:(num → num). D.body(«right»(x))"))))
					})),
				Case(
					"Shift D's variables and legs past C's",
					Unfold(cone_context.ConeExtensionDef),
					SplitConj(
						Case(
							"The shifted variables are distinct and retain their alphabets and sectors",
							Simp(Fwd(functions.InjectiveOnDef)),
							ByArith(right, product)),
						Case(
							"Use C's coefficient on assignments with empty labels past both blocks, and zero elsewhere",
							Witness(a.TermAs[Fun[Nat, Nat]]("λj:num. C.legs + j")),
							Witness(a.TermAs[Fun2[Fun[Nat, Nat], Op[Nat], A]](
								"λx:(num → num). λy:(num → num → num). "+
									"    COND(x ∈ cone_assignments(cone_product(K, C, D)) ∧ «emptyTail»(y), "+
									"        «leftCoeff»(x, y), "+
									"        K.zero)")),
							Unfold(cone_context.ConeLegEmbeddingDef),
							SplitConjAll(
								Case(
									"Addition of C's leg count is injective",
									Simp(Fwd(functions.InjectiveOnDef)),
									ByArith()),
								Case(
									"The translated legs lie at D's sites",
									ByArith()),
								Case(
									"The extra factor always belongs to K",
									Derive(func(b *Argument) {
										x := b.FixAs[Fun[Nat, Nat]]("x")
										b.FixAs[Op[Nat]]("y")
										inField := b.Have(
											"On assignments the first coefficient belongs to K",
											"x ∈ cone_assignments(cone_product(K, C, D)) ⇒ «leftCoeff»(x, y) ∈ K.carrier",
											Derive(func(c *Argument) {
												given := c.Assume()
												c.Show(
													"Read the coefficient at the first assignment",
													By(given, ConeProductAssignmentParts.At(K, C, D, x), isField, left, cone_context.ConeCoeffInField))
											}))
										b.Show(
											"Zero belongs to K as well",
											By(inField, comm_ring.ZeroIn.Read(ring)))
									})),
								Case(
									"The factor depends only on labels outside D's legs",
									Derive(productOutsideRight)),
								Case(
									"The labels and the coefficient restrict to D",
									Derive(func(b *Argument) {
										x := b.FixAs[Fun[Nat, Nat]]("x")
										y := b.FixAs[Op[Nat]]("y")
										given := b.Assume()
										parts := productAssignmentParts(b, given, K, C, D, x)
										pull := b.Have(
											"The second assignment already vanishes beyond D's variables",
											"cone_assignment_pull(D.arity, λi:num. C.arity + i, x) = «right»(x)",
											Simp(Fwd(cone_context.ConeAssignmentPullDef)),
											Funext(),
											Derive(func(c *Argument) {
												letters := c.Simplified(
													parts.right,
													Fwd(cone_context.ConeAssignmentsDef),
													Fwd(indexed_functions.IndexedFunctionsDef))
												c.Show(
													"Truncating the second assignment changes no letter",
													BySets(letters))
											}))
										b.Do(pull.Rw(), SplitConj(
											Case(
												"The shifted legs carry D's labels",
												ByArith()),
											Case(
												"The condition on the unused labels transfers to the extra factor",
												Derive(func(c *Argument) {
													values := c.Have(
														"Both coefficients on the separate blocks belong to K",
														"«leftCoeff»(x, y) ∈ K.carrier ∧ «rightCut»(x, y) ∈ K.carrier",
														By(isField, left, right, parts.left, parts.right, cone_context.ConeCoeffInField))
													shifted := c.Have(
														"The shifted coefficient vanishes unless the labels beyond D's block are empty",
														"«rightCoeff»(x, y) = COND(«emptyTail»(y), «rightCut»(x, y), K.zero)",
														By(
															parts.right,
															cone_context.ConeCoeffShifted.Read(right).At(
																c.TermAs[Fun[Nat, Nat]]("«right»(x)"), y, c.TermAs[Nat]("C.legs"))))
													c.Show(
														"With empty labels the factors commute, and otherwise both products vanish",
														By(shifted, given, values, comm_ring.MulCommOn.Read(ring), comm_ring.MulRightZeroOn.Read(ring)))
												}))))
									})),
							))))))
		}),
})}

// productOutsideRight compares the first block and the labels past the product
// for two choices of labels agreeing outside the shifted legs of D.
func productOutsideRight(a *Argument) {
	a.FixAs[Fun[Nat, Nat]]("x")
	a.FixAs[Op[Nat]]("y")
	a.FixAs[Op[Nat]]("z")
	agree := a.Assume()
	outside := a.Have(
		"The choices agree before and after D's block",
		"∀j:num. j < C.legs ∨ C.legs + D.legs ≤ j ⇒ y(j) = z(j)",
		Derive(func(b *Argument) {
			j := b.FixAs[Nat]("j")
			off := b.Assume()
			b.Show(
				"No leg of D translates to j",
				ByArith(off, agree.At(j)))
		}))
	tail := a.Have(
		"Emptiness beyond the product is the same for both choices",
		"«emptyTail»(y) ⇔ «emptyTail»(z)",
		Derive(func(b *Argument) {
			b.Iff()
			b.Forward(
				"Transfer empty labels from y to z",
				func(c *Argument, empty Fact) {
					j := c.FixAs[Nat]("j")
					past := c.Assume()
					c.Show(
						"At j the two labels coincide",
						By(Normalized, empty.At(j), outside.At(j), past))
				})
			b.Backward(
				"Transfer empty labels from z to y",
				func(c *Argument, empty Fact) {
					j := c.FixAs[Nat]("j")
					past := c.Assume()
					c.Show(
						"At j the two labels coincide",
						By(Normalized, empty.At(j), outside.At(j), past))
				})
		}))
	first := a.Have(
		"The labels restricted to C also coincide",
		"(λj:num. COND(j < C.legs, y(j), λk:num. 0)) = (λj:num. COND(j < C.legs, z(j), λk:num. 0))",
		Funext(),
		By(Normalized, outside))
	a.Show(
		"Both the condition and C's coefficient agree",
		By(tail, first))
}
