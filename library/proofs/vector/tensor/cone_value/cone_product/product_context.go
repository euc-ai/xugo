// product_context.go — the product of two contexts is a context: a common level of the two is a
// level of the product, its assignments are the pairs of assignments, its body at a pair is the two
// bodies side by side, and the axioms of a context pass to it; with the readers of the product's
// clauses and of the parts of its assignments.

package cone_product

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_family"
	"github.com/euc-ai/xugo/library/registry"
)

// ConeProductLevel — a common level of two contexts is a level of their product: at an assignment
// the truncated body of the product is the two truncated bodies side by side
// (ConeProductTruncatedBody), nonzero tensors on their legs, so it is a nonzero tensor on the legs of
// the product.
var ConeProductLevel = coneProductLevelThm{family.Add(registry.ProofEntry{
	Name: "ConeProductLevel",
	Key:  "prop_36d7a301f96907b9",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C D:cone_context(A). ∀n:num.",
		Hypotheses: []string{
			"field_on(K)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
			"cone_level(K, C, n)",
			"cone_level(K, D, n)",
		},
		Conclusion: "cone_level(K, cone_product(K, C, D), n)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		isField field.FieldFact[on.K],
		ν *Arrow[A, Real],
		C *Expr[ConeContext[A]],
		left cone_context.ConeContextFact[on.K],
		D *Expr[ConeContext[A]],
		right cone_context.ConeContextFact[on.K],
		n *Expr[Nat],
		leftLevel, rightLevel Fact,
	) {
		d := productClauses(a, At(ConeProductFields, K, C, D))
		fieldRingTerm := a.TermAs[module_record.RingOps[A]]("field_ring(K)")
		legsC := a.TermAs[Nat]("C.legs")
		legsD := a.TermAs[Nat]("D.legs")
		terms := a.Have(
			"at each assignment the truncated term of the product is a nonzero tensor on its legs",
			Statement{
				Binders:    "∀x:(num → num).",
				Hypotheses: []string{"x ∈ cone_assignments(cone_product(K, C, D))"},
				Conclusion: "site_tensor_on(field_ring(K), " +
					"    {j:num | j < cone_product(K, C, D).legs}, " +
					"    site_truncate(field_ring(K), n, cone_product(K, C, D).body(x))) ∧ " +
					"site_nonzero(field_ring(K), site_truncate(field_ring(K), n, cone_product(K, C, D).body(x)))",
			},
			Derive(func(c *Argument) {
				x := c.FixAs[Fun[Nat, Nat]]("x")
				given := c.Assume()
				pts := productAssignmentParts(c, given, K, C, D, x)
				truncatedLeft := c.TermAs[SiteTensor[A, Nat]]("site_truncate(field_ring(K), n, C.body(«left»(x)))")
				truncatedRight := c.TermAs[SiteTensor[A, Nat]](
					"site_truncate(field_ring(K), n, D.body(«right»(x)))")
				leftTerm := c.Conjuncts(
					GroupPremises(
						pts.left,
						c.Unfolded(leftLevel, cone_context.ConeLevelDef).At(c.TermAs[Fun[Nat, Nat]]("«left»(x)"))),
					"C's truncated term is a tensor on C's legs",
					"and it is nonzero")
				rightTerm := c.Conjuncts(
					GroupPremises(
						pts.right,
						c.Unfolded(rightLevel, cone_context.ConeLevelDef).At(c.TermAs[Fun[Nat, Nat]]("«right»(x)"))),
					"D's truncated term is a tensor on D's legs",
					"and it is nonzero")
				truncation := GroupPremises(
					isField,
					left,
					right,
					given,
					ConeProductTruncatedBody.At(K, ν, C, D, n, x))
				c.Show(
					"it is the two truncated terms side by side, nonzero tensors on their legs",
					By(
						d.legs,
						truncation,
						leftTerm[0],
						leftTerm[1],
						rightTerm[0],
						rightTerm[1],
						field.RingOn.Read(isField),
						field.FieldIntegralDomain.Read(isField),
						tensor_family.SiteJuxtaposeOn.At(fieldRingTerm, legsC, legsD, truncatedLeft, truncatedRight),
						tensor_family.SiteJuxtaposeNonzero.At(fieldRingTerm, legsC, legsD, truncatedLeft, truncatedRight)))
			}))
		a.Show(
			"so n is a level of the product",
			Simp(Fwd(cone_context.ConeLevelDef)),
			By(terms))
	}),
})}

// ConeProductContext — the product of two contexts over K is a context. An assignment of the
// product is a pair of assignments, its first part read off C's variables and its second off the
// variables past them, and a coefficient of the product's body is C's coefficient on C's legs
// times D's on the legs past them. The variables, legs and sites are C's and then D's; a truncation
// of the body is the two truncations side by side, so from past both contexts' levels it is a
// nonzero tensor on the legs; the taps of C on C's legs and those of D on the legs past them
// separate the assignments; and a product of two decaying coefficients decays at the smaller
// rate, ν adding on products.
var ConeProductContext = coneProductContextThm{family.Add(registry.ProofEntry{
	Name: "ConeProductContext",
	Key:  "prop_d622a3ed1bd9160f",
	Build: family.Sections(Statement{
		Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C D:cone_context(A).",
		Hypotheses: []string{
			"ultrametric_log_abs(K, ν)",
			"cone_context_on(K, ν, C)",
			"cone_context_on(K, ν, D)",
		},
		Conclusion: "cone_context_on(K, ν, cone_product(K, C, D))",
		Abbrev: Abbrev{
			{Name: "leftIndices", Text: "λx:(num → num). λy:(num → num → num). " +
				"    Σ_{j<C.legs} COND(finite(C.body(«left»(x)).labels(j)), &0, &COND(j < C.legs, y(j), λk:num. 0, 0))"},
			{Name: "rightIndices", Text: "λx:(num → num). λy:(num → num → num). " +
				"    Σ_{j<D.legs} COND(finite(D.body(«right»(x)).labels(j)), &0, &y(C.legs + j, 0))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		coefficients := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C D:cone_context(A). ∀x:(num → num).",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"cone_context_on(K, ν, D)",
				"x ∈ cone_assignments(cone_product(K, C, D))",
			},
			Conclusion: "(∀y:(num → num → num). " +
				"    «leftCoeff»(x, y) ∈ K.carrier ∧ «rightCoeff»(x, y) ∈ K.carrier) ∧ " +
				"(∀y:(num → num → num). " +
				"    cone_product(K, C, D).body(x).coeff(y) ≠ K.zero ⇒ " +
				"    «leftCoeff»(x, y) ≠ K.zero ∧ «rightCoeff»(x, y) ≠ K.zero)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			left cone_context.ConeContextFact[on.K],
			D *Expr[ConeContext[A]],
			right cone_context.ConeContextFact[on.K],
			x *Arrow[Nat, Nat],
			assignment Fact,
		) {
			d := productClauses(a, At(ConeProductFields, K, C, D))
			pts := productAssignmentParts(a, assignment, K, C, D, x)
			leftPart := a.TermAs[Fun[Nat, Nat]]("«left»(x)")
			rightPart := a.TermAs[Fun[Nat, Nat]]("«right»(x)")
			inField := a.Have(
				"both coefficients are coefficients of contexts at assignments, so lie in K",
				"∀y:(num → num → num). «leftCoeff»(x, y) ∈ K.carrier ∧ «rightCoeff»(x, y) ∈ K.carrier",
				Derive(func(b *Argument) {
					b.FixAs[Fun2[Nat, Nat, Nat]]()
					b.Show(
						"C's body at the first part and D's at the second",
						By(
							cone_context.ConeCoeffInField.At(
								K,
								ν,
								C,
								leftPart,
								b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < C.legs, y(j), λk:num. 0)")),
							cone_context.ConeCoeffInField.At(
								K, ν, D, rightPart, b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. y(C.legs + j)")),
							isField,
							left,
							right,
							pts.left,
							pts.right))
				}))
			nonzero := a.Have(
				"a nonzero product of two elements of K has both factors nonzero",
				Statement{
					Binders:    "∀y:(num → num → num).",
					Hypotheses: []string{"cone_product(K, C, D).body(x).coeff(y) ≠ K.zero"},
					Conclusion: "«leftCoeff»(x, y) ≠ K.zero ∧ «rightCoeff»(x, y) ≠ K.zero",
				},
				Derive(func(b *Argument) {
					y := b.FixAs[Fun2[Nat, Nat, Nat]]()
					given := b.Assume()
					b.Show(
						"the coefficient is C's times D's, both in K",
						By(
							given,
							d.coeff.At(x, y),
							inField.At(y),
							At(
								field.MulEqZeroOn.Read(isField),
								b.TermAs[A]("«leftCoeff»(x, y)"),
								b.TermAs[A]("«rightCoeff»(x, y)"))))
				}))
			a.Show(
				"both coefficients lie in K, and neither vanishes where their product does not",
				By(inField, nonzero))
		})
		taps := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C D:cone_context(A).",
			Hypotheses: []string{
				"field_on(K)",
				"cone_context_on(K, ν, C)",
				"cone_context_on(K, ν, D)",
			},
			Conclusion: "∃J:set(num). ∃l:(num → (num → num) → num → num). " +
				"    cone_separating(K, cone_product(K, C, D), J, l)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			isField field.FieldFact[on.K],
			ν *Arrow[A, Real],
			C *Expr[ConeContext[A]],
			left cone_context.ConeContextFact[on.K],
			D *Expr[ConeContext[A]],
			right cone_context.ConeContextFact[on.K],
		) {
			d := productClauses(a, At(ConeProductFields, K, C, D))
			_, _, leftTaps := a.Unpack2(cone_context.ConeSeparatingTaps.Read(left), "J₁", "l₁")
			_, _, rightTaps := a.Unpack2(cone_context.ConeSeparatingTaps.Read(right), "J₂", "l₂")
			a.Take(a.TermAs[Set[Nat]]("{j:num | j < C.legs ∧ j ∈ J₁ ∨ C.legs ≤ j ∧ j - C.legs ∈ J₂}"))
			a.Take(a.TermAs[Fun2[Nat, Fun[Nat, Nat], Fun[Nat, Nat]]](
				"λj:num. λx:(num → num). COND(j < C.legs, l₁(j, «left»(x)), l₂(j - C.legs, «right»(x)))"))
			tapLegs := a.Have(
				"a tap of C is a leg, and so is the copy of a tap of D past C's legs",
				"∀j:num. j < C.legs ∧ j ∈ J₁ ∨ C.legs ≤ j ∧ j - C.legs ∈ J₂ ⇒ j < cone_product(K, C, D).legs",
				Derive(func(b *Argument) {
					b.FixAs[Nat]()
					tap := b.Assume()
					b.Cases(b.TermAs[Bool]("j < C.legs"))
					b.When(
						"a leg of C",
						func(c *Argument, first Fact) {
							c.Show(
								"lies below the legs",
								ByArith(first, d.legs))
						})
					b.Otherwise(
						"a leg past C's",
						func(c *Argument, second Fact) {
							rightTap := c.Have(
								"j - C.legs is a tap of D, so one of its legs",
								"j - C.legs < D.legs",
								By(tap, second, Read(cone_context.ConeSeparatingLegs, rightTaps).At(c.TermAs[Nat]("j - C.legs"))))
							c.Show(
								"so j lies below the legs",
								ByArith(rightTap, second, d.legs))
						})
				}))
			finiteTaps := a.Have(
				"on a tap the product's body carries C's or D's labels, finitely many",
				Statement{
					Binders: "∀j:num. ∀x:(num → num).",
					Hypotheses: []string{
						"j < C.legs ∧ j ∈ J₁ ∨ C.legs ≤ j ∧ j - C.legs ∈ J₂",
						"x ∈ cone_assignments(cone_product(K, C, D))",
					},
					Conclusion: "finite(cone_product(K, C, D).body(x).labels(j))",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]()
					x := b.FixAs[Fun[Nat, Nat]]()
					given := b.Assume()
					pts := productAssignmentParts(b, given, K, C, D, x)
					b.Cases(b.TermAs[Bool]("j < C.legs"))
					b.When(
						"a tap of C",
						func(c *Argument, first Fact) {
							notSecond := c.Have(
								"j is no leg past C's",
								"¬(C.legs ≤ j)",
								ByArith(first))
							c.Show(
								"carries C's labels at the first part",
								By(
									d.labels.At(x, j),
									first,
									notSecond,
									given,
									Read(cone_context.ConeSeparatingFinite, leftTaps).At(j, c.TermAs[Fun[Nat, Nat]]("«left»(x)")),
									pts.left))
						})
					b.Otherwise(
						"the copy of a tap of D",
						func(c *Argument, second Fact) {
							c.Show(
								"carries D's labels at the second part",
								By(
									d.labels.At(x, j),
									second,
									given,
									Read(cone_context.ConeSeparatingFinite, rightTaps).At(
										c.TermAs[Nat]("j - C.legs"), c.TermAs[Fun[Nat, Nat]]("«right»(x)")),
									pts.right))
						})
				}))
			tapReads := a.Have(
				"a nonzero coefficient of the product's body carries the "+
					"label of C's tap on a tap of C and of D's on a tap of D",
				Statement{
					Binders: "∀j:num. ∀x:(num → num). ∀y:(num → num → num).",
					Hypotheses: []string{
						"j < C.legs ∧ j ∈ J₁ ∨ C.legs ≤ j ∧ j - C.legs ∈ J₂",
						"x ∈ cone_assignments(cone_product(K, C, D))",
						"cone_product(K, C, D).body(x).coeff(y) ≠ K.zero",
					},
					Conclusion: "y(j) = COND(j < C.legs, l₁(j, «left»(x)), l₂(j - C.legs, «right»(x)))",
				},
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]()
					x := b.FixAs[Fun[Nat, Nat]]()
					y := b.FixAs[Fun2[Nat, Nat, Nat]]()
					given := b.Assume()
					pts := productAssignmentParts(b, given, K, C, D, x)
					coefficient := b.Conjuncts(
						GroupPremises(isField, left, right, given, At(coefficients, K, ν, C, D, x)),
						"both coefficients lie in K",
						"neither vanishes where the product does not")
					nonzero := b.Conjuncts(
						GroupPremises(given, coefficient[1].At(y)),
						"C's coefficient is not zero",
						"nor D's")
					b.Cases(b.TermAs[Bool]("j < C.legs"))
					b.When(
						"on a tap of C",
						func(c *Argument, first Fact) {
							notSecond := c.Have(
								"j is no leg past C's",
								"¬(C.legs ≤ j)",
								ByArith(first))
							c.Show(
								"y reads C's tap label at the first part",
								By(
									given,
									first,
									notSecond,
									pts.left,
									nonzero[0],
									Read(cone_context.ConeSeparatingLabel, leftTaps).At(j,
										c.TermAs[Fun[Nat, Nat]]("«left»(x)"),
										c.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. COND(i < C.legs, y(i), λk:num. 0)"))))
						})
					b.Otherwise(
						"on the copy of a tap of D",
						func(c *Argument, second Fact) {
							back := c.Have(
								"the copy of j - C.legs is j",
								"C.legs + (j - C.legs) = j",
								ByArith(second))
							c.Show(
								"y reads D's tap label at the second part",
								By(
									given,
									second,
									back,
									pts.right,
									nonzero[1],
									Read(cone_context.ConeSeparatingLabel, rightTaps).At(c.TermAs[Nat]("j - C.legs"),
										c.TermAs[Fun[Nat, Nat]]("«right»(x)"),
										c.TermAs[Fun2[Nat, Nat, Nat]]("λi:num. y(C.legs + i)"))))
						})
				}))
			separates := a.Have(
				"the labels on the taps tell the assignments apart: C's the first part, D's the second",
				Statement{
					Binders: "∀x y:(num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(cone_product(K, C, D))",
						"y ∈ cone_assignments(cone_product(K, C, D))",
						"∀j:num. " +
							"    j < C.legs ∧ j ∈ J₁ ∨ C.legs ≤ j ∧ j - C.legs ∈ J₂ ⇒ " +
							"    COND(j < C.legs, l₁(j, «left»(x)), l₂(j - C.legs, «right»(x))) = " +
							"    COND(j < C.legs, l₁(j, «left»(y)), l₂(j - C.legs, «right»(y)))",
					},
					Conclusion: "x = y",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]()
					y := b.FixAs[Fun[Nat, Nat]]()
					given := b.Assume()
					ptsX := productAssignmentParts(b, given, K, C, D, x)
					ptsY := productAssignmentParts(b, given, K, C, D, y)
					agreeLeft := b.Have(
						"C's taps carry the same labels at the two first parts",
						"∀j:num. j ∈ J₁ ⇒ l₁(j, «left»(x)) = l₁(j, «left»(y))",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]()
							tap := c.Assume()
							first := c.Have(
								"a tap of C is a leg of C",
								"j < C.legs ∧ ¬(C.legs ≤ j)",
								ByArith(Read(cone_context.ConeSeparatingLegs, leftTaps).At(j), tap))
							c.Show(
								"where the product's taps read C's",
								By(given, tap, first))
						}))
					agreeRight := b.Have(
						"D's taps carry the same labels at the two second parts",
						"∀j:num. j ∈ J₂ ⇒ l₂(j, «right»(x)) = l₂(j, «right»(y))",
						Derive(func(c *Argument) {
							c.FixAs[Nat]()
							tap := c.Assume()
							shifted := c.Have(
								"the copy C.legs + j of the tap j is past C's legs, read back as j",
								"¬(C.legs + j < C.legs) ∧ C.legs ≤ C.legs + j ∧ C.legs + j - C.legs = j",
								ByArith())
							c.Show(
								"where the product's taps read D's",
								By(given, tap, shifted))
						}))
					sameLeft := b.Have(
						"C's taps recover the first part",
						"«left»(x) = «left»(y)",
						By(
							Read(cone_context.ConeSeparatingApart, leftTaps).At(
								b.TermAs[Fun[Nat, Nat]]("«left»(x)"), b.TermAs[Fun[Nat, Nat]]("«left»(y)")),
							ptsX.left,
							ptsY.left,
							agreeLeft))
					sameRight := b.Have(
						"D's taps recover the second part",
						"«right»(x) = «right»(y)",
						By(
							Read(cone_context.ConeSeparatingApart, rightTaps).At(
								b.TermAs[Fun[Nat, Nat]]("«right»(x)"), b.TermAs[Fun[Nat, Nat]]("«right»(y)")),
							ptsX.right,
							ptsY.right,
							agreeRight))
					pointwise := b.Have(
						"so x and y agree at every number",
						"∀i:num. x(i) = y(i)",
						Derive(func(c *Argument) {
							c.FixAs[Nat]()
							c.Cases(c.TermAs[Bool]("i < C.arity"))
							c.When(
								"on a variable of C, the first parts agree",
								func(e *Argument, first Fact) {
									e.Show(
										"at i",
										By(sameLeft, first))
								})
							c.Otherwise(
								"past them, i is C.arity + (i - C.arity), where the second parts agree",
								func(e *Argument, second Fact) {
									back := e.Have(
										"the copy of i - C.arity is i",
										"C.arity + (i - C.arity) = i",
										ByArith(second))
									e.Show(
										"at i",
										By(sameRight, back))
								})
						}))
					b.Show(
						"x and y are the same assignment",
						By(pointwise))
				}))
			a.Show(
				"the taps of C and the copies of the taps of D separate the product",
				Simp(Fwd(cone_context.ConeSeparatingDef)),
				By(tapLegs, finiteTaps, tapReads, separates))
		})
		decay := ctx.Lemma(Statement{
			Binders: "∀K:field_ops(A). ∀ν:(A → real). ∀C D:cone_context(A).",
			Hypotheses: []string{
				"ultrametric_log_abs(K, ν)",
				"cone_context_on(K, ν, C)",
				"cone_context_on(K, ν, D)",
			},
			Conclusion: "∃e M:real. cone_decays(K, ν, cone_product(K, C, D), e, M)",
		}, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
			C *Expr[ConeContext[A]],
			left cone_context.ConeContextFact[on.K],
			D *Expr[ConeContext[A]],
			right cone_context.ConeContextFact[on.K],
		) {
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			d := productClauses(a, At(ConeProductFields, K, C, D))
			_, _, leftDecay := a.Unpack2(cone_context.ConeDecay.Read(left), "e₁", "M₁")
			_, _, rightDecay := a.Unpack2(cone_context.ConeDecay.Read(right), "e₂", "M₂")
			leftRate := Read(cone_context.ConeDecaysRate, leftDecay)
			rightRate := Read(cone_context.ConeDecaysRate, rightDecay)
			e, rate := a.ObtainAs[Real](
				"the smaller of the two rates is a positive rate below both",
				"∃e:real. &0 < e ∧ e ≤ e₁ ∧ e ≤ e₂",
				Derive(func(b *Argument) {
					b.Cases(b.TermAs[Bool]("e₁ ≤ e₂"))
					b.When(
						"e₁ is the smaller",
						func(c *Argument, smaller Fact) {
							c.Take(c.TermAs[Real]("e₁"))
							c.Show(
								"e₁ is positive and at most e₂",
								ByArith(leftRate, smaller))
						})
					b.Otherwise(
						"e₂ is the smaller",
						func(c *Argument, larger Fact) {
							c.Take(c.TermAs[Real]("e₂"))
							c.Show(
								"e₂ is positive and below e₁",
								ByArith(rightRate, larger))
						})
				}))
			a.Take(e)
			a.Take(a.TermAs[Real]("M₁ + M₂"))
			termsNonneg := a.Have(
				"each term of an index sum is zero or the real of a number",
				"∀b:bool. ∀n:num. &0 ≤ COND(b, &0, &n)",
				Derive(func(b *Argument) {
					b.FixAs[Bool]()
					b.FixAs[Nat]()
					b.Cases(b.TermAs[Bool]("b"))
					b.When(
						"zero",
						func(c *Argument, holds Fact) {
							c.Show(
								"is not negative",
								ByArith(holds))
						})
					b.Otherwise(
						"the real of a number",
						func(c *Argument, fails Fact) {
							c.Show(
								"is not negative",
								ByArith(fails))
						})
				}))
			bound := a.Have(
				"a nonzero coefficient of the product's body is a product of a "+
					"nonzero coefficient of C and one of D, and decays at the rate e",
				Statement{
					Binders: "∀x:(num → num). ∀y:(num → num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(cone_product(K, C, D))",
						"cone_product(K, C, D).body(x).coeff(y) ≠ K.zero",
					},
					Conclusion: "(∀j:num. " +
						"    ¬finite(cone_product(K, C, D).body(x).labels(j)) ⇒ y(j) = number_label(y(j, 0))) ∧ " +
						"ν(cone_product(K, C, D).body(x).coeff(y)) ≤ " +
						"M₁ + " +
						"M₂ - " +
						"e * " +
						"Σ_{j<cone_product(K, C, D).legs} COND(finite(cone_product(K, C, D).body(x).labels(j)), &0, &y(j, 0))",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]()
					y := b.FixAs[Fun2[Nat, Nat, Nat]]()
					given := b.Assume()
					pts := productAssignmentParts(b, given, K, C, D, x)
					coefficient := b.Conjuncts(
						GroupPremises(isField, left, right, given, At(coefficients, K, ν, C, D, x)),
						"both coefficients lie in K",
						"neither vanishes where the product does not")
					inField := b.Conjuncts(
						coefficient[0].At(y),
						"C's coefficient lies in K",
						"and D's")
					nonzero := b.Conjuncts(
						GroupPremises(given, coefficient[1].At(y)),
						"C's coefficient is not zero",
						"nor D's")
					leftBound := b.Conjuncts(
						GroupPremises(
							pts.left,
							nonzero[0],
							Read(cone_context.ConeDecaysBound, leftDecay).At(
								b.TermAs[Fun[Nat, Nat]]("«left»(x)"),
								b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. COND(j < C.legs, y(j), λk:num. 0)"))),
						"on an infinite leg of C the first part of y carries the label of a number",
						"and C's coefficient decays")
					rightBound := b.Conjuncts(
						GroupPremises(
							pts.right,
							nonzero[1],
							Read(cone_context.ConeDecaysBound, rightDecay).At(
								b.TermAs[Fun[Nat, Nat]]("«right»(x)"),
								b.TermAs[Fun2[Nat, Nat, Nat]]("λj:num. y(C.legs + j)"))),
						"on an infinite leg of D, y carries the label of a number from C.legs on",
						"and D's coefficient decays")
					numbers := b.Have(
						"on an infinite leg of the product's body, C's or D's, y carries the label of a number",
						"∀j:num. ¬finite(cone_product(K, C, D).body(x).labels(j)) ⇒ y(j) = number_label(y(j, 0))",
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]()
							infinite := c.Assume()
							c.Cases(c.TermAs[Bool]("j < C.legs"))
							c.When(
								"an infinite leg of C",
								func(g *Argument, first Fact) {
									g.Show(
										"where y is its first part",
										By(d.labels.At(x, j), first, infinite, leftBound[0].At(j)))
								})
							c.Otherwise(
								"an infinite leg of D, j - C.legs",
								func(g *Argument, second Fact) {
									back := g.Have(
										"the copy of j - C.legs is j",
										"C.legs + (j - C.legs) = j",
										ByArith(second))
									g.Show(
										"where y is read from C.legs on",
										By(d.labels.At(x, j), second, infinite, back, rightBound[0].At(g.TermAs[Nat]("j - C.legs"))))
								})
						}))
					value := b.Have(
						"ν adds on the product of the two coefficients",
						"ν(cone_product(K, C, D).body(x).coeff(y)) = ν(«leftCoeff»(x, y)) + ν(«rightCoeff»(x, y))",
						By(
							d.coeff.At(x, y),
							ultrametric_log_abs.LogAbsProduct.Read(valuation).AsFact().At(
								b.TermAs[A]("«leftCoeff»(x, y)"),
								b.TermAs[A]("«rightCoeff»(x, y)")),
							inField[0],
							inField[1],
							nonzero[0],
							nonzero[1]))
					indices := b.TermAs[Fun[Nat, Real]](
						"λj:num. COND(finite(cone_product(K, C, D).body(x).labels(j)), &0, &y(j, 0))")
					split := b.Have(
						"the index sum over the product's legs is the sum over C's legs and over those past them",
						"Σ_{j<cone_product(K, C, D).legs} COND(finite(cone_product(K, C, D).body(x).labels(j)), &0, &y(j, 0)) = "+
							"Σ_{j<C.legs} COND(finite(cone_product(K, C, D).body(x).labels(j)), &0, &y(j, 0)) + "+
							"Σ_{j<D.legs} COND(finite(cone_product(K, C, D).body(x).labels(C.legs + j)), &0, &y(C.legs + j, 0))",
						By(d.legs, real_sum.BelowSplit.At(b.TermAs[Nat]("C.legs"), b.TermAs[Nat]("D.legs"), indices)))
					leftSummand := b.TermAs[Fun[Nat, Real]](
						"λj:num. COND(finite(C.body(«left»(x)).labels(j)), &0, &COND(j < C.legs, y(j), λk:num. 0, 0))")
					rightSummand := b.TermAs[Fun[Nat, Real]](
						"λj:num. COND(finite(D.body(«right»(x)).labels(j)), &0, &y(C.legs + j, 0))")
					leftLegs := b.TermAs[Set[Nat]]("{j:num | j < C.legs}")
					rightLegs := b.TermAs[Set[Nat]]("{j:num | j < D.legs}")
					leftSum := b.Have(
						"on C's legs the product's body carries C's labels, and y is its first part",
						"Σ_{j<C.legs} COND(finite(cone_product(K, C, D).body(x).labels(j)), &0, &y(j, 0)) = "+
							"«leftIndices»(x, y)",
						By(d.labels, real_sum.Congruence.At(leftLegs, indices, leftSummand)))
					rightSum := b.Have(
						"on the legs past them it carries D's labels, so the "+
							"sum over them is D's index sum of y read from C.legs on",
						"Σ_{j<D.legs} COND(finite(cone_product(K, C, D).body(x).labels(C.legs + j)), &0, &y(C.legs + j, 0)) = "+
							"«rightIndices»(x, y)",
						By(
							d.rightLabels,
							real_sum.Congruence.At(
								rightLegs,
								b.TermAs[Fun[Nat, Real]](
									"λj:num. COND(finite(cone_product(K, C, D).body(x).labels(C.legs + j)), &0, &y(C.legs + j, 0))"),
								rightSummand)))
					nonnegative := b.Have(
						"both index sums are sums of terms that are not negative",
						"&0 ≤ «leftIndices»(x, y) ∧ &0 ≤ «rightIndices»(x, y)",
						By(
							termsNonneg,
							real_sum.Nonneg.At(leftLegs, leftSummand),
							real_sum.Nonneg.At(rightLegs, rightSummand)))
					leftSlower := b.Have(
						"at the rate e C's index sum counts for no more than at e₁",
						"e * «leftIndices»(x, y) ≤ e₁ * «leftIndices»(x, y)",
						By(
							rate,
							nonnegative,
							real_order_ring.LessEqMulRight.At(e, b.TermAs[Real]("e₁"), b.TermAs[Real]("«leftIndices»(x, y)"))))
					rightSlower := b.Have(
						"and D's no more than at e₂",
						"e * «rightIndices»(x, y) ≤ e₂ * «rightIndices»(x, y)",
						By(
							rate,
							nonnegative,
							real_order_ring.LessEqMulRight.At(
								e, b.TermAs[Real]("e₂"), b.TermAs[Real]("«rightIndices»(x, y)"))))
					decays := b.Have(
						"ν of the product is the sum of the two values, each bounded by its "+
							"decay, and the rate e counts the index sums for no more than e₁ and e₂ do",
						"ν(cone_product(K, C, D).body(x).coeff(y)) ≤ "+
							"M₁ + "+
							"M₂ - "+
							"e * "+
							"Σ_{j<cone_product(K, C, D).legs} COND(finite(cone_product(K, C, D).body(x).labels(j)), &0, &y(j, 0))",
						ByArith(value, leftBound[1], rightBound[1], split, leftSum, rightSum, leftSlower, rightSlower))
					b.Show(
						"numbers on the infinite legs, and the decay",
						By(numbers, decays))
				}))
			a.Show(
				"so the product's coefficients decay at the rate e from M₁ + M₂, e being positive",
				Simp(Fwd(cone_context.ConeDecaysDef)),
				By(rate, bound))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			K *Expr[FieldOps[A]],
			ν *Arrow[A, Real],
			valuation ultrametric_log_abs.UltrametricLogAbsFact[on.K],
			C *Expr[ConeContext[A]],
			left cone_context.ConeContextFact[on.K],
			D *Expr[ConeContext[A]],
			right cone_context.ConeContextFact[on.K],
		) {
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			d := productClauses(a, At(ConeProductFields, K, C, D))
			variables := a.Have(
				"each variable of the product, C's or the copy of D's, has "+
					"a finite nonempty alphabet and a sector of positive length",
				Statement{
					Binders:    "∀i:num.",
					Hypotheses: []string{"i < cone_product(K, C, D).arity"},
					Conclusion: "finite(cone_product(K, C, D).alphabet(i)) ∧ " +
						"cone_product(K, C, D).alphabet(i) ≠ ∅ ∧ " +
						"fst(cone_product(K, C, D).sector(i)) < snd(cone_product(K, C, D).sector(i))",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]()
					below := b.Assume()
					b.Cases(b.TermAs[Bool]("i < C.arity"))
					b.When(
						"a variable of C",
						func(c *Argument, first Fact) {
							c.Show(
								"has C's alphabet and sector",
								By(first, d.alphabet.At(i), d.sector.At(i), cone_context.ConeAlphabets.Read(left).At(i)))
						})
					b.Otherwise(
						"the copy of D's variable i - C.arity",
						func(c *Argument, second Fact) {
							back := c.Have(
								"i - C.arity is a variable of D",
								"i - C.arity < D.arity",
								ByArith(below, second, d.arity))
							c.Show(
								"has D's alphabet and sector",
								By(
									second,
									back,
									d.alphabet.At(i),
									d.sector.At(i),
									cone_context.ConeAlphabets.Read(right).At(c.TermAs[Nat]("i - C.arity"))))
						})
				}))
			sites := a.Have(
				"its legs stand in the plane: C's legs at their sites, the legs past them at D's",
				"∀j:num. j < cone_product(K, C, D).legs ⇒ cone_product(K, C, D).site(j) ∈ vec_plane",
				Derive(func(b *Argument) {
					j := b.FixAs[Nat]()
					below := b.Assume()
					b.Cases(b.TermAs[Bool]("j < C.legs"))
					b.When(
						"a leg of C stands at its site",
						func(c *Argument, first Fact) {
							c.Show(
								"in the plane",
								By(d.site.At(j), first, cone_context.ConeLegsInPlane.Read(left).At(j)))
						})
					b.Otherwise(
						"a leg past C's stands at the site of D's leg j - C.legs",
						func(c *Argument, second Fact) {
							back := c.Have(
								"j - C.legs is a leg of D",
								"j - C.legs < D.legs",
								ByArith(below, second, d.legs))
							c.Show(
								"in the plane",
								By(
									d.site.At(j),
									second,
									back,
									cone_context.ConeLegsInPlane.Read(right).At(c.TermAs[Nat]("j - C.legs"))))
						})
				}))
			formats := a.Have(
				"its terms share one format: C's on C's legs, D's on the legs past them",
				Statement{
					Binders: "∀x y:(num → num).",
					Hypotheses: []string{
						"x ∈ cone_assignments(cone_product(K, C, D))",
						"y ∈ cone_assignments(cone_product(K, C, D))",
					},
					Conclusion: "cone_product(K, C, D).body(x).labels = cone_product(K, C, D).body(y).labels",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]()
					y := b.FixAs[Fun[Nat, Nat]]()
					given := b.Assume()
					ptsX := productAssignmentParts(b, given, K, C, D, x)
					ptsY := productAssignmentParts(b, given, K, C, D, y)
					leftSame := b.Have(
						"C has one format at the two first parts",
						"C.body(«left»(x)).labels = C.body(«left»(y)).labels",
						By(
							cone_context.ConeOneFormat.Read(left).At(
								b.TermAs[Fun[Nat, Nat]]("«left»(x)"), b.TermAs[Fun[Nat, Nat]]("«left»(y)")),
							ptsX.left,
							ptsY.left))
					rightSame := b.Have(
						"D has one format at the two second parts",
						"D.body(«right»(x)).labels = D.body(«right»(y)).labels",
						By(
							cone_context.ConeOneFormat.Read(right).At(
								b.TermAs[Fun[Nat, Nat]]("«right»(x)"), b.TermAs[Fun[Nat, Nat]]("«right»(y)")),
							ptsX.right,
							ptsY.right))
					b.Show(
						"so the product's body has one format",
						By(d.labels, leftSame, rightSame))
				}))
			infinite := a.Have(
				"an infinite leg of the product's body is a leg of C or the copy of a leg of D",
				Statement{
					Binders: "∀x:(num → num). ∀j:num.",
					Hypotheses: []string{
						"x ∈ cone_assignments(cone_product(K, C, D))",
						"¬finite(cone_product(K, C, D).body(x).labels(j))",
					},
					Conclusion: "j < cone_product(K, C, D).legs",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[Fun[Nat, Nat]]()
					j := b.FixAs[Nat]()
					given := b.Assume()
					b.Cases(b.TermAs[Bool]("j < C.legs"))
					b.When(
						"a leg of C",
						func(c *Argument, first Fact) {
							c.Show(
								"is a leg",
								ByArith(first, d.legs))
						})
					b.Otherwise(
						"past C's legs",
						func(c *Argument, second Fact) {
							pts := productAssignmentParts(c, given, K, C, D, x)
							rightLeg := c.Have(
								"j - C.legs is an infinite leg of D, so one of its legs",
								"j - C.legs < D.legs",
								By(
									cone_context.ConeInfiniteLegs.Read(right).At(
										c.TermAs[Fun[Nat, Nat]]("«right»(x)"), c.TermAs[Nat]("j - C.legs")),
									pts.right,
									given,
									d.labels.At(x, j),
									second))
							c.Show(
								"so j is a leg",
								ByArith(rightLeg, second, d.legs))
						})
				}))
			_, leftLevels := a.UnpackAs[Nat](cone_context.ConeEventualLevel.Read(left), "N₁")
			_, rightLevels := a.UnpackAs[Nat](cone_context.ConeEventualLevel.Read(right), "N₂")
			levels := a.Have(
				"every level from N₁ + N₂ on is a level of the product",
				"∃N:num. ∀n:num. N ≤ n ⇒ cone_level(K, cone_product(K, C, D), n)",
				Derive(func(b *Argument) {
					b.Take(b.TermAs[Nat]("N₁ + N₂"))
					n := b.FixAs[Nat]()
					above := b.Assume()
					leftLevel := b.Have(
						"n, at least N₁, is a level of C",
						"cone_level(K, C, n)",
						ByArith(leftLevels.At(n), above))
					rightLevel := b.Have(
						"and, at least N₂, a level of D",
						"cone_level(K, D, n)",
						ByArith(rightLevels.At(n), above))
					b.Show(
						"so n, a common level, is a level of the product",
						By(isField, left, right, leftLevel, rightLevel, At(ConeProductLevel, K, ν, C, D, n)))
				}))

			a.Show(
				"the clauses of a context",
				cone_context.ConeContextOn.Intro(
					Case(
						"the alphabets of the product are finite",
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
						"every level from N₁ + N₂ on is a level of it",
						By(levels)),
					Case(
						"the taps of C and the copies of the taps of D separate it",
						By(GroupPremises(isField, left, right, At(taps, K, ν, C, D)))),
					Case(
						"and its coefficients decay",
						By(GroupPremises(valuation, left, right, At(decay, K, ν, C, D))))))
		})
	}),
})}

// productData holds the clauses of the product's fields, as ConeProductFields states them.
type productData struct {
	arity       Fact // C's variables and then D's
	alphabet    Fact // with their alphabets
	sector      Fact // and their sectors
	legs        Fact // C's legs and then D's
	site        Fact // at their sites
	labels      Fact // C's labels on C's legs and D's on the legs past them
	rightLabels Fact // the leg C.legs + j carries D's labels at j
	coeff       Fact // a coefficient is C's coefficient times D's
	body        Fact // the body is C's body beside D's
}

// productClauses reads the clauses of the product's data apart.
func productClauses(a *Argument, data Fact) productData {
	c := a.Conjuncts(
		data,
		"the product has C's variables and then D's",
		"with their alphabets",
		"and their sectors",
		"C's legs and then D's",
		"at their sites",
		"C's labels on C's legs and D's on the legs past them",
		"the leg C.legs + j carries D's labels at j",
		"a coefficient is C's coefficient times D's",
		"the body is C's body beside D's")
	return productData{
		arity:       c[0],
		alphabet:    c[1],
		sector:      c[2],
		legs:        c[3],
		site:        c[4],
		labels:      c[5],
		rightLabels: c[6],
		coeff:       c[7],
		body:        c[8],
	}
}

// assignmentParts holds the two parts of an assignment of the product.
type assignmentParts struct {
	left  Fact // the first part is an assignment of C
	right Fact // the second part is an assignment of D
}

// productAssignmentParts reads the two parts of an assignment x of the product of C and D apart
// (ConeProductAssignmentParts), from the fact that x is one.
func productAssignmentParts(a *Argument, assignment any, K, C, D, x TermLike) assignmentParts {
	c := a.Conjuncts(
		GroupPremises(assignment, At(ConeProductAssignmentParts, K, C, D, x)),
		"the first part is an assignment of C",
		"the second part is an assignment of D")
	return assignmentParts{left: c[0], right: c[1]}
}
