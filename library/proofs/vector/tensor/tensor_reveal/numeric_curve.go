// numeric_curve.go — the numeric curve: the numbered signal readings of the powered copied tensor
// give a polynomial family from the copied tensor with its returned diagonal to restrictions of the
// original tensor with its borrowed diagonal.

package tensor_reveal

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
)

// numberedLabelReading characterizes a label in the finite numbered format by its zeroth entry.
func numberedLabelReading(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀q:num. ∀l:(num → num).", Hypotheses: []string{"l ∈ number_labels(q)"},
		Conclusion: "l(0) < q ∧ l = number_label(l(0))",
	}, func(a *Argument, q *Expr[Nat], l *Arrow[Nat, Nat], numbered Fact) {
		j, index := a.ObtainAs[Nat](
			"read the index of the numbered label",
			"∃j:num. j < q ∧ l = number_label(j)",
			BySets(numbered))
		a.Show(
			"the index is recovered at coordinate zero",
			By(Normalized, index, site_tensor.NumberLabelDef.At(j, a.TermAs[Nat]("0"))))
	})
}

// returnedDiagonalReading reads the diagonal coefficient by comparing digit zero at the old sites.
func returnedDiagonalReading(ctx *Script) *GoalStackNode {
	numbered := numberedLabelReading(ctx)
	return ctx.Lemma(Statement{
		Binders: "∀R:ring_ops(A). ∀J S:set(B). ∀x:B. ∀q:num. ∀w:(B → num → num).",
		Hypotheses: []string{
			"site_tensor_on(R, J, «returnedDiagonal»)", "x ∈ S",
			"w ∈ indexed_functions(J, λs:B. λi:num. 0, «returnedDiagonal».labels)",
		},
		Conclusion: "(∀s:B. s ∈ S ⇒ w(s, 0) < q) ∧ " +
			"«returnedDiagonal».coeff(w) = COND(∀s:B. s ∈ delete(S, x) ⇒ w(s, 0) = w(x, 0), R.one, R.zero)",
		Abbrev: Abbrev{{Name: "returnedDiagonal", Text: "site_diagonal(R, S, number_labels(q))"}},
	}, func(
		a *Argument,
		R *Expr[RingOps[A]],
		J, S *Expr[Set[B]],
		x *Expr[B],
		q *Expr[Nat],
		w *Arrow2[B, Nat, Nat],
		format, pivotIn, wordIn Fact,
	) {
		labels := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(q)")
		diagonal := a.TermAs[SiteTensor[A, B]]("«returnedDiagonal»")
		labelChoices := a.Have(
			"the diagonal word chooses a label at every site",
			"∀s:B. w(s) ∈ «returnedDiagonal».labels(s)",
			By(format, wordIn, site_tensor.WordsOfFormat.At(R, J, diagonal)))
		localChoices := a.Have(
			"diagonal labels are numbered on S and padding elsewhere",
			"(∀s:B. s ∈ S ⇒ w(s) ∈ number_labels(q)) ∧ (∀s:B. s ∉ S ⇒ w(s) = λi:num. 0)",
			SplitConj(
				Case(
					"read the label choice on S",
					Derive(func(b *Argument) {
						s := b.FixAs[B]("s")
						inside := b.Assume()
						b.Show(
							"the format there is the numbered alphabet",
							By(
								inside,
								labelChoices.At(s),
								site_tensor.SiteDiagonalDef.At(R, S, labels),
								site_tensor.SiteLabelsDef))
					})),
				Case(
					"read the padding elsewhere",
					Derive(func(b *Argument) {
						s := b.FixAs[B]("s")
						outside := b.Assume()
						b.Show(
							"the outside format is the zero-label singleton",
							BySets(Normalized, outside, labelChoices.At(s)))
					})),
			))
		digits := a.Have(
			"the zeroth entry identifies each numbered label and is within range",
			"∀s:B. s ∈ S ⇒ w(s, 0) < q ∧ w(s) = number_label(w(s, 0))",
			Derive(func(b *Argument) {
				b.FixAs[B]("s")
				inside := b.Assume()
				b.Show(
					"apply the reading to this numbered label",
					By(inside, localChoices, At(numbered, q, b.TermAs[Fun[Nat, Nat]]("w(s)"))))
			}))
		selector := a.Have(
			"a shared label exists exactly when the returned digits agree away from the pivot",
			"(∃l:(num → num). l ∈ number_labels(q) ∧ w = λs:B. COND(s ∈ S, l, λi:num. 0)) ⇔ "+
				"(∀s:B. s ∈ delete(S, x) ⇒ w(s, 0) = w(x, 0))",
			Derive(func(b *Argument) {
				b.Iff()
				b.Forward(
					"a shared label carries the same digit at each old site",
					func(c *Argument, shared Fact) {
						_, sameLabel := c.UnpackAs[Fun[Nat, Nat]](shared, "l")
						c.FixAs[B]("s")
						oldSite := c.Assume()
						c.Show(
							"read the common zeroth entry",
							BySets(Normalized, sameLabel, pivotIn, oldSite))
					})
				b.Backward(
					"equal digits determine the pivot's numbered label at every old site",
					func(c *Argument, sameDigit Fact) {
						c.Show(
							"choose the label at the pivot",
							Witness(c.TermAs[Fun[Nat, Nat]]("w(x)")),
							SplitConj(
								Case(
									"the pivot's label is numbered",
									By(pivotIn, localChoices)),
								Case(
									"the word agrees pointwise with the padded constant word",
									Funext(),
									Derive(func(d *Argument) {
										s := d.FixAs[B]("s")
										d.Cases(d.TermAs[Bool]("s ∈ S"))
										d.When(
											"the site is old",
											func(e *Argument, inside Fact) {
												e.Cases(e.TermAs[Bool]("s = x"))
												e.When(
													"the pivot already has the selected label",
													func(f *Argument, sameSite Fact) {
														f.Show(
															"read the pivot label",
															By(Normalized, inside, sameSite))
													})
												e.Otherwise(
													"another old site has the same zeroth entry",
													func(f *Argument, differentSite Fact) {
														otherOld := f.Have(
															"the site belongs to the old sites away from the pivot",
															"s ∈ delete(S, x)",
															BySets(inside, differentSite))
														sameLabel := f.Have(
															"the numbered labels agree because their digits agree",
															"w(s) = w(x)",
															By(inside, pivotIn, otherOld, sameDigit.At(s), digits.At(s), digits.At(x)))
														f.Show(
															"the word agrees with the selected label",
															By(Normalized, inside, sameLabel))
													})
											})
										d.Otherwise(
											"the site lies off the diagonal",
											func(e *Argument, outside Fact) {
												e.Show(
													"the word and the constant word both use padding",
													By(Normalized, outside, localChoices))
											})
									})),
							))
					})
			}))
		a.Show(
			"the digit bound and coefficient both follow from the numbered format",
			SplitConj(
				Case(
					"every old-site digit is within range",
					By(digits)),
				Case(
					"the coefficient is one exactly at shared returned digits",
					Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteCoeffDef)),
					By(selector)),
			))
	})
}

// numericCoefficient reads the padded copied tensor at one of its words y. The word splits into a
// copied word, which projects to an original word and masks its coefficient by the copied-digit
// test, and a returned-diagonal word, which carries the returned-digit test. Every digit the word
// reads is at most q − 1.
func numericCoefficient(ctx *Script) *GoalStackNode {
	diagonalReading := returnedDiagonalReading(ctx)
	return ctx.Lemma(Statement{
		Binders: "∀F:field_on(A). " +
			"∀J S T:set(B). " +
			"∀x:B. " +
			"∀X Y:site_tensor(A, B). " +
			"∀q:num. " +
			"∀p:(B → (num → num) → num → num). " +
			"∀h g:(B → (num → num) → num). " +
			"∀y:(B → num → num).",
		Hypotheses: []string{
			"x ∈ S",
			"site_tensor_on(field_ring(F), J, X)",
			"site_tensor_on(field_ring(F), J, Y)",
			"site_tensor_on(field_ring(F), J, «returnedDiagonal»)",
			"∀s:B. ∀l:(num → num). l ∈ Y.labels(s) ⇒ (s ∈ S ⇒ h(s, l) < q) ∧ (s ∈ T ⇒ g(s, l) < q)",
			"∀w:(B → num → num). " +
				"    w ∈ «words»(Y) ⇒ " +
				"    «numericProjection»(w) ∈ «words»(X) ∧ " +
				"    (X.coeff(«numericProjection»(w)) ≠ F.zero ⇒ ∀s:B. s ∈ S ⇒ h(s, w(s)) = h(x, w(x))) ∧ " +
				"    Y.coeff(w) = " +
				"    COND(∀s:B. s ∈ T ⇒ g(s, w(s)) = h(x, w(x)), X.coeff(«numericProjection»(w)), F.zero)",
			"y ∈ «words»(«numericTarget»)",
		},
		Conclusion: "«numericProjectedWord»(y) ∈ «words»(X) ∧ " +
			"(X.coeff(«numericProjectedWord»(y)) ≠ F.zero ⇒ " +
			"    ∀s:B. s ∈ delete(S, x) ⇒ «numericOldDigit»(s, y(s)) = «numericOldDigit»(x, y(x))) ∧ " +
			"«numericTarget».coeff(y) = " +
			"COND((∀s:B. s ∈ T ⇒ «numericCopyDigit»(s, y(s)) = «numericOldDigit»(x, y(x))) ∧ " +
			"    (∀s:B. s ∈ delete(S, x) ⇒ «returnedDigit»(s, y(s)) = «returnedDigit»(x, y(x))), " +
			"    X.coeff(«numericProjectedWord»(y)), " +
			"    F.zero) ∧ " +
			"«numericOldDigit»(x, y(x)) ≤ «digitBound» ∧ " +
			"«returnedDigit»(x, y(x)) ≤ «digitBound» ∧ " +
			"(∀s:B. s ∈ delete(S, x) ⇒ «returnedDigit»(s, y(s)) ≤ «digitBound») ∧ " +
			"(∀s:B. s ∈ T ⇒ «numericCopyDigit»(s, y(s)) ≤ «digitBound»)",
		Abbrev: Abbrev{
			{Name: "numericProjection", Text: "λy:(B → num → num). λs:B. p(s, y(s))"},
			{Name: "returnedDiagonal", Text: "site_diagonal(field_ring(F), S, number_labels(q))"},
			{Name: "numericTarget", Text: "site_product(field_ring(F), Y, «returnedDiagonal»)"},
			{Name: "digitBound", Text: "q - 1"},
			{Name: "numericOldDigit", Text: "λs:B. λl:(num → num). h(s, λi:num. l(2 * i))"},
			{Name: "numericCopyDigit", Text: "λs:B. λl:(num → num). g(s, λi:num. l(2 * i))"},
			// Entry 1 of a product label is entry 0 of its odd half, the digit the returned
			// diagonal carries at the site.
			{Name: "returnedDigit", Text: "λs:B. λl:(num → num). l(1)"},
			{Name: "numericProjectedWord", Text: "λy:(B → num → num). λs:B. p(s, λi:num. y(s, 2 * i))"},
		},
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		J, S, T *Expr[Set[B]],
		x *Expr[B],
		X, Y *Expr[SiteTensor[A, B]],
		q *Expr[Nat],
		p *Expr[Fun3[B, Fun[Nat, Nat], Nat, Nat]],
		h, g *Arrow2[B, Fun[Nat, Nat], Nat],
		y *Expr[Fun2[B, Nat, Nat]],
		pivotOld, originalFormat, copiedFormat, returnedFormat, boundedDigits, copiedData, inFormat Fact,
	) {
		fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
		ringLaw := field.RingOn.Read(F)
		returned := a.TermAs[SiteTensor[A, B]]("«returnedDiagonal»")
		even, evenDef := a.LetAs[Fun2[B, Nat, Nat]]("u", "λs:B. λi:num. y(s, 2 * i)")
		odd, oddDef := a.LetAs[Fun2[B, Nat, Nat]]("v", "λs:B. λi:num. y(s, 2 * i + 1)")
		projected := a.TermAs[Fun2[B, Nat, Nat]]("«numericProjectedWord»(y)")
		coefficient := a.TermAs[A]("X.coeff(«numericProjectedWord»(y))")
		productWord := a.Have(
			"the output word splits into copied and returned-diagonal words",
			"u ∈ «words»(Y) ∧ "+
				"v ∈ «words»(«returnedDiagonal») ∧ "+
				"«numericTarget».coeff(y) = Y.coeff(u) * «returnedDiagonal».coeff(v)",
			By(
				ringLaw,
				copiedFormat,
				returnedFormat,
				inFormat,
				evenDef,
				oddDef,
				productWordHalves.At(fieldRing, J, Y, returned, y)))
		projectedData := a.Have(
			"the original projection is valid and determines the old signal on its nonzero support",
			"«numericProjectedWord»(y) ∈ «words»(X) ∧ "+
				"(X.coeff(«numericProjectedWord»(y)) ≠ F.zero ⇒ "+
				"    ∀s:B. s ∈ S ⇒ «numericOldDigit»(s, y(s)) = «numericOldDigit»(x, y(x))) ∧ "+
				"Y.coeff(u) = "+
				"COND(∀s:B. s ∈ T ⇒ «numericCopyDigit»(s, y(s)) = «numericOldDigit»(x, y(x)), "+
				"    X.coeff(«numericProjectedWord»(y)), "+
				"    F.zero)",
			By(Normalized, productWord, evenDef, copiedData.At(even)))
		diagonalData := a.Have(
			"the returned diagonal contributes exactly the returned-digit agreement test",
			"(∀s:B. s ∈ S ⇒ «returnedDigit»(s, y(s)) < q) ∧ "+
				"«returnedDiagonal».coeff(v) = "+
				"COND(∀s:B. s ∈ delete(S, x) ⇒ «returnedDigit»(s, y(s)) = «returnedDigit»(x, y(x)), F.one, F.zero)",
			ByArith(
				Normalized,
				oddDef,
				productWord,
				returnedFormat,
				pivotOld,
				At(diagonalReading, fieldRing, J, S, x, q, odd)))
		pointwise := a.Have(
			"the copied half is a label of the underlying copied tensor at each site",
			"∀s:B. u(s) ∈ Y.labels(s)",
			By(copiedFormat, productWord, site_tensor.WordsOfFormat.At(fieldRing, J, Y)))
		digitRanges := a.Have(
			"the old and appended signal digits stay below q on their respective sites",
			"∀s:B. (s ∈ S ⇒ «numericOldDigit»(s, y(s)) < q) ∧ (s ∈ T ⇒ «numericCopyDigit»(s, y(s)) < q)",
			Derive(func(b *Argument) {
				s := b.FixAs[B]("s")
				label := b.TermAs[Fun[Nat, Nat]]("u(s)")
				b.Show(
					"apply the local digit bounds to the copied half of the word",
					By(Normalized, evenDef, pointwise.At(s), boundedDigits.At(s, label)))
			}))
		returnedRanges := a.Conjuncts(
			diagonalData,
			"the returned digits at the old sites are below q",
			"the diagonal coefficient tests agreement")[0]
		bounded := a.Have(
			"all four kinds of digit satisfy the weak digit bound",
			"«numericOldDigit»(x, y(x)) ≤ «digitBound» ∧ "+
				"«returnedDigit»(x, y(x)) ≤ «digitBound» ∧ "+
				"(∀s:B. s ∈ delete(S, x) ⇒ «returnedDigit»(s, y(s)) ≤ «digitBound») ∧ "+
				"(∀s:B. s ∈ T ⇒ «numericCopyDigit»(s, y(s)) ≤ «digitBound»)",
			SplitConjAll(
				Case(
					"the pivot reads an old signal digit",
					ByArith(pivotOld, digitRanges.At(x))),
				Case(
					"the returned diagonal bounds the pivot's returned digit",
					ByArith(pivotOld, returnedRanges.At(x))),
				Case(
					"each other old site has a bounded returned digit",
					Derive(func(b *Argument) {
						s := b.FixAs[B]("s")
						otherOld := b.Assume()
						oldSite := b.Have(
							"a nonpivot old site still belongs to S",
							"s ∈ S",
							BySets(otherOld))
						b.Show(
							"the returned digit is at most q minus one",
							ByArith(oldSite, returnedRanges.At(s)))
					})),
				Case(
					"each copied site has a bounded appended digit",
					Derive(func(b *Argument) {
						s := b.FixAs[B]("s")
						copiedSite := b.Assume()
						b.Show(
							"the appended digit is at most q minus one",
							ByArith(copiedSite, digitRanges.At(s)))
					}))))
		copyTest := a.TermAs[Bool]("∀s:B. s ∈ T ⇒ «numericCopyDigit»(s, y(s)) = «numericOldDigit»(x, y(x))")
		returnedTest := a.TermAs[Bool](
			"∀s:B. s ∈ delete(S, x) ⇒ «returnedDigit»(s, y(s)) = «returnedDigit»(x, y(x))")
		combinedCoefficient := a.Have(
			"the copied tensor and diagonal multiply the two coordinate tests",
			"«numericTarget».coeff(y) = "+
				"COND((∀s:B. s ∈ T ⇒ «numericCopyDigit»(s, y(s)) = «numericOldDigit»(x, y(x))) ∧ "+
				"    (∀s:B. s ∈ delete(S, x) ⇒ «returnedDigit»(s, y(s)) = «returnedDigit»(x, y(x))), "+
				"    X.coeff(«numericProjectedWord»(y)), "+
				"    F.zero)",
			By(
				ringLaw,
				originalFormat,
				productWord,
				projectedData,
				diagonalData,
				site_tensor.OnCoeffIn.At(fieldRing, J, X, projected),
				comm_ring.OneIn.Read(ringLaw),
				At(ring.MulOneOn.Read(comm_ring.RingOn.Read(ringLaw)), coefficient),
				maskedProduct.At(fieldRing, coefficient, a.TermAs[A]("F.one"), copyTest, returnedTest)))
		projectionParts := a.Conjuncts(
			projectedData,
			"the projection is a valid original word",
			"the old signal agrees on nonzero original support",
			"the copied coefficient is masked by the signal digits")
		supportedOld := a.Have(
			"the old digits agree away from the pivot on nonzero projected support",
			"X.coeff(«numericProjectedWord»(y)) ≠ F.zero ⇒ "+
				"∀s:B. s ∈ delete(S, x) ⇒ «numericOldDigit»(s, y(s)) = «numericOldDigit»(x, y(x))",
			Derive(func(b *Argument) {
				nonzero := b.Assume()
				agreement := b.Have(
					"the decoded signal agrees at every old site",
					"∀s:B. s ∈ S ⇒ «numericOldDigit»(s, y(s)) = «numericOldDigit»(x, y(x))",
					By(nonzero, projectionParts[1]))
				s := b.FixAs[B]("s")
				otherOld := b.Assume()
				oldSite := b.Have(
					"the site is an old site",
					"s ∈ S",
					BySets(otherOld))
				b.Show(
					"read the old decoding at this site",
					By(oldSite, agreement.At(s)))
			}))
		a.Show(
			"the projected word, the masked coefficient and the digit bounds",
			By(projectionParts[0], supportedOld, combinedCoefficient, bounded, evenDef))
	})
}

// revealNumericCurve converts the numbered coefficient and signal readings into a polynomial family.
func revealNumericCurve(
	ctx *Script,
	arithmetic *GoalStackNode,
) *GoalStackNode {
	centeredFourier := centeredFourierSum(ctx)
	coefficient := numericCoefficient(ctx)
	return ctx.Lemma(Statement{
		Binders: "∀F:algebraically_closed_field_on(A). " +
			"∀J S T:set(B). " +
			"∀x:B. " +
			"∀X Y:site_tensor(A, B). " +
			"∀q:num. " +
			"∀p:(B → (num → num) → num → num). " +
			"∀h g:(B → (num → num) → num).",
		Hypotheses: []string{
			"finite(J)", "x ∈ S", "S ⊆ T", "T ⊆ J", "2 ≤ q",
			"site_tensor_on(field_ring(F), J, X)", "site_tensor_on(field_ring(F), J, Y)",
			"∀s:B. ∀l:(num → num). l ∈ Y.labels(s) ⇒ (s ∈ S ⇒ h(s, l) < q) ∧ (s ∈ T ⇒ g(s, l) < q)",
			"∀y:(B → num → num). " +
				"    y ∈ «words»(Y) ⇒ " +
				"    «numericProjection»(y) ∈ «words»(X) ∧ " +
				"    (X.coeff(«numericProjection»(y)) ≠ F.zero ⇒ ∀s:B. s ∈ S ⇒ h(s, y(s)) = h(x, y(x))) ∧ " +
				"    Y.coeff(y) = " +
				"    COND(∀s:B. s ∈ T ⇒ g(s, y(s)) = h(x, y(x)), X.coeff(«numericProjection»(y)), F.zero)",
		},
		Conclusion: "∃P:((B → num → num) → num → A). " +
			"    (∀y:(B → num → num). " +
			"        polynomial_over(F.carrier, P(y)) ∧ " +
			"        polynomial_eval(P(y), F.zero) = «numericTarget».coeff(y)) ∧ " +
			"    (∀t:A. " +
			"        t ∈ F.carrier ∧ t ≠ F.zero ⇒ " +
			"        site_restriction(field_ring(F), " +
			"            J, " +
			"            site_tensor_of(«numericTarget».labels, " +
			"                λy:(B → num → num). polynomial_eval(P(y), t)), " +
			"            «numericSource»))",
		Abbrev: Abbrev{
			{Name: "numericProjection", Text: "λy:(B → num → num). λs:B. p(s, y(s))"},
			{Name: "returnedDiagonal", Text: "site_diagonal(field_ring(F), S, number_labels(q))"},
			{Name: "numericSource", Text: "site_product(field_ring(F), " +
				"    X, " +
				"    site_diagonal(field_ring(F), T, number_labels(q * (2 * card(T) + 1))))"},
			{Name: "numericTarget", Text: "site_product(field_ring(F), Y, «returnedDiagonal»)"},
			{Name: "digitBound", Text: "q - 1"},
			{Name: "numericPhaseBound", Text: "2 * card(T) * q"},
			{Name: "numericCenter", Text: "(card(T) + card(delete(S, x))) * «digitBound»"},
			// With g, h and v the copied, old and returned digits of a word, a constant old signal
			// and the phase at L, the plus and minus terms summed over J differ by the degree
			// penaltyWeight · Σ_T (g − h(x))² + Σ_{delete(S, x)} v² − card(delete(S, x)) · v(x)²,
			// split in ℕ into its positive and negative terms; the weight exceeds how far the
			// second part can fall below zero, so the degree vanishes exactly when every g is h(x)
			// and every v is v(x).
			{Name: "penaltyWeight", Text: "card(delete(S, x)) * («digitBound» * «digitBound») + 1"},
			{Name: "numericTargetProjection", Text: "λs:B. λl:(num → num). p(s, λi:num. l(2 * i))"},
			{Name: "numericOldDigit", Text: "λs:B. λl:(num → num). h(s, λi:num. l(2 * i))"},
			{Name: "numericCopyDigit", Text: "λs:B. λl:(num → num). g(s, λi:num. l(2 * i))"},
			// Entry 1 of a product label is entry 0 of its odd half, the digit the returned
			// diagonal carries at the site.
			{Name: "returnedDigit", Text: "λs:B. λl:(num → num). l(1)"},
			{Name: "numericPhase", Text: "λs:B. λl:(num → num). " +
				"    COND(s = x, " +
				"        card(T) * («digitBound» - «numericOldDigit»(s, l)) + " +
				"        card(delete(S, x)) * «returnedDigit»(s, l) + " +
				"        (L - «numericCenter»), " +
				"        0) + " +
				"    COND(s ∈ delete(S, x), «digitBound» - «returnedDigit»(s, l), 0) + " +
				"    COND(s ∈ T, «numericCopyDigit»(s, l), 0)"},
			{Name: "numericPlus", Text: "λs:B. λl:(num → num). " +
				"    COND(s = x, " +
				"        «penaltyWeight» * " +
				"        2 * " +
				"        «numericOldDigit»(s, l) * " +
				"        card(delete(S, x)) * " +
				"        «returnedDigit»(s, l), " +
				"        0) + " +
				"    COND(s ∈ delete(S, x), «returnedDigit»(s, l) * «returnedDigit»(s, l), 0) + " +
				"    COND(s ∈ T, «penaltyWeight» * «numericCopyDigit»(s, l) * «numericCopyDigit»(s, l), 0)"},
			{Name: "numericMinus", Text: "λs:B. λl:(num → num). " +
				"    COND(s = x, " +
				"        «penaltyWeight» * card(T) * «numericOldDigit»(s, l) * «numericOldDigit»(s, l) + " +
				"        card(delete(S, x)) * «returnedDigit»(s, l) * «returnedDigit»(s, l), " +
				"        0) + " +
				"    COND(s ∈ delete(S, x), " +
				"        «penaltyWeight» * 2 * «numericOldDigit»(s, l) * «returnedDigit»(s, l), " +
				"        0)"},
			{Name: "numericProjectedWord", Text: "λy:(B → num → num). λs:B. " +
				"    «numericTargetProjection»(s, y(s))"},
			{Name: "numericTotalPhase", Text: "λy:(B → num → num). Σ_{s∈J} «numericPhase»(s, y(s))"},
			{Name: "numericTotalPlus", Text: "λy:(B → num → num). Σ_{s∈J} «numericPlus»(s, y(s))"},
			{Name: "numericTotalMinus", Text: "λy:(B → num → num). Σ_{s∈J} «numericMinus»(s, y(s))"},
			{Name: "numericDegree", Text: "λy:(B → num → num). «numericTotalPlus»(y) - «numericTotalMinus»(y)"},
			{Name: "numericPolynomial", Text: "λy:(B → num → num). " +
				"    vec_scalar_mul(F.mul, " +
				"        COND(y ∈ «words»(«numericTarget») ∧ «numericTotalPhase»(y) = L, " +
				"            X.coeff(«numericProjectedWord»(y)), " +
				"            F.zero), " +
				"        basis_vector(F.zero, F.one, «numericDegree»(y)))"},
		},
	}, func(
		a *Argument,
		F algebraic_closure.AlgebraicallyClosedFieldFact[on.F],
		J, S, T *Expr[Set[B]],
		x *Expr[B],
		X, Y *Expr[SiteTensor[A, B]],
		q *Expr[Nat],
		p *Expr[Fun3[B, Fun[Nat, Nat], Nat, Nat]],
		h, g *Arrow2[B, Fun[Nat, Nat], Nat],
		finiteSites, pivotOld, oldCopied, copiesIn, enoughDigits, originalFormat, copiedFormat, boundedDigits, copiedData Fact,
	) {
		fieldOps := a.TermAs[field.FieldOps[A]]("F")
		fieldRing := a.TermAs[RingOps[A]]("field_ring(F)")
		fieldLaw := algebraic_closure.FieldOn.Read(F)
		ringLaw := field.RingOn.Read(fieldLaw)
		otherOldSites := a.TermAs[Set[B]]("delete(S, x)")
		D := a.TermAs[Nat]("«numericPhaseBound»")
		center := a.TermAs[Nat]("«numericCenter»")
		digitBound := a.TermAs[Nat]("«digitBound»")
		N := a.TermAs[Nat]("q * (2 * card(T) + 1)")
		fourierLength, ω, fourier := a.Unpack2As[Nat, A](
			GroupPremises(F, BoundedFourierSelector.At(fieldOps, D)), "L", "ω")
		lengthBound := a.Have(
			"the borrowed diagonal has enough labels for the Fourier length",
			"L ≤ q * (2 * card(T) + 1)",
			ByArith(fourier, enoughDigits))
		lengthAbovePhase := a.Have(
			"the Fourier length exceeds the phase bound",
			"«numericPhaseBound» < L",
			By(fourier))
		finiteCopies := a.Have(
			"T is finite, as a subset of J",
			"finite(T)",
			By(finiteSites, copiesIn, finite_set.FiniteSubset.At(T, J)))
		oldSet := a.Have(
			"the old sites away from the pivot lie among the copied sites",
			"finite(delete(S, x)) ∧ delete(S, x) ⊆ S ∧ delete(S, x) ⊆ T ∧ delete(S, x) ⊆ J ∧ x ∈ J ∧ x ∈ T",
			BySets(finiteCopies, pivotOld, oldCopied, copiesIn, finite_set.FiniteSubset.At(otherOldSites, T)))
		oldCard := a.Have(
			"there are at most as many nonpivot old sites as copied sites",
			"card(delete(S, x)) ≤ card(T)",
			By(oldSet, finiteCopies, cardinality.CardSubset.At(otherOldSites, T)))
		boundedCenter := a.Have(
			"the centered affine exponent stays within the selector bound",
			"«numericCenter» ≤ «numericPhaseBound»",
			ByArith(
				oldCard,
				enoughDigits,
				nat_order.LessEqMul2.At(
					a.TermAs[Nat]("card(T) + card(delete(S, x))"),
					a.TermAs[Nat]("2 * card(T)"), digitBound, q)))
		centerWithinLength := a.Have(
			"the centered affine exponent stays within the Fourier length",
			"«numericCenter» ≤ L",
			ByArith(boundedCenter, lengthAbovePhase))
		phaseSupport := a.Have(
			"only copied sites contribute to the Fourier phase",
			"∀s:B. ∀l:(num → num). s ∉ T ⇒ «numericPhase»(s, l) = 0",
			Derive(func(c *Argument) {
				c.FixAs[B]("s")
				c.FixAs[Fun[Nat, Nat]]("l")
				outside := c.Assume()
				guards := c.Have(
					"a site outside T is neither the pivot nor an old site",
					"s ≠ x ∧ s ∉ delete(S, x)",
					BySets(oldSet, outside))
				c.Show(
					"all three local phase contributions vanish",
					ByArith(Normalized, outside, guards))
			}))
		k, numeralDef := a.LetAs[A]("k", "monoid_pow(F.add, F.zero, F.one, L)")
		numeral := a.Have(
			"the additive Fourier length is a nonzero field element",
			"k ∈ F.carrier ∧ k ≠ F.zero",
			By(
				fourier,
				numeralDef,
				At(
					comm_monoid.PowIn.Read(comm_ring.AddMonoidOn.Read(ringLaw)), a.TermAs[A]("F.one"), fourierLength),
				comm_ring.OneIn.Read(ringLaw)))
		labels := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(q)")
		returned := a.TermAs[SiteTensor[A, B]]("«returnedDiagonal»")
		target := a.TermAs[SiteTensor[A, B]]("«numericTarget»")
		oldInside := a.Have(
			"the old sites lie in J",
			"S ⊆ J",
			BySets(oldCopied, copiesIn))
		returnedFormat := a.Have(
			"the returned diagonal lives on J",
			"site_tensor_on(field_ring(F), J, «returnedDiagonal»)",
			By(
				ringLaw,
				finiteSites,
				oldInside,
				site_tensor.NumberLabelsCard.At(q),
				site_tensor.DiagonalOn.At(fieldRing, J, S, labels)))
		targetFormat := a.Have(
			"the copied tensor with its returned diagonal lives on J",
			"site_tensor_on(field_ring(F), J, «numericTarget»)",
			By(ringLaw, copiedFormat, returnedFormat, site_tensor.ProductOn.At(fieldRing, J, Y, returned)))
		coordinateData := a.Have(
			"each returned word has a projected input and a selected constant term",
			Statement{
				Binders: "∀y:(B → num → num).", Hypotheses: []string{"y ∈ «words»(«numericTarget»)"},
				Conclusion: "«numericProjectedWord»(y) ∈ «words»(X) ∧ " +
					"(«numericTotalPhase»(y) = L ∧ X.coeff(«numericProjectedWord»(y)) ≠ F.zero ⇒ " +
					"    «numericTotalMinus»(y) ≤ «numericTotalPlus»(y)) ∧ " +
					"«numericTarget».coeff(y) = " +
					"COND(«numericTotalPhase»(y) = L ∧ «numericDegree»(y) = 0, " +
					"    X.coeff(«numericProjectedWord»(y)), " +
					"    F.zero) ∧ " +
					"module_sum(F.add, " +
					"    F.zero, " +
					"    {j:num | j < L}, " +
					"    λj:num. monoid_pow(F.mul, F.one, ω, j * «numericTotalPhase»(y))) = " +
					"COND(«numericTotalPhase»(y) = L, k, F.zero)",
			},
			Derive(func(c *Argument) {
				y := c.FixAs[Fun2[B, Nat, Nat]]("y")
				inFormat := c.Assume()
				oldDigits := c.TermAs[Fun[B, Nat]]("λs:B. «numericOldDigit»(s, y(s))")
				returnedDigits := c.TermAs[Fun[B, Nat]]("λs:B. «returnedDigit»(s, y(s))")
				copiedDigits := c.TermAs[Fun[B, Nat]]("λs:B. «numericCopyDigit»(s, y(s))")
				phase := c.TermAs[Nat]("«numericTotalPhase»(y)")
				word := c.Conjuncts(
					GroupPremises(
						fieldLaw,
						pivotOld,
						originalFormat,
						copiedFormat,
						returnedFormat,
						boundedDigits,
						copiedData,
						inFormat,
						At(coefficient, fieldOps, J, S, T, x, X, Y, q, p, h, g, y)),
					"the projection is a valid original word",
					"the old digits agree away from the pivot on nonzero projected support",
					"the copied tensor and diagonal multiply the two coordinate tests",
					"the pivot's old digit is at most q − 1",
					"the pivot's returned digit is at most q − 1",
					"the other old sites' returned digits are at most q − 1",
					"the copied sites' appended digits are at most q − 1")
				digits := c.Conjuncts(
					GroupPremises(
						finiteSites,
						oldSet,
						copiesIn,
						word[3],
						word[4],
						word[5],
						word[6],
						centerWithinLength,
						At(
							arithmetic,
							J,
							otherOldSites,
							T,
							x,
							oldDigits,
							returnedDigits,
							copiedDigits,
							digitBound,
							fourierLength)),
					"the phase is a bounded index shifted to L",
					"with a constant old signal, the phase at L with degree zero is exactly the agreement")
				phaseIndex, indexData := c.UnpackAs[Nat](digits[0], "a")
				c.Show(
					"the projected word, degree, zero term, and Fourier phase give the required data",
					SplitConjAll(
						Case(
							"project into the original format",
							By(word[0])),
						Case(
							"the degree is nonnegative on the selected nonzero support",
							Derive(func(d *Argument) {
								selected := d.Assume()
								d.Show(
									"use the degree bound on the selected nonzero support",
									By(selected, word[1], digits[1]))
							})),
						Case(
							"degree zero is exactly the conjunction of the two coefficient tests on support",
							Derive(func(d *Argument) {
								d.Cases(d.TermAs[Bool]("X.coeff(«numericProjectedWord»(y)) = F.zero"))
								d.When(
									"a zero projected coefficient gives zero regardless of the tests",
									func(e *Argument, zero Fact) {
										e.Show(
											"both expressions vanish",
											By(zero, word[2]))
									})
								d.Otherwise(
									"with a nonzero coefficient the old digits agree, so the two masks coincide",
									func(e *Argument, nonzero Fact) {
										maskCriterion := e.Have(
											"the selected phase and zero degree test both digit agreements",
											"(«numericTotalPhase»(y) = L ∧ «numericDegree»(y) = 0) ⇔ "+
												"(∀s:B. s ∈ T ⇒ «numericCopyDigit»(s, y(s)) = «numericOldDigit»(x, y(x))) ∧ "+
												"(∀s:B. s ∈ delete(S, x) ⇒ «returnedDigit»(s, y(s)) = «returnedDigit»(x, y(x)))",
											By(nonzero, word[1], digits[1]))
										e.Show(
											"use the two equal coefficient masks",
											maskCriterion.Rw(),
											By(word[2]))
									})
							})),
						Case(
							"evaluate the shifted Fourier sum",
							By(
								lengthAbovePhase,
								fourier,
								boundedCenter,
								indexData,
								At(centeredFourier, fieldOps, D, fourierLength, ω, k, phaseIndex, center, phase)))))
			}))
		polynomials := a.TermAs[Fun2[Fun2[B, Nat, Nat], Nat, A]]("«numericPolynomial»")
		a.Show(
			"the selected monomial coordinates yield the polynomial family",
			Witness(polynomials),
			By(
				fieldLaw,
				finiteSites,
				copiesIn,
				oldSet,
				originalFormat,
				targetFormat,
				lengthBound,
				fourier,
				numeral,
				phaseSupport,
				coordinateData,
				borrowedDiagonalCurve.At(
					fieldOps,
					J,
					T,
					x,
					X,
					target,
					a.TermAs[Fun3[B, Fun[Nat, Nat], Nat, Nat]]("«numericTargetProjection»"),
					a.TermAs[Fun2[B, Fun[Nat, Nat], Nat]]("«numericPlus»"),
					a.TermAs[Fun2[B, Fun[Nat, Nat], Nat]]("«numericMinus»"),
					a.TermAs[Fun2[B, Fun[Nat, Nat], Nat]]("«numericPhase»"),
					fourierLength,
					N,
					ω,
					k)))
	})
}
