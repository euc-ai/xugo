// digit_selection.go — the digit arithmetic of the reveal: the affine phase centered on the Fourier
// length, and the quadratic degree that vanishes exactly when the copied and returned digits agree
// with the pivot.

package tensor_reveal

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/iterate/int/int_sum"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
)

// threeSiteSums separates the three contributions even where their index sets overlap.
func threeSiteSums(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀J I T:set(B). ∀x:B. ∀c f g:(B → num).",
		Hypotheses: []string{"finite(J)", "I ⊆ J", "T ⊆ J", "x ∈ J"},
		Conclusion: "(Σ_{s∈J} (COND(s = x, c(s), 0) + COND(s ∈ I, f(s), 0) + COND(s ∈ T, g(s), 0))) = " +
			"c(x) + sum(I, f) + sum(T, g)",
	}, func(a *Argument, J, I, T *Expr[Set[B]], x *Expr[B], c, f, g *Arrow[B, Nat],
		finite, oldInside, copiedInside, pivot Fact,
	) {
		onlyPivot := a.TermAs[Set[B]]("λs:B. s = x")
		pivotSet := a.Have(
			"restricting J to x gives its singleton",
			"{s:B | s ∈ J ∧ s = x} = {x}",
			BySets(pivot))
		pivotSum := a.Have(
			"the pivot contributes its own weight",
			"(Σ_{s∈J} COND(s = x, c(s), 0)) = c(x)",
			By(
				pivotSet,
				nat_sum.Restrict.At(J, onlyPivot, c),
				finite_set.FiniteRules,
				nat_sum.Clauses,
				set_basic.NotInEmpty,
				nat_arith.AddZero))
		oldSet := a.Have(
			"I is already within J",
			"{s:B | s ∈ J ∧ s ∈ I} = I",
			BySets(oldInside))
		oldSum := a.Have(
			"the old-site contribution sums over I",
			"(Σ_{s∈J} COND(s ∈ I, f(s), 0)) = sum(I, f)",
			By(oldSet, nat_sum.Restrict.At(J, a.TermAs[Set[B]]("λs:B. s ∈ I"), f)))
		copiedSet := a.Have(
			"T is already within J",
			"{s:B | s ∈ J ∧ s ∈ T} = T",
			BySets(copiedInside))
		copiedSum := a.Have(
			"the copied-site contribution sums over T",
			"(Σ_{s∈J} COND(s ∈ T, g(s), 0)) = sum(T, g)",
			By(copiedSet, nat_sum.Restrict.At(J, a.TermAs[Set[B]]("λs:B. s ∈ T"), g)))
		a.Show(
			"sum the pivot, old-site, and copied-site contributions",
			By(
				finite,
				pivotSum,
				oldSum,
				copiedSum,
				nat_sum.Add.At(a.TermAs[Fun[B, Nat]]("λs:B. COND(s = x, c(s), 0)"),
					a.TermAs[Fun[B, Nat]]("λs:B. COND(s ∈ I, f(s), 0)"), J),
				nat_sum.Add.At(a.TermAs[Fun[B, Nat]]("λs:B. COND(s = x, c(s), 0) + COND(s ∈ I, f(s), 0)"),
					a.TermAs[Fun[B, Nat]]("λs:B. COND(s ∈ T, g(s), 0)"), J)))
	})
}

// boundedComplementSum adds the digit and its complement before summing.
func boundedComplementSum(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀S:set(B). ∀f:(B → num). ∀b:num.",
		Hypotheses: []string{"finite(S)", "∀s:B. s ∈ S ⇒ f(s) ≤ b"},
		Conclusion: "(Σ_{s∈S} (b - f(s))) + sum(S, f) = card(S) * b",
	}, func(a *Argument, S *Expr[Set[B]], f *Arrow[B, Nat], b *Expr[Nat], finite, bounded Fact) {
		complement := a.TermAs[Fun[B, Nat]]("λs:B. b - f(s)")
		constant := a.TermAs[Fun[B, Nat]]("λs:B. b")
		pointwise := a.Have(
			"each digit and its complement add up to the bound",
			"∀s:B. s ∈ S ⇒ b - f(s) + f(s) = b",
			ByArith(bounded))
		a.Show(
			"sum the constant digit bound over S",
			By(
				finite,
				pointwise,
				nat_sum.Add.At(complement, f, S),
				nat_sum.Congruence.At(S, a.TermAs[Fun[B, Nat]]("λs:B. b - f(s) + f(s)"), constant),
				nat_sum.SumConst.At(S, b)))
	})
}

// affineQuadraticSelection gathers the site weights into a centered affine phase and a quadratic
// degree. The phase is a bounded index shifted so that its center lands on L, and agreement of the
// copied and returned digits with the pivot balances the index. Under a constant old signal, the
// phase at L with degree zero is exactly that agreement, and the degree is nonnegative there.
func affineQuadraticSelection(ctx *Script) *GoalStackNode {
	gather := threeSiteSums(ctx)
	complement := boundedComplementSum(ctx)
	quadratic := quadraticDigitSelection(ctx)
	return ctx.Lemma(Statement{
		Binders: "∀J I T:set(B). ∀x:B. ∀H v g:(B → num). ∀b L:num.",
		Hypotheses: []string{
			"finite(J)", "I ⊆ J", "T ⊆ J", "x ∈ J",
			"H(x) ≤ b", "v(x) ≤ b", "∀s:B. s ∈ I ⇒ v(s) ≤ b", "∀s:B. s ∈ T ⇒ g(s) ≤ b",
			"«affineCenter» ≤ L",
		},
		Conclusion: "(∃a:num. a ≤ 2 * «affineCenter» ∧ sum(J, «affineLocal») = a + L - «affineCenter») ∧ " +
			"((∀s:B. s ∈ I ⇒ H(s) = H(x)) ⇒ " +
			"    (sum(J, «affineLocal») = L ⇒ sum(J, «affineMinus») ≤ sum(J, «affinePlus»)) ∧ " +
			"    (sum(J, «affineLocal») = L ∧ sum(J, «affinePlus») - sum(J, «affineMinus») = 0 ⇔ " +
			"        (∀s:B. s ∈ T ⇒ g(s) = H(x)) ∧ (∀s:B. s ∈ I ⇒ v(s) = v(x))))",
		Abbrev: Abbrev{
			{Name: "affineCenter", Text: "(card(T) + card(I)) * b"},
			{Name: "affineLocal", Text: "λs:B. " +
				"    COND(s = x, card(T) * (b - H(s)) + card(I) * v(s) + (L - «affineCenter»), 0) + " +
				"    COND(s ∈ I, b - v(s), 0) + " +
				"    COND(s ∈ T, g(s), 0)"},
			{Name: "penaltyWeight", Text: "card(I) * (b * b) + 1"},
			{Name: "affinePlus", Text: "λs:B. " +
				"    COND(s = x, «penaltyWeight» * 2 * H(s) * card(I) * v(s), 0) + " +
				"    COND(s ∈ I, v(s) * v(s), 0) + " +
				"    COND(s ∈ T, «penaltyWeight» * g(s) * g(s), 0)"},
			{Name: "affineMinus", Text: "λs:B. " +
				"    COND(s = x, «penaltyWeight» * card(T) * H(s) * H(s) + card(I) * v(s) * v(s), 0) + " +
				"    COND(s ∈ I, «penaltyWeight» * 2 * H(s) * v(s), 0)"},
			{Name: "affineIndex", Text: "card(T) * (b - H(x)) + " +
				"card(I) * v(x) + " +
				"(Σ_{s∈I} (b - v(s))) + " +
				"sum(T, g)"},
		},
	}, func(a *Argument, J, I, T *Expr[Set[B]], x *Expr[B], H, v, g *Arrow[B, Nat], b, L *Expr[Nat],
		finiteJ, oldInside, copiedInside, pivot, boundedH, boundedPivotReturned, boundedV, boundedG, centerWithinLength Fact,
	) {
		finiteI := a.Have(
			"I is finite, as a subset of J",
			"finite(I)",
			By(finiteJ, oldInside, finite_set.FiniteSubset.At(I, J)))
		finiteT := a.Have(
			"T is finite, as a subset of J",
			"finite(T)",
			By(finiteJ, copiedInside, finite_set.FiniteSubset.At(T, J)))
		oldComplement := a.TermAs[Fun[B, Nat]]("λs:B. b - v(s)")
		index := a.TermAs[Nat]("«affineIndex»")
		pivotReturnedDigit := a.TermAs[Nat]("v(x)")
		pivotOldDigit := a.TermAs[Nat]("H(x)")
		phase := a.Have(
			"gathering the site weights gives the affine index shifted to L",
			"sum(J, «affineLocal») = «affineIndex» + L - «affineCenter»",
			ByArith(
				finiteJ,
				oldInside,
				copiedInside,
				pivot,
				centerWithinLength,
				At(
					gather,
					J,
					I,
					T,
					x,
					a.TermAs[Fun[B, Nat]]("λs:B. card(T) * (b - H(s)) + card(I) * v(s) + (L - «affineCenter»)"),
					oldComplement,
					g)))
		oldBalance := a.Have(
			"sum the complements of the returned digits at the old sites",
			"(Σ_{s∈I} (b - v(s))) + sum(I, v) = card(I) * b",
			By(finiteI, boundedV, At(complement, I, v, b)))
		copyBound := a.Have(
			"the copied digits sum to at most their count times the bound",
			"sum(T, g) ≤ card(T) * b",
			ByArith(finiteT, boundedG, At(complement, T, g, b)))
		pivotComplement := a.Have(
			"the pivot signal and its bounded complement add to the digit bound",
			"b - H(x) + H(x) = b",
			ByArith(boundedH))
		pivotBalance := a.Have(
			"every copied site contributes one copy of the pivot digit and its complement",
			"card(T) * (b - H(x)) + card(T) * H(x) = card(T) * b",
			By(
				pivotComplement,
				nat_arith.LeftAddDistrib.At(a.TermAs[Nat]("card(T)"), a.TermAs[Nat]("b - H(x)"), pivotOldDigit)))
		oldPivotBound := a.Have(
			"repeating the pivot's returned digit also obeys the bound",
			"card(I) * v(x) ≤ card(I) * b",
			By(
				boundedPivotReturned,
				nat_order.LessEqMulMono.At(a.TermAs[Nat]("card(I)"), pivotReturnedDigit, b)))
		centerTotals := nat_arith.RightAddDistrib.At(a.TermAs[Nat]("card(T)"), a.TermAs[Nat]("card(I)"), b)
		indexBound := a.Have(
			"the affine index is at most twice its center",
			"«affineIndex» ≤ 2 * «affineCenter»",
			ByArith(oldBalance, copyBound, pivotBalance, oldPivotBound, centerTotals))
		affineBalance := a.Have(
			"the affine index equals the center precisely at balance",
			"«affineIndex» = «affineCenter» ⇔ sum(T, g) + card(I) * v(x) = sum(I, v) + card(T) * H(x)",
			ByArith(oldBalance, pivotBalance, centerTotals))
		selection := a.Have(
			"with a constant old signal and the phase at L, the "+
				"degree is nonnegative and vanishes exactly at agreement",
			Statement{
				Hypotheses: []string{
					"∀s:B. s ∈ I ⇒ H(s) = H(x)",
					"sum(J, «affineLocal») = L",
				},
				Conclusion: "sum(J, «affineMinus») ≤ sum(J, «affinePlus») ∧ " +
					"(sum(J, «affinePlus») - sum(J, «affineMinus») = 0 ⇔ " +
					"    (∀s:B. s ∈ T ⇒ g(s) = H(x)) ∧ (∀s:B. s ∈ I ⇒ v(s) = v(x)))",
			},
			Derive(func(c *Argument) {
				selected := c.Assume()
				balance := c.Have(
					"the phase at L puts the digits in affine balance",
					"sum(T, g) + card(I) * v(x) = sum(I, v) + card(T) * H(x)",
					ByArith(affineBalance, selected, phase, centerWithinLength))
				factor := c.TermAs[Nat]("«penaltyWeight»")
				copySquares := c.TermAs[Fun[B, Nat]]("λs:B. g(s) * g(s)")
				oldSquares := c.TermAs[Fun[B, Nat]]("λs:B. v(s) * v(s)")
				positivePivot := c.TermAs[Fun[B, Nat]]("λs:B. «penaltyWeight» * 2 * H(s) * card(I) * v(s)")
				negativePivot := c.TermAs[Fun[B, Nat]](
					"λs:B. «penaltyWeight» * card(T) * H(s) * H(s) + card(I) * v(s) * v(s)")
				copiedLocal := c.TermAs[Fun[B, Nat]]("λs:B. «penaltyWeight» * g(s) * g(s)")
				oldLocal := c.TermAs[Fun[B, Nat]]("λs:B. «penaltyWeight» * 2 * H(s) * v(s)")
				oldFactor := c.TermAs[Nat]("«penaltyWeight» * 2 * H(x)")
				positiveSplit := c.Have(
					"separate the positive weights at the pivot, old sites, and copied sites",
					"sum(J, «affinePlus») = "+
						"«penaltyWeight» * 2 * H(x) * card(I) * v(x) + "+
						"(Σ_{s∈I} v(s) * v(s)) + "+
						"(Σ_{s∈T} «penaltyWeight» * g(s) * g(s))",
					By(
						finiteJ,
						oldInside,
						copiedInside,
						pivot,
						At(gather, J, I, T, x, positivePivot, oldSquares, copiedLocal)))
				negativeSplit := c.Have(
					"the negative weights occur at the pivot and at the old sites",
					"sum(J, «affineMinus») = "+
						"«penaltyWeight» * card(T) * H(x) * H(x) + "+
						"card(I) * v(x) * v(x) + "+
						"(Σ_{s∈I} «penaltyWeight» * 2 * H(s) * v(s))",
					By(
						finiteJ,
						finiteT,
						oldInside,
						copiedInside,
						pivot,
						At(gather, J, I, T, x, negativePivot, oldLocal, c.TermAs[Fun[B, Nat]]("λs:B. 0")),
						nat_sum.SumConst.At(T, c.TermAs[Nat]("0")),
						nat_arith.AddZero,
						nat_arith.MulZero))
				copiedFactor := c.Have(
					"factor the penalty weight out of the copied squares",
					"(Σ_{s∈T} «penaltyWeight» * g(s) * g(s)) = «penaltyWeight» * (Σ_{s∈T} g(s) * g(s))",
					By(
						finiteT,
						nat_sum.Congruence.At(
							T, copiedLocal, c.TermAs[Fun[B, Nat]]("λs:B. «penaltyWeight» * (g(s) * g(s))")),
						nat_sum.ScalarLeft.At(factor, copySquares, T),
						nat_arith.MulAssoc))
				oldFactorSum := c.Have(
					"the common old signal is the pivot signal",
					"(Σ_{s∈I} «penaltyWeight» * 2 * H(s) * v(s)) = «penaltyWeight» * 2 * H(x) * sum(I, v)",
					By(
						finiteI,
						selected,
						nat_sum.Congruence.At(
							I, oldLocal, c.TermAs[Fun[B, Nat]]("λs:B. «penaltyWeight» * 2 * H(x) * v(s)")),
						nat_sum.ScalarLeft.At(oldFactor, v, I)))
				positiveTotal := c.Have(
					"the positive total is the copied second moment plus the old correction",
					"sum(J, «affinePlus») = "+
						"«penaltyWeight» * (2 * H(x) * card(I) * v(x) + (Σ_{s∈T} g(s) * g(s))) + (Σ_{s∈I} v(s) * v(s))",
					ByArith(positiveSplit, copiedFactor))
				negativeTotal := c.Have(
					"the negative total collects the two pivot moments",
					"sum(J, «affineMinus») = "+
						"«penaltyWeight» * (card(T) * H(x) * H(x) + 2 * H(x) * sum(I, v)) + card(I) * v(x) * v(x)",
					ByArith(negativeSplit, oldFactorSum))
				c.Show(
					"apply the quadratic selection under affine balance",
					positiveTotal.Rw(),
					negativeTotal.Rw(),
					By(
						finiteI,
						finiteT,
						boundedPivotReturned,
						balance,
						At(quadratic, I, T, v, g, pivotOldDigit, pivotReturnedDigit, b)))
			}))
		agreementPhase := a.Have(
			"agreement of the copied and returned digits with the pivot balances the index, so the phase is L",
			"(∀s:B. s ∈ T ⇒ g(s) = H(x)) ∧ (∀s:B. s ∈ I ⇒ v(s) = v(x)) ⇒ sum(J, «affineLocal») = L",
			Derive(func(c *Argument) {
				agreement := c.Assume()
				c.Show(
					"sum each constant digit row",
					ByArith(
						Normalized,
						agreement,
						affineBalance,
						phase,
						centerWithinLength,
						finiteI,
						finiteT,
						nat_sum.Congruence.At(T, g, c.TermAs[Fun[B, Nat]]("λs:B. H(x)")),
						nat_sum.Congruence.At(I, v, c.TermAs[Fun[B, Nat]]("λs:B. v(x)")),
						nat_sum.SumConst.At(T, pivotOldDigit),
						nat_sum.SumConst.At(I, pivotReturnedDigit)))
			}))
		a.Show(
			"the affine index selects the phase and the balanced degree selects the two agreements",
			SplitConj(
				Case(
					"use the bounded and shifted affine index",
					Witness(index),
					By(indexBound, phase)),
				Case(
					"with a constant old signal, the phase at L with degree zero is exactly the agreement",
					By(selection, agreementPhase))))
	})
}

// nonnegativeIntegerSum reads nonnegativity and the zero criterion from the summands. The body
// binds S and its finiteness alone: f and its sign hypothesis stay in the goal, so the induction on
// S proves the claim for every f.
func nonnegativeIntegerSum(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀S:set(B). ∀f:(B → int).",
		Hypotheses: []string{"finite(S)", "∀s:B. s ∈ S ⇒ 0 ≤ f(s)"},
		Conclusion: "0 ≤ sum(S, f) ∧ (sum(S, f) = 0 ⇔ ∀s:B. s ∈ S ⇒ f(s) = 0)",
	}, func(a *Argument, S *Expr[Set[B]], finite Fact) {
		a.Show(
			"a finite sum of nonnegative integers is zero exactly when each summand is zero",
			ByInduction(finite_set.FiniteInductFresh.Inst[B](), finite,
				Case(
					"the empty sum is zero and has no terms",
					StripQuant(),
					StripImp(),
					SplitConj(
						Case(
							"zero is nonnegative",
							ByArith(int_sum.IntSumClauses)),
						Case(
							"there are no summands",
							BySets(int_sum.IntSumClauses)))),
				Case(
					"inserting a fresh site adds one nonnegative summand",
					Derive(func(b *Argument) {
						b.FixAs[B]("x")
						b.FixAs[Set[B]]("U")
						insertion := b.Assume()
						b.FixAs[Fun[B, Int]]("f")
						nonnegative := b.Assume()
						pieces := b.Have(
							"the new summand and the previous summands are nonnegative",
							"0 ≤ f(x) ∧ (∀u:B. u ∈ U ⇒ 0 ≤ f(u))",
							BySets(nonnegative))
						previous := b.Have(
							"the previous sum is nonnegative with the claimed zero criterion",
							"0 ≤ sum(U, f) ∧ (sum(U, f) = 0 ⇔ ∀u:B. u ∈ U ⇒ f(u) = 0)",
							By(insertion, pieces))
						expanded := b.Have(
							"the inserted index contributes its own summand",
							"sum(insert(x, U), f) = f(x) + sum(U, f)",
							By(insertion, int_sum.IntSumClauses))
						zeroTest := b.Have(
							"a sum of these two nonnegative integers vanishes when both do",
							"0 ≤ sum(insert(x, U), f) ∧ (sum(insert(x, U), f) = 0 ⇔ f(x) = 0 ∧ sum(U, f) = 0)",
							ByArith(pieces, previous, expanded))
						members := b.Have(
							"the enlarged set covers the new index and the previous set",
							"(∀u:B. u ∈ insert(x, U) ⇒ f(u) = 0) ⇔ f(x) = 0 ∧ (∀u:B. u ∈ U ⇒ f(u) = 0)",
							BySets())
						b.Show(
							"combine the zero criteria",
							By(previous, zeroTest, members))
					}))))
	})
}

// integerCenteredSquares expands the squared shifts and tests when their sum vanishes.
func integerCenteredSquares(ctx *Script, nonnegative *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀S:set(B). ∀f:(B → int). ∀h:int.",
		Hypotheses: []string{"finite(S)"},
		Conclusion: "(Σ_{s∈S} (f(s) - h) * (f(s) - h)) = " +
			"(Σ_{s∈S} (f(s) * f(s) - h * h)) - 2 * h * (Σ_{s∈S} (f(s) - h)) ∧ " +
			"0 ≤ Σ_{s∈S} (f(s) - h) * (f(s) - h) ∧ " +
			"((Σ_{s∈S} (f(s) - h) * (f(s) - h)) = 0 ⇔ ∀s:B. s ∈ S ⇒ f(s) = h)",
	}, func(a *Argument, S *Expr[Set[B]], f *Arrow[B, Int], h *Expr[Int], finite Fact) {
		square := a.TermAs[Fun[B, Int]]("λs:B. (f(s) - h) * (f(s) - h)")
		difference := a.TermAs[Fun[B, Int]]("λs:B. f(s) - h")
		moment := a.TermAs[Fun[B, Int]]("λs:B. f(s) * f(s) - h * h")
		expand := a.Have(
			"expand the square at each site",
			"∀s:B. s ∈ S ⇒ (f(s) - h) * (f(s) - h) = f(s) * f(s) - h * h + (-2 * h) * (f(s) - h)",
			ByArith())
		sumExpand := a.Have(
			"sum the pointwise expansion",
			"(Σ_{s∈S} (f(s) - h) * (f(s) - h)) = Σ_{s∈S} (f(s) * f(s) - h * h + (-2 * h) * (f(s) - h))",
			By(
				expand,
				int_sum.Congruence.At(S, square,
					a.TermAs[Fun[B, Int]]("λs:B. f(s) * f(s) - h * h + (-2 * h) * (f(s) - h)"))))
		criteria := a.Have(
			"every shifted square is nonnegative and is zero at the center alone",
			"∀s:B. s ∈ S ⇒ 0 ≤ (f(s) - h) * (f(s) - h) ∧ ((f(s) - h) * (f(s) - h) = 0 ⇔ f(s) = h)",
			ByArith())
		signAndZero := a.Have(
			"sum the nonnegative shifted squares",
			"0 ≤ Σ_{s∈S} (f(s) - h) * (f(s) - h) ∧ "+
				"((Σ_{s∈S} (f(s) - h) * (f(s) - h)) = 0 ⇔ ∀s:B. s ∈ S ⇒ (f(s) - h) * (f(s) - h) = 0)",
			By(finite, criteria, At(nonnegative, S, square)))
		a.Show(
			"collect the moments and apply the zero criterion",
			SplitConjAll(
				Case(
					"collect the shifted first and second moments",
					ByArith(
						finite,
						sumExpand,
						int_sum.Combine.At(S, moment, difference,
							a.TermAs[Int]("1"), a.TermAs[Int]("-2 * h")))),
				Case(
					"the total is nonnegative",
					By(signAndZero)),
				Case(
					"each square vanishes precisely when the digit equals the center",
					By(signAndZero, criteria))))
	})
}

// shiftedNaturalMoments passes the first and second moment differences into the integers.
func shiftedNaturalMoments(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀S:set(B). ∀f:(B → num). ∀h:num.",
		Hypotheses: []string{"finite(S)"},
		Conclusion: "(Σ_{s∈S} (int_of_num(f(s)) - h)) = &sum(S, f) - &(card(S) * h) ∧ " +
			"(Σ_{s∈S} (int_of_num(f(s)) * f(s) - &h * h)) = &(Σ_{s∈S} f(s) * f(s)) - &(card(S) * h * h)",
	}, func(a *Argument, S *Expr[Set[B]], f *Arrow[B, Nat], h *Expr[Nat], finite Fact) {
		hSquared := a.TermAs[Nat]("h * h")
		fSquared := a.TermAs[Fun[B, Nat]]("λs:B. f(s) * f(s)")
		a.Show(
			"distribute subtraction and lift each natural sum",
			SplitConj(
				Case(
					"lift the first moment and its constant offset",
					By(
						finite,
						int_sum.Sub.At(S,
							a.TermAs[Fun[B, Int]]("λs:B. &f(s)"), a.TermAs[Fun[B, Int]]("λs:B. &h")),
						int_sum.IntOfNatSum.At(S, f),
						int_sum.IntOfNatSum.At(S, a.TermAs[Fun[B, Nat]]("λs:B. h")),
						nat_sum.SumConst.At(S, h))),
				Case(
					"lift the second moment and the squared constant",
					ByArith(
						finite,
						int_sum.Sub.At(S,
							a.TermAs[Fun[B, Int]]("λs:B. &f(s) * f(s)"), a.TermAs[Fun[B, Int]]("λs:B. &h * h")),
						int_sum.IntOfNatSum.At(S, fSquared),
						int_sum.IntOfNatSum.At(S, a.TermAs[Fun[B, Nat]]("λs:B. h * h")),
						nat_sum.SumConst.At(S, hSquared),
						int_embed.OfNumMul))))
	})
}

// dominantSignalPenalty weights a positive integer penalty so that even one
// unit exceeds the largest possible negative correction.
func dominantSignalPenalty(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀r w K:int.",
		Hypotheses: []string{"0 ≤ K", "0 ≤ r", "-K ≤ w", "r = 0 ⇒ 0 ≤ w"},
		Conclusion: "0 ≤ (K + 1) * r + w ∧ ((K + 1) * r + w = 0 ⇔ r = 0 ∧ w = 0)",
	}, func(a *Argument, r, w, K *Expr[Int], nonnegK, nonnegR, lowerW, nonnegativeWithoutPenalty Fact) {
		a.Cases(a.TermAs[Bool]("r = 0"))
		a.When(
			"a zero penalty leaves only its nonnegative correction",
			func(b *Argument, vanishes Fact) {
				b.Show(
					"reduce the weighted penalty to the correction",
					ByArith(vanishes, nonnegativeWithoutPenalty))
			})
		a.Otherwise(
			"a positive integer penalty is at least one",
			func(b *Argument, nonzero Fact) {
				positive := b.Have(
					"the nonzero penalty is at least one",
					"1 ≤ r ∧ 0 ≤ K + 1",
					ByArith(nonzero, nonnegK, nonnegR))
				weighted := b.Have(
					"one weighted unit of penalty exceeds the size of the correction",
					"K + 1 ≤ (K + 1) * r",
					ByArith(positive, int_ring.LessEqMulLeft.At(b.TermAs[Int]("K + 1"), b.TermAs[Int]("1"), r)))
				b.Show(
					"the combined penalty is positive",
					ByArith(weighted, lowerW, nonzero))
			})
	})
}

// quadraticDigitSelection proves that a balanced quadratic degree vanishes exactly on both agreements.
func quadraticDigitSelection(ctx *Script) *GoalStackNode {
	nonnegative := nonnegativeIntegerSum(ctx)
	squares := integerCenteredSquares(ctx, nonnegative)
	moments := shiftedNaturalMoments(ctx)
	dominant := dominantSignalPenalty(ctx)
	return ctx.Lemma(Statement{
		Binders: "∀I T:set(B). ∀v g:(B → num). ∀h k b:num.",
		Hypotheses: []string{
			"finite(I)",
			"finite(T)",
			"k ≤ b",
			"sum(T, g) + card(I) * k = sum(I, v) + card(T) * h",
		},
		Conclusion: "«digitMinus» ≤ «digitPlus» ∧ " +
			"(«digitPlus» - «digitMinus» = 0 ⇔ (∀s:B. s ∈ T ⇒ g(s) = h) ∧ (∀s:B. s ∈ I ⇒ v(s) = k))",
		Abbrev: Abbrev{
			{Name: "correctionBound", Text: "card(I) * (b * b)"},
			{Name: "penaltyWeight", Text: "«correctionBound» + 1"},
			{Name: "digitCopyPlus", Text: "2 * h * card(I) * k + (Σ_{s∈T} g(s) * g(s))"},
			{Name: "digitPlus", Text: "«penaltyWeight» * «digitCopyPlus» + (Σ_{s∈I} v(s) * v(s))"},
			{Name: "digitCopyMinus", Text: "card(T) * h * h + 2 * h * sum(I, v)"},
			{Name: "digitMinus", Text: "«penaltyWeight» * «digitCopyMinus» + card(I) * k * k"},
			{Name: "penalty", Text: "Σ_{s∈T} (int_of_num(g(s)) - h) * (int_of_num(g(s)) - h)"},
			{Name: "correction", Text: "int_of_num(Σ_{s∈I} v(s) * v(s)) - int_of_num(card(I) * k * k)"},
		},
	}, func(
		a *Argument,
		I, T *Expr[Set[B]],
		v, g *Arrow[B, Nat],
		h, k, b *Expr[Nat],
		finiteI, finiteT, kBound, balance Fact,
	) {
		readV := a.Have(
			"the old-site shifted moments read as differences of natural sums",
			"(Σ_{s∈I} (int_of_num(v(s)) - k)) = &sum(I, v) - &(card(I) * k) ∧ "+
				"(Σ_{s∈I} (int_of_num(v(s)) * v(s) - &k * k)) = &(Σ_{s∈I} v(s) * v(s)) - &(card(I) * k * k)",
			By(finiteI, At(moments, I, v, k)))
		readG := a.Have(
			"the copied-site moments have the same form",
			"(Σ_{s∈T} (int_of_num(g(s)) - h)) = &sum(T, g) - &(card(T) * h) ∧ "+
				"(Σ_{s∈T} (int_of_num(g(s)) * g(s) - &h * h)) = &(Σ_{s∈T} g(s) * g(s)) - &(card(T) * h * h)",
			By(finiteT, At(moments, T, g, h)))
		centeredBalance := a.Have(
			"the two integer shifted first moments coincide",
			"(Σ_{s∈T} (int_of_num(g(s)) - h)) = Σ_{s∈I} (int_of_num(v(s)) - k)",
			ByArith(readV, readG, balance, int_embed.OfNumAdd, int_embed.OfNumEq))
		copyEquality := a.Have(
			"integer embedding preserves equality of copied digits",
			"(∀s:B. s ∈ T ⇒ int_of_num(g(s)) = h) ⇔ ∀s:B. s ∈ T ⇒ g(s) = h",
			Simp(Fwd(int_embed.OfNumEq)),
			Basic())
		oldEquality := a.Have(
			"integer embedding preserves equality of the returned digits",
			"(∀s:B. s ∈ I ⇒ int_of_num(v(s)) = k) ⇔ ∀s:B. s ∈ I ⇒ v(s) = k",
			Simp(Fwd(int_embed.OfNumEq)),
			Basic())
		copySquares := a.Have(
			"the penalty, a sum of squares of copied-digit differences, "+
				"expands, is nonnegative and vanishes exactly at agreement",
			"«penalty» = "+
				"(Σ_{s∈T} (int_of_num(g(s)) * g(s) - &h * h)) - 2 * &h * (Σ_{s∈T} (int_of_num(g(s)) - h)) ∧ "+
				"0 ≤ «penalty» ∧ "+
				"(«penalty» = 0 ⇔ ∀s:B. s ∈ T ⇒ g(s) = h)",
			By(
				copyEquality,
				finiteT,
				At(squares, T, a.TermAs[Fun[B, Int]]("λs:B. &g(s)"), a.TermAs[Int]("&h"))))
		oldSquares := a.Have(
			"the old shifted squared sum is the correction once its first moment vanishes",
			"(Σ_{s∈I} (int_of_num(v(s)) - k) * (int_of_num(v(s)) - k)) = "+
				"«correction» - 2 * &k * (Σ_{s∈I} (int_of_num(v(s)) - k)) ∧ "+
				"0 ≤ Σ_{s∈I} (int_of_num(v(s)) - k) * (int_of_num(v(s)) - k) ∧ "+
				"((Σ_{s∈I} (int_of_num(v(s)) - k) * (int_of_num(v(s)) - k)) = 0 ⇔ ∀s:B. s ∈ I ⇒ v(s) = k)",
			By(
				oldEquality,
				finiteI,
				readV,
				At(squares, I, a.TermAs[Fun[B, Int]]("λs:B. &v(s)"), a.TermAs[Int]("&k"))))
		correction := a.Have(
			"when the penalty vanishes, the correction is a nonnegative sum of old-site squares",
			"«penalty» = 0 ⇒ 0 ≤ «correction» ∧ («correction» = 0 ⇔ ∀s:B. s ∈ I ⇒ v(s) = k)",
			Derive(func(c *Argument) {
				zeroPenalty := c.Assume()
				zeroCopy := c.Have(
					"all copied shifts vanish",
					"∀s:B. s ∈ T ⇒ int_of_num(g(s)) - h = 0",
					ByArith(zeroPenalty, copySquares, int_embed.OfNumEq))
				zeroFirst := c.Have(
					"balance then forces the old shifted first moment to vanish",
					"(Σ_{s∈I} (int_of_num(v(s)) - k)) = 0",
					By(zeroCopy, centeredBalance, int_sum.Vanish.At(T, c.TermAs[Fun[B, Int]]("λs:B. &g(s) - h"))))
				squareSum := c.Have(
					"the correction equals the old shifted sum of squares",
					"«correction» = Σ_{s∈I} (int_of_num(v(s)) - k) * (int_of_num(v(s)) - k)",
					ByArith(zeroFirst, oldSquares))
				c.Show(
					"read the sign and zero criterion of the square sum",
					By(squareSum, oldSquares))
			}))
		bound := a.Have(
			"the magnitude of the negative correction is bounded "+
				"by the number of old sites times the maximal square",
			"-int_of_num(«correctionBound») ≤ «correction»",
			ByArith(
				kBound,
				int_embed.OfNumLe,
				nat_order.LessEqMul2.At(k, b, k, b),
				nat_order.LessEqMulMono.At(
					a.TermAs[Nat]("card(I)"), a.TermAs[Nat]("k * k"), a.TermAs[Nat]("b * b"))))
		correctionBound := a.TermAs[Nat]("«correctionBound»")
		nonnegativeBound := a.Have(
			"the correction bound embeds as a nonnegative integer",
			"int_of_num(0) ≤ int_of_num(«correctionBound»)",
			ByArith(int_embed.OfNumLe.At(a.TermAs[Nat]("0"), correctionBound)))
		combined := a.Have(
			"the weighted exponent is nonnegative and is zero exactly when both terms vanish",
			"0 ≤ (&«correctionBound» + 1) * «penalty» + «correction» ∧ "+
				"(((&«correctionBound» + 1) * «penalty» + «correction» = 0) ⇔ «penalty» = 0 ∧ «correction» = 0)",
			By(
				nonnegativeBound,
				copySquares,
				bound,
				correction,
				At(
					dominant,
					a.TermAs[Int]("«penalty»"),
					a.TermAs[Int]("«correction»"),
					a.TermAs[Int]("int_of_num(«correctionBound»)"))))
		penaltyExpansion := a.Have(
			"use the shared first moment in the copied square expansion",
			"«penalty» = "+
				"(int_of_num(Σ_{s∈T} g(s) * g(s)) - int_of_num(card(T) * h * h)) - "+
				"2 * int_of_num(h) * (int_of_num(sum(I, v)) - int_of_num(card(I) * k))",
			ByArith(readV, readG, copySquares, centeredBalance))
		penaltyDifference := a.Have(
			"the two natural copied totals differ by the penalty",
			"int_of_num(«digitCopyPlus») - int_of_num(«digitCopyMinus») = «penalty»",
			ByArith(
				penaltyExpansion,
				int_embed.OfNumAdd.At(a.TermAs[Nat]("2 * h * card(I) * k"), a.TermAs[Nat]("Σ_{s∈T} g(s) * g(s)")),
				int_embed.OfNumAdd.At(a.TermAs[Nat]("card(T) * h * h"), a.TermAs[Nat]("2 * h * sum(I, v)")),
				int_embed.OfNumMul.At(a.TermAs[Nat]("2 * h * card(I)"), k),
				int_embed.OfNumMul.At(a.TermAs[Nat]("2 * h"), a.TermAs[Nat]("card(I)")),
				int_embed.OfNumMul.At(a.TermAs[Nat]("card(I)"), k),
				int_embed.OfNumMul.At(a.TermAs[Nat]("2 * h"), a.TermAs[Nat]("sum(I, v)")),
				int_embed.OfNumMul.At(a.TermAs[Nat]("2"), h)))
		factor := a.TermAs[Nat]("«penaltyWeight»")
		plus := a.TermAs[Nat]("«digitCopyPlus»")
		minus := a.TermAs[Nat]("«digitCopyMinus»")
		oldPlus := a.TermAs[Nat]("Σ_{s∈I} v(s) * v(s)")
		oldMinus := a.TermAs[Nat]("card(I) * k * k")
		signedDifference := a.Have(
			"the positive and negative totals represent that weighted exponent",
			"int_of_num(«digitPlus») - int_of_num(«digitMinus») = "+
				"(&«correctionBound» + 1) * «penalty» + «correction»",
			ByArith(
				penaltyDifference,
				int_embed.OfNumAdd.At(correctionBound, a.TermAs[Nat]("1")),
				int_embed.OfNumAdd.At(a.TermAs[Nat]("«penaltyWeight» * «digitCopyPlus»"), oldPlus),
				int_embed.OfNumAdd.At(a.TermAs[Nat]("«penaltyWeight» * «digitCopyMinus»"), oldMinus),
				int_embed.OfNumMul.At(factor, plus),
				int_embed.OfNumMul.At(factor, minus)))
		ordered := a.Have(
			"nonnegativity orders the two natural totals",
			"«digitMinus» ≤ «digitPlus»",
			ByArith(
				signedDifference,
				combined,
				int_embed.OfNumLe.At(a.TermAs[Nat]("«digitMinus»"), a.TermAs[Nat]("«digitPlus»"))))
		naturalZero := a.Have(
			"a natural difference over its bound is zero exactly when the signed difference is",
			"∀m n:num. n ≤ m ⇒ (m - n = 0 ⇔ int_of_num(m) - int_of_num(n) = 0)",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				n := b.FixAs[Nat]("n")
				bounded := b.Assume()
				b.Show(
					"both differences vanish exactly when the two naturals are equal",
					ByArith(bounded, int_embed.OfNumEq.At(m, n)))
			}))
		a.Show(
			"read both agreement conditions from the zero-degree case",
			By(
				ordered,
				naturalZero.At(a.TermAs[Nat]("«digitPlus»"), a.TermAs[Nat]("«digitMinus»")),
				signedDifference,
				combined,
				copySquares,
				correction))
	})
}
