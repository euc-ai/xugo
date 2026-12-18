// cancellation.go — the two cancellation laws of the asymptotic order, a
// nonzero common factor and a common summand, and the assembly of the
// chapter's asymptotic cancellation theorem.

package strassen_preorder

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// AsymptoticCancelFactor — a nonzero common factor cancels in the asymptotic
// order: x·t ≲ y·t gives x ≲ y. The asymptotic order is again a Strassen
// preorder, in which t lies between the unit and N copies of it, so
// xⁿ ≲ xⁿ·t ≲ yⁿ·t ≲ N·yⁿ for every n; a fixed number of copies is
// subexponential, and idempotence removes the second level.
var AsymptoticCancelFactor = asymptoticCancelFactorThm{family.Add(registry.ProofEntry{
	Name: "AsymptoticCancelFactor",
	Key:  "prop_37f8ca0d0a3a0a01",
	Build: family.Sections(Statement{
		Binders: "∀S:strassen_order_on(A). ∀x y t:A.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"t ∈ S.carrier",
			"t ≠ S.zero",
			"subexp_copies(S, x * t, y * t)",
		},
		Conclusion: "subexp_copies(S, x, y)",
		Abbrev: Abbrev{
			{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"},
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A common factor survives iteration: x·t ≤ y·t gives xⁿ·t ≤ yⁿ·t.
		iterateCommonFactor := ctx.Lemma(Statement{
			Binders: "∀S:strassen_order_on(A). ∀x y t:A. ∀n:num.",
			Hypotheses: []string{
				"x ∈ S.carrier",
				"y ∈ S.carrier",
				"t ∈ S.carrier",
				"x * t ≤ y * t",
			},
			Conclusion: "«power»(x, n) * t ≤ «power»(y, n) * t",
		}, func(
			arg *Argument,
			order Fact,
			x, y, t *Expr[A],
			xIn, yIn, tIn, compared Fact,
		) {
			carrier := arg.TermAs[Set[A]]("S.carrier")
			mul := arg.TermAs[Fun2[A, A, A]]("S.mul")
			one := arg.TermAs[A]("S.one")
			le := arg.TermAs[Fun2[A, A, Bool]]("S.le")
			laws := readStrassenOrder(arg, order)
			reflexive := arg.Have(
				"the order is reflexive on the carrier",
				"∀v:A. v ∈ S.carrier ⇒ v ≤ v",
				By(laws.elements))
			transitive := arg.Have(
				"the order is transitive on the carrier",
				"∀v w s:A. v ∈ S.carrier ∧ w ∈ S.carrier ∧ s ∈ S.carrier ⇒ (v ≤ w ∧ w ≤ s ⇒ v ≤ s)",
				By(laws.operations))
			compatible := arg.Have(
				"the order is compatible with multiplication",
				"∀v w s:A. v ∈ S.carrier ∧ w ∈ S.carrier ∧ s ∈ S.carrier ⇒ (v ≤ w ⇒ v * s ≤ w * s)",
				By(laws.operations))
			arg.Show(
				"iterate in the multiplicative monoid",
				By(
					laws.multiplication,
					reflexive,
					transitive,
					compatible,
					xIn,
					yIn,
					tIn,
					compared,
					At(comm_monoid.PreorderCommonTermPow, carrier, mul, one, le, x, y, t)))
		})
		// With the common factor between the unit and N copies of the unit,
		// xⁿ = xⁿ·1 ≤ xⁿ·t ≤ yⁿ·t = t·yⁿ ≤ N·yⁿ.
		boundWithCommonFactor := ctx.Lemma(Statement{
			Binders: "∀S:strassen_order_on(A). ∀x y t:A. ∀N n:num.",
			Hypotheses: []string{
				"x ∈ S.carrier",
				"y ∈ S.carrier",
				"t ∈ S.carrier",
				"S.one ≤ t",
				"t ≤ «copies»(N)",
				"x * t ≤ y * t",
			},
			Conclusion: "«power»(x, n) ≤ «copies»(N) * «power»(y, n)",
		}, func(arg *Argument, order Fact, x, y, t *Expr[A], N, n *Expr[Nat],
			xIn, yIn, tIn, unitBelowT, tBelowCopies, compared Fact) {
			S := arg.TermAs[StrassenOps[A]]("S")
			one := arg.TermAs[A]("S.one")
			laws := readStrassenOrder(arg, order)
			xPower := arg.TermAs[A]("«power»(x, n)")
			yPower := arg.TermAs[A]("«power»(y, n)")
			copies := arg.TermAs[A]("«copies»(N)")
			unitIn := arg.Have(
				"the unit lies in the carrier",
				"S.one ∈ S.carrier",
				By(comm_monoid.IdentityIn.Read(laws.multiplication)))
			factorsIn := arg.Have(
				"the n-th powers and N copies of the unit lie in the carrier",
				"«power»(x, n) ∈ S.carrier ∧ «power»(y, n) ∈ S.carrier ∧ «copies»(N) ∈ S.carrier",
				By(order, xIn, yIn, PowerIn.At(S, x, n), PowerIn.At(S, y, n), CopiesIn.At(S, N)))
			productsIn := arg.Have(
				"the products of the chain lie in the carrier",
				"«power»(x, n) * t ∈ S.carrier ∧ "+
					"«power»(y, n) * t ∈ S.carrier ∧ "+
					"«copies»(N) * «power»(y, n) ∈ S.carrier",
				By(
					factorsIn,
					tIn,
					At(comm_monoid.OpIn.Read(laws.multiplication), xPower, t),
					At(comm_monoid.OpIn.Read(laws.multiplication), yPower, t),
					At(comm_monoid.OpIn.Read(laws.multiplication), copies, yPower)))
			iterated := arg.Have(
				"the common factor survives iteration",
				"«power»(x, n) * t ≤ «power»(y, n) * t",
				By(
					order,
					xIn,
					yIn,
					tIn,
					compared,
					At(ctx.AtTypeVars(iterateCommonFactor, TypeBinder.BindA[A]()), S, x, y, t, n)))
			unitTimesPower := arg.Have(
				"multiply 1 ≤ t by xⁿ",
				"S.one * «power»(x, n) ≤ t * «power»(x, n)",
				By(unitIn, tIn, factorsIn, unitBelowT, At(laws.operations, one, t, xPower)))
			unitCommutes := arg.Have(
				"the unit commutes with xⁿ",
				"S.one * «power»(x, n) = «power»(x, n) * S.one",
				By(unitIn, factorsIn, At(comm_monoid.CommOn.Read(laws.multiplication), one, xPower)))
			factorCommutes := arg.Have(
				"t commutes with xⁿ",
				"t * «power»(x, n) = «power»(x, n) * t",
				By(tIn, factorsIn, At(comm_monoid.CommOn.Read(laws.multiplication), t, xPower)))
			unitRemoved := arg.Have(
				"xⁿ times the unit is xⁿ",
				"«power»(x, n) * S.one = «power»(x, n)",
				By(factorsIn, At(comm_monoid.RightIdentityOn.Read(laws.multiplication), xPower)))
			lower := arg.Have(
				"xⁿ lies below xⁿ·t",
				"«power»(x, n) ≤ «power»(x, n) * t",
				By(unitTimesPower, unitCommutes, factorCommutes, unitRemoved))
			copiesTimesPower := arg.Have(
				"multiply t ≤ N by yⁿ",
				"t * «power»(y, n) ≤ «copies»(N) * «power»(y, n)",
				By(tIn, factorsIn, tBelowCopies, At(laws.operations, t, copies, yPower)))
			targetCommutes := arg.Have(
				"t commutes with yⁿ",
				"t * «power»(y, n) = «power»(y, n) * t",
				By(tIn, factorsIn, At(comm_monoid.CommOn.Read(laws.multiplication), t, yPower)))
			upper := arg.Have(
				"yⁿ·t lies below N copies of yⁿ",
				"«power»(y, n) * t ≤ «copies»(N) * «power»(y, n)",
				By(targetCommutes, copiesTimesPower))
			middle := arg.Have(
				"xⁿ lies below yⁿ·t",
				"«power»(x, n) ≤ «power»(y, n) * t",
				By(
					factorsIn,
					productsIn,
					lower,
					iterated,
					At(
						laws.operations,
						xPower,
						arg.TermAs[A]("«power»(x, n) * t"),
						arg.TermAs[A]("«power»(y, n) * t"))))
			arg.Show(
				"chain through yⁿ·t",
				By(
					factorsIn,
					productsIn,
					middle,
					upper,
					At(
						laws.operations,
						xPower,
						arg.TermAs[A]("«power»(y, n) * t"),
						arg.TermAs[A]("«copies»(N) * «power»(y, n)"))))
		})
		// A fixed positive number of copies at every exponent is subexponential.
		liftFixedCopyBound := ctx.Lemma(Statement{
			Binders:    "∀S:strassen_ops(A). ∀x y:A. ∀K:num.",
			Hypotheses: []string{"0 < K", "∀n:num. «power»(x, n) ≤ «copies»(K) * «power»(y, n)"},
			Conclusion: "subexp_copies(S, x, y)",
		}, func(
			arg *Argument,
			S *Expr[StrassenOps[A]],
			x, y *Expr[A],
			K *Expr[Nat],
			positiveK, fixed Fact,
		) {
			arg.Do(Simp(Fwd(SubexpCopiesDef)))
			e := arg.FixAs[Real]("e")
			positive := arg.Assume()
			N, threshold := arg.ObtainAs[Nat](
				"a threshold N with log K < N·e",
				"∃N:num. log(&K) < &N * e",
				By(positive, At(real_archimedean.Archimedean, e, arg.TermAs[Real]("log(&K)"))))
			arg.Take(N)
			n := arg.FixAs[Nat]("n")
			late := arg.Assume()
			budget := arg.Have(
				"the budget e·n only grows past the threshold",
				"e * &N ≤ e * &n",
				ByArith(
					late,
					positive,
					At(real_order_ring.LessEqMulLeft, e, arg.TermAs[Real]("&N"), arg.TermAs[Real]("&n"))))
			arg.Take(K)
			arg.Show(
				"K copies at every later exponent",
				SplitConj(
					Case(
						"K is positive and its logarithm fits the budget",
						ByArith(positiveK, threshold, budget)),
					Case(
						"the given comparison at n",
						By(At(fixed, n)))))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			order Fact,
			x, y, t *Expr[A],
			xIn, yIn, tIn, tNonzero, compared Fact,
		) {
			S := arg.TermAs[StrassenOps[A]]("S")
			one := arg.TermAs[A]("S.one")
			laws := readStrassenOrder(arg, order)
			asymptotic := arg.TermAs[StrassenOps[A]]("strassen_asymptotic(S)")
			asymptoticOrder := arg.Have(
				"the asymptotic order is a Strassen preorder",
				"strassen_order_on(strassen_asymptotic(S))",
				By(order, AsymptoticStrassenOrder.At(S)))
			N, bound := arg.ObtainAs[Nat](
				"bound t by a positive number N of copies of the unit",
				"∃N:num. 0 < N ∧ t ≤ «copies»(N)",
				By(order, tIn, BoundedByCopies.At(S, t)))
			bounds := arg.Conjuncts(
				bound,
				"N is positive",
				"t lies below N copies of the unit")
			copies := arg.TermAs[A]("«copies»(N)")
			unitIn := arg.Have(
				"the unit lies in the carrier",
				"S.one ∈ S.carrier",
				By(comm_monoid.IdentityIn.Read(laws.multiplication)))
			copiesIn := arg.Have(
				"N copies of the unit lie in the carrier",
				"«copies»(N) ∈ S.carrier",
				By(order, CopiesIn.At(S, N)))
			aboveUnit := arg.Have(
				"the nonzero t lies above the unit",
				"S.one ≤ t",
				By(tIn, tNonzero, At(laws.elements, t)))
			unitBelowT := arg.Have(
				"the unit lies asymptotically below t",
				"subexp_copies(S, S.one, t)",
				By(order, unitIn, tIn, aboveUnit, AsymptoticExtendsOrder.At(S, one, t)))
			tBelowCopies := arg.Have(
				"t lies asymptotically below N copies of the unit",
				"subexp_copies(S, t, «copies»(N))",
				By(order, tIn, copiesIn, bounds[1], AsymptoticExtendsOrder.At(S, t, copies)))
			fixedCopies := arg.Have(
				"N copies bound every power in the asymptotic order",
				"∀n:num. subexp_copies(S, «power»(x, n), «copies»(N) * «power»(y, n))",
				By(
					asymptoticOrder,
					xIn,
					yIn,
					tIn,
					unitBelowT,
					tBelowCopies,
					compared,
					At(
						ctx.AtTypeVars(boundWithCommonFactor, TypeBinder.BindA[A]()),
						asymptotic, x, y, t, N)))
			twice := arg.Have(
				"a fixed number of copies is subexponential",
				"subexp_copies(strassen_asymptotic(S), x, y)",
				By(
					bounds[0],
					fixedCopies,
					At(ctx.AtTypeVars(liftFixedCopyBound, TypeBinder.BindA[A]()), asymptotic, x, y, N)))
			arg.Show(
				"idempotence removes the second level",
				By(order, xIn, yIn, twice, AsymptoticIdempotent.At(S, x, y)))
		})
	}),
})}

// AsymptoticCancelSummand — a common summand cancels in the asymptotic order:
// x + t ≲ y + t gives x ≲ y. A zero y forces x to be zero. For a nonzero y,
// t lies below N copies of y; repeating the translated comparison N·i times
// and cancelling the factor N compares i copies of x with i + 1 copies of y
// for every i, which telescopes to xⁿ ≲ (n + 1)·yⁿ; linearly many copies are
// subexponential, and idempotence removes the second level.
var AsymptoticCancelSummand = asymptoticCancelSummandThm{family.Add(registry.ProofEntry{
	Name: "AsymptoticCancelSummand",
	Key:  "prop_c476b9937820c260",
	Build: family.Sections(Statement{
		Binders: "∀S:strassen_order_on(A). ∀x y t:A.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"t ∈ S.carrier",
			"subexp_copies(S, x + t, y + t)",
		},
		Conclusion: "subexp_copies(S, x, y)",
		Abbrev: Abbrev{
			{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"},
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A common summand survives repetition: x + t ≤ y + t gives
		// n·x + t ≤ n·y + t, the n-fold sums of the additive monoid being
		// n copies.
		iterateCommonSummand := ctx.Lemma(Statement{
			Binders: "∀S:strassen_order_on(A). ∀x y t:A. ∀n:num.",
			Hypotheses: []string{
				"x ∈ S.carrier",
				"y ∈ S.carrier",
				"t ∈ S.carrier",
				"x + t ≤ y + t",
			},
			Conclusion: "«copies»(n) * x + t ≤ «copies»(n) * y + t",
		}, func(
			arg *Argument,
			order Fact,
			x, y, t *Expr[A],
			n *Expr[Nat],
			xIn, yIn, tIn, compared Fact,
		) {
			S := arg.TermAs[StrassenOps[A]]("S")
			carrier := arg.TermAs[Set[A]]("S.carrier")
			add := arg.TermAs[Fun2[A, A, A]]("S.add")
			zero := arg.TermAs[A]("S.zero")
			le := arg.TermAs[Fun2[A, A, Bool]]("S.le")
			laws := readStrassenOrder(arg, order)
			reflexive := arg.Have(
				"the order is reflexive on the carrier",
				"∀v:A. v ∈ S.carrier ⇒ v ≤ v",
				By(laws.elements))
			transitive := arg.Have(
				"the order is transitive on the carrier",
				"∀v w s:A. v ∈ S.carrier ∧ w ∈ S.carrier ∧ s ∈ S.carrier ⇒ (v ≤ w ∧ w ≤ s ⇒ v ≤ s)",
				By(laws.operations))
			compatible := arg.Have(
				"the order is compatible with addition",
				"∀v w s:A. v ∈ S.carrier ∧ w ∈ S.carrier ∧ s ∈ S.carrier ⇒ (v ≤ w ⇒ v + s ≤ w + s)",
				By(laws.operations))
			repeated := arg.Have(
				"iterate in the additive monoid",
				"monoid_pow(S.add, S.zero, x, n) + t ≤ monoid_pow(S.add, S.zero, y, n) + t",
				By(
					laws.addition,
					reflexive,
					transitive,
					compatible,
					xIn,
					yIn,
					tIn,
					compared,
					At(comm_monoid.PreorderCommonTermPow, carrier, add, zero, le, x, y, t, n)))
			copies := arg.TermAs[A]("«copies»(n)")
			copiesIn := arg.Have(
				"n copies of the unit lie in the carrier",
				"«copies»(n) ∈ S.carrier",
				By(order, CopiesIn.At(S, n)))
			sourceSum := arg.Have(
				"x times n copies is the n-fold sum of x",
				"x * «copies»(n) = monoid_pow(S.add, S.zero, x, n)",
				By(order, xIn, MulCopies.At(S, x, n)))
			sourceCommutes := arg.Have(
				"n copies commute with x",
				"«copies»(n) * x = x * «copies»(n)",
				By(copiesIn, xIn, At(comm_monoid.CommOn.Read(laws.multiplication), copies, x)))
			targetSum := arg.Have(
				"y times n copies is the n-fold sum of y",
				"y * «copies»(n) = monoid_pow(S.add, S.zero, y, n)",
				By(order, yIn, MulCopies.At(S, y, n)))
			targetCommutes := arg.Have(
				"n copies commute with y",
				"«copies»(n) * y = y * «copies»(n)",
				By(copiesIn, yIn, At(comm_monoid.CommOn.Read(laws.multiplication), copies, y)))
			arg.Show(
				"write the n-fold sums as n copies",
				By(Normalized, repeated, sourceSum, sourceCommutes, targetSum, targetCommutes))
		})
		// Compatibility with addition on the left: x ≲ y gives t + x ≲ t + y.
		addOnLeft := ctx.Lemma(Statement{
			Binders: "∀S:strassen_order_on(A). ∀x y t:A.",
			Hypotheses: []string{
				"x ∈ S.carrier",
				"y ∈ S.carrier",
				"t ∈ S.carrier",
				"subexp_copies(S, x, y)",
			},
			Conclusion: "subexp_copies(S, t + x, t + y)",
		}, func(
			arg *Argument,
			order Fact,
			x, y, t *Expr[A],
			xIn, yIn, tIn, compared Fact,
		) {
			S := arg.TermAs[StrassenOps[A]]("S")
			laws := readStrassenOrder(arg, order)
			onRight := arg.Have(
				"add t on the right",
				"subexp_copies(S, x + t, y + t)",
				By(order, xIn, yIn, tIn, compared, AsymptoticAddMonotone.At(S, x, y, t)))
			sourceCommutes := arg.Have(
				"x + t = t + x",
				"x + t = t + x",
				By(xIn, tIn, At(comm_monoid.CommOn.Read(laws.addition), x, t)))
			targetCommutes := arg.Have(
				"y + t = t + y",
				"y + t = t + y",
				By(yIn, tIn, At(comm_monoid.CommOn.Read(laws.addition), y, t)))
			arg.Show(
				"addition commutes",
				By(onRight, sourceCommutes, targetCommutes))
		})
		// Repeating a translated comparison: x + t ≲ y + t gives
		// n·x ≲ n·y + t, since n·x ≤ n·x + t and the common summand survives
		// repetition in the asymptotic order.
		boundRepeatedSums := ctx.Lemma(Statement{
			Binders: "∀S:strassen_order_on(A). ∀x y t:A. ∀n:num.",
			Hypotheses: []string{
				"x ∈ S.carrier",
				"y ∈ S.carrier",
				"t ∈ S.carrier",
				"subexp_copies(S, x + t, y + t)",
			},
			Conclusion: "subexp_copies(S, «copies»(n) * x, «copies»(n) * y + t)",
		}, func(
			arg *Argument,
			order Fact,
			x, y, t *Expr[A],
			n *Expr[Nat],
			xIn, yIn, tIn, translated Fact,
		) {
			S := arg.TermAs[StrassenOps[A]]("S")
			laws := readStrassenOrder(arg, order)
			asymptotic := arg.TermAs[StrassenOps[A]]("strassen_asymptotic(S)")
			asymptoticOrder := arg.Have(
				"the asymptotic order is a Strassen preorder",
				"strassen_order_on(strassen_asymptotic(S))",
				By(order, AsymptoticStrassenOrder.At(S)))
			sourceCopies := arg.TermAs[A]("«copies»(n) * x")
			targetCopies := arg.TermAs[A]("«copies»(n) * y")
			sourceSum := arg.TermAs[A]("«copies»(n) * x + t")
			targetSum := arg.TermAs[A]("«copies»(n) * y + t")
			copiesIn := arg.Have(
				"n copies of x and of y lie in the carrier",
				"«copies»(n) * x ∈ S.carrier ∧ «copies»(n) * y ∈ S.carrier",
				By(order, xIn, yIn, ScaledIn.At(S, x, n), ScaledIn.At(S, y, n)))
			sumsIn := arg.Have(
				"adding t stays in the carrier",
				"«copies»(n) * x + t ∈ S.carrier ∧ «copies»(n) * y + t ∈ S.carrier",
				By(
					copiesIn,
					tIn,
					At(comm_monoid.OpIn.Read(laws.addition), sourceCopies, t),
					At(comm_monoid.OpIn.Read(laws.addition), targetCopies, t)))
			repeated := arg.Have(
				"the common summand survives repetition",
				"subexp_copies(S, «copies»(n) * x + t, «copies»(n) * y + t)",
				By(
					asymptoticOrder,
					xIn,
					yIn,
					tIn,
					translated,
					At(
						ctx.AtTypeVars(iterateCommonSummand, TypeBinder.BindA[A]()),
						asymptotic, x, y, t, n)))
			belowSum := arg.Have(
				"n·x lies below n·x + t",
				"«copies»(n) * x ≤ «copies»(n) * x + t",
				By(copiesIn, tIn, At(laws.operations, sourceCopies, t, t)))
			belowSumAsymptotic := arg.Have(
				"n·x lies asymptotically below n·x + t",
				"subexp_copies(S, «copies»(n) * x, «copies»(n) * x + t)",
				By(order, copiesIn, sumsIn, belowSum, AsymptoticExtendsOrder.At(S, sourceCopies, sourceSum)))
			arg.Show(
				"chain the two comparisons",
				By(
					order,
					copiesIn,
					sumsIn,
					belowSumAsymptotic,
					repeated,
					AsymptoticTransitive.At(S, sourceCopies, sourceSum, targetSum)))
		})
		// A translated comparison with zero, x + t ≲ 0 + t, forces x = 0: a
		// nonzero x gives N + 1 ≤ (N + 1)·x ≲ t ≲ N for a bound t ≤ N, while
		// the asymptotic order compares copies of the unit as their counts.
		zeroTargetForcesZeroSource := ctx.Lemma(Statement{
			Binders: "∀S:strassen_order_on(A). ∀x t:A.",
			Hypotheses: []string{
				"x ∈ S.carrier",
				"t ∈ S.carrier",
				"subexp_copies(S, x + t, S.zero + t)",
			},
			Conclusion: "x = S.zero",
		}, func(
			arg *Argument,
			order Fact,
			x, t *Expr[A],
			xIn, tIn, translated Fact,
		) {
			S := arg.TermAs[StrassenOps[A]]("S")
			zero := arg.TermAs[A]("S.zero")
			one := arg.TermAs[A]("S.one")
			laws := readStrassenOrder(arg, order)
			nonzero := arg.SupposeNot()
			zeroIn := arg.Have(
				"zero lies in the carrier",
				"S.zero ∈ S.carrier",
				By(comm_monoid.IdentityIn.Read(laws.addition)))
			unitIn := arg.Have(
				"the unit lies in the carrier",
				"S.one ∈ S.carrier",
				By(comm_monoid.IdentityIn.Read(laws.multiplication)))
			unitBelowX := arg.Have(
				"a nonzero x lies above the unit",
				"S.one ≤ x",
				By(xIn, nonzero, At(laws.elements, x)))
			N, upper := arg.ObtainAs[Nat](
				"bound t by a positive number N of copies of the unit",
				"∃N:num. 0 < N ∧ t ≤ «copies»(N)",
				By(order, tIn, BoundedByCopies.At(S, t)))
			upperFacts := arg.Conjuncts(
				upper,
				"N is positive",
				"t lies below N copies of the unit")
			next := arg.TermAs[Nat]("N + 1")
			copiesN := arg.TermAs[A]("«copies»(N)")
			copiesNext := arg.TermAs[A]("«copies»(N + 1)")
			nextX := arg.TermAs[A]("«copies»(N + 1) * x")
			copiesIn := arg.Have(
				"N and N + 1 copies of the unit lie in the carrier",
				"«copies»(N) ∈ S.carrier ∧ «copies»(N + 1) ∈ S.carrier",
				By(order, CopiesIn.At(S, N), CopiesIn.At(S, next)))
			nextXIn := arg.Have(
				"N + 1 copies of x lie in the carrier",
				"«copies»(N + 1) * x ∈ S.carrier",
				By(order, xIn, ScaledIn.At(S, x, next)))
			upperAsymptotic := arg.Have(
				"t lies asymptotically below N copies of the unit",
				"subexp_copies(S, t, «copies»(N))",
				By(order, tIn, copiesIn, upperFacts[1], AsymptoticExtendsOrder.At(S, t, copiesN)))
			nextReflexive := arg.Have(
				"N + 1 copies compare with themselves",
				"«copies»(N + 1) ≤ «copies»(N + 1)",
				By(copiesIn, At(laws.elements, copiesNext)))
			lowerProduct := arg.Have(
				"multiply 1 ≤ x by N + 1 copies",
				"«copies»(N + 1) * S.one ≤ «copies»(N + 1) * x",
				By(
					order,
					copiesIn,
					unitIn,
					xIn,
					nextReflexive,
					unitBelowX,
					MulComparisons.At(S, copiesNext, copiesNext, one, x)))
			removeUnit := arg.Have(
				"N + 1 copies times the unit are N + 1 copies",
				"«copies»(N + 1) * S.one = «copies»(N + 1)",
				By(copiesIn, At(comm_monoid.RightIdentityOn.Read(laws.multiplication), copiesNext)))
			lower := arg.Have(
				"N + 1 copies of the unit lie below N + 1 copies of x",
				"«copies»(N + 1) ≤ «copies»(N + 1) * x",
				By(lowerProduct, removeUnit))
			lowerAsymptotic := arg.Have(
				"the same comparison in the asymptotic order",
				"subexp_copies(S, «copies»(N + 1), «copies»(N + 1) * x)",
				By(order, copiesIn, nextXIn, lower, AsymptoticExtendsOrder.At(S, copiesNext, nextX)))
			repeated := arg.Have(
				"repeat the translated comparison N + 1 times",
				"subexp_copies(S, «copies»(N + 1) * x, «copies»(N + 1) * S.zero + t)",
				By(
					order,
					xIn,
					zeroIn,
					tIn,
					translated,
					At(ctx.AtTypeVars(boundRepeatedSums, TypeBinder.BindA[A]()), S, x, zero, t, next)))
			zeroProduct := arg.Have(
				"every multiple of zero is zero",
				"«copies»(N + 1) * S.zero = S.zero",
				By(copiesIn, At(laws.elements, copiesNext)))
			zeroSum := arg.Have(
				"adding zero leaves t",
				"S.zero + t = t",
				By(tIn, At(comm_monoid.LeftIdentityOn.Read(laws.addition), t)))
			multipleBelowT := arg.Have(
				"N + 1 copies of x lie asymptotically below t",
				"subexp_copies(S, «copies»(N + 1) * x, t)",
				By(repeated, zeroProduct, zeroSum))
			nextBelowT := arg.Have(
				"N + 1 copies of the unit lie asymptotically below t",
				"subexp_copies(S, «copies»(N + 1), t)",
				By(
					order,
					copiesIn,
					nextXIn,
					tIn,
					lowerAsymptotic,
					multipleBelowT,
					AsymptoticTransitive.At(S, copiesNext, nextX, t)))
			reversed := arg.Have(
				"N + 1 copies lie asymptotically below N copies",
				"subexp_copies(S, «copies»(N + 1), «copies»(N))",
				By(
					order,
					copiesIn,
					tIn,
					nextBelowT,
					upperAsymptotic,
					AsymptoticTransitive.At(S, copiesNext, t, copiesN)))
			asymptoticOrder := arg.Have(
				"the asymptotic order is a Strassen preorder",
				"strassen_order_on(strassen_asymptotic(S))",
				By(order, AsymptoticStrassenOrder.At(S)))
			impossible := arg.Have(
				"the asymptotic order compares copies of the unit as their counts",
				"N + 1 ≤ N",
				By(reversed, At(readStrassenOrder(arg, asymptoticOrder).naturals, next, N)))
			arg.Show(
				"no number is at least its successor",
				ByArith(impossible))
		})
		// With t below N copies of y, repeating the translated comparison
		// N·i times and replacing t gives N·i copies of x below N·(i + 1)
		// copies of y; cancelling the nonzero factor N compares i copies of x
		// with i + 1 copies of y.
		compareAdjacentCopies := ctx.Lemma(Statement{
			Binders: "∀S:strassen_order_on(A). ∀x y t:A. ∀N i:num.",
			Hypotheses: []string{
				"x ∈ S.carrier",
				"y ∈ S.carrier",
				"t ∈ S.carrier",
				"0 < N",
				"subexp_copies(S, t, «copies»(N) * y)",
				"subexp_copies(S, x + t, y + t)",
			},
			Conclusion: "subexp_copies(S, «copies»(i) * x, «copies»(i + 1) * y)",
		}, func(arg *Argument, order Fact, x, y, t *Expr[A], N, i *Expr[Nat],
			xIn, yIn, tIn, positiveN, tBound, translated Fact) {
			S := arg.TermAs[StrassenOps[A]]("S")
			laws := readStrassenOrder(arg, order)
			addIn := comm_monoid.OpIn.Read(laws.addition)
			next := arg.TermAs[Nat]("i + 1")
			blocks := arg.TermAs[Nat]("N * i")
			copiesN := arg.TermAs[A]("«copies»(N)")
			copiesI := arg.TermAs[A]("«copies»(i)")
			copiesNext := arg.TermAs[A]("«copies»(i + 1)")
			blocksX := arg.TermAs[A]("«copies»(N * i) * x")
			blocksY := arg.TermAs[A]("«copies»(N * i) * y")
			boundY := arg.TermAs[A]("«copies»(N) * y")
			iX := arg.TermAs[A]("«copies»(i) * x")
			nextY := arg.TermAs[A]("«copies»(i + 1) * y")
			copiesIn := arg.Have(
				"N, i and i + 1 copies of the unit lie in the carrier",
				"«copies»(N) ∈ S.carrier ∧ «copies»(i) ∈ S.carrier ∧ «copies»(i + 1) ∈ S.carrier",
				By(order, CopiesIn.At(S, N), CopiesIn.At(S, i), CopiesIn.At(S, next)))
			multiplesIn := arg.Have(
				"the multiples of x and y lie in the carrier",
				"«copies»(N * i) * x ∈ S.carrier ∧ "+
					"«copies»(N * i) * y ∈ S.carrier ∧ "+
					"«copies»(N) * y ∈ S.carrier ∧ "+
					"«copies»(i) * x ∈ S.carrier ∧ "+
					"«copies»(i + 1) * y ∈ S.carrier",
				By(
					order,
					xIn,
					yIn,
					ScaledIn.At(S, x, blocks),
					ScaledIn.At(S, y, blocks),
					ScaledIn.At(S, y, N),
					ScaledIn.At(S, x, i),
					ScaledIn.At(S, y, next)))
			sumsIn := arg.Have(
				"adjoining t or its bound stays in the carrier",
				"«copies»(N * i) * y + t ∈ S.carrier ∧ «copies»(N * i) * y + «copies»(N) * y ∈ S.carrier",
				By(multiplesIn, tIn, At(addIn, blocksY, t), At(addIn, blocksY, boundY)))
			repeated := arg.Have(
				"repeat the translated comparison N·i times",
				"subexp_copies(S, «copies»(N * i) * x, «copies»(N * i) * y + t)",
				By(
					order,
					xIn,
					yIn,
					tIn,
					translated,
					At(ctx.AtTypeVars(boundRepeatedSums, TypeBinder.BindA[A]()), S, x, y, t, blocks)))
			replaceT := arg.Have(
				"replace t by its bound beside N·i copies of y",
				"subexp_copies(S, «copies»(N * i) * y + t, «copies»(N * i) * y + «copies»(N) * y)",
				By(
					order,
					tIn,
					multiplesIn,
					tBound,
					At(ctx.AtTypeVars(addOnLeft, TypeBinder.BindA[A]()), S, t, boundY, blocksY)))
			added := arg.Have(
				"N·i copies of x lie below N·i copies of y plus N copies of y",
				"subexp_copies(S, «copies»(N * i) * x, «copies»(N * i) * y + «copies»(N) * y)",
				By(
					order,
					multiplesIn,
					sumsIn,
					repeated,
					replaceT,
					AsymptoticTransitive.At(
						S,
						blocksX,
						arg.TermAs[A]("«copies»(N * i) * y + t"),
						arg.TermAs[A]("«copies»(N * i) * y + «copies»(N) * y"))))
			sumCopies := arg.Have(
				"the two multiples of y add their copy counts",
				"«copies»(N * i) * y + «copies»(N) * y = «copies»(N * i + N) * y",
				By(order, yIn, CopiesAdd.At(S, y, blocks, N)))
			factorCount := arg.Have(
				"N·i + N = N·(i + 1)",
				"N * i + N = N * (i + 1)",
				ByArith())
			scaled := arg.Have(
				"N·i copies of x lie below N·(i + 1) copies of y",
				"subexp_copies(S, «copies»(N * i) * x, «copies»(N * (i + 1)) * y)",
				By(added, sumCopies, factorCount))
			assoc := comm_monoid.AssocOn.Read(laws.multiplication)
			commute := comm_monoid.CommOn.Read(laws.multiplication)
			sourceFactor := arg.Have(
				"N·i copies of x are i copies of x times N copies",
				"«copies»(i) * x * «copies»(N) = «copies»(N * i) * x",
				By(
					multiplesIn,
					copiesIn,
					xIn,
					order,
					At(commute, iX, copiesN),
					At(assoc, copiesN, copiesI, x),
					CopiesMul.At(S, N, i)))
			targetFactor := arg.Have(
				"N·(i + 1) copies of y are i + 1 copies of y times N copies",
				"«copies»(i + 1) * y * «copies»(N) = «copies»(N * (i + 1)) * y",
				By(
					multiplesIn,
					copiesIn,
					yIn,
					order,
					At(commute, nextY, copiesN),
					At(assoc, copiesN, copiesNext, y),
					CopiesMul.At(S, N, next)))
			withFactor := arg.Have(
				"both sides carry the factor N copies",
				"subexp_copies(S, «copies»(i) * x * «copies»(N), «copies»(i + 1) * y * «copies»(N))",
				By(scaled, sourceFactor, targetFactor))
			nonzero := arg.Have(
				"N copies of the unit are not zero",
				"«copies»(N) ≠ S.zero",
				By(order, positiveN, CopiesNonzero.At(S, N)))
			arg.Show(
				"cancel the factor N",
				By(
					order,
					multiplesIn,
					copiesIn,
					nonzero,
					withFactor,
					AsymptoticCancelFactor.At(S, iX, nextY, copiesN)))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			order Fact,
			x, y, t *Expr[A],
			xIn, yIn, tIn, translated Fact,
		) {
			S := arg.TermAs[StrassenOps[A]]("S")
			zeroElem := arg.TermAs[A]("S.zero")
			one := arg.TermAs[A]("S.one")
			laws := readStrassenOrder(arg, order)
			arg.Cases(arg.TermAs[Bool]("y = S.zero"))
			arg.When(
				"a zero y forces x to be zero",
				func(zero *Argument, yZero Fact) {
					zeroTranslated := zero.Have(
						"the translated comparison at y = 0",
						"subexp_copies(S, x + t, S.zero + t)",
						By(Normalized, translated, yZero))
					xZero := zero.Have(
						"a translated comparison with zero makes x zero",
						"x = S.zero",
						By(
							order,
							xIn,
							tIn,
							zeroTranslated,
							At(ctx.AtTypeVars(zeroTargetForcesZeroSource, TypeBinder.BindA[A]()), S, x, t)))
					zeroIn := zero.Have(
						"zero lies in the carrier",
						"S.zero ∈ S.carrier",
						By(comm_monoid.IdentityIn.Read(laws.addition)))
					zeroReflexive := zero.Have(
						"zero compares with itself",
						"S.zero ≤ S.zero",
						By(zeroIn, At(laws.elements, zeroElem)))
					zeroAsymptotic := zero.Have(
						"zero compares asymptotically with itself",
						"subexp_copies(S, S.zero, S.zero)",
						By(order, zeroIn, zeroReflexive, AsymptoticExtendsOrder.At(S, zeroElem, zeroElem)))
					zero.Show(
						"both elements are zero",
						By(Normalized, zeroAsymptotic, xZero, yZero))
				})
			arg.Otherwise(
				"for a nonzero y, adjacent copy counts telescope to a linear bound",
				func(nonzero *Argument, yNonzero Fact) {
					asymptotic := nonzero.TermAs[StrassenOps[A]]("strassen_asymptotic(S)")
					asymptoticOrder := nonzero.Have(
						"the asymptotic order is a Strassen preorder",
						"strassen_order_on(strassen_asymptotic(S))",
						By(order, AsymptoticStrassenOrder.At(S)))
					N, bound := nonzero.ObtainAs[Nat](
						"bound t by a positive number N of copies of y",
						"∃N:num. 0 < N ∧ t ≤ «copies»(N) * y",
						By(order, tIn, yIn, yNonzero, NonzeroCopiesDominate.At(S, t, y)))
					boundFacts := nonzero.Conjuncts(
						bound,
						"N is positive",
						"t lies below N copies of y")
					boundY := nonzero.TermAs[A]("«copies»(N) * y")
					boundYIn := nonzero.Have(
						"N copies of y lie in the carrier",
						"«copies»(N) * y ∈ S.carrier",
						By(order, yIn, ScaledIn.At(S, y, N)))
					asymptoticBound := nonzero.Have(
						"t lies asymptotically below N copies of y",
						"subexp_copies(S, t, «copies»(N) * y)",
						By(order, tIn, boundYIn, boundFacts[1], AsymptoticExtendsOrder.At(S, t, boundY)))
					adjacent := nonzero.Have(
						"i copies of x lie below i + 1 copies of y for every i",
						"∀i:num. subexp_copies(S, «copies»(i) * x, «copies»(i + 1) * y)",
						Derive(func(each *Argument) {
							i := each.FixAs[Nat]("i")
							each.Show(
								"compare adjacent copy counts",
								By(
									order,
									xIn,
									yIn,
									tIn,
									boundFacts[0],
									asymptoticBound,
									translated,
									At(
										ctx.AtTypeVars(compareAdjacentCopies, TypeBinder.BindA[A]()),
										S, x, y, t, N, i)))
						}))
					unitIn := nonzero.Have(
						"the unit lies in the carrier",
						"S.one ∈ S.carrier",
						By(comm_monoid.IdentityIn.Read(laws.multiplication)))
					oneCopy := nonzero.Have(
						"one copy of the unit is the unit",
						"«copies»(1) = S.one",
						By(unitIn, At(comm_monoid.PowOneOn.Read(laws.addition), one)))
					linear := nonzero.Have(
						"xⁿ lies below n + 1 copies of yⁿ in the asymptotic order",
						"∀n:num. subexp_copies(S, «power»(x, n), «copies»(n + 1) * «power»(y, n))",
						Derive(func(each *Argument) {
							n := each.FixAs[Nat]("n")
							xPower := each.TermAs[A]("«power»(x, n)")
							telescoped := each.Have(
								"telescope from one copy of xⁿ",
								"subexp_copies(S, «copies»(1) * «power»(x, n), «copies»(1 + n) * «power»(y, n))",
								By(
									asymptoticOrder,
									xIn,
									yIn,
									adjacent,
									TelescopeCopies.At(asymptotic, x, y, n, each.TermAs[Nat]("1"))))
							xPowerIn := each.Have(
								"xⁿ lies in the carrier",
								"«power»(x, n) ∈ S.carrier",
								By(order, xIn, PowerIn.At(S, x, n)))
							removeUnit := each.Have(
								"the unit times xⁿ is xⁿ",
								"S.one * «power»(x, n) = «power»(x, n)",
								By(xPowerIn, At(comm_monoid.LeftIdentityOn.Read(laws.multiplication), xPower)))
							each.Show(
								"one copy is the unit and 1 + n = n + 1",
								By(telescoped, oneCopy, removeUnit, At(nat_arith.AddSym, each.TermAs[Nat]("1"), n)))
						}))
					twice := nonzero.Have(
						"linearly many copies are subexponential",
						"subexp_copies(strassen_asymptotic(S), x, y)",
						By(linear, AsymptoticOfLinearCopies.At(asymptotic, x, y)))
					nonzero.Show(
						"idempotence removes the second level",
						By(order, xIn, yIn, twice, AsymptoticIdempotent.At(S, x, y)))
				})
		})
	}),
})}

// AsymptoticCancellation — comparison with subexponentially many copies,
// subexp_copies, is itself a Strassen preorder, applying it twice adds no
// comparison, and it cancels a common summand and a nonzero common factor:
// the four facts are AsymptoticStrassenOrder, AsymptoticIdempotent,
// AsymptoticCancelSummand and AsymptoticCancelFactor.
var AsymptoticCancellation = asymptoticCancellationThm{family.Add(registry.ProofEntry{
	Name: "AsymptoticCancellation",
	Key:  "prop_b93b0d33205d7b87",
	Reading: "Subexponential-copy comparison is an idempotent compatible " +
		"preorder allowing cancellation of common summands and nonzero common factors.",
	Build: StrassenOrderOn.Law(Statement{
		Binders: "∀x y:A.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
		},
		Conclusion: "strassen_order_on(strassen_asymptotic(S)) ∧ " +
			"(subexp_copies(strassen_asymptotic(S), x, y) ⇔ subexp_copies(S, x, y)) ∧ " +
			"(∀t:A. " +
			"    t ∈ S.carrier ∧ " +
			"    (subexp_copies(S, x + t, y + t) ∨ (t ≠ S.zero ∧ subexp_copies(S, x * t, y * t))) ⇒ " +
			"    subexp_copies(S, x, y))",
	}, func(arg *Argument, S *Expr[StrassenOps[A]], order Fact, x, y *Expr[A], xIn, yIn Fact) {
		arg.Show(
			"the asymptotic order is an idempotent Strassen preorder with both cancellations",
			SplitConjAll(
				Case(
					"the asymptotic order is a Strassen preorder",
					By(order, AsymptoticStrassenOrder.At(S))),
				Case(
					"the asymptotic order is idempotent",
					By(order, xIn, yIn, AsymptoticIdempotent.At(S, x, y))),
				Case(
					"a common summand or a nonzero common factor cancels",
					Derive(func(cancel *Argument) {
						t := cancel.FixAs[A]("t")
						translated := cancel.Conjuncts(
							cancel.Assume(),
							"t lies in the carrier",
							"one of the two translated comparisons holds")
						tIn := translated[0]
						cancel.Show(
							"cancel t in either comparison",
							translated[1].SplitDisj(
								LeftHolds(
									"cancel the common summand t",
									Given(func(sum *Argument, sums Fact) {
										sum.Show(
											"x + t ≲ y + t gives x ≲ y",
											By(order, xIn, yIn, tIn, sums, AsymptoticCancelSummand.At(S, x, y, t)))
									})),
								RightHolds(
									"cancel the nonzero common factor t",
									Given(func(product *Argument, products Fact) {
										factor := product.Conjuncts(
											products,
											"t is not zero",
											"x·t ≲ y·t")
										product.Show(
											"x·t ≲ y·t with t ≠ 0 gives x ≲ y",
											By(order, xIn, yIn, tIn, factor[0], factor[1], AsymptoticCancelFactor.At(S, x, y, t)))
									})),
							))
					})),
			))
	}),
})}
