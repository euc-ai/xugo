// asymptotic_order.go — the asymptotic order subexp_copies of a Strassen
// preorder: compatible with sums and products, transitive, itself a Strassen
// preorder, and idempotent.

package strassen_preorder

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/registry"
)

// AsymptoticAddMonotone — the asymptotic order is compatible with addition:
// x ≲ y gives x + t ≲ y + t. For a nonzero y the comparison holds with one
// copy count through every exponent up to n, and the powers of the sums are
// compared term by term in their binomial expansions.
var AsymptoticAddMonotone = asymptoticAddMonotoneThm{family.Add(registry.ProofEntry{
	Name: "AsymptoticAddMonotone",
	Key:  "prop_a110c21f018b2c3b",
	Build: family.Sections(Statement{
		Binders: "∀S:strassen_order_on(A). ∀x y t:A.",
		Hypotheses: []string{
			"x ∈ S.carrier", "y ∈ S.carrier", "t ∈ S.carrier", "subexp_copies(S, x, y)",
		},
		Conclusion: "subexp_copies(S, x + t, y + t)",
		Abbrev: Abbrev{
			{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"},
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// An asymptotic comparison with a nonzero y holds uniformly in the
		// exponent.
		uniformBoundsFromComparison := ctx.Lemma(Statement{
			Binders: "∀S:strassen_order_on(A). ∀x y:A. ∀e:real.",
			Hypotheses: []string{
				"x ∈ S.carrier",
				"y ∈ S.carrier",
				"y ≠ S.zero",
				"subexp_copies(S, x, y)",
				"&0 < e",
			},
			Conclusion: "∃N:num. ∀n:num. " +
				"    N ≤ n ⇒ " +
				"    ∃k:num. " +
				"        0 < k ∧ log(&k) ≤ e * &n ∧ (∀i:num. i ≤ n ⇒ «power»(x, i) ≤ «copies»(k) * «power»(y, i))",
		}, func(
			arg *Argument,
			order Fact,
			x, y *Expr[A],
			xIn, yIn, yNonzero, compared Fact,
			e *Expr[Real],
			ePositive Fact,
		) {
			S := arg.TermAs[StrassenOps[A]]("S")
			blocks := arg.Have(
				"a favorable block at every positive rate",
				Statement{
					Binders:    "∀e:real.",
					Hypotheses: []string{"&0 < e"},
					Conclusion: "∃p k:num. " +
						"    0 < p ∧ 0 < k ∧ log(&k) ≤ e * &p ∧ «power»(x, p) ≤ «copies»(k) * «power»(y, p)",
				},
				By(compared, At(AsymptoticFavorableBlock.Inst[A](), S, x, y)))
			arg.Show(
				"assemble the blocks uniformly",
				By(order, xIn, yIn, yNonzero, blocks, ePositive, UniformCopiesFromBlocks.At(S, x, y, e)))
		})
		// One step of the binomial expansion: xⁱ·(x + t)^(j+1) =
		// x^(i+1)·(x + t)ʲ + t·xⁱ·(x + t)ʲ, by distributivity.
		expandMixedPower := ctx.Lemma(Statement{
			Binders:    "∀S:strassen_order_on(A). ∀x t:A. ∀i j:num.",
			Hypotheses: []string{"x ∈ S.carrier", "t ∈ S.carrier"},
			Conclusion: "«power»(x, i) * «power»(x + t, suc(j)) = " +
				"«power»(x, suc(i)) * «power»(x + t, j) + t * («power»(x, i) * «power»(x + t, j))",
		}, func(
			arg *Argument,
			order Fact,
			x, t *Expr[A],
			i, j *Expr[Nat],
			xIn, tIn Fact,
		) {
			S := arg.TermAs[StrassenOps[A]]("S")
			laws := readStrassenOrder(arg, order)
			sum := arg.TermAs[A]("x + t")
			xPower := arg.TermAs[A]("«power»(x, i)")
			sumPower := arg.TermAs[A]("«power»(x + t, j)")
			mixed := arg.TermAs[A]("«power»(x, i) * «power»(x + t, j)")
			sumIn := arg.Have(
				"x + t lies in the carrier",
				"x + t ∈ S.carrier",
				By(xIn, tIn, At(comm_monoid.OpIn.Read(laws.addition), x, t)))
			factorsIn := arg.Have(
				"the two powers lie in the carrier",
				"«power»(x, i) ∈ S.carrier ∧ «power»(x + t, j) ∈ S.carrier",
				By(order, xIn, sumIn, PowerIn.At(S, x, i), PowerIn.At(S, sum, j)))
			mixedIn := arg.Have(
				"their product lies in the carrier",
				"«power»(x, i) * «power»(x + t, j) ∈ S.carrier",
				By(factorsIn, At(comm_monoid.OpIn.Read(laws.multiplication), xPower, sumPower)))
			sumSuccessor := arg.Have(
				"the successor power of x + t",
				"«power»(x + t, suc(j)) = (x + t) * «power»(x + t, j)",
				Simp(Fwd(comm_monoid.MonoidPowDef)),
				Refl())
			xSuccessor := arg.Have(
				"the successor power of x",
				"«power»(x, suc(i)) = x * «power»(x, i)",
				Simp(Fwd(comm_monoid.MonoidPowDef)),
				Refl())
			distribute := arg.Have(
				"distribute the product over x + t",
				"«power»(x, i) * «power»(x + t, j) * (x + t) = "+
					"«power»(x, i) * «power»(x + t, j) * x + «power»(x, i) * «power»(x + t, j) * t",
				By(mixedIn, xIn, tIn, At(laws.operations, mixed, x, t)))
			regroupSum := arg.Have(
				"move the factor x + t to the right",
				"«power»(x, i) * ((x + t) * «power»(x + t, j)) = «power»(x, i) * «power»(x + t, j) * (x + t)",
				By(
					factorsIn,
					sumIn,
					mixedIn,
					At(comm_monoid.LeftCommOn.Read(laws.multiplication), xPower, sum, sumPower),
					At(comm_monoid.CommOn.Read(laws.multiplication), sum, mixed),
					At(comm_monoid.AssocOn.Read(laws.multiplication), sum, xPower, sumPower)))
			absorbX := arg.Have(
				"the factor x raises the power of x",
				"«power»(x, i) * «power»(x + t, j) * x = «power»(x, suc(i)) * «power»(x + t, j)",
				By(
					xIn,
					factorsIn,
					mixedIn,
					xSuccessor,
					At(comm_monoid.CommOn.Read(laws.multiplication), mixed, x),
					At(comm_monoid.AssocOn.Read(laws.multiplication), x, xPower, sumPower)))
			moveT := arg.Have(
				"the factor t moves to the front",
				"«power»(x, i) * «power»(x + t, j) * t = t * («power»(x, i) * «power»(x + t, j))",
				By(tIn, mixedIn, At(comm_monoid.CommOn.Read(laws.multiplication), mixed, t)))
			arg.Show(
				"combine the regroupings",
				By(sumSuccessor, distribute, regroupSum, absorbX, moveT))
		})
		// A uniform bound xⁱ ≤ k·yⁱ for i ≤ n extends to the mixed powers:
		// xⁱ·(x + t)ʲ ≤ k·yⁱ·(y + t)ʲ whenever i + j ≤ n, by induction on j,
		// expanding one factor x + t into x and t.
		compareMixedPowers := ctx.Lemma(Statement{
			Binders: "∀S:strassen_order_on(A). ∀x y t:A. ∀n k j i:num.",
			Hypotheses: []string{
				"x ∈ S.carrier",
				"y ∈ S.carrier",
				"t ∈ S.carrier",
				"∀i:num. i ≤ n ⇒ «power»(x, i) ≤ «copies»(k) * «power»(y, i)",
				"i + j ≤ n",
			},
			Conclusion: "«power»(x, i) * «power»(x + t, j) ≤ «copies»(k) * («power»(y, i) * «power»(y + t, j))",
		}, func(
			arg *Argument,
			order Fact,
			x, y, t *Expr[A],
			n, k, j *Expr[Nat],
			xIn, yIn, tIn, uniform Fact,
		) {
			S := arg.TermAs[StrassenOps[A]]("S")
			laws := readStrassenOrder(arg, order)
			xSum := arg.TermAs[A]("x + t")
			ySum := arg.TermAs[A]("y + t")
			sumsIn := arg.Have(
				"x + t and y + t lie in the carrier",
				"x + t ∈ S.carrier ∧ y + t ∈ S.carrier",
				By(
					xIn,
					yIn,
					tIn,
					At(comm_monoid.OpIn.Read(laws.addition), x, t),
					At(comm_monoid.OpIn.Read(laws.addition), y, t)))
			arg.Induct(j)
			arg.Base(
				"with no factor x + t, this is the uniform bound at i",
				func(base *Argument) {
					i := base.FixAs[Nat]("i")
					inRange := base.Assume()
					iAtMostN := base.Have(
						"i is at most n",
						"i ≤ n",
						ByArith(inRange))
					atI := base.Have(
						"the uniform bound at i",
						"«power»(x, i) ≤ «copies»(k) * «power»(y, i)",
						By(iAtMostN, At(uniform, i)))
					base.Show(
						"the zeroth power of a sum is the unit",
						Simp(Fwd(comm_monoid.MonoidPowDef)),
						By(
							xIn,
							yIn,
							atI,
							At(comm_monoid.PowIn.Read(laws.multiplication), x, i),
							At(comm_monoid.PowIn.Read(laws.multiplication), y, i),
							At(comm_monoid.RightIdentityOn.Read(laws.multiplication), base.TermAs[A]("«power»(x, i)")),
							At(comm_monoid.RightIdentityOn.Read(laws.multiplication), base.TermAs[A]("«power»(y, i)"))))
				})
			arg.Step(
				"expand one factor x + t and compare at i + 1 and at i",
				func(step *Argument, previous Fact) {
					step.StepArgs("j")
					j := step.TermAs[Nat]("j")
					i := step.FixAs[Nat]("i")
					inRange := step.Assume()
					successor := step.TermAs[Nat]("suc(i)")
					xMixed := step.TermAs[A]("«power»(x, i) * «power»(x + t, j)")
					yMixed := step.TermAs[A]("«power»(y, i) * «power»(y + t, j)")
					yMixedNext := step.TermAs[A]("«power»(y, suc(i)) * «power»(y + t, j)")
					copies := step.TermAs[A]("«copies»(k)")
					nextInRange := step.Have(
						"suc(i) + j is at most n",
						"suc(i) + j ≤ n",
						ByArith(inRange))
					sameInRange := step.Have(
						"i + j is at most n",
						"i + j ≤ n",
						ByArith(inRange))
					atNext := step.Have(
						"the induction hypothesis at i + 1",
						"«power»(x, suc(i)) * «power»(x + t, j) ≤ «copies»(k) * («power»(y, suc(i)) * «power»(y + t, j))",
						By(nextInRange, At(previous, successor)))
					atSame := step.Have(
						"the induction hypothesis at i",
						"«power»(x, i) * «power»(x + t, j) ≤ «copies»(k) * («power»(y, i) * «power»(y + t, j))",
						By(sameInRange, At(previous, i)))
					powersIn := step.Have(
						"the powers involved lie in the carrier",
						"«power»(x, i) ∈ S.carrier ∧ "+
							"«power»(x, suc(i)) ∈ S.carrier ∧ "+
							"«power»(x + t, j) ∈ S.carrier ∧ "+
							"«power»(y, i) ∈ S.carrier ∧ "+
							"«power»(y, suc(i)) ∈ S.carrier ∧ "+
							"«power»(y + t, j) ∈ S.carrier",
						By(
							order,
							xIn,
							yIn,
							sumsIn,
							PowerIn.At(S, x, i),
							PowerIn.At(S, x, successor),
							PowerIn.At(S, xSum, j),
							PowerIn.At(S, y, i),
							PowerIn.At(S, y, successor),
							PowerIn.At(S, ySum, j)))
					productsIn := step.Have(
						"the mixed products lie in the carrier",
						"«power»(x, i) * «power»(x + t, j) ∈ S.carrier ∧ "+
							"«power»(x, suc(i)) * «power»(x + t, j) ∈ S.carrier ∧ "+
							"«power»(y, i) * «power»(y + t, j) ∈ S.carrier ∧ "+
							"«power»(y, suc(i)) * «power»(y + t, j) ∈ S.carrier",
						By(
							powersIn,
							At(comm_monoid.OpIn.Read(laws.multiplication), step.TermAs[A]("«power»(x, i)"),
								step.TermAs[A]("«power»(x + t, j)")),
							At(comm_monoid.OpIn.Read(laws.multiplication), step.TermAs[A]("«power»(x, suc(i))"),
								step.TermAs[A]("«power»(x + t, j)")),
							At(comm_monoid.OpIn.Read(laws.multiplication), step.TermAs[A]("«power»(y, i)"),
								step.TermAs[A]("«power»(y + t, j)")),
							At(comm_monoid.OpIn.Read(laws.multiplication), step.TermAs[A]("«power»(y, suc(i))"),
								step.TermAs[A]("«power»(y + t, j)"))))
					tProductsIn := step.Have(
						"the products with t lie in the carrier",
						"t * («power»(x, i) * «power»(x + t, j)) ∈ S.carrier ∧ "+
							"t * («power»(y, i) * «power»(y + t, j)) ∈ S.carrier",
						By(
							tIn,
							productsIn,
							At(comm_monoid.OpIn.Read(laws.multiplication), t, xMixed),
							At(comm_monoid.OpIn.Read(laws.multiplication), t, yMixed)))
					yTMixed := step.TermAs[A]("t * («power»(y, i) * «power»(y + t, j))")
					scaledIn := step.Have(
						"the scaled products lie in the carrier",
						"«copies»(k) * («power»(y, i) * «power»(y + t, j)) ∈ S.carrier ∧ "+
							"«copies»(k) * («power»(y, suc(i)) * «power»(y + t, j)) ∈ S.carrier ∧ "+
							"«copies»(k) * (t * («power»(y, i) * «power»(y + t, j))) ∈ S.carrier",
						By(
							order,
							productsIn,
							tProductsIn,
							ScaledIn.At(S, yMixed, k),
							ScaledIn.At(S, yMixedNext, k),
							ScaledIn.At(S, yTMixed, k)))
					timesT := step.Have(
						"multiply the comparison at i by t",
						"«power»(x, i) * «power»(x + t, j) * t ≤ «copies»(k) * («power»(y, i) * «power»(y + t, j)) * t",
						By(
							productsIn,
							scaledIn,
							tIn,
							atSame,
							At(
								laws.operations,
								xMixed,
								step.TermAs[A]("«copies»(k) * («power»(y, i) * «power»(y + t, j))"),
								t)))
					swapSource := step.Have(
						"t moves to the front of the source",
						"«power»(x, i) * «power»(x + t, j) * t = t * («power»(x, i) * «power»(x + t, j))",
						By(productsIn, tIn, At(comm_monoid.CommOn.Read(laws.multiplication), xMixed, t)))
					swapTarget := step.Have(
						"t moves to the front of the target",
						"«copies»(k) * («power»(y, i) * «power»(y + t, j)) * t = "+
							"t * («copies»(k) * («power»(y, i) * «power»(y + t, j)))",
						By(
							scaledIn,
							tIn,
							At(
								comm_monoid.CommOn.Read(laws.multiplication),
								step.TermAs[A]("«copies»(k) * («power»(y, i) * «power»(y + t, j))"),
								t)))
					copiesOutside := step.Have(
						"the copies move outside t",
						"t * («copies»(k) * («power»(y, i) * «power»(y + t, j))) = "+
							"«copies»(k) * (t * («power»(y, i) * «power»(y + t, j)))",
						By(
							tIn,
							order,
							CopiesIn.At(S, k),
							productsIn,
							At(comm_monoid.LeftCommOn.Read(laws.multiplication), t, copies, yMixed)))
					tTerm := step.Have(
						"the t-term of the expansion compares",
						"t * («power»(x, i) * «power»(x + t, j)) ≤ «copies»(k) * (t * («power»(y, i) * «power»(y + t, j)))",
						By(timesT, swapSource, swapTarget, copiesOutside))
					sumOfTerms := step.Have(
						"add the comparisons of the two terms",
						"«power»(x, suc(i)) * «power»(x + t, j) + t * («power»(x, i) * «power»(x + t, j)) ≤ "+
							"«copies»(k) * («power»(y, suc(i)) * «power»(y + t, j)) + "+
							"«copies»(k) * (t * («power»(y, i) * «power»(y + t, j)))",
						By(
							order,
							productsIn,
							scaledIn,
							tProductsIn,
							atNext,
							tTerm,
							AddComparisons.At(
								S,
								step.TermAs[A]("«power»(x, suc(i)) * «power»(x + t, j)"),
								step.TermAs[A]("«copies»(k) * («power»(y, suc(i)) * «power»(y + t, j))"),
								step.TermAs[A]("t * («power»(x, i) * «power»(x + t, j))"),
								step.TermAs[A]("«copies»(k) * (t * («power»(y, i) * «power»(y + t, j)))"))))
					factorCopies := step.Have(
						"factor the copies out of the target sum",
						"«copies»(k) * "+
							"(«power»(y, suc(i)) * «power»(y + t, j) + t * («power»(y, i) * «power»(y + t, j))) = "+
							"«copies»(k) * («power»(y, suc(i)) * «power»(y + t, j)) + "+
							"«copies»(k) * (t * («power»(y, i) * «power»(y + t, j)))",
						By(
							order,
							CopiesIn.At(S, k),
							productsIn,
							tProductsIn,
							At(laws.operations, copies, yMixedNext, yTMixed)))
					expandSource := step.Have(
						"expand the source",
						"«power»(x, i) * «power»(x + t, suc(j)) = "+
							"«power»(x, suc(i)) * «power»(x + t, j) + t * («power»(x, i) * «power»(x + t, j))",
						By(order, xIn, tIn, At(ctx.AtTypeVars(expandMixedPower, TypeBinder.BindA[A]()), S, x, t, i, j)))
					expandTarget := step.Have(
						"expand the target",
						"«power»(y, i) * «power»(y + t, suc(j)) = "+
							"«power»(y, suc(i)) * «power»(y + t, j) + t * («power»(y, i) * «power»(y + t, j))",
						By(order, yIn, tIn, At(ctx.AtTypeVars(expandMixedPower, TypeBinder.BindA[A]()), S, y, t, i, j)))
					step.Show(
						"the expansions compare term by term",
						By(sumOfTerms, factorCopies, expandSource, expandTarget))
				})
		})
		// A uniform bound on the powers of x and y through n bounds the n-th
		// powers of x + t and y + t with the same copy count: the mixed
		// comparison at i = 0.
		comparePowersOfSums := ctx.Lemma(Statement{
			Binders: "∀S:strassen_order_on(A). ∀x y t:A. ∀n k:num.",
			Hypotheses: []string{
				"x ∈ S.carrier",
				"y ∈ S.carrier",
				"t ∈ S.carrier",
				"∀i:num. i ≤ n ⇒ «power»(x, i) ≤ «copies»(k) * «power»(y, i)",
			},
			Conclusion: "«power»(x + t, n) ≤ «copies»(k) * «power»(y + t, n)",
		}, func(
			arg *Argument,
			order Fact,
			x, y, t *Expr[A],
			n, k *Expr[Nat],
			xIn, yIn, tIn, uniform Fact,
		) {
			S := arg.TermAs[StrassenOps[A]]("S")
			laws := readStrassenOrder(arg, order)
			xSum := arg.TermAs[A]("x + t")
			ySum := arg.TermAs[A]("y + t")
			sumsIn := arg.Have(
				"x + t and y + t lie in the carrier",
				"x + t ∈ S.carrier ∧ y + t ∈ S.carrier",
				By(
					xIn,
					yIn,
					tIn,
					At(comm_monoid.OpIn.Read(laws.addition), x, t),
					At(comm_monoid.OpIn.Read(laws.addition), y, t)))
			inRange := arg.Have(
				"0 + n is at most n",
				"0 + n ≤ n",
				ByArith())
			mixed := arg.Have(
				"the mixed comparison with no factor x",
				"«power»(x, 0) * «power»(x + t, n) ≤ «copies»(k) * («power»(y, 0) * «power»(y + t, n))",
				By(
					order,
					xIn,
					yIn,
					tIn,
					uniform,
					inRange,
					At(
						ctx.AtTypeVars(compareMixedPowers, TypeBinder.BindA[A]()),
						S, x, y, t, n, k, n, arg.TermAs[Nat]("0"))))
			xZeroth := arg.Have(
				"the zeroth power of x is the unit",
				"«power»(x, 0) = S.one",
				By(comm_monoid.MonoidPowDef))
			yZeroth := arg.Have(
				"the zeroth power of y is the unit",
				"«power»(y, 0) = S.one",
				By(comm_monoid.MonoidPowDef))
			units := arg.Have(
				"the unit times a power is that power",
				"S.one * «power»(x + t, n) = «power»(x + t, n) ∧ S.one * «power»(y + t, n) = «power»(y + t, n)",
				By(
					order,
					sumsIn,
					PowerIn.At(S, xSum, n),
					PowerIn.At(S, ySum, n),
					At(comm_monoid.LeftIdentityOn.Read(laws.multiplication), arg.TermAs[A]("«power»(x + t, n)")),
					At(comm_monoid.LeftIdentityOn.Read(laws.multiplication), arg.TermAs[A]("«power»(y + t, n)"))))
			arg.Show(
				"drop the zeroth powers",
				By(mixed, xZeroth, yZeroth, units))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			order Fact,
			x, y, t *Expr[A],
			xIn, yIn, tIn, compared Fact,
		) {
			S := arg.TermAs[StrassenOps[A]]("S")
			laws := readStrassenOrder(arg, order)
			arg.Cases(arg.TermAs[Bool]("y = S.zero"))
			arg.When(
				"a zero target makes both sums equal",
				func(zero *Argument, yZero Fact) {
					belowZero := zero.Have(
						"x is asymptotically below zero",
						"subexp_copies(S, x, S.zero)",
						By(Normalized, compared, yZero))
					xZero := zero.Have(
						"only zero is asymptotically below zero",
						"x = S.zero",
						By(order, xIn, belowZero, AsymptoticBelowZeroIsZero.At(S, x)))
					sum := zero.TermAs[A]("y + t")
					sumIn := zero.Have(
						"y + t lies in the carrier",
						"y + t ∈ S.carrier",
						By(yIn, tIn, At(comm_monoid.OpIn.Read(laws.addition), y, t)))
					self := zero.Have(
						"y + t is below itself",
						"y + t ≤ y + t",
						By(sumIn, At(laws.elements, sum)))
					reflexive := zero.Have(
						"y + t is asymptotically below itself",
						"subexp_copies(S, y + t, y + t)",
						By(order, sumIn, self, AsymptoticExtendsOrder.At(S, sum, sum)))
					zero.Show(
						"the two sums are equal",
						By(xZero, yZero, reflexive))
				})
			arg.Otherwise(
				"compare the binomial expansions with one uniform copy count",
				func(nonzero *Argument, yNonzero Fact) {
					nonzero.Do(Simp(Fwd(SubexpCopiesDef)))
					e := nonzero.FixAs[Real]("e")
					positive := nonzero.Assume()
					N, uniform := nonzero.ObtainAs[Nat](
						"x ≲ y holds uniformly in the exponent",
						"∃N:num. ∀n:num. "+
							"    N ≤ n ⇒ "+
							"    ∃b:num. "+
							"        0 < b ∧ log(&b) ≤ e * &n ∧ (∀i:num. i ≤ n ⇒ «power»(x, i) ≤ «copies»(b) * «power»(y, i))",
						By(
							order,
							xIn,
							yIn,
							yNonzero,
							compared,
							positive,
							At(ctx.AtTypeVars(uniformBoundsFromComparison, TypeBinder.BindA[A]()), S, x, y, e)))
					nonzero.Take(N)
					n := nonzero.FixAs[Nat]("n")
					late := nonzero.Assume()
					b, found := nonzero.ObtainAs[Nat](
						"one copy count for all the powers through n",
						"∃b:num. 0 < b ∧ log(&b) ≤ e * &n ∧ (∀i:num. i ≤ n ⇒ «power»(x, i) ≤ «copies»(b) * «power»(y, i))",
						By(late, At(uniform, n)))
					bound := nonzero.Conjuncts(
						found,
						"the copy count is positive",
						"the copy count meets the rate",
						"the copy count bounds all powers through n")
					nonzero.Take(b)
					nonzero.Show(
						"the same copy count bounds the powers of the sums",
						SplitConj(
							Case(
								"the copy count is positive and meets the rate",
								By(bound[0], bound[1])),
							Case(
								"compare the powers of the sums",
								By(
									order,
									xIn,
									yIn,
									tIn,
									bound[2],
									At(ctx.AtTypeVars(comparePowersOfSums, TypeBinder.BindA[A]()), S, x, y, t, n, b)))))
				})
		})
	}),
})}

// AsymptoticMulMonotone — the asymptotic order is compatible with
// multiplication: x ≲ y gives x·t ≲ y·t with the same copy counts, the powers
// of t multiplied in.
var AsymptoticMulMonotone = asymptoticMulMonotoneThm{family.Add(registry.ProofEntry{
	Name: "AsymptoticMulMonotone",
	Key:  "prop_edc8d10792da0501",
	Build: StrassenOrderOn.Law(Statement{
		Binders: "∀x y t:A.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"t ∈ S.carrier",
			"subexp_copies(S, x, y)",
		},
		Conclusion: "subexp_copies(S, x * t, y * t)",
		Abbrev: Abbrev{
			{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"},
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
		},
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]],
		order Fact,
		x, y, t *Expr[A],
		xIn, yIn, tIn, compared Fact,
	) {
		laws := readStrassenOrder(arg, order)
		eventual := arg.Unfolded(compared, SubexpCopiesDef)
		arg.Do(Unfold(SubexpCopiesDef))
		e := arg.FixAs[Real]("e")
		positive := arg.Assume()
		N, tail := arg.ObtainAs[Nat](
			"the threshold of x ≲ y at rate e",
			"∃N:num. ∀n:num. "+
				"    N ≤ n ⇒ ∃b:num. 0 < b ∧ log(&b) ≤ e * &n ∧ «power»(x, n) ≤ «copies»(b) * «power»(y, n)",
			By(positive, At(eventual, e)))
		arg.Take(N)
		n := arg.FixAs[Nat]("n")
		late := arg.Assume()
		b, found := arg.ObtainAs[Nat](
			"the copy count of x ≲ y at the exponent n",
			"∃b:num. 0 < b ∧ log(&b) ≤ e * &n ∧ «power»(x, n) ≤ «copies»(b) * «power»(y, n)",
			By(late, At(tail, n)))
		bound := arg.Conjuncts(
			found,
			"the copy count is positive",
			"the copy count meets the rate",
			"the n-th powers compare with this copy count")
		arg.Take(b)
		arg.Show(
			"the same copy count bounds the powers of the products",
			SplitConj(
				Case(
					"the copy count is positive and meets the rate",
					By(bound[0], bound[1])),
				Case(
					"multiply by the n-th power of t",
					Derive(func(d *Argument) {
						yPower := d.TermAs[A]("«power»(y, n)")
						tPower := d.TermAs[A]("«power»(t, n)")
						copies := d.TermAs[A]("«copies»(b)")
						powersIn := d.Have(
							"the n-th powers lie in the carrier",
							"«power»(x, n) ∈ S.carrier ∧ «power»(y, n) ∈ S.carrier ∧ «power»(t, n) ∈ S.carrier",
							By(order, xIn, yIn, tIn, PowerIn.At(S, x, n), PowerIn.At(S, y, n), PowerIn.At(S, t, n)))
						timesT := d.Have(
							"multiply the comparison of the n-th powers by tⁿ",
							"«power»(x, n) * «power»(t, n) ≤ «copies»(b) * «power»(y, n) * «power»(t, n)",
							By(
								order,
								powersIn,
								bound[2],
								ScaledIn.At(S, yPower, b),
								At(
									laws.operations,
									d.TermAs[A]("«power»(x, n)"),
									d.TermAs[A]("«copies»(b) * «power»(y, n)"),
									tPower)))
						regroup := d.Have(
							"regroup the copies",
							"«copies»(b) * «power»(y, n) * «power»(t, n) = «copies»(b) * («power»(y, n) * «power»(t, n))",
							By(
								order,
								CopiesIn.At(S, b),
								powersIn,
								At(comm_monoid.AssocOn.Read(laws.multiplication), copies, yPower, tPower)))
						xProduct := d.Have(
							"the power of x·t is the product of the powers",
							"«power»(x * t, n) = «power»(x, n) * «power»(t, n)",
							By(xIn, tIn, At(comm_monoid.MulPowOn.Read(laws.multiplication), x, t, n)))
						yProduct := d.Have(
							"the power of y·t is the product of the powers",
							"«power»(y * t, n) = «power»(y, n) * «power»(t, n)",
							By(yIn, tIn, At(comm_monoid.MulPowOn.Read(laws.multiplication), y, t, n)))
						d.Show(
							"rewrite both sides",
							By(xProduct, yProduct, regroup, timesT))
					}))))
	}),
})}

// AsymptoticTransitive — the asymptotic order is transitive: blocks for x ≲ y
// and y ≲ t at half the rate compose, their copy counts multiplying.
var AsymptoticTransitive = asymptoticTransitiveThm{family.Add(registry.ProofEntry{
	Name: "AsymptoticTransitive",
	Key:  "prop_8b6a9bb5954c99ec",
	Build: StrassenOrderOn.Law(Statement{
		Binders: "∀x y t:A.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"t ∈ S.carrier",
			"subexp_copies(S, x, y)",
			"subexp_copies(S, y, t)",
		},
		Conclusion: "subexp_copies(S, x, t)",
		Abbrev: Abbrev{
			{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"},
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
		},
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]], order Fact,
		x, y, t *Expr[A],
		xIn, yIn, tIn, xToY, yToT Fact,
	) {
		laws := readStrassenOrder(arg, order)
		arg.Do(Simp(Fwd(SubexpCopiesDef)))
		arg.FixAs[Real]("e")
		positive := arg.Assume()
		half := arg.TermAs[Real]("e / &2")
		halfPositive := arg.Have(
			"half the rate is positive",
			"&0 < e / &2",
			ByArith(positive))
		_, firstTail := arg.ObtainAs[Nat](
			"the threshold N of x ≲ y at half the rate",
			"∃N:num. ∀n:num. "+
				"    N ≤ n ⇒ ∃b:num. 0 < b ∧ log(&b) ≤ e / &2 * &n ∧ «power»(x, n) ≤ «copies»(b) * «power»(y, n)",
			By(halfPositive, At(arg.Unfolded(xToY, SubexpCopiesDef), half)))
		_, secondTail := arg.ObtainAs[Nat](
			"the threshold H of y ≲ t at half the rate",
			"∃H:num. ∀n:num. "+
				"    H ≤ n ⇒ ∃c:num. 0 < c ∧ log(&c) ≤ e / &2 * &n ∧ «power»(y, n) ≤ «copies»(c) * «power»(t, n)",
			By(halfPositive, At(arg.Unfolded(yToT, SubexpCopiesDef), half)))
		arg.Take(arg.TermAs[Nat]("N + H"))
		n := arg.FixAs[Nat]("n")
		late := arg.Assume()
		pastFirst := arg.Have(
			"n is beyond the first threshold",
			"N ≤ n",
			ByArith(late))
		pastSecond := arg.Have(
			"n is beyond the second threshold",
			"H ≤ n",
			ByArith(late))
		b, firstBound := arg.ObtainAs[Nat](
			"b copies for x ≲ y at the exponent n",
			"∃b:num. 0 < b ∧ log(&b) ≤ e / &2 * &n ∧ «power»(x, n) ≤ «copies»(b) * «power»(y, n)",
			By(pastFirst, At(firstTail, n)))
		first := arg.Conjuncts(
			firstBound,
			"b is positive",
			"b meets half the rate",
			"the n-th powers of x and y compare")
		c, secondBound := arg.ObtainAs[Nat](
			"c copies for y ≲ t at the exponent n",
			"∃c:num. 0 < c ∧ log(&c) ≤ e / &2 * &n ∧ «power»(y, n) ≤ «copies»(c) * «power»(t, n)",
			By(pastSecond, At(secondTail, n)))
		second := arg.Conjuncts(
			secondBound,
			"c is positive",
			"c meets half the rate",
			"the n-th powers of y and t compare")
		logProduct := arg.Have(
			"multiplying the copy counts adds their logarithms",
			"log(&(b * c)) = log(&b) + log(&c)",
			By(first[0], second[0], At(real_exp_log.LogOfNatMul, b, c)))
		arg.Take(arg.TermAs[Nat]("b * c"))
		arg.Show(
			"compose the comparisons using b times c copies",
			SplitConj(
				Case(
					"the two half rates bound the logarithm of the product",
					ByArith(first[0], second[0], logProduct, first[1], second[1], At(nat_order.MulPositive, b, c))),
				Case(
					"multiply the copy factors and apply transitivity",
					Derive(func(o *Argument) {
						powersIn := o.Have(
							"the n-th powers of x, y and t lie in the carrier",
							"«power»(x, n) ∈ S.carrier ∧ «power»(y, n) ∈ S.carrier ∧ «power»(t, n) ∈ S.carrier",
							By(order, xIn, yIn, tIn, PowerIn.At(S, x, n), PowerIn.At(S, y, n), PowerIn.At(S, t, n)))
						copiesIn := o.Have(
							"b, c and b·c copies of the unit lie in the carrier",
							"«copies»(b) ∈ S.carrier ∧ «copies»(c) ∈ S.carrier ∧ «copies»(b * c) ∈ S.carrier",
							By(order, CopiesIn.At(S, b), CopiesIn.At(S, c), CopiesIn.At(S, o.TermAs[Nat]("b * c"))))
						tPower := o.TermAs[A]("«power»(t, n)")
						yPower := o.TermAs[A]("«power»(y, n)")
						scaledIn := o.Have(
							"the scaled powers lie in the carrier",
							"«copies»(c) * «power»(t, n) ∈ S.carrier ∧ "+
								"«copies»(b) * «power»(y, n) ∈ S.carrier ∧ "+
								"«copies»(b * c) * «power»(t, n) ∈ S.carrier",
							By(
								order,
								powersIn,
								ScaledIn.At(S, tPower, c),
								ScaledIn.At(S, yPower, b),
								ScaledIn.At(S, tPower, o.TermAs[Nat]("b * c"))))
						firstCopiesOnRight := o.Have(
							"multiply y ≲ t at n by b copies",
							"«power»(y, n) * «copies»(b) ≤ «copies»(c) * «power»(t, n) * «copies»(b)",
							By(
								powersIn,
								scaledIn,
								copiesIn,
								second[2],
								At(
									laws.operations,
									o.TermAs[A]("«power»(y, n)"),
									o.TermAs[A]("«copies»(c) * «power»(t, n)"),
									o.TermAs[A]("«copies»(b)"))),
						)
						commuteSource := o.Have(
							"b copies commute with the power of y",
							"«power»(y, n) * «copies»(b) = «copies»(b) * «power»(y, n)",
							By(
								powersIn,
								copiesIn,
								At(
									comm_monoid.CommOn.Read(laws.multiplication),
									o.TermAs[A]("«power»(y, n)"),
									o.TermAs[A]("«copies»(b)"))),
						)
						commuteTarget := o.Have(
							"b copies commute with c copies of the power of t",
							"«copies»(c) * «power»(t, n) * «copies»(b) = «copies»(b) * («copies»(c) * «power»(t, n))",
							By(
								scaledIn,
								copiesIn,
								At(
									comm_monoid.CommOn.Read(laws.multiplication),
									o.TermAs[A]("«copies»(c) * «power»(t, n)"),
									o.TermAs[A]("«copies»(b)"))),
						)
						firstCopiesOnLeft := o.Have(
							"place the first copy element on the left",
							"«copies»(b) * «power»(y, n) ≤ «copies»(b) * («copies»(c) * «power»(t, n))",
							By(firstCopiesOnRight, commuteSource, commuteTarget),
						)
						associateCopies := o.Have(
							"associate the copies",
							"«copies»(b) * («copies»(c) * «power»(t, n)) = «copies»(b) * «copies»(c) * «power»(t, n)",
							By(
								copiesIn,
								powersIn,
								At(
									comm_monoid.AssocOn.Read(laws.multiplication),
									o.TermAs[A]("«copies»(b)"),
									o.TermAs[A]("«copies»(c)"),
									o.TermAs[A]("«power»(t, n)"))),
						)
						multiplyCounts := o.Have(
							"b copies times c copies are b·c copies",
							"«copies»(b) * «copies»(c) = «copies»(b * c)",
							By(order, CopiesMul.At(S, b, c)),
						)
						combineCopies := o.Have(
							"b copies of c copies are b·c copies",
							"«copies»(b) * («copies»(c) * «power»(t, n)) = «copies»(b * c) * «power»(t, n)",
							By(associateCopies, multiplyCounts),
						)
						combinedComparison := o.Have(
							"compare the middle power with the scaled final power",
							"«copies»(b) * «power»(y, n) ≤ «copies»(b * c) * «power»(t, n)",
							By(combineCopies, firstCopiesOnLeft),
						)
						o.Show(
							"compose the two power comparisons",
							By(
								powersIn,
								scaledIn,
								first[2],
								combinedComparison,
								At(
									laws.operations,
									o.TermAs[A]("«power»(x, n)"),
									o.TermAs[A]("«copies»(b) * «power»(y, n)"),
									o.TermAs[A]("«copies»(b * c) * «power»(t, n)"))),
						)
					})),
			),
		)
	}),
})}

// AsymptoticStrassenOrder — the asymptotic order subexp_copies of a Strassen
// preorder is again a Strassen preorder: the laws at one element lift with one
// copy, transitivity and compatibility are the asymptotic ones, and copies of
// the unit compare asymptotically exactly as their counts.
var AsymptoticStrassenOrder = asymptoticStrassenOrderThm{family.Add(registry.ProofEntry{
	Name: "AsymptoticStrassenOrder",
	Key:  "prop_2b2a7d2f127912ae",
	Build: family.Sections(Statement{
		Binders:    "∀S:strassen_order_on(A).",
		Conclusion: "strassen_order_on(strassen_asymptotic(S))",
		Abbrev: Abbrev{
			{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"},
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Copies of the unit compare asymptotically exactly as their counts:
		// i copies ≲ j copies with i > j would let a block cost of half the
		// logarithmic gap log i − log j bridge the whole gap.
		naturalsReflectOrder := ctx.Lemma(Statement{
			Binders:    "∀S:strassen_order_on(A). ∀i j:num.",
			Conclusion: "subexp_copies(S, «copies»(i), «copies»(j)) ⇔ i ≤ j",
		}, func(arg *Argument, order Fact, i, j *Expr[Nat]) {
			S := arg.TermAs[StrassenOps[A]]("S")
			laws := readStrassenOrder(arg, order)
			left := arg.TermAs[A]("«copies»(i)")
			right := arg.TermAs[A]("«copies»(j)")
			leftIn := arg.Have(
				"i copies of the unit lie in the carrier",
				"«copies»(i) ∈ S.carrier",
				By(order, CopiesIn.At(S, i)))
			rightIn := arg.Have(
				"j copies of the unit lie in the carrier",
				"«copies»(j) ∈ S.carrier",
				By(order, CopiesIn.At(S, j)))
			arg.Show(
				"comparison of natural copies reflects the ordinary natural order",
				SplitIff(
					Forward(
						"rule out a reversed asymptotic comparison",
						Given(func(d *Argument, compared Fact) {
							reversed := d.SupposeNot()
							d.Cases(d.TermAs[Bool]("j = 0"))
							d.When(
								"at the zero target, zero rigidity gives the contradiction",
								func(b *Argument, jZero Fact) {
									zero := b.Have(
										"zero copies equal the additive identity",
										"«copies»(0) = S.zero",
										By(comm_monoid.MonoidPowDef))
									belowZero := b.Have(
										"the asymptotic comparison is with zero",
										"subexp_copies(S, «copies»(i), S.zero)",
										By(compared, jZero, zero))
									leftZero := b.Have(
										"zero rigidity makes i copies vanish",
										"«copies»(i) = S.zero",
										By(order, leftIn, belowZero, AsymptoticBelowZeroIsZero.At(S, left)))
									iPositive := b.Have(
										"a reversed comparison with zero requires positive i",
										"0 < i",
										ByArith(reversed, jZero))
									leftNonzero := b.Have(
										"a positive number of copies cannot vanish",
										"«copies»(i) ≠ S.zero",
										By(order, iPositive, CopiesNonzero.At(S, i)))
									b.Show(
										"contradict the vanishing of i copies",
										By(leftZero, leftNonzero))
								})
							d.Otherwise(
								"at a positive target, use half the logarithmic gap",
								func(b *Argument, jNonzero Fact) {
									iPositive := b.Have(
										"the source copy count is positive",
										"0 < i",
										ByArith(reversed))
									jPositive := b.Have(
										"the target copy count is positive",
										"0 < j",
										ByArith(jNonzero))
									iRealPositive := b.Have(
										"the real source copy count is positive",
										"real_of_num(0) < real_of_num(i)",
										By(iPositive, At(real_order_ring.OfNumLessThan, b.TermAs[Nat]("0"), i)))
									jRealPositive := b.Have(
										"the real target copy count is positive",
										"real_of_num(0) < real_of_num(j)",
										By(jPositive, At(real_order_ring.OfNumLessThan, b.TermAs[Nat]("0"), j)))
									reversedReal := b.Have(
										"the real copy counts are in reversed order",
										"real_of_num(j) < real_of_num(i)",
										ByArith(reversed, At(real_order_ring.OfNumLessThan, j, i)))
									logGap := b.Have(
										"strict increase of log gives a positive gap",
										"&0 < log(&i) - log(&j)",
										ByArith(
											iRealPositive,
											jRealPositive,
											reversedReal,
											At(real_exp_log.LogLessIff, b.TermAs[Real]("&j"), b.TermAs[Real]("&i"))))
									half := b.TermAs[Real]("(log(&i) - log(&j)) / &2")
									halfPositive := b.Have(
										"half the gap is positive",
										"&0 < (log(&i) - log(&j)) / &2",
										ByArith(logGap))
									p, k, favorable := b.Obtain2As[Nat, Nat](
										"choose a block whose copy cost is at most half the gap",
										"∃p k:num. "+
											"    0 < p ∧ "+
											"    0 < k ∧ "+
											"    log(&k) ≤ (log(&i) - log(&j)) / &2 * &p ∧ "+
											"    «power»(«copies»(i), p) ≤ «copies»(k) * «power»(«copies»(j), p)",
										By(compared, halfPositive, AsymptoticFavorableBlock.At(S, left, right, half)))
									facts := b.Conjuncts(
										favorable,
										"the exponent is positive",
										"the copy count is positive",
										"the copy count fits half the gap",
										"the powered natural copies compare")
									iPower := b.TermAs[Nat]("i ^ p")
									jPower := b.TermAs[Nat]("j ^ p")
									product := b.TermAs[Nat]("k * j ^ p")
									iPowerEq := b.Have(
										"powering the source copies raises their count",
										"«power»(«copies»(i), p) = «copies»(i ^ p)",
										By(order, CopiesPow.At(S, i, p)))
									jPowerEq := b.Have(
										"powering the target copies raises their count",
										"«power»(«copies»(j), p) = «copies»(j ^ p)",
										By(order, CopiesPow.At(S, j, p)))
									copyProduct := b.Have(
										"the copy factor multiplies the target count",
										"«copies»(k) * «copies»(j ^ p) = «copies»(k * j ^ p)",
										By(order, CopiesMul.At(S, k, jPower)))
									asNumbers := b.Have(
										"express the power comparison as a comparison of natural copies",
										"«copies»(i ^ p) ≤ «copies»(k * j ^ p)",
										By(facts[3], iPowerEq, jPowerEq, copyProduct))
									orderPowers := b.Have(
										"read that comparison on the natural counts",
										"i ^ p ≤ k * j ^ p",
										By(asNumbers, At(laws.naturals, iPower, product)))
									positiveProduct := b.Have(
										"the target product is at least one",
										"1 ≤ k * j ^ p",
										ByArith(jPositive, facts[1], At(nat_order.PowPositive, j, p), At(nat_order.MulPositive, k, jPower)))
									positiveSource := b.Have(
										"the source count is at least one",
										"1 ≤ i",
										ByArith(iPositive))
									withPowerOne := b.Have(
										"write the target product as a first power",
										"i ^ p ≤ (k * j ^ p) ^ 1",
										By(orderPowers, At(nat_arith.PowOne, product)))
									takeLogs := b.Have(
										"take logarithms of the inequality between positive natural powers",
										"&p * log(&i) ≤ &1 * log(&(k * j ^ p))",
										By(
											positiveProduct,
											positiveSource,
											withPowerOne,
											At(real_exp_log.LogPowerLessEq, i, product, p, b.TermAs[Nat]("1"))))
									swapCounts := b.Have(
										"commute the factors in the target count",
										"k * j ^ p = j ^ p * k",
										By(At(nat_arith.MulSym, k, jPower)))
									logProduct := b.Have(
										"the target logarithm includes the copy cost",
										"log(&(j ^ p * k)) = &p * log(&j) + log(&k)",
										By(jPositive, facts[1], At(real_exp_log.LogOfNatPowMul, j, k, p)))
									strictGap := b.Have(
										"the positive block length preserves the half-gap",
										"&0 < (log(&i) - log(&j)) / &2 * &p",
										ByArith(halfPositive, facts[0]))
									b.Show(
										"the copy cost cannot bridge the full logarithmic gap",
										ByArith(takeLogs, swapCounts, logProduct, facts[2], strictGap))
								})
						})),
					Backward(
						"lift the ordinary comparison of natural copies",
						Given(func(d *Argument, ordered Fact) {
							ordinary := d.Have(
								"natural order gives ordinary comparison of the copies",
								"«copies»(i) ≤ «copies»(j)",
								By(ordered, At(laws.naturals, i, j)))
							d.Show(
								"one copy suffices for the ordinary comparison",
								By(order, leftIn, rightIn, ordinary, AsymptoticExtendsOrder.At(S, left, right)))
						}))))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			order Fact,
		) {
			S := arg.TermAs[StrassenOps[A]]("S")
			one := arg.TermAs[A]("S.one")
			laws := readStrassenOrder(arg, order)
			arg.Show(
				"verify the Strassen-order axioms for the asymptotic relation",
				Simp(Fwd(StrassenOrderOn)),
				SplitConjAll(
					Case(
						"addition is still a commutative monoid",
						By(laws.addition)),
					Case(
						"multiplication is still a commutative monoid",
						By(laws.multiplication)),
					Case(
						"zero remains absorbing",
						Derive(func(d *Argument) {
							x := d.FixAs[A]("x")
							xIn := d.Assume()
							d.Show(
								"use zero absorption in the original structure",
								By(xIn, At(laws.elements, x)))
						})),
					Case(
						"the asymptotic relation is reflexive",
						Derive(func(d *Argument) {
							x := d.FixAs[A]("x")
							xIn := d.Assume()
							self := d.Have(
								"the original relation is reflexive",
								"x ≤ x",
								By(xIn, At(laws.elements, x)))
							d.Show(
								"lift reflexivity with one copy",
								By(order, xIn, self, AsymptoticExtendsOrder.At(S, x, x)))
						})),
					Case(
						"a nonzero element asymptotically dominates the unit",
						Derive(func(d *Argument) {
							x := d.FixAs[A]("x")
							xIn := d.Assume()
							nonzero := d.Assume()
							unitIn := d.Have(
								"the unit lies in the carrier",
								"S.one ∈ S.carrier",
								By(comm_monoid.IdentityIn.Read(laws.multiplication)))
							below := d.Have(
								"the original order puts the unit below x",
								"S.one ≤ x",
								By(xIn, nonzero, At(laws.elements, x)))
							d.Show(
								"lift the unit bound with one copy",
								By(order, unitIn, xIn, below, AsymptoticExtendsOrder.At(S, one, x)))
						})),
					Case(
						"each element has an asymptotic natural upper bound",
						Derive(func(d *Argument) {
							x := d.FixAs[A]("x")
							xIn := d.Assume()
							N, ordinary := d.ObtainAs[Nat](
								"choose an ordinary natural upper bound",
								"∃N:num. 0 < N ∧ x ≤ «copies»(N)",
								By(order, xIn, BoundedByCopies.At(S, x)))
							bound := d.Conjuncts(
								ordinary,
								"the natural bound is positive",
								"the bound holds in the ordinary preorder")
							natural := d.TermAs[A]("«copies»(N)")
							naturalIn := d.Have(
								"N copies of the unit lie in the carrier",
								"«copies»(N) ∈ S.carrier",
								By(order, CopiesIn.At(S, N)))
							d.Take(N)
							d.Show(
								"use the same natural bound asymptotically",
								By(order, xIn, naturalIn, bound[1], AsymptoticExtendsOrder.At(S, x, natural)))
						})),
					Case(
						"multiplication still distributes over addition",
						Derive(func(d *Argument) {
							x := d.FixAs[A]("x")
							y := d.FixAs[A]("y")
							t := d.FixAs[A]("t")
							carrier := d.Conjuncts(
								d.Assume(),
								"x lies in the carrier",
								"y lies in the carrier",
								"t lies in the carrier")
							d.Show(
								"use distributivity in the original structure",
								By(carrier[0], carrier[1], carrier[2], At(laws.operations, x, y, t)))
						})),
					Case(
						"a summand still compares to its sum",
						Derive(func(d *Argument) {
							x := d.FixAs[A]("x")
							y := d.FixAs[A]("y")
							t := d.FixAs[A]("t")
							carrier := d.Conjuncts(
								d.Assume(),
								"x lies in the carrier",
								"y lies in the carrier",
								"t lies in the carrier")
							sum := d.TermAs[A]("x + y")
							sumIn := d.Have(
								"the sum is in the carrier",
								"x + y ∈ S.carrier",
								By(carrier[0], carrier[1], At(comm_monoid.OpIn.Read(laws.addition), x, y)))
							below := d.Have(
								"the original order puts x below its sum with y",
								"x ≤ x + y",
								By(carrier[0], carrier[1], carrier[2], At(laws.operations, x, y, t)))
							d.Show(
								"lift the summand comparison asymptotically",
								By(order, carrier[0], sumIn, below, AsymptoticExtendsOrder.At(S, x, sum)))
						})),
					Case(
						"the asymptotic relation is transitive",
						Derive(func(d *Argument) {
							x := d.FixAs[A]("x")
							y := d.FixAs[A]("y")
							t := d.FixAs[A]("t")
							carrier := d.Conjuncts(
								d.Assume(),
								"x lies in the carrier",
								"y lies in the carrier",
								"t lies in the carrier")
							comparisons := d.Conjuncts(
								d.Assume(),
								"x compares to y",
								"y compares to t")
							d.Show(
								"compose the two asymptotic comparisons",
								By(
									order,
									carrier[0],
									carrier[1],
									carrier[2],
									comparisons[0],
									comparisons[1],
									AsymptoticTransitive.At(S, x, y, t)))
						})),
					Case(
						"addition is monotone for the asymptotic relation",
						Derive(func(d *Argument) {
							x := d.FixAs[A]("x")
							y := d.FixAs[A]("y")
							t := d.FixAs[A]("t")
							carrier := d.Conjuncts(
								d.Assume(),
								"x lies in the carrier",
								"y lies in the carrier",
								"t lies in the carrier")
							compared := d.Assume()
							d.Show(
								"add the common summand to both sides",
								By(order, carrier[0], carrier[1], carrier[2], compared, AsymptoticAddMonotone.At(S, x, y, t)))
						})),
					Case(
						"multiplication is monotone for the asymptotic relation",
						Derive(func(d *Argument) {
							x := d.FixAs[A]("x")
							y := d.FixAs[A]("y")
							t := d.FixAs[A]("t")
							carrier := d.Conjuncts(
								d.Assume(),
								"x lies in the carrier",
								"y lies in the carrier",
								"t lies in the carrier")
							compared := d.Assume()
							d.Show(
								"multiply both sides by the common factor",
								By(order, carrier[0], carrier[1], carrier[2], compared, AsymptoticMulMonotone.At(S, x, y, t)))
						})),
					Case(
						"the asymptotic relation induces the usual order on natural copies",
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							j := d.FixAs[Nat]("j")
							d.Show(
								"apply the natural comparison in both directions",
								By(order, At(ctx.AtTypeVars(naturalsReflectOrder, TypeBinder.BindA[A]()), S, i, j)))
						})),
				))
		})
	}),
})}

// AsymptoticIdempotent — the asymptotic order is idempotent: taking
// subexp_copies of subexp_copies adds no comparison, two levels of favorable
// blocks composing into one.
var AsymptoticIdempotent = asymptoticIdempotentThm{family.Add(registry.ProofEntry{
	Name: "AsymptoticIdempotent",
	Key:  "prop_937f75703a4fda30",
	Build: family.Sections(Statement{
		Binders:    "∀S:strassen_order_on(A). ∀x y:A.",
		Hypotheses: []string{"x ∈ S.carrier", "y ∈ S.carrier"},
		Conclusion: "subexp_copies(strassen_asymptotic(S), x, y) ⇔ subexp_copies(S, x, y)",
		Abbrev: Abbrev{
			{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"},
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// Two levels of favorable blocks compose: an outer block xᵖ ≲ k·yᵖ at
		// half the rate, and an inner block of it at exponent q at the
		// remaining budget, give x^(pq) ≤ k^q·ℓ·y^(pq).
		composeFavorableBlocks := ctx.Lemma(Statement{
			Binders: "∀S:strassen_order_on(A). ∀x y:A. ∀e:real.",
			Hypotheses: []string{
				"x ∈ S.carrier", "y ∈ S.carrier",
				"subexp_copies(strassen_asymptotic(S), x, y)", "&0 < e",
			},
			Conclusion: "∃n b:num. " +
				"    0 < n ∧ 0 < b ∧ log(&b) ≤ e * &n ∧ «power»(x, n) ≤ «copies»(b) * «power»(y, n)",
		}, func(arg *Argument, order Fact, x, y *Expr[A], xIn, yIn, twice Fact,
			e *Expr[Real], ePositive Fact) {
			S := arg.TermAs[StrassenOps[A]]("S")
			laws := readStrassenOrder(arg, order)
			asymptotic := arg.TermAs[StrassenOps[A]]("strassen_asymptotic(S)")
			half := arg.TermAs[Real]("e / &2")
			halfPositive := arg.Have(
				"reserve half the logarithmic budget for the inner block",
				"&0 < e / &2",
				ByArith(ePositive))
			p, k, outer := arg.Obtain2As[Nat, Nat](
				"choose an outer power p with k copies",
				"∃p k:num. "+
					"    0 < p ∧ "+
					"    0 < k ∧ "+
					"    log(&k) ≤ e / &2 * &p ∧ "+
					"    subexp_copies(S, «power»(x, p), «copies»(k) * «power»(y, p))",
				By(halfPositive, twice, AsymptoticFavorableBlock.At(asymptotic, x, y, half)))
			outerFacts := arg.Conjuncts(
				outer,
				"p is positive",
				"k is positive",
				"k uses half the budget per power of p",
				"the outer block compares asymptotically")
			pPositive, kPositive, outerLog, outerComparison :=
				outerFacts[0], outerFacts[1], outerFacts[2], outerFacts[3]
			innerTolerance := arg.TermAs[Real]("e / &2 * &p")
			innerPositive := arg.Have(
				"the inner tolerance is positive",
				"&0 < e / &2 * &p",
				ByArith(halfPositive, pPositive))
			q, l, inner := arg.Obtain2As[Nat, Nat](
				"choose an inner power q with ℓ copies",
				"∃q l:num. "+
					"    0 < q ∧ "+
					"    0 < l ∧ "+
					"    log(&l) ≤ e / &2 * &p * &q ∧ "+
					"    «power»(«power»(x, p), q) ≤ «copies»(l) * «power»(«copies»(k) * «power»(y, p), q)",
				By(
					outerComparison,
					innerPositive,
					AsymptoticFavorableBlock.At(S,
						arg.TermAs[A]("«power»(x, p)"), arg.TermAs[A]("«copies»(k) * «power»(y, p)"), innerTolerance)))
			innerFacts := arg.Conjuncts(
				inner,
				"q is positive",
				"ℓ is positive",
				"ℓ uses the remaining budget per power of pq",
				"the inner block compares in the original order")
			qPositive, lPositive, innerLog, innerComparison :=
				innerFacts[0], innerFacts[1], innerFacts[2], innerFacts[3]
			kPower := arg.TermAs[Nat]("k ^ q")
			combinedPower := arg.TermAs[Nat]("p * q")
			combinedCopies := arg.TermAs[Nat]("k ^ q * l")
			kPowerPositive := arg.Have(
				"k to the inner power is positive",
				"0 < k ^ q",
				ByArith(kPositive, At(nat_order.PowPositive, k, q)))
			combinedLog := arg.Have(
				"the logarithm separates the outer and inner costs",
				"log(&(k ^ q * l)) = &q * log(&k) + log(&l)",
				By(kPositive, lPositive, At(real_exp_log.LogOfNatPowMul, k, l, q)))
			repeatedOuterLog := arg.Have(
				"the outer copy count is repeated q times",
				"&q * log(&k) ≤ &q * (e / &2 * &p)",
				ByArith(
					outerLog,
					At(real_order_ring.LessEqMulLeft, arg.TermAs[Real]("&q"),
						arg.TermAs[Real]("log(&k)"), innerTolerance)))
			powerY := arg.TermAs[A]("«power»(y, p)")
			yBlockIn := arg.Have(
				"the outer power of y lies in the carrier",
				"«power»(y, p) ∈ S.carrier",
				By(order, yIn, PowerIn.At(S, y, p)))
			scaledPower := arg.Have(
				"the inner power raises the outer copy count to q",
				"«power»(«copies»(k) * «power»(y, p), q) = «copies»(k ^ q) * «power»(«power»(y, p), q)",
				By(order, yBlockIn, ScaledPow.At(S, powerY, k, q)))
			repeatedY := arg.TermAs[A]("«power»(«power»(y, p), q)")
			repeatedYIn := arg.Have(
				"the repeated power of y lies in the carrier",
				"«power»(«power»(y, p), q) ∈ S.carrier",
				By(order, yBlockIn, PowerIn.At(S, powerY, q)))
			lCopies := arg.TermAs[A]("«copies»(l)")
			kPowerCopies := arg.TermAs[A]("«copies»(k ^ q)")
			lCopiesIn := arg.Have(
				"ℓ copies of the unit lie in the carrier",
				"«copies»(l) ∈ S.carrier",
				By(order, CopiesIn.At(S, l)))
			kPowerCopiesIn := arg.Have(
				"k^q copies of the unit lie in the carrier",
				"«copies»(k ^ q) ∈ S.carrier",
				By(order, CopiesIn.At(S, kPower)))
			regroupCopies := arg.Have(
				"bring the two copy factors together",
				"«copies»(l) * («copies»(k ^ q) * «power»(«power»(y, p), q)) = "+
					"«copies»(l) * «copies»(k ^ q) * «power»(«power»(y, p), q)",
				By(
					lCopiesIn,
					kPowerCopiesIn,
					repeatedYIn,
					At(comm_monoid.AssocOn.Read(laws.multiplication),
						lCopies, kPowerCopies, repeatedY)))
			multiplyCopies := arg.Have(
				"multiply the two natural copy counts",
				"«copies»(l) * «copies»(k ^ q) = «copies»(l * k ^ q)",
				By(order, CopiesMul.At(S, l, kPower)))
			orderedCopies := arg.Have(
				"write the outer count before the inner count",
				"l * k ^ q = k ^ q * l",
				By(At(nat_arith.MulSym, l, kPower)))
			arg.Take(combinedPower)
			arg.Take(combinedCopies)
			arg.Show(
				"the combined block has exponent pq and k^qℓ copies",
				SplitConj(
					Case(
						"the combined exponent and count are positive and meet the logarithmic budget",
						ByArith(
							pPositive,
							qPositive,
							kPowerPositive,
							lPositive,
							combinedLog,
							repeatedOuterLog,
							innerLog,
							At(nat_order.MulPositive, p, q),
							At(nat_order.MulPositive, kPower, l),
							At(real_construction.OfNumMul, p, q))),
					Case(
						"collapse repeated powers and multiply their copy factors",
						By(
							innerComparison,
							scaledPower,
							regroupCopies,
							multiplyCopies,
							orderedCopies,
							xIn,
							yIn,
							At(comm_monoid.PowPowOn.Read(laws.multiplication), x, p, q),
							At(comm_monoid.PowPowOn.Read(laws.multiplication), y, p, q)))))
		})
		// A uniform bound through every exponent is in particular a bound
		// at the exponent itself.
		uniformBoundsGiveComparison := ctx.Lemma(Statement{
			Binders: "∀S:strassen_ops(A). ∀x y:A.",
			Hypotheses: []string{
				"∀e:real. " +
					"    &0 < e ⇒ " +
					"    ∃N:num. ∀n:num. " +
					"        N ≤ n ⇒ " +
					"        ∃k:num. " +
					"            0 < k ∧ " +
					"            log(&k) ≤ e * &n ∧ " +
					"            (∀i:num. i ≤ n ⇒ «power»(x, i) ≤ «copies»(k) * «power»(y, i))",
			},
			Conclusion: "subexp_copies(S, x, y)",
		}, func(arg *Argument, S *Expr[StrassenOps[A]], x, y *Expr[A], uniform Fact) {
			arg.Do(Unfold(SubexpCopiesDef))
			e := arg.FixAs[Real]("e")
			positive := arg.Assume()
			N, tail := arg.ObtainAs[Nat](
				"the index of the uniform bound at rate e",
				"∃N:num. ∀n:num. "+
					"    N ≤ n ⇒ "+
					"    ∃k:num. "+
					"        0 < k ∧ log(&k) ≤ e * &n ∧ (∀i:num. i ≤ n ⇒ «power»(x, i) ≤ «copies»(k) * «power»(y, i))",
				By(positive, At(uniform, e)))
			arg.Take(N)
			n := arg.FixAs[Nat]("n")
			pastThreshold := arg.Assume()
			k, found := arg.ObtainAs[Nat](
				"the copy count that works through the exponent n",
				"∃k:num. 0 < k ∧ log(&k) ≤ e * &n ∧ (∀i:num. i ≤ n ⇒ «power»(x, i) ≤ «copies»(k) * «power»(y, i))",
				By(pastThreshold, At(tail, n)))
			bound := arg.Conjuncts(
				found,
				"the copy count is positive",
				"the copy count meets the rate",
				"the copy count works at every exponent through n")
			arg.Take(k)
			arg.Show(
				"take the bound at the exponent n",
				ByArith(bound[0], bound[1], At(bound[2], n)))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			order Fact,
			x, y *Expr[A],
			xIn, yIn Fact,
		) {
			S := arg.TermAs[StrassenOps[A]]("S")
			zeroElem := arg.TermAs[A]("S.zero")
			laws := readStrassenOrder(arg, order)
			asymptotic := arg.TermAs[StrassenOps[A]]("strassen_asymptotic(S)")
			asymptoticOrder := arg.Have(
				"use the asymptotic relation as a Strassen preorder",
				"strassen_order_on(strassen_asymptotic(S))",
				By(order, AsymptoticStrassenOrder.At(S)))
			arg.Show(
				"the asymptotic construction is idempotent",
				SplitIff(
					Forward(
						"combine the two levels of power comparison",
						Given(func(d *Argument, twice Fact) {
							d.Cases(d.TermAs[Bool]("y = S.zero"))
							d.When(
								"a zero target forces the source to be zero",
								func(zero *Argument, yZero Fact) {
									zeroIn := zero.Have(
										"zero lies in the carrier",
										"S.zero ∈ S.carrier",
										By(comm_monoid.IdentityIn.Read(laws.addition)))
									twiceAtZero := zero.Have(
										"the iterated comparison is with zero",
										"subexp_copies(strassen_asymptotic(S), x, S.zero)",
										By(Normalized, yZero, twice))
									xZero := zero.Have(
										"zero rigidity for the asymptotic preorder gives x = z",
										"x = S.zero",
										By(asymptoticOrder, xIn, twiceAtZero, AsymptoticBelowZeroIsZero.At(asymptotic, x)))
									zeroReflexive := zero.Have(
										"zero compares with itself in the original order",
										"S.zero ≤ S.zero",
										By(zeroIn, At(laws.elements, zeroElem)))
									zeroAsymptotic := zero.Have(
										"apply the one-copy lift to zero",
										"subexp_copies(S, S.zero, S.zero)",
										By(order, zeroIn, zeroReflexive, AsymptoticExtendsOrder.At(S, zeroElem, zeroElem)))
									zero.Show(
										"both elements are zero",
										By(Normalized, xZero, yZero, zeroAsymptotic))
								})
							d.Otherwise(
								"a nonzero target allows a uniform bound from one favorable block",
								func(nonzero *Argument, yNonzero Fact) {
									blocks := nonzero.Have(
										"choose a combined block at every positive tolerance",
										Statement{
											Binders: "∀e:real.", Hypotheses: []string{"&0 < e"},
											Conclusion: "∃p k:num. " +
												"    0 < p ∧ 0 < k ∧ log(&k) ≤ e * &p ∧ «power»(x, p) ≤ «copies»(k) * «power»(y, p)",
										},
										Derive(func(b *Argument) {
											e := b.FixAs[Real]("e")
											positive := b.Assume()
											b.Show(
												"combine the outer and inner favorable blocks",
												By(
													order,
													xIn,
													yIn,
													twice,
													positive,
													At(ctx.AtTypeVars(composeFavorableBlocks, TypeBinder.BindA[A]()), S, x, y, e)))
										}))
									uniform := nonzero.Have(
										"turn each combined block into a uniform power bound",
										Statement{
											Binders: "∀e:real.", Hypotheses: []string{"&0 < e"},
											Conclusion: "∃N:num. ∀n:num. " +
												"    N ≤ n ⇒ " +
												"    ∃k:num. " +
												"        0 < k ∧ log(&k) ≤ e * &n ∧ (∀i:num. i ≤ n ⇒ «power»(x, i) ≤ «copies»(k) * «power»(y, i))",
										},
										By(order, xIn, yIn, yNonzero, blocks, At(UniformCopiesFromBlocks.Inst[A](), S, x, y)))
									nonzero.Show(
										"use the uniform bound at the exponent itself",
										By(uniform, At(ctx.AtTypeVars(uniformBoundsGiveComparison, TypeBinder.BindA[A]()), S, x, y)))
								})
						})),
					Backward(
						"one copy lifts a comparison in the asymptotic preorder",
						Given(func(d *Argument, compared Fact) {
							d.Show(
								"apply the ordinary one-copy lift to the asymptotic preorder",
								By(asymptoticOrder, xIn, yIn, compared, AsymptoticExtendsOrder.At(asymptotic, x, y)))
						}))))
		})
	}),
})}
