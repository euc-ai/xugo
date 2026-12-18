// favorable_blocks.go — the favorable block of an asymptotic comparison,
// the asymptotic rigidity of zero, the bounds of an element by copies of
// the unit, the copy count that favorable blocks make uniform over all
// exponents, and the blocks with a spare target factor that absorb a fixed
// factor.

package strassen_preorder

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/registry"
)

// AsymptoticFavorableBlock — an asymptotic comparison at a positive rate e has
// a favorable block: a positive exponent p and a positive copy count k with
// log k ≤ e·p and xᵖ ≤ k·yᵖ. The exponent is one past the rate's threshold.
var AsymptoticFavorableBlock = asymptoticFavorableBlockThm{family.Add(registry.ProofEntry{
	Name: "AsymptoticFavorableBlock",
	Key:  "prop_6f83f1b128cdd99a",
	Build: family.Theorem(Statement{
		Binders:    "∀S:strassen_ops(A). ∀x y:A. ∀e:real.",
		Hypotheses: []string{"subexp_copies(S, x, y)", "&0 < e"},
		Conclusion: "∃p k:num. " +
			"    0 < p ∧ 0 < k ∧ log(&k) ≤ e * &p ∧ «power»(x, p) ≤ «copies»(k) * «power»(y, p)",
		Abbrev: Abbrev{
			{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"},
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
		},
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]],
		x, y *Expr[A],
		e *Expr[Real],
		compared, positive Fact,
	) {
		eventual := arg.Unfolded(compared, SubexpCopiesDef)
		_, tail := arg.ObtainAs[Nat](
			"choose the threshold for the rate e",
			"∃N:num. ∀n:num. "+
				"    N ≤ n ⇒ ∃k:num. 0 < k ∧ log(&k) ≤ e * &n ∧ «power»(x, n) ≤ «copies»(k) * «power»(y, n)",
			By(positive, At(eventual, e)))
		p := arg.TermAs[Nat]("N + 1")
		pastThreshold := arg.Have(
			"N + 1 is past the threshold",
			"N ≤ N + 1",
			ByArith())
		k, block := arg.ObtainAs[Nat](
			"choose the copy count at the exponent N + 1",
			"∃k:num. 0 < k ∧ log(&k) ≤ e * &(N + 1) ∧ «power»(x, N + 1) ≤ «copies»(k) * «power»(y, N + 1)",
			By(pastThreshold, At(tail, p)))
		arg.Take(p)
		arg.Take(k)
		arg.Show(
			"the exponent N + 1 is positive",
			ByArith(block))
	}),
})}

// AsymptoticBelowZeroIsZero — only zero is asymptotically below zero: a
// favorable block makes a power of x vanish, while a nonzero x would put the
// unit below zero.
var AsymptoticBelowZeroIsZero = asymptoticBelowZeroIsZeroThm{family.Add(registry.ProofEntry{
	Name: "AsymptoticBelowZeroIsZero",
	Key:  "prop_b70870ef71019d0",
	Build: StrassenOrderOn.Law(Statement{
		Binders: "∀x:A.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"subexp_copies(S, x, S.zero)",
		},
		Conclusion: "x = S.zero",
		Abbrev: Abbrev{
			{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"},
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
		},
	}, func(arg *Argument, S *Expr[StrassenOps[A]], order Fact, x *Expr[A], xIn, belowZero Fact) {
		zero := arg.TermAs[A]("S.zero")
		one := arg.TermAs[A]("S.one")
		laws := readStrassenOrder(arg, order)
		zeroIn := arg.Have(
			"zero lies in the carrier",
			"S.zero ∈ S.carrier",
			By(comm_monoid.IdentityIn.Read(laws.addition)))
		unitIn := arg.Have(
			"the unit lies in the carrier",
			"S.one ∈ S.carrier",
			By(comm_monoid.IdentityIn.Read(laws.multiplication)))
		p, k, found := arg.Obtain2As[Nat, Nat](
			"a favorable block at rate one",
			"∃p k:num. 0 < p ∧ 0 < k ∧ log(&k) ≤ &1 * &p ∧ «power»(x, p) ≤ «copies»(k) * «power»(S.zero, p)",
			ByArith(
				order,
				xIn,
				zeroIn,
				belowZero,
				AsymptoticFavorableBlock.At(S, x, zero,
					arg.TermAs[Real]("&1"))))
		block := arg.Conjuncts(
			found,
			"the exponent is positive",
			"the copy count is positive",
			"the copy count meets the rate",
			"the block")
		zeroPower := arg.Have(
			"the p-th power of zero is zero",
			"«power»(S.zero, p) = S.zero",
			By(order, block[0], ZeroPow.At(S, p)))
		zeroScaled := arg.Have(
			"k copies of zero are zero",
			"«copies»(k) * S.zero = S.zero",
			By(order, CopiesIn.At(S, k), At(laws.elements, arg.TermAs[A]("«copies»(k)"))))
		powerBelowZero := arg.Have(
			"the p-th power of x is below zero",
			"«power»(x, p) ≤ S.zero",
			By(zeroPower, zeroScaled, block[3]))
		unitPower := arg.Have(
			"the p-th power of the unit is the unit",
			"«power»(S.one, p) = S.one",
			By(At(comm_monoid.IdentityPowOn.Read(laws.multiplication), p)))
		aboveUnit := arg.Have(
			"a nonzero x is above the unit",
			"x ≠ S.zero ⇒ S.one ≤ x",
			By(xIn, At(laws.elements, x)))
		powerAboveUnit := arg.Have(
			"a nonzero x has p-th power above that of the unit",
			"x ≠ S.zero ⇒ «power»(S.one, p) ≤ «power»(x, p)",
			By(aboveUnit, order, unitIn, xIn, PowerMonotone.At(S, one, x, p)))
		unitBelowZero := arg.Have(
			"a nonzero x puts the unit below zero",
			"x ≠ S.zero ⇒ S.one ≤ S.zero",
			By(
				unitPower,
				powerAboveUnit,
				powerBelowZero,
				unitIn,
				PowerIn.At(S, x, p),
				order,
				xIn,
				zeroIn,
				At(laws.operations, one, arg.TermAs[A]("«power»(x, p)"), zero)))
		unitIsZero := arg.Have(
			"a nonzero x makes the unit zero",
			"x ≠ S.zero ⇒ S.one = S.zero",
			By(order, unitBelowZero, unitIn, BelowZeroIsZero.At(S, one)))
		oneCopy := arg.Have(
			"one copy is the unit",
			"«copies»(1) = S.one",
			By(unitIn, At(comm_monoid.PowOneOn.Read(laws.addition), one)))
		oneCopyNonzero := arg.Have(
			"one copy is not zero",
			"«copies»(1) ≠ S.zero",
			ByArith(order, CopiesNonzero.At(S, arg.TermAs[Nat]("1"))))
		arg.Show(
			"the unit is not zero",
			By(unitIsZero, oneCopy, oneCopyNonzero))
	}),
})}

// BoundedByCopies — every element of the carrier lies below a positive number
// of copies of the unit: one more copy than the bound the order provides.
var BoundedByCopies = boundedByCopiesThm{family.Add(registry.ProofEntry{
	Name: "BoundedByCopies",
	Key:  "prop_f65c8e74db53c56c",
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀t:A.",
		Hypotheses: []string{"t ∈ S.carrier"},
		Conclusion: "∃N:num. 0 < N ∧ t ≤ «copies»(N)",
		Abbrev:     Abbrev{{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"}},
	}, func(arg *Argument, S *Expr[StrassenOps[A]], order Fact, t *Expr[A], tIn Fact) {
		laws := readStrassenOrder(arg, order)
		j, bound := arg.ObtainAs[Nat](
			"the order bounds t by some number of copies of the unit",
			"∃j:num. t ≤ «copies»(j)",
			By(tIn, At(laws.elements, t)))
		next := arg.TermAs[Nat]("j + 1")
		successor := arg.Have(
			"j is below j + 1",
			"j ≤ j + 1",
			ByArith())
		oneMore := arg.Have(
			"j copies are below j + 1 copies",
			"«copies»(j) ≤ «copies»(j + 1)",
			By(successor, At(laws.naturals, j, next)))
		above := arg.Have(
			"t is below j + 1 copies",
			"t ≤ «copies»(j + 1)",
			By(
				tIn,
				order,
				CopiesIn.At(S, j),
				CopiesIn.At(S, next),
				bound,
				oneMore,
				At(laws.operations, t, arg.TermAs[A]("«copies»(j)"), arg.TermAs[A]("«copies»(j + 1)"))))
		arg.Take(next)
		arg.Show(
			"j + 1 is positive",
			ByArith(above))
	}),
})}

// NonzeroCopiesDominate — a nonzero y dominates any x after enough copies: x
// lies below B copies of the unit, and the unit below y.
var NonzeroCopiesDominate = nonzeroCopiesDominateThm{family.Add(registry.ProofEntry{
	Name: "NonzeroCopiesDominate",
	Key:  "prop_5ce0534dd71029bb",
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀x y:A.",
		Hypotheses: []string{"x ∈ S.carrier", "y ∈ S.carrier", "y ≠ S.zero"},
		Conclusion: "∃B:num. 0 < B ∧ x ≤ «copies»(B) * y",
		Abbrev:     Abbrev{{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"}},
	}, func(arg *Argument, S *Expr[StrassenOps[A]], order Fact, x, y *Expr[A], xIn, yIn, nonzero Fact) {
		one := arg.TermAs[A]("S.one")
		laws := readStrassenOrder(arg, order)
		B, bound := arg.ObtainAs[Nat](
			"bound x by a positive number of copies of the unit",
			"∃B:num. 0 < B ∧ x ≤ «copies»(B)",
			By(order, xIn, BoundedByCopies.At(S, x)))
		bounded := arg.Conjuncts(
			bound,
			"the copy count is positive",
			"x is below that many copies of the unit")
		unitIn := arg.Have(
			"the unit lies in the carrier",
			"S.one ∈ S.carrier",
			By(comm_monoid.IdentityIn.Read(laws.multiplication)))
		copiesIn := arg.Have(
			"B copies of the unit lie in the carrier",
			"«copies»(B) ∈ S.carrier",
			By(order, CopiesIn.At(S, B)))
		byUnit := arg.Have(
			"the nonzero y is above the unit",
			"S.one ≤ y",
			By(yIn, nonzero, At(laws.elements, y)))
		copiesB := arg.TermAs[A]("«copies»(B)")
		reflexive := arg.Have(
			"B copies compare with themselves",
			"«copies»(B) ≤ «copies»(B)",
			By(copiesIn, At(laws.elements, copiesB)))
		scaled := arg.Have(
			"multiply 1 ≤ y by B copies",
			"«copies»(B) * S.one ≤ «copies»(B) * y",
			By(order, copiesIn, unitIn, yIn, reflexive, byUnit, MulComparisons.At(S, copiesB, copiesB, one, y)))
		removeUnit := arg.Have(
			"B copies times the unit are B copies",
			"«copies»(B) * S.one = «copies»(B)",
			By(copiesIn, At(comm_monoid.RightIdentityOn.Read(laws.multiplication), copiesB)))
		ordered := arg.Have(
			"B copies of the unit are below B copies of y",
			"«copies»(B) ≤ «copies»(B) * y",
			By(scaled, removeUnit))
		arg.Take(B)
		arg.Show(
			"x ≤ B ≤ B copies of y",
			By(
				bounded[0],
				bounded[1],
				ordered,
				xIn,
				copiesIn,
				order,
				yIn,
				ScaledIn.At(S, y, B),
				At(laws.operations, x, copiesB, arg.TermAs[A]("«copies»(B) * y"))))
	}),
})}

// UniformCopiesFromBlocks — favorable blocks at every positive rate, with y
// nonzero, make the comparison uniform in the exponent: at a rate e, for every
// large n one copy count k with log k ≤ e·n gives xⁱ ≤ k·yⁱ for all i ≤ n. The
// complete blocks are taken at half the rate, and the remainder is paid with
// a fixed multiple of y above x.
var UniformCopiesFromBlocks = uniformCopiesFromBlocksThm{family.Add(registry.ProofEntry{
	Name: "UniformCopiesFromBlocks",
	Key:  "prop_f8e227c22d1a5a9e",
	Build: family.Sections(Statement{
		Binders: "∀S:strassen_order_on(A). ∀x y:A. ∀e:real.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"y ≠ S.zero",
			"∀δ:real. " +
				"    &0 < δ ⇒ " +
				"    ∃p k:num. 0 < p ∧ 0 < k ∧ log(&k) ≤ δ * &p ∧ «power»(x, p) ≤ «copies»(k) * «power»(y, p)",
			"&0 < e",
		},
		Conclusion: "∃N:num. ∀n:num. " +
			"    N ≤ n ⇒ " +
			"    ∃k:num. " +
			"        0 < k ∧ log(&k) ≤ e * &n ∧ (∀i:num. i ≤ n ⇒ «power»(x, i) ≤ «copies»(k) * «power»(y, i))",
		Abbrev: Abbrev{
			{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"},
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// A favorable block raised to the q-th power: xᵖ ≤ k·yᵖ gives
		// x^(pq) ≤ k^q·y^(pq).
		repeatFavorableBlock := ctx.Lemma(Statement{
			Binders: "∀S:strassen_order_on(A). ∀x y:A. ∀p k q:num.",
			Hypotheses: []string{
				"x ∈ S.carrier",
				"y ∈ S.carrier",
				"«power»(x, p) ≤ «copies»(k) * «power»(y, p)",
			},
			Conclusion: "«power»(x, p * q) ≤ «copies»(k ^ q) * «power»(y, p * q)",
		}, func(
			arg *Argument,
			order Fact,
			x, y *Expr[A],
			p, k, q *Expr[Nat],
			xIn, yIn, block Fact,
		) {
			S := arg.TermAs[StrassenOps[A]]("S")
			laws := readStrassenOrder(arg, order)
			xPower := arg.TermAs[A]("«power»(x, p)")
			yPower := arg.TermAs[A]("«power»(y, p)")
			yPowerIn := arg.Have(
				"the p-th power of y lies in the carrier",
				"«power»(y, p) ∈ S.carrier",
				By(order, yIn, PowerIn.At(S, y, p)))
			raised := arg.Have(
				"raise both sides of the block to the q-th power",
				"«power»(«power»(x, p), q) ≤ «power»(«copies»(k) * «power»(y, p), q)",
				By(
					order,
					xIn,
					yPowerIn,
					block,
					PowerIn.At(S, x, p),
					ScaledIn.At(S, yPower, k),
					PowerMonotone.At(S, xPower, arg.TermAs[A]("«copies»(k) * «power»(y, p)"), q)))
			scaled := arg.Have(
				"the q-th power of k copies of yᵖ is k^q copies of its q-th power",
				"«power»(«copies»(k) * «power»(y, p), q) = «copies»(k ^ q) * «power»(«power»(y, p), q)",
				By(order, yPowerIn, ScaledPow.At(S, yPower, k, q)))
			arg.Show(
				"a power of a power multiplies the exponents",
				By(
					xIn,
					yIn,
					raised,
					scaled,
					At(comm_monoid.PowPowOn.Read(laws.multiplication), x, p, q),
					At(comm_monoid.PowPowOn.Read(laws.multiplication), y, p, q)))
		})
		// Powers below a block bound: write i = p·div(i, p) + rem(i, p);
		// the complete blocks cost k copies each, the remainder at most
		// B copies per factor, so xⁱ ≤ k^div(n, p)·B^p·yⁱ for every i ≤ n.
		boundPowersByBlocks := ctx.Lemma(Statement{
			Binders: "∀S:strassen_order_on(A). ∀x y:A. ∀p k B i n:num.",
			Hypotheses: []string{
				"x ∈ S.carrier",
				"y ∈ S.carrier",
				"0 < p",
				"0 < k",
				"0 < B",
				"i ≤ n",
				"x ≤ «copies»(B) * y",
				"«power»(x, p) ≤ «copies»(k) * «power»(y, p)",
			},
			Conclusion: "«power»(x, i) ≤ «copies»(k ^ div(n, p) * B ^ p) * «power»(y, i)",
		}, func(arg *Argument, order Fact, x, y *Expr[A], p, k, B, i, n *Expr[Nat],
			xIn, yIn, pPositive, kPositive, BPositive, iAtMostN, single, block Fact) {
			S := arg.TermAs[StrassenOps[A]]("S")
			laws := readStrassenOrder(arg, order)
			blocks := arg.TermAs[Nat]("p * div(i, p)")
			remainder := arg.TermAs[Nat]("rem(i, p)")
			smallCount := arg.TermAs[Nat]("k ^ div(i, p) * B ^ rem(i, p)")
			largeCount := arg.TermAs[Nat]("k ^ div(n, p) * B ^ p")
			pNonzero := arg.Have(
				"p is not zero",
				"p ≠ 0",
				ByArith(pPositive))
			division := arg.Have(
				"divide i by p",
				"i = p * div(i, p) + rem(i, p)",
				By(
					Normalized,
					pNonzero,
					At(nat_div_mod.Division, i, p),
					At(nat_arith.MulSym, arg.TermAs[Nat]("div(i, p)"), p)))
			remainderBelow := arg.Have(
				"the remainder is below p",
				"rem(i, p) < p",
				By(pNonzero, At(nat_div_mod.Division, i, p)))
			quotientBelow := arg.Have(
				"the quotient of i is at most that of n",
				"div(i, p) ≤ div(n, p)",
				ByArith(
					iAtMostN,
					pNonzero,
					At(nat_div_mod.DivMulLessEq, i, p),
					At(nat_div_mod.LessEqRightDivEq, p, n, arg.TermAs[Nat]("div(i, p)"))))
			remainderAtMost := arg.Have(
				"the remainder is at most p",
				"rem(i, p) ≤ p",
				ByArith(remainderBelow))
			blockCost := arg.Have(
				"the cost of the complete blocks of i is at most that of n",
				"k ^ div(i, p) ≤ k ^ div(n, p)",
				ByArith(
					kPositive,
					quotientBelow,
					At(nat_order.LessEqPow, k, arg.TermAs[Nat]("div(i, p)"), arg.TermAs[Nat]("div(n, p)"))))
			remainderCost := arg.Have(
				"the cost of the remainder is at most B^p",
				"B ^ rem(i, p) ≤ B ^ p",
				ByArith(BPositive, remainderAtMost, At(nat_order.LessEqPow, B, remainder, p)))
			countBelow := arg.Have(
				"the copy count at i is at most the one at n",
				"k ^ div(i, p) * B ^ rem(i, p) ≤ k ^ div(n, p) * B ^ p",
				By(
					blockCost,
					remainderCost,
					At(
						nat_order.LessEqMul2,
						arg.TermAs[Nat]("k ^ div(i, p)"),
						arg.TermAs[Nat]("k ^ div(n, p)"),
						arg.TermAs[Nat]("B ^ rem(i, p)"),
						arg.TermAs[Nat]("B ^ p"))))
			remainderRaised := arg.Have(
				"raise x ≤ B·y to the remainder",
				"«power»(x, rem(i, p)) ≤ «power»(«copies»(B) * y, rem(i, p))",
				By(
					order,
					xIn,
					yIn,
					single,
					ScaledIn.At(S, y, B),
					PowerMonotone.At(S, x, arg.TermAs[A]("«copies»(B) * y"), remainder)))
			remainderScaled := arg.Have(
				"the remainder costs B^rem(i, p) copies",
				"«power»(x, rem(i, p)) ≤ «copies»(B ^ rem(i, p)) * «power»(y, rem(i, p))",
				By(remainderRaised, order, yIn, ScaledPow.At(S, y, B, remainder)))
			blocksRepeated := arg.Have(
				"the complete blocks cost k^div(i, p) copies",
				"«power»(x, p * div(i, p)) ≤ «copies»(k ^ div(i, p)) * «power»(y, p * div(i, p))",
				By(
					order,
					xIn,
					yIn,
					block,
					At(
						ctx.AtTypeVars(repeatFavorableBlock, TypeBinder.BindA[A]()),
						S,
						x,
						y,
						p,
						k,
						arg.TermAs[Nat]("div(i, p)"))))
			powersIn := arg.Have(
				"the powers of x and y at the blocks and the remainder lie in the carrier",
				"«power»(x, p * div(i, p)) ∈ S.carrier ∧ "+
					"«power»(y, p * div(i, p)) ∈ S.carrier ∧ "+
					"«power»(x, rem(i, p)) ∈ S.carrier ∧ "+
					"«power»(y, rem(i, p)) ∈ S.carrier ∧ "+
					"«power»(x, i) ∈ S.carrier ∧ "+
					"«power»(y, i) ∈ S.carrier",
				By(
					order,
					xIn,
					yIn,
					PowerIn.At(S, x, blocks),
					PowerIn.At(S, y, blocks),
					PowerIn.At(S, x, remainder),
					PowerIn.At(S, y, remainder),
					PowerIn.At(S, x, i),
					PowerIn.At(S, y, i)))
			yBlocks := arg.TermAs[A]("«power»(y, p * div(i, p))")
			yRemainder := arg.TermAs[A]("«power»(y, rem(i, p))")
			yPower := arg.TermAs[A]("«power»(y, i)")
			scaledIn := arg.Have(
				"the scaled powers of y lie in the carrier",
				"«copies»(k ^ div(i, p)) * «power»(y, p * div(i, p)) ∈ S.carrier ∧ "+
					"«copies»(B ^ rem(i, p)) * «power»(y, rem(i, p)) ∈ S.carrier ∧ "+
					"«copies»(k ^ div(i, p) * B ^ rem(i, p)) * «power»(y, i) ∈ S.carrier ∧ "+
					"«copies»(k ^ div(n, p) * B ^ p) * «power»(y, i) ∈ S.carrier",
				By(
					order,
					powersIn,
					ScaledIn.At(S, yBlocks, arg.TermAs[Nat]("k ^ div(i, p)")),
					ScaledIn.At(S, yRemainder, arg.TermAs[Nat]("B ^ rem(i, p)")),
					ScaledIn.At(S, yPower, smallCount),
					ScaledIn.At(S, yPower, largeCount)))
			product := arg.Have(
				"multiply the blocks' comparison by the remainder's",
				"«power»(x, p * div(i, p)) * «power»(x, rem(i, p)) ≤ "+
					"«copies»(k ^ div(i, p)) * "+
					"«power»(y, p * div(i, p)) * "+
					"(«copies»(B ^ rem(i, p)) * «power»(y, rem(i, p)))",
				By(
					order,
					powersIn,
					scaledIn,
					blocksRepeated,
					remainderScaled,
					MulComparisons.At(
						S,
						arg.TermAs[A]("«power»(x, p * div(i, p))"),
						arg.TermAs[A]("«copies»(k ^ div(i, p)) * «power»(y, p * div(i, p))"),
						arg.TermAs[A]("«power»(x, rem(i, p))"),
						arg.TermAs[A]("«copies»(B ^ rem(i, p)) * «power»(y, rem(i, p))"))))
			collectCopies := arg.Have(
				"collect the copies of the two factors",
				"«copies»(k ^ div(i, p)) * "+
					"«power»(y, p * div(i, p)) * "+
					"(«copies»(B ^ rem(i, p)) * «power»(y, rem(i, p))) = "+
					"«copies»(k ^ div(i, p) * B ^ rem(i, p)) * («power»(y, p * div(i, p)) * «power»(y, rem(i, p)))",
				By(
					order,
					powersIn,
					ScaledMul.At(
						S,
						yBlocks,
						yRemainder,
						arg.TermAs[Nat]("k ^ div(i, p)"),
						arg.TermAs[Nat]("B ^ rem(i, p)"))))
			xSplit := arg.Have(
				"split the i-th power of x at the division",
				"«power»(x, i) = «power»(x, p * div(i, p)) * «power»(x, rem(i, p))",
				By(xIn, division, At(comm_monoid.PowAddOn.Read(laws.multiplication), x, blocks, remainder)))
			ySplit := arg.Have(
				"split the i-th power of y at the division",
				"«power»(y, i) = «power»(y, p * div(i, p)) * «power»(y, rem(i, p))",
				By(yIn, division, At(comm_monoid.PowAddOn.Read(laws.multiplication), y, blocks, remainder)))
			atI := arg.Have(
				"the i-th power of x is below its copy count of the i-th power of y",
				"«power»(x, i) ≤ «copies»(k ^ div(i, p) * B ^ rem(i, p)) * «power»(y, i)",
				By(product, collectCopies, xSplit, ySplit))
			moreCopies := arg.Have(
				"raise the copy count to the one at n",
				"«copies»(k ^ div(i, p) * B ^ rem(i, p)) * «power»(y, i) ≤ "+
					"«copies»(k ^ div(n, p) * B ^ p) * «power»(y, i)",
				By(order, powersIn, countBelow, CopiesMonotone.At(S, yPower, smallCount, largeCount)))
			arg.Show(
				"chain the two comparisons",
				By(
					powersIn,
					scaledIn,
					atI,
					moreCopies,
					At(
						laws.operations,
						arg.TermAs[A]("«power»(x, i)"),
						arg.TermAs[A]("«copies»(k ^ div(i, p) * B ^ rem(i, p)) * «power»(y, i)"),
						arg.TermAs[A]("«copies»(k ^ div(n, p) * B ^ p) * «power»(y, i)"))))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			order Fact,
			x, y *Expr[A],
			xIn, yIn, yNonzero, favorable Fact,
			e *Expr[Real],
			ePositive Fact,
		) {
			S := arg.TermAs[StrassenOps[A]]("S")
			half := arg.TermAs[Real]("e / &2")
			halfPositive := arg.Have(
				"half the rate is positive",
				"&0 < e / &2",
				ByArith(ePositive))
			B, dominated := arg.ObtainAs[Nat](
				"bound x by a positive multiple of y",
				"∃B:num. 0 < B ∧ x ≤ «copies»(B) * y",
				By(order, xIn, yIn, yNonzero, NonzeroCopiesDominate.At(S, x, y)))
			single := arg.Conjuncts(
				dominated,
				"the multiple is positive",
				"B copies of y bound x")
			p, k, found := arg.Obtain2As[Nat, Nat](
				"a favorable block at half the rate",
				"∃p k:num. 0 < p ∧ 0 < k ∧ log(&k) ≤ e / &2 * &p ∧ «power»(x, p) ≤ «copies»(k) * «power»(y, p)",
				By(halfPositive, At(favorable, half)))
			block := arg.Conjuncts(
				found,
				"the block length is positive",
				"the block copy count is positive",
				"the block meets half the rate",
				"the block")
			residueFactor := arg.TermAs[Nat]("B ^ p")
			residuePositive := arg.Have(
				"the residue copy factor is positive",
				"0 < B ^ p",
				ByArith(single[0], At(nat_order.PowPositive, B, p)))
			N, budget := arg.ObtainAs[Nat](
				"an index from which the copy count meets the rate",
				"∃N:num. ∀n:num. N ≤ n ⇒ log(&(k ^ div(n, p) * B ^ p)) ≤ e * &n",
				By(
					block[1],
					residuePositive,
					ePositive,
					block[2],
					At(real_exp_log.LogBlockPowerEventuallyBounded, p, k, residueFactor, e)))
			arg.Take(N)
			n := arg.FixAs[Nat]("n")
			late := arg.Assume()
			completeFactor := arg.TermAs[Nat]("k ^ div(n, p)")
			completePositive := arg.Have(
				"the copy factor of the complete blocks is positive",
				"0 < k ^ div(n, p)",
				ByArith(block[1], At(nat_order.PowPositive, k, arg.TermAs[Nat]("div(n, p)"))))
			countPositive := arg.Have(
				"the copy count is positive",
				"0 < k ^ div(n, p) * B ^ p",
				By(completePositive, residuePositive, At(nat_order.MulPositive, completeFactor, residueFactor)))
			arg.Take(arg.TermAs[Nat]("k ^ div(n, p) * B ^ p"))
			arg.Show(
				"the complete blocks and the residue give one copy count",
				SplitConj(
					Case(
						"the count is positive and meets the rate at n",
						By(countPositive, late, At(budget, n))),
					Case(
						"the count bounds every exponent through n",
						Derive(func(d *Argument) {
							i := d.FixAs[Nat]("i")
							inRange := d.Assume()
							d.Show(
								"split the exponent into blocks and remainder",
								By(
									order,
									xIn,
									yIn,
									block[0],
									block[1],
									single[0],
									single[1],
									block[3],
									inRange,
									At(
										ctx.AtTypeVars(boundPowersByBlocks, TypeBinder.BindA[A]()),
										S, x, y, p, k, B, i, n)))
						}))))
		})
	}),
})}

// AbsorbPowerBlocks — when the (d + 1)·q-th power of x lies below c times the
// d·q-th power of y at every positive q, and some power of y lies above two
// copies of the unit, the powers of x eventually lie below those of y. Write n
// as (d + 1)·q + j with j ≤ d: the q complete blocks give xⁿ ≤ c·xʲ·y^(d·q),
// and one spare factor of y from each block, with the remainder, pays for
// c·xʲ, since the powers of y dominate the carrier.
var AbsorbPowerBlocks = absorbPowerBlocksThm{family.Add(registry.ProofEntry{
	Name: "AbsorbPowerBlocks",
	Key:  "prop_444835d2a4595461",
	Reading: "A fixed factor can be absorbed into spare factors of the " +
		"target power when one target power dominates two copies of the unit.",
	Build: family.Sections(Statement{
		Binders: "∀S:strassen_order_on(A). ∀x y c:A. ∀d h:num.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"c ∈ S.carrier",
			"S.one ≤ y",
			"«copies»(2) ≤ «power»(y, h)",
			"∀q:num. 0 < q ⇒ «power»(x, (d + 1) * q) ≤ c * «power»(y, d * q)",
		},
		Conclusion: "∃N:num. ∀n:num. N ≤ n ⇒ «power»(x, n) ≤ «power»(y, n)",
		Abbrev: Abbrev{
			{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"},
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		increasing := absorbIncreasingPowers(ctx)
		division := absorbBlockDivision(ctx)
		fixedRemainders := absorbFixedRemainders(ctx, increasing, division)
		boundedRemainders := absorbBoundedRemainders(ctx, increasing, fixedRemainders)
		growth := absorbBinaryGrowth(ctx)
		dominate := absorbPowersDominate(ctx, growth)
		return ctx.Theorem(headline, func(
			a *Argument,
			order Fact,
			x, y, c *Expr[A],
			d, h *Expr[Nat],
			xIn, yIn, cIn, unitBelow, binaryBelow, blocks Fact,
		) {
			S := a.TermAs[StrassenOps[A]]("S")
			dominating := a.Have(
				"the powers of y dominate the carrier",
				"∀v:A. v ∈ S.carrier ⇒ ∃p:num. v ≤ «power»(y, p)",
				By(
					order,
					yIn,
					unitBelow,
					binaryBelow,
					At(ctx.AtTypeVars(dominate, TypeBinder.BindA[A]()), S, y, h)))
			a.Show(
				"so one power of y bounds every scaled remainder",
				By(
					order,
					xIn,
					yIn,
					cIn,
					unitBelow,
					dominating,
					blocks,
					At(ctx.AtTypeVars(boundedRemainders, TypeBinder.BindA[A]()), S, x, y, c, d)))
		})
	}),
})}

// absorbIncreasingPowers — the powers of an element above the unit increase
// with the exponent: yʲ is yⁱ times yʲ⁻ⁱ, which lies above the unit.
func absorbIncreasingPowers(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀S:strassen_order_on(A). ∀y:A. ∀i j:num.",
		Hypotheses: []string{"y ∈ S.carrier", "S.one ≤ y", "i ≤ j"},
		Conclusion: "«power»(y, i) ≤ «power»(y, j)",
	}, func(a *Argument, order Fact, y *Expr[A], i, j *Expr[Nat], yIn, unitBelow, ordered Fact) {
		S := a.TermAs[StrassenOps[A]]("S")
		one := a.TermAs[A]("S.one")
		laws := readStrassenOrder(a, order)
		gap := a.TermAs[Nat]("j - i")
		extra, initial := a.TermAs[A]("«power»(y, j - i)"), a.TermAs[A]("«power»(y, i)")
		split := a.Have(
			"j - i and i add up to j",
			"j - i + i = j",
			ByArith(ordered))
		a.Show(
			"multiply yⁱ by yʲ⁻ⁱ, which lies above the unit",
			By(
				order,
				yIn,
				unitBelow,
				split,
				comm_monoid.IdentityIn.Read(laws.multiplication),
				PowerIn.At(S, y, i),
				PowerIn.At(S, y, gap),
				UnitBelowPower.At(S, y, gap),
				laws.operations.At(one, extra, initial),
				At(comm_monoid.LeftIdentityOn.Read(laws.multiplication), initial),
				At(comm_monoid.PowAddOn.Read(laws.multiplication), y, gap, i)))
	})
}

// absorbBlockDivision — past (d + 1)·(p + 1), an exponent n is q complete
// blocks of length d + 1 and a remainder j < d + 1, with at least p spare
// factors q + j: n = (d + 1)·q + j = (q + j) + d·q.
func absorbBlockDivision(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀d p n:num.",
		Hypotheses: []string{"(d + 1) * (p + 1) ≤ n"},
		Conclusion: "∃q j:num. 0 < q ∧ p ≤ q + j ∧ j < d + 1 ∧ n = (d + 1) * q + j ∧ n = q + j + d * q",
	}, func(a *Argument, d, p, n *Expr[Nat], large Fact) {
		block := a.TermAs[Nat]("d + 1")
		q := a.TermAs[Nat]("div(n, d + 1)")
		nonzero := a.Have(
			"the block length is nonzero",
			"d + 1 ≠ 0",
			ByArith())
		enough := a.Have(
			"n has at least p + 1 complete blocks",
			"p + 1 ≤ div(n, d + 1)",
			By(nonzero, large, nat_div_mod.LessEqRightDivEq.At(block, n, a.TermAs[Nat]("p + 1"))))
		division := a.Have(
			"divide n by the block length",
			"n = div(n, d + 1) * (d + 1) + rem(n, d + 1) ∧ rem(n, d + 1) < d + 1",
			By(nonzero, nat_div_mod.Division.At(n, block)))
		a.Take(q)
		a.Take(a.TermAs[Nat]("rem(n, d + 1)"))
		a.Show(
			"one factor of each complete block is spare",
			SplitConjAll(
				Case(
					"there is a complete block",
					ByArith(enough)),
				Case(
					"the spare factors are at least p",
					ByArith(enough)),
				Case(
					"the remainder is below the block length",
					ByArith(division)),
				Case(
					"n is the complete blocks and the remainder",
					By(division, nat_arith.MulSym.At(q, block))),
				Case(
					"n is the spare factors and d factors of each block",
					ByArith(
						division,
						nat_arith.LeftAddDistrib.At(q, d, a.TermAs[Nat]("1")),
						nat_arith.MulSym.At(q, d),
						nat_arith.MulOne.At(q)))))
	})
}

// absorbFixedRemainders — when yᵖ lies above c·xʲ for every remainder j ≤ d,
// the blocks give xⁿ ≤ c·xʲ·y^(d·q) ≤ y^(q + j)·y^(d·q) = yⁿ once the q + j
// spare factors reach p.
func absorbFixedRemainders(ctx *Script, increasing, division *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀S:strassen_order_on(A). ∀x y c:A. ∀d p:num.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"c ∈ S.carrier",
			"S.one ≤ y",
			"∀j:num. j < d + 1 ⇒ c * «power»(x, j) ≤ «power»(y, p)",
			"∀q:num. 0 < q ⇒ «power»(x, (d + 1) * q) ≤ c * «power»(y, d * q)",
		},
		Conclusion: "∃N:num. ∀n:num. N ≤ n ⇒ «power»(x, n) ≤ «power»(y, n)",
	}, func(
		a *Argument,
		order Fact,
		x, y, c *Expr[A],
		d, p *Expr[Nat],
		xIn, yIn, cIn, unitBelow, remainderBound, blocks Fact,
	) {
		S := a.TermAs[StrassenOps[A]]("S")
		laws := readStrassenOrder(a, order)
		a.Take(a.TermAs[Nat]("(d + 1) * (p + 1)"))
		n := a.FixAs[Nat]("n")
		large := a.Assume()
		q, j, decomposition := a.Unpack2As[Nat, Nat](GroupPremises(large, At(division, d, p, n)), "q", "j")
		parts := a.Conjuncts(
			decomposition,
			"q is positive",
			"the q + j spare factors are at least p",
			"the remainder j is below d + 1",
			"n is (d + 1)·q + j",
			"n is (q + j) + d·q")
		fullBlocks := a.TermAs[Nat]("(d + 1) * q")
		shortBlocks := a.TermAs[Nat]("d * q")
		spare := a.TermAs[Nat]("q + j")
		xBlocks := a.TermAs[A]("«power»(x, (d + 1) * q)")
		xRemainder := a.TermAs[A]("«power»(x, j)")
		yBlocks := a.TermAs[A]("«power»(y, d * q)")
		yBound := a.TermAs[A]("«power»(y, p)")
		ySpare := a.TermAs[A]("«power»(y, q + j)")
		scaledBlocks := a.TermAs[A]("c * «power»(y, d * q)")
		scaledRemainder := a.TermAs[A]("c * «power»(x, j)")
		powersIn := a.Have(
			"the powers of x and y involved lie in the carrier",
			"«power»(x, n) ∈ S.carrier ∧ "+
				"«power»(x, (d + 1) * q) ∈ S.carrier ∧ "+
				"«power»(x, j) ∈ S.carrier ∧ "+
				"«power»(y, p) ∈ S.carrier ∧ "+
				"«power»(y, d * q) ∈ S.carrier ∧ "+
				"«power»(y, q + j) ∈ S.carrier",
			By(
				order,
				xIn,
				yIn,
				PowerIn.At(S, x, n),
				PowerIn.At(S, x, fullBlocks),
				PowerIn.At(S, x, j),
				PowerIn.At(S, y, p),
				PowerIn.At(S, y, shortBlocks),
				PowerIn.At(S, y, spare)))
		productsIn := a.Have(
			"and so do their products",
			"c * «power»(x, j) ∈ S.carrier ∧ "+
				"c * «power»(y, d * q) ∈ S.carrier ∧ "+
				"c * «power»(x, j) * «power»(y, d * q) ∈ S.carrier ∧ "+
				"«power»(y, q + j) * «power»(y, d * q) ∈ S.carrier",
			By(
				cIn,
				powersIn,
				At(comm_monoid.OpIn.Read(laws.multiplication), c, xRemainder),
				At(comm_monoid.OpIn.Read(laws.multiplication), c, yBlocks),
				At(comm_monoid.OpIn.Read(laws.multiplication), scaledRemainder, yBlocks),
				At(comm_monoid.OpIn.Read(laws.multiplication), ySpare, yBlocks)))
		withRemainder := a.Have(
			"the complete blocks, times the remainder of x",
			"«power»(x, (d + 1) * q) * «power»(x, j) ≤ c * «power»(y, d * q) * «power»(x, j)",
			By(
				powersIn,
				productsIn,
				parts[0],
				blocks.At(q),
				laws.operations.At(xBlocks, scaledBlocks, xRemainder)))
		regrouped := a.Have(
			"regroup c with the remainder of x",
			"c * «power»(y, d * q) * «power»(x, j) = c * «power»(x, j) * «power»(y, d * q)",
			By(
				cIn,
				powersIn,
				At(comm_monoid.AssocOn.Read(laws.multiplication), c, yBlocks, xRemainder),
				At(comm_monoid.AssocOn.Read(laws.multiplication), c, xRemainder, yBlocks),
				At(comm_monoid.CommOn.Read(laws.multiplication), yBlocks, xRemainder)))
		first := a.Have(
			"xⁿ lies below c·xʲ times the shorter blocks of y",
			"«power»(x, n) ≤ c * «power»(x, j) * «power»(y, d * q)",
			By(
				parts[3],
				xIn,
				withRemainder,
				regrouped,
				At(comm_monoid.PowAddOn.Read(laws.multiplication), x, fullBlocks, j)))
		absorbed := a.Have(
			"the spare factors of y pay for c·xʲ: c·xʲ ≤ yᵖ ≤ y^(q + j)",
			"c * «power»(x, j) ≤ «power»(y, q + j)",
			By(
				order,
				yIn,
				unitBelow,
				powersIn,
				productsIn,
				parts[1],
				parts[2],
				remainderBound.At(j),
				At(ctx.AtTypeVars(increasing, TypeBinder.BindA[A]()), S, y, p, spare),
				laws.operations.At(scaledRemainder, yBound, ySpare)))
		second := a.Have(
			"so c·xʲ times the shorter blocks of y lies below the spare factors times them",
			"c * «power»(x, j) * «power»(y, d * q) ≤ «power»(y, q + j) * «power»(y, d * q)",
			By(powersIn, productsIn, absorbed, laws.operations.At(scaledRemainder, ySpare, yBlocks)))
		a.Show(
			"join the two comparisons, the exponents of y adding up to n",
			By(
				yIn,
				powersIn,
				productsIn,
				first,
				second,
				parts[4],
				laws.operations.At(
					a.TermAs[A]("«power»(x, n)"),
					a.TermAs[A]("c * «power»(x, j) * «power»(y, d * q)"),
					a.TermAs[A]("«power»(y, q + j) * «power»(y, d * q)")),
				At(comm_monoid.PowAddOn.Read(laws.multiplication), y, spare, shortBlocks)))
	})
}

// absorbBoundedRemainders — when the powers of y dominate the carrier, one
// power yᵖ lies above c·xʲ for each of the finitely many remainders j ≤ d,
// the powers of y increasing with the exponent.
func absorbBoundedRemainders(
	ctx *Script,
	increasing, fixedRemainders *GoalStackNode,
) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀S:strassen_order_on(A). ∀x y c:A. ∀d:num.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"c ∈ S.carrier",
			"S.one ≤ y",
			"∀v:A. v ∈ S.carrier ⇒ ∃p:num. v ≤ «power»(y, p)",
			"∀q:num. 0 < q ⇒ «power»(x, (d + 1) * q) ≤ c * «power»(y, d * q)",
		},
		Conclusion: "∃N:num. ∀n:num. N ≤ n ⇒ «power»(x, n) ≤ «power»(y, n)",
	}, func(
		a *Argument,
		order Fact,
		x, y, c *Expr[A],
		d *Expr[Nat],
		xIn, yIn, cIn, unitBelow, dominating, blocks Fact,
	) {
		S := a.TermAs[StrassenOps[A]]("S")
		laws := readStrassenOrder(a, order)
		pointwise := a.Have(
			"each c·xʲ lies below some power of y",
			"∀j:num. ∃p:num. c * «power»(x, j) ≤ «power»(y, p)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				scaled := b.TermAs[A]("c * «power»(x, j)")
				b.Show(
					"c·xʲ lies in the carrier",
					By(
						order,
						xIn,
						cIn,
						PowerIn.At(S, x, j),
						At(comm_monoid.OpIn.Read(laws.multiplication), c, b.TermAs[A]("«power»(x, j)")),
						dominating.At(scaled)))
			}))
		monotone := a.Have(
			"a power of y above c·xʲ stays above it as the exponent grows",
			"∀j i k:num. c * «power»(x, j) ≤ «power»(y, i) ∧ i ≤ k ⇒ c * «power»(x, j) ≤ «power»(y, k)",
			Derive(func(b *Argument) {
				j, i, k := b.FixAs[Nat]("j"), b.FixAs[Nat]("i"), b.FixAs[Nat]("k")
				premises := b.Conjuncts(
					b.Assume(),
					"yⁱ lies above c·xʲ",
					"i ≤ k")
				scaled := b.TermAs[A]("c * «power»(x, j)")
				earlier, later := b.TermAs[A]("«power»(y, i)"), b.TermAs[A]("«power»(y, k)")
				b.Show(
					"yⁱ ≤ yᵏ, the powers of y increasing",
					By(
						order,
						xIn,
						yIn,
						cIn,
						unitBelow,
						premises[0],
						premises[1],
						PowerIn.At(S, x, j),
						PowerIn.At(S, y, i),
						PowerIn.At(S, y, k),
						At(comm_monoid.OpIn.Read(laws.multiplication), c, b.TermAs[A]("«power»(x, j)")),
						At(ctx.AtTypeVars(increasing, TypeBinder.BindA[A]()), S, y, i, k),
						laws.operations.At(scaled, earlier, later)))
			}))
		p, bound := a.UnpackAs[Nat](
			GroupPremises(
				pointwise,
				monotone,
				nat_order.CommonBoundBelow.At(
					a.TermAs[Fun2[Nat, Nat, Bool]]("λj k:num. c * «power»(x, j) ≤ «power»(y, k)"),
					a.TermAs[Nat]("d + 1"))),
			"p")
		a.Show(
			"one power of y lies above every c·xʲ with j ≤ d",
			By(
				order,
				xIn,
				yIn,
				cIn,
				unitBelow,
				blocks,
				bound,
				At(ctx.AtTypeVars(fixedRemainders, TypeBinder.BindA[A]()), S, x, y, c, d, p)))
	})
}

// absorbBinaryGrowth — when y^h lies above two copies of the unit, k copies
// of the unit lie below y^(h·k): one more block of y at least doubles what
// lies below, and doubling a power above the unit passes one more copy.
func absorbBinaryGrowth(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀S:strassen_order_on(A). ∀y:A. ∀h k:num.",
		Hypotheses: []string{"y ∈ S.carrier", "S.one ≤ y", "«copies»(2) ≤ «power»(y, h)"},
		Conclusion: "«copies»(k) ≤ «power»(y, h * k)",
	}, func(a *Argument, order Fact, y *Expr[A], h *Expr[Nat], yIn, unitBelow, binaryBelow Fact) {
		S := a.TermAs[StrassenOps[A]]("S")
		one := a.TermAs[A]("S.one")
		zero := a.TermAs[A]("S.zero")
		laws := readStrassenOrder(a, order)
		two := a.TermAs[A]("«copies»(2)")
		block := a.TermAs[A]("«power»(y, h)")
		unitIn := a.Have(
			"the unit and zero lie in the carrier",
			"S.one ∈ S.carrier ∧ S.zero ∈ S.carrier",
			By(comm_monoid.IdentityIn.Read(laws.multiplication), comm_monoid.IdentityIn.Read(laws.addition)))
		twoIsSum := a.Have(
			"two copies are the unit plus the unit",
			"«copies»(2) = S.one + S.one",
			By(unitIn, At(comm_monoid.PowTwoOn.Read(laws.addition), one)))
		a.Induct(a.Binder("k"))
		a.Base(
			"zero copies are zero, below the unit",
			Simp(Fwd(nat_arith.MulZero), Fwd(comm_monoid.MonoidPowDef)),
			By(
				Normalized,
				unitIn,
				laws.operations.At(zero, one, one),
				At(comm_monoid.LeftIdentityOn.Read(laws.addition), one)))
		a.Step(
			"one more block of y passes one more copy",
			func(b *Argument, previous Fact) {
				b.StepArgs("k")
				k := b.TermAs[Nat]("k")
				exponent := b.TermAs[Nat]("h * k")
				power := b.TermAs[A]("«power»(y, h * k)")
				copies := b.TermAs[A]("«copies»(k)")
				increased := b.TermAs[A]("«power»(y, h * k) + S.one")
				doubled := b.TermAs[A]("«power»(y, h * k) + «power»(y, h * k)")
				carrier := b.Have(
					"the powers, copies and sums involved lie in the carrier",
					"«power»(y, h * k) ∈ S.carrier ∧ "+
						"«power»(y, h * suc(k)) ∈ S.carrier ∧ "+
						"«copies»(k) ∈ S.carrier ∧ "+
						"«copies»(suc(k)) ∈ S.carrier ∧ "+
						"«power»(y, h * k) + S.one ∈ S.carrier ∧ "+
						"«power»(y, h * k) + «power»(y, h * k) ∈ S.carrier ∧ "+
						"«copies»(2) ∈ S.carrier ∧ "+
						"«power»(y, h) ∈ S.carrier",
					By(
						order,
						yIn,
						unitIn,
						PowerIn.At(S, y, exponent),
						PowerIn.At(S, y, b.TermAs[Nat]("h * suc(k)")),
						PowerIn.At(S, y, h),
						CopiesIn.At(S, k),
						CopiesIn.At(S, b.TermAs[Nat]("suc(k)")),
						CopiesIn.At(S, b.TermAs[Nat]("2")),
						At(comm_monoid.OpIn.Read(laws.addition), power, one),
						At(comm_monoid.OpIn.Read(laws.addition), power, power)))
				successor := b.Have(
					"k + 1 copies are k copies plus the unit",
					"«copies»(suc(k)) = «copies»(k) + S.one",
					Simp(Fwd(comm_monoid.MonoidPowDef)),
					By(carrier, unitIn, At(comm_monoid.CommOn.Read(laws.addition), one, copies)))
				belowIncreased := b.Have(
					"so they lie below y^(h·k) plus the unit",
					"«copies»(suc(k)) ≤ «power»(y, h * k) + S.one",
					By(successor, carrier, unitIn, previous, laws.operations.At(copies, power, one)))
				increasedBelowDoubled := b.Have(
					"which lies below twice y^(h·k), y^(h·k) lying above the unit",
					"«power»(y, h * k) + S.one ≤ «power»(y, h * k) + «power»(y, h * k)",
					By(
						order,
						yIn,
						unitBelow,
						carrier,
						unitIn,
						UnitBelowPower.At(S, y, exponent),
						laws.operations.At(one, power, power),
						At(comm_monoid.CommOn.Read(laws.addition), one, power)))
				doubledBelowNext := b.Have(
					"twice y^(h·k) is two copies times it, below y^h times it",
					"«power»(y, h * k) + «power»(y, h * k) ≤ «power»(y, h * suc(k))",
					By(
						yIn,
						carrier,
						unitIn,
						twoIsSum,
						binaryBelow,
						laws.operations.At(two, block, power),
						laws.operations.At(power, one, one),
						At(comm_monoid.CommOn.Read(laws.multiplication), two, power),
						At(comm_monoid.RightIdentityOn.Read(laws.multiplication), power),
						At(comm_monoid.PowAddOn.Read(laws.multiplication), y, h, exponent),
						At(nat_arith.MulSuc, h, k)))
				b.Show(
					"chain the three comparisons",
					By(
						carrier,
						belowIncreased,
						increasedBelowDoubled,
						doubledBelowNext,
						laws.operations.At(b.TermAs[A]("«copies»(suc(k))"), increased, doubled),
						laws.operations.At(
							b.TermAs[A]("«copies»(suc(k))"), doubled, b.TermAs[A]("«power»(y, h * suc(k))"))))
			})
	})
}

// absorbPowersDominate — when y^h lies above two copies of the unit, the
// powers of y dominate the carrier: an element lies below k copies of the
// unit, and those below y^(h·k).
func absorbPowersDominate(ctx *Script, growth *GoalStackNode) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders:    "∀S:strassen_order_on(A). ∀y:A. ∀h:num. ∀v:A.",
		Hypotheses: []string{"y ∈ S.carrier", "S.one ≤ y", "«copies»(2) ≤ «power»(y, h)", "v ∈ S.carrier"},
		Conclusion: "∃p:num. v ≤ «power»(y, p)",
	}, func(
		a *Argument,
		order Fact,
		y *Expr[A],
		h *Expr[Nat],
		v *Expr[A],
		yIn, unitBelow, binaryBelow, vIn Fact,
	) {
		S := a.TermAs[StrassenOps[A]]("S")
		laws := readStrassenOrder(a, order)
		k, bounded := a.ObtainAs[Nat](
			"v lies below some number of copies of the unit",
			"∃k:num. v ≤ «copies»(k)",
			By(vIn, laws.elements.At(v)))
		exponent := a.TermAs[Nat]("h * k")
		a.Take(exponent)
		a.Show(
			"v lies below k copies of the unit, which lie below y^(h·k)",
			By(
				order,
				yIn,
				vIn,
				unitBelow,
				binaryBelow,
				bounded,
				CopiesIn.At(S, k),
				PowerIn.At(S, y, exponent),
				At(ctx.AtTypeVars(growth, TypeBinder.BindA[A]()), S, y, h, k),
				laws.operations.At(v, a.TermAs[A]("«copies»(k)"), a.TermAs[A]("«power»(y, h * k)"))))
	})
}
