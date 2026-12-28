// order_calculus.go — the calculus of a Strassen preorder: which elements
// lie in the carrier, how the order meets sums, products and powers, how
// copies of the unit add and act, and the two ways an ordinary comparison
// lifts to the asymptotic order subexp_copies.

package strassen_preorder

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/registry"
)

// CopiesIn — every number of copies of the unit lies in the carrier: the unit
// does, and the additive monoid is closed under its powers.
var CopiesIn = copiesInThm{family.Add(registry.ProofEntry{
	Name: "CopiesIn",
	Key:  "prop_e46d26dad17c37b5",
	Build: StrassenOrderOn.Law("∀k:num. monoid_pow(S.add, S.zero, S.one, k) ∈ S.carrier", func(
		arg *Argument,
		S *Expr[StrassenOps[A]],
		order Fact,
		k *Expr[Nat],
	) {
		one := arg.TermAs[A]("S.one")
		laws := readStrassenOrder(arg, order)
		arg.Show(
			"the additive powers of the unit stay in the carrier",
			By(
				comm_monoid.IdentityIn.Read(laws.multiplication),
				At(comm_monoid.PowIn.Read(laws.addition), one, k)))
	}),
})}

// PowerIn — every power of an element of the carrier lies in the carrier, the
// multiplicative monoid being closed under its powers.
var PowerIn = powerInThm{family.Add(registry.ProofEntry{
	Name: "PowerIn",
	Key:  "prop_e8a05b56900bf8aa",
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀x:A. ∀n:num.",
		Hypotheses: []string{"x ∈ S.carrier"},
		Conclusion: "monoid_pow(S.mul, S.one, x, n) ∈ S.carrier",
	}, func(arg *Argument, S *Expr[StrassenOps[A]], order Fact, x *Expr[A], n *Expr[Nat], xIn Fact) {
		laws := readStrassenOrder(arg, order)
		arg.Show(
			"the multiplicative powers of x stay in the carrier",
			By(xIn, At(comm_monoid.PowIn.Read(laws.multiplication), x, n)))
	}),
})}

// ScaledIn — k copies of an element of the carrier, the product of k copies of
// the unit with it, lie in the carrier.
var ScaledIn = scaledInThm{family.Add(registry.ProofEntry{
	Name: "ScaledIn",
	Key:  "prop_c0b0b915dd94fde9",
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀x:A. ∀k:num.",
		Hypotheses: []string{"x ∈ S.carrier"},
		Conclusion: "monoid_pow(S.add, S.zero, S.one, k) * x ∈ S.carrier",
	}, func(arg *Argument, S *Expr[StrassenOps[A]], order Fact, x *Expr[A], k *Expr[Nat], xIn Fact) {
		laws := readStrassenOrder(arg, order)
		copies := arg.TermAs[A]("monoid_pow(S.add, S.zero, S.one, k)")
		copiesIn := arg.Have(
			"the copies of the unit lie in the carrier",
			"monoid_pow(S.add, S.zero, S.one, k) ∈ S.carrier",
			By(order, CopiesIn.At(S, k)))
		arg.Show(
			"the carrier is closed under multiplication",
			By(copiesIn, xIn, At(comm_monoid.OpIn.Read(laws.multiplication), copies, x)))
	}),
})}

// OrderRefl — a Strassen preorder is reflexive on its carrier.
var OrderRefl = orderReflThm{family.Add(registry.ProofEntry{
	Name:       "OrderRefl",
	Key:        "prop_79f2b615e3f37046",
	Structural: true,
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀x:A.",
		Hypotheses: []string{"x ∈ S.carrier"},
		Conclusion: "x ≤ x",
	}, func(arg *Argument, S *Expr[StrassenOps[A]], order Fact, x *Expr[A], xIn Fact) {
		laws := readStrassenOrder(arg, order)
		arg.Show(
			"the element laws give reflexivity at x",
			By(xIn, At(laws.elements, x)))
	}),
})}

// OrderTrans — a Strassen preorder is transitive on its carrier.
var OrderTrans = orderTransThm{family.Add(registry.ProofEntry{
	Name:       "OrderTrans",
	Key:        "prop_65ade235ef6df538",
	Structural: true,
	Build: StrassenOrderOn.Law(Statement{
		Binders: "∀x y t:A.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"t ∈ S.carrier",
			"x ≤ y",
			"y ≤ t",
		},
		Conclusion: "x ≤ t",
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]],
		order Fact,
		x, y, t *Expr[A],
		xIn, yIn, tIn, xy, yt Fact,
	) {
		laws := readStrassenOrder(arg, order)
		arg.Show(
			"chain the comparisons through y",
			By(xIn, yIn, tIn, xy, yt, At(laws.operations, x, y, t)))
	}),
})}

// PowerMonotone — powers are monotone in a Strassen preorder: x ≤ y gives
// xⁿ ≤ yⁿ, by induction on n, replacing one factor at a time.
var PowerMonotone = powerMonotoneThm{family.Add(registry.ProofEntry{
	Name:       "PowerMonotone",
	Key:        "prop_a78a40b195df0564",
	Structural: true,
	Build: StrassenOrderOn.Law(Statement{
		Binders: "∀x y:A. ∀n:num.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"x ≤ y",
		},
		Conclusion: "«power»(x, n) ≤ «power»(y, n)",
		Abbrev:     Abbrev{{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"}},
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]],
		order Fact,
		x, y *Expr[A],
		n *Expr[Nat],
		xIn, yIn, compared Fact,
	) {
		laws := readStrassenOrder(arg, order)
		arg.Induct(n)
		arg.Base(
			"the zeroth powers are both the unit",
			Simp(Fwd(comm_monoid.MonoidPowDef)),
			ByStructure(order, comm_monoid.IdentityIn.Read(laws.multiplication)))
		arg.Step(
			"replace one factor and then compare the remaining power",
			func(step *Argument, previous Fact) {
				step.StepArgs("j")
				j := step.TermAs[Nat]("j")
				xPower := step.TermAs[A]("«power»(x, j)")
				yPower := step.TermAs[A]("«power»(y, j)")
				xPowerIn := step.Have(
					"the power of x lies in the carrier",
					"«power»(x, j) ∈ S.carrier",
					By(order, xIn, PowerIn.At(S, x, j)))
				yPowerIn := step.Have(
					"the power of y lies in the carrier",
					"«power»(y, j) ∈ S.carrier",
					By(order, yIn, PowerIn.At(S, y, j)))
				replaceFactor := step.Have(
					"compare the first factors at the power of x",
					"x * «power»(x, j) ≤ y * «power»(x, j)",
					By(xIn, yIn, xPowerIn, compared, At(laws.operations, x, y, xPower)))
				replacePower := step.Have(
					"compare the remaining powers at the factor y",
					"«power»(x, j) * y ≤ «power»(y, j) * y",
					By(xPowerIn, yPowerIn, yIn, previous, At(laws.operations, xPower, yPower, y)))
				sourceCommutes := step.Have(
					"y commutes with the power of x",
					"«power»(x, j) * y = y * «power»(x, j)",
					By(xPowerIn, yIn, At(comm_monoid.CommOn.Read(laws.multiplication), xPower, y)))
				targetCommutes := step.Have(
					"y commutes with its own power",
					"«power»(y, j) * y = y * «power»(y, j)",
					By(yPowerIn, yIn, At(comm_monoid.CommOn.Read(laws.multiplication), yPower, y)))
				commonFactor := step.Have(
					"keep the common factor y on the left",
					"y * «power»(x, j) ≤ y * «power»(y, j)",
					By(replacePower, sourceCommutes, targetCommutes))
				step.Show(
					"chain the two comparisons of the successor powers",
					Simp(Fwd(comm_monoid.MonoidPowDef)),
					ByStructure(
						order,
						xIn,
						yIn,
						xPowerIn,
						yPowerIn,
						replaceFactor,
						commonFactor,
						At(comm_monoid.OpIn.Read(laws.multiplication), x, xPower),
						At(comm_monoid.OpIn.Read(laws.multiplication), y, xPower),
						At(comm_monoid.OpIn.Read(laws.multiplication), y, yPower)))
			})
	}),
})}

// UnitBelowPower — the powers of an element above the unit stay above the
// unit: the n-th power of the unit is the unit, and powers are monotone.
var UnitBelowPower = unitBelowPowerThm{family.Add(registry.ProofEntry{
	Name: "UnitBelowPower",
	Key:  "prop_138a51726f881fe6",
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀y:A. ∀n:num.",
		Hypotheses: []string{"y ∈ S.carrier", "S.one ≤ y"},
		Conclusion: "S.one ≤ monoid_pow(S.mul, S.one, y, n)",
	}, func(
		a *Argument,
		S *Expr[StrassenOps[A]],
		order Fact,
		y *Expr[A],
		n *Expr[Nat],
		yIn, unitBelow Fact,
	) {
		one := a.TermAs[A]("S.one")
		laws := readStrassenOrder(a, order)
		a.Show(
			"the n-th power of the unit is the unit, below the n-th power of y",
			By(
				order,
				yIn,
				unitBelow,
				comm_monoid.IdentityIn.Read(laws.multiplication),
				At(comm_monoid.IdentityPowOn.Read(laws.multiplication), n),
				PowerMonotone.At(S, one, y, n)))
	}),
})}

// AsymptoticExtendsOrder — the asymptotic order extends the preorder: x ≤ y
// gives xⁿ ≤ yⁿ for every n, so one copy suffices at every exponent.
var AsymptoticExtendsOrder = asymptoticExtendsOrderThm{family.Add(registry.ProofEntry{
	Name: "AsymptoticExtendsOrder",
	Key:  "prop_b44b36d629148f05",
	Build: StrassenOrderOn.Law(Statement{
		Binders: "∀x y:A.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"x ≤ y",
		},
		Conclusion: "subexp_copies(S, x, y)",
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]],
		order Fact,
		x, y *Expr[A],
		xIn, yIn, compared Fact,
	) {
		one := arg.TermAs[A]("S.one")
		laws := readStrassenOrder(arg, order)
		arg.Do(Unfold(SubexpCopiesDef))
		arg.FixAs[Real]("e")
		positive := arg.Assume()
		arg.Take(arg.TermAs[Nat]("0"))
		n := arg.FixAs[Nat]("n")
		arg.Assume()
		arg.Take(arg.TermAs[Nat]("1"))
		arg.Show(
			"one copy suffices at every exponent",
			SplitConj(
				Case(
					"one is positive and its logarithm is zero",
					ByArith(positive, real_exp_log.LogOne)),
				Case(
					"the powers compare, and one copy of the unit is the unit",
					Derive(func(d *Argument) {
						powerComparison := d.Have(
							"the n-th powers compare",
							"monoid_pow(S.mul, S.one, x, n) ≤ monoid_pow(S.mul, S.one, y, n)",
							ByStructure(order, xIn, yIn, compared))
						oneCopy := d.Have(
							"one copy of the unit is the unit",
							"monoid_pow(S.add, S.zero, S.one, 1) = S.one",
							By(
								comm_monoid.IdentityIn.Read(laws.multiplication),
								At(comm_monoid.PowOneOn.Read(laws.addition), one)))
						removeUnit := d.Have(
							"the unit times the power of y is that power",
							"S.one * monoid_pow(S.mul, S.one, y, n) = monoid_pow(S.mul, S.one, y, n)",
							By(
								yIn,
								At(
									comm_monoid.LeftIdentityOn.Read(laws.multiplication),
									d.TermAs[A]("monoid_pow(S.mul, S.one, y, n)")),
								At(comm_monoid.PowIn.Read(laws.multiplication), y, n)))
						d.Show(
							"one copy suffices for an ordinary comparison",
							By(powerComparison, oneCopy, removeUnit))
					})),
			))
	}),
})}

// MulCopies — multiplying an element by k copies of the unit is the k-fold sum
// of the element: distributivity, by induction on k.
var MulCopies = mulCopiesThm{family.Add(registry.ProofEntry{
	Name: "MulCopies",
	Key:  "prop_fddd8787fd49d2e5",
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀x:A. ∀k:num.",
		Hypotheses: []string{"x ∈ S.carrier"},
		Conclusion: "x * monoid_pow(S.add, S.zero, S.one, k) = monoid_pow(S.add, S.zero, x, k)",
	}, func(arg *Argument, S *Expr[StrassenOps[A]], order Fact, x *Expr[A], k *Expr[Nat], xIn Fact) {
		one := arg.TermAs[A]("S.one")
		laws := readStrassenOrder(arg, order)
		arg.Induct(k)
		arg.Base(
			"zero copies multiply to zero",
			Simp(Fwd(comm_monoid.MonoidPowDef)),
			By(xIn, At(laws.elements, x)))
		arg.Step(
			"distribute multiplication over one more copy of the unit",
			func(step *Argument, previous Fact) {
				step.StepArgs("j")
				j := step.TermAs[Nat]("j")
				step.Do(Simp(Fwd(comm_monoid.MonoidPowDef)))
				copiesIn := step.Have(
					"the copies of the unit lie in the carrier",
					"monoid_pow(S.add, S.zero, S.one, j) ∈ S.carrier",
					By(order, CopiesIn.At(S, j)))
				distribute := step.Have(
					"x distributes over the added copy",
					"x * (S.one + monoid_pow(S.add, S.zero, S.one, j)) = "+
						"x * S.one + x * monoid_pow(S.add, S.zero, S.one, j)",
					By(
						comm_monoid.IdentityIn.Read(laws.multiplication),
						xIn,
						copiesIn,
						At(laws.operations, x, one, step.TermAs[A]("monoid_pow(S.add, S.zero, S.one, j)"))))
				unit := step.Have(
					"x times the unit is x",
					"x * S.one = x",
					By(xIn, At(comm_monoid.RightIdentityOn.Read(laws.multiplication), x)))
				step.Show(
					"the added copy contributes one more x",
					By(distribute, unit, previous))
			})
	}),
})}

// AddComparisons — comparisons add: x ≤ y and s ≤ t give x + s ≤ y + t,
// through the intermediate sum y + s.
var AddComparisons = addComparisonsThm{family.Add(registry.ProofEntry{
	Name: "AddComparisons",
	Key:  "prop_d61f25cf5a7408ed",
	Build: StrassenOrderOn.Law(Statement{
		Binders: "∀x y s t:A.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"s ∈ S.carrier",
			"t ∈ S.carrier",
			"x ≤ y",
			"s ≤ t",
		},
		Conclusion: "x + s ≤ y + t",
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]],
		order Fact,
		x, y, s, t *Expr[A],
		xIn, yIn, sIn, tIn, xy, st Fact,
	) {
		laws := readStrassenOrder(arg, order)
		first := arg.Have(
			"add s to both sides of x ≤ y",
			"x + s ≤ y + s",
			By(xIn, yIn, sIn, xy, At(laws.operations, x, y, s)))
		secondSwapped := arg.Have(
			"add y to both sides of s ≤ t",
			"s + y ≤ t + y",
			By(sIn, tIn, yIn, st, At(laws.operations, s, t, y)))
		swapS := arg.Have(
			"addition commutes at s and y",
			"s + y = y + s",
			By(sIn, yIn, At(comm_monoid.CommOn.Read(laws.addition), s, y)))
		swapT := arg.Have(
			"addition commutes at t and y",
			"t + y = y + t",
			By(tIn, yIn, At(comm_monoid.CommOn.Read(laws.addition), t, y)))
		second := arg.Have(
			"y plus s is below y plus t",
			"y + s ≤ y + t",
			By(secondSwapped, swapS, swapT))
		arg.Show(
			"chain the two comparisons through y plus s",
			By(
				xIn,
				yIn,
				sIn,
				tIn,
				first,
				second,
				At(laws.operations, arg.TermAs[A]("x + s"), arg.TermAs[A]("y + s"), arg.TermAs[A]("y + t")),
				At(comm_monoid.OpIn.Read(laws.addition), x, s),
				At(comm_monoid.OpIn.Read(laws.addition), y, s),
				At(comm_monoid.OpIn.Read(laws.addition), y, t)))
	}),
})}

// CopiesAdd — copies add: i copies of x plus j copies of x are i + j copies of
// x, each side read as a sum of x by MulCopies.
var CopiesAdd = copiesAddThm{family.Add(registry.ProofEntry{
	Name: "CopiesAdd",
	Key:  "prop_fc71b56d7255bfa2",
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀x:A. ∀i j:num.",
		Hypotheses: []string{"x ∈ S.carrier"},
		Conclusion: "«copies»(i) * x + «copies»(j) * x = «copies»(i + j) * x",
		Abbrev:     Abbrev{{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"}},
	}, func(arg *Argument, S *Expr[StrassenOps[A]], order Fact, x *Expr[A], i, j *Expr[Nat], xIn Fact) {
		laws := readStrassenOrder(arg, order)
		ij := arg.TermAs[Nat]("i + j")
		iSum := arg.Have(
			"i copies of x are the i-fold sum of x",
			"«copies»(i) * x = monoid_pow(S.add, S.zero, x, i)",
			By(
				order,
				xIn,
				CopiesIn.At(S, i),
				MulCopies.At(S, x, i),
				At(comm_monoid.CommOn.Read(laws.multiplication), arg.TermAs[A]("«copies»(i)"), x)))
		jSum := arg.Have(
			"j copies of x are the j-fold sum of x",
			"«copies»(j) * x = monoid_pow(S.add, S.zero, x, j)",
			By(
				order,
				xIn,
				CopiesIn.At(S, j),
				MulCopies.At(S, x, j),
				At(comm_monoid.CommOn.Read(laws.multiplication), arg.TermAs[A]("«copies»(j)"), x)))
		ijSum := arg.Have(
			"i + j copies of x are the (i + j)-fold sum of x",
			"«copies»(i + j) * x = monoid_pow(S.add, S.zero, x, i + j)",
			By(
				order,
				xIn,
				CopiesIn.At(S, ij),
				MulCopies.At(S, x, ij),
				At(comm_monoid.CommOn.Read(laws.multiplication), arg.TermAs[A]("«copies»(i + j)"), x)))
		arg.Show(
			"the powers of x in the additive monoid add their exponents",
			By(xIn, iSum, jSum, ijSum, At(comm_monoid.PowAddOn.Read(laws.addition), x, i, j)))
	}),
})}

// AsymptoticOfLinearCopies — a comparison with linearly many copies is
// asymptotic: when xⁿ ≤ (n + 1)·yⁿ for every n, the copy count n + 1 has
// logarithm below any positive rate times n from some n on.
var AsymptoticOfLinearCopies = asymptoticOfLinearCopiesThm{family.Add(registry.ProofEntry{
	Name: "AsymptoticOfLinearCopies",
	Key:  "prop_32956d0e44657b7c",
	Build: family.Theorem(Statement{
		Binders: "∀S:strassen_ops(A). ∀x y:A.",
		Hypotheses: []string{
			"∀n:num. «power»(x, n) ≤ monoid_pow(S.add, S.zero, S.one, n + 1) * «power»(y, n)",
		},
		Conclusion: "subexp_copies(S, x, y)",
		Abbrev:     Abbrev{{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"}},
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]],
		x, y *Expr[A],
		powers Fact,
	) {
		arg.Do(Unfold(SubexpCopiesDef))
		e := arg.FixAs[Real]("e")
		positive := arg.Assume()
		N, budget := arg.ObtainAs[Nat](
			"choose the index from which the logarithm of the copy count meets the rate",
			"∃N:num. ∀n:num. N ≤ n ⇒ log(&(n + 1)) ≤ e * &n",
			By(positive, At(real_rpow.LogSuccEventuallyBelow, e)))
		arg.Take(N)
		n := arg.FixAs[Nat]("n")
		late := arg.Assume()
		arg.Take(arg.TermAs[Nat]("n + 1"))
		arg.Show(
			"take one more copy than the exponent",
			SplitConj(
				Case(
					"n plus one is positive and its logarithm meets the rate",
					ByArith(late, At(budget, n))),
				Case(
					"the comparison with n plus one copies",
					By(At(powers, n)))))
	}),
})}

// TelescopeCopies — a one-step comparison telescopes over powers: if i copies of
// x are below i + 1 copies of y for every i, then i copies of xⁿ are below
// i + n copies of yⁿ, by induction on n, one factor x traded for y at a time.
var TelescopeCopies = telescopeCopiesThm{family.Add(registry.ProofEntry{
	Name: "TelescopeCopies",
	Key:  "prop_9bf247eb4a187585",
	Build: StrassenOrderOn.Law(Statement{
		Binders: "∀x y:A. ∀n i:num.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"∀j:num. «copies»(j) * x ≤ «copies»(j + 1) * y",
		},
		Conclusion: "«copies»(i) * «power»(x, n) ≤ «copies»(i + n) * «power»(y, n)",
		Abbrev: Abbrev{
			{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"},
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
		},
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]],
		order Fact,
		x, y *Expr[A],
		n *Expr[Nat],
		xIn, yIn, oneStep Fact,
	) {
		one := arg.TermAs[A]("S.one")
		laws := readStrassenOrder(arg, order)
		arg.Induct(n)
		arg.Base(
			"at exponent zero both sides are i copies of the unit",
			func(base *Argument) {
				i := base.FixAs[Nat]("i")
				base.Do(Simp(Fwd(comm_monoid.MonoidPowDef), Fwd(nat_arith.AddZero)))
				scaledUnitIn := base.Have(
					"i copies of the unit lie in the carrier",
					"«copies»(i) * S.one ∈ S.carrier",
					By(order, comm_monoid.IdentityIn.Read(laws.multiplication), ScaledIn.At(S, one, i)))
				base.Show(
					"the order is reflexive",
					By(scaledUnitIn, At(laws.elements, base.TermAs[A]("«copies»(i) * S.one"))))
			})
		arg.Step(
			"trade one factor x for a factor y at the cost of one more copy",
			func(step *Argument, previous Fact) {
				step.StepArgs("n")
				n := step.TermAs[Nat]("n")
				i := step.FixAs[Nat]("i")
				xPowerIn := step.Have(
					"the power of x lies in the carrier",
					"«power»(x, n) ∈ S.carrier",
					By(order, xIn, PowerIn.At(S, x, n)))
				yPowerIn := step.Have(
					"the power of y lies in the carrier",
					"«power»(y, n) ∈ S.carrier",
					By(order, yIn, PowerIn.At(S, y, n)))
				copiesIn := step.Have(
					"i copies and i + 1 copies of the unit lie in the carrier",
					"«copies»(i) ∈ S.carrier ∧ "+
						"«copies»(i + 1) ∈ S.carrier ∧ "+
						"«copies»(i + 1 + n) ∈ S.carrier ∧ "+
						"«copies»(i + suc(n)) ∈ S.carrier",
					By(
						order,
						CopiesIn.At(S, i),
						CopiesIn.At(S, step.TermAs[Nat]("i + 1")),
						CopiesIn.At(S, step.TermAs[Nat]("i + 1 + n")),
						CopiesIn.At(S, step.TermAs[Nat]("i + suc(n)"))))
				scaledIn := step.Have(
					"the scaled elements of the step lie in the carrier",
					"«copies»(i) * x ∈ S.carrier ∧ "+
						"«copies»(i + 1) * y ∈ S.carrier ∧ "+
						"«copies»(i + 1) * «power»(x, n) ∈ S.carrier ∧ "+
						"«copies»(i + 1 + n) * «power»(y, n) ∈ S.carrier",
					By(
						order,
						xIn,
						yIn,
						xPowerIn,
						yPowerIn,
						ScaledIn.At(S, x, i),
						ScaledIn.At(S, y, step.TermAs[Nat]("i + 1")),
						ScaledIn.At(S, step.TermAs[A]("«power»(x, n)"), step.TermAs[Nat]("i + 1")),
						ScaledIn.At(S, step.TermAs[A]("«power»(y, n)"), step.TermAs[Nat]("i + 1 + n"))))
				tradeX := step.Have(
					"multiply the one-step comparison at i by the power of x",
					"«copies»(i) * x * «power»(x, n) ≤ «copies»(i + 1) * y * «power»(x, n)",
					By(
						scaledIn,
						xPowerIn,
						At(oneStep, i),
						At(
							laws.operations,
							step.TermAs[A]("«copies»(i) * x"),
							step.TermAs[A]("«copies»(i + 1) * y"),
							step.TermAs[A]("«power»(x, n)"))))
				tradeRest := step.Have(
					"multiply the comparison at exponent n and i + 1 copies by y",
					"«copies»(i + 1) * «power»(x, n) * y ≤ «copies»(i + 1 + n) * «power»(y, n) * y",
					By(
						scaledIn,
						yIn,
						At(previous, step.TermAs[Nat]("i + 1")),
						At(
							laws.operations,
							step.TermAs[A]("«copies»(i + 1) * «power»(x, n)"),
							step.TermAs[A]("«copies»(i + 1 + n) * «power»(y, n)"),
							y)))
				regroupSourceLeft := step.Have(
					"regroup i copies of x times the power of x",
					"«copies»(i) * x * «power»(x, n) = «copies»(i) * (x * «power»(x, n))",
					By(
						copiesIn,
						xIn,
						xPowerIn,
						At(
							comm_monoid.AssocOn.Read(laws.multiplication),
							step.TermAs[A]("«copies»(i)"),
							x,
							step.TermAs[A]("«power»(x, n)"))))
				regroupSourceRight := step.Have(
					"regroup i + 1 copies of y times the power of x",
					"«copies»(i + 1) * y * «power»(x, n) = «copies»(i + 1) * (y * «power»(x, n))",
					By(
						copiesIn,
						yIn,
						xPowerIn,
						At(
							comm_monoid.AssocOn.Read(laws.multiplication),
							step.TermAs[A]("«copies»(i + 1)"),
							y,
							step.TermAs[A]("«power»(x, n)"))))
				regroupTargetLeft := step.Have(
					"regroup i + 1 copies of the power of x times y",
					"«copies»(i + 1) * «power»(x, n) * y = «copies»(i + 1) * («power»(x, n) * y)",
					By(
						copiesIn,
						xPowerIn,
						yIn,
						At(
							comm_monoid.AssocOn.Read(laws.multiplication),
							step.TermAs[A]("«copies»(i + 1)"),
							step.TermAs[A]("«power»(x, n)"),
							y)))
				regroupTargetRight := step.Have(
					"regroup i + 1 + n copies of the power of y times y",
					"«copies»(i + 1 + n) * «power»(y, n) * y = «copies»(i + 1 + n) * («power»(y, n) * y)",
					By(
						copiesIn,
						yPowerIn,
						yIn,
						At(
							comm_monoid.AssocOn.Read(laws.multiplication),
							step.TermAs[A]("«copies»(i + 1 + n)"),
							step.TermAs[A]("«power»(y, n)"),
							y)))
				swapX := step.Have(
					"y commutes with the power of x",
					"y * «power»(x, n) = «power»(x, n) * y",
					By(
						yIn,
						xPowerIn,
						At(comm_monoid.CommOn.Read(laws.multiplication), y, step.TermAs[A]("«power»(x, n)"))))
				swapY := step.Have(
					"y commutes with its own power",
					"«power»(y, n) * y = y * «power»(y, n)",
					By(
						yIn,
						yPowerIn,
						At(comm_monoid.CommOn.Read(laws.multiplication), step.TermAs[A]("«power»(y, n)"), y)))
				xSuccessor := step.Have(
					"the successor power of x",
					"«power»(x, suc(n)) = x * «power»(x, n)",
					Simp(Fwd(comm_monoid.MonoidPowDef)),
					Refl())
				ySuccessor := step.Have(
					"the successor power of y",
					"«power»(y, suc(n)) = y * «power»(y, n)",
					Simp(Fwd(comm_monoid.MonoidPowDef)),
					Refl())
				copyCount := step.Have(
					"the copy counts agree",
					"i + 1 + n = i + suc(n)",
					ByArith())
				firstHalf := step.Have(
					"the source side, regrouped",
					"«copies»(i) * «power»(x, suc(n)) ≤ «copies»(i + 1) * («power»(x, n) * y)",
					By(regroupSourceLeft, regroupSourceRight, swapX, xSuccessor, tradeX))
				secondHalf := step.Have(
					"the target side, regrouped",
					"«copies»(i + 1) * («power»(x, n) * y) ≤ «copies»(i + suc(n)) * «power»(y, suc(n))",
					By(regroupTargetLeft, regroupTargetRight, swapY, ySuccessor, copyCount, tradeRest))
				ends := step.Have(
					"the three terms of the chain lie in the carrier",
					"«copies»(i) * «power»(x, suc(n)) ∈ S.carrier ∧ "+
						"«copies»(i + 1) * («power»(x, n) * y) ∈ S.carrier ∧ "+
						"«copies»(i + suc(n)) * «power»(y, suc(n)) ∈ S.carrier",
					By(
						order,
						xIn,
						yIn,
						xPowerIn,
						At(comm_monoid.OpIn.Read(laws.multiplication), step.TermAs[A]("«power»(x, n)"), y),
						ScaledIn.At(S, step.TermAs[A]("«power»(x, suc(n))"), i),
						ScaledIn.At(S, step.TermAs[A]("«power»(x, n) * y"), step.TermAs[Nat]("i + 1")),
						ScaledIn.At(S, step.TermAs[A]("«power»(y, suc(n))"), step.TermAs[Nat]("i + suc(n)")),
						PowerIn.At(S, x, step.TermAs[Nat]("suc(n)")),
						PowerIn.At(S, y, step.TermAs[Nat]("suc(n)"))))
				step.Show(
					"chain the two halves",
					By(
						firstHalf,
						secondHalf,
						ends,
						At(
							laws.operations,
							step.TermAs[A]("«copies»(i) * «power»(x, suc(n))"),
							step.TermAs[A]("«copies»(i + 1) * («power»(x, n) * y)"),
							step.TermAs[A]("«copies»(i + suc(n)) * «power»(y, suc(n))"))))
			})
	}),
})}

// CopiesMul — copies multiply: k copies of the unit times l copies of the unit
// are k·l copies, the product being the l-fold sum of k copies.
var CopiesMul = copiesMulThm{family.Add(registry.ProofEntry{
	Name: "CopiesMul",
	Key:  "prop_b1933035683f1188",
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀k l:num.",
		Conclusion: "«copies»(k) * «copies»(l) = «copies»(k * l)",
		Abbrev:     Abbrev{{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"}},
	}, func(arg *Argument, S *Expr[StrassenOps[A]], order Fact, k, l *Expr[Nat]) {
		one := arg.TermAs[A]("S.one")
		laws := readStrassenOrder(arg, order)
		copies := arg.TermAs[A]("«copies»(k)")
		asSum := arg.Have(
			"k copies times l copies are the l-fold sum of k copies",
			"«copies»(k) * «copies»(l) = monoid_pow(S.add, S.zero, «copies»(k), l)",
			By(order, CopiesIn.At(S, k), MulCopies.At(S, copies, l)))
		arg.Show(
			"an additive power of an additive power multiplies the exponents",
			By(
				comm_monoid.IdentityIn.Read(laws.multiplication),
				asSum,
				At(comm_monoid.PowPowOn.Read(laws.addition), one, k, l)))
	}),
})}

// CopiesPow — the n-th power of k copies of the unit is kⁿ copies, by
// induction on n with CopiesMul.
var CopiesPow = copiesPowThm{family.Add(registry.ProofEntry{
	Name: "CopiesPow",
	Key:  "prop_5c4bf35dbe27ad79",
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀k n:num.",
		Conclusion: "monoid_pow(S.mul, S.one, «copies»(k), n) = «copies»(k ^ n)",
		Abbrev:     Abbrev{{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"}},
	}, func(arg *Argument, S *Expr[StrassenOps[A]], order Fact, k, n *Expr[Nat]) {
		one := arg.TermAs[A]("S.one")
		laws := readStrassenOrder(arg, order)
		arg.Induct(n)
		arg.Base(
			"the zeroth power is the unit, one copy of itself",
			Simp(Fwd(comm_monoid.MonoidPowDef), Fwd(nat_arith.NatPow)),
			By(
				comm_monoid.IdentityIn.Read(laws.multiplication),
				At(comm_monoid.PowOneOn.Read(laws.addition), one)))
		arg.Step(
			"one more factor of k copies multiplies the copy count by k",
			func(step *Argument, previous Fact) {
				step.StepArgs("j")
				step.Do(Simp(Fwd(comm_monoid.MonoidPowDef), Fwd(nat_arith.NatPow)))
				step.Show(
					"k copies times kʲ copies are k·kʲ copies",
					By(previous, order, CopiesMul.At(S, k, step.TermAs[Nat]("k ^ j"))))
			})
	}),
})}

// MulComparisons — comparisons multiply: x ≤ y and s ≤ t give x·s ≤ y·t,
// through the intermediate product y·s.
var MulComparisons = mulComparisonsThm{family.Add(registry.ProofEntry{
	Name: "MulComparisons",
	Key:  "prop_2936b4f6273ec8b6",
	Build: StrassenOrderOn.Law(Statement{
		Binders: "∀x y s t:A.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"s ∈ S.carrier",
			"t ∈ S.carrier",
			"x ≤ y",
			"s ≤ t",
		},
		Conclusion: "x * s ≤ y * t",
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]],
		order Fact,
		x, y, s, t *Expr[A],
		xIn, yIn, sIn, tIn, xy, st Fact,
	) {
		laws := readStrassenOrder(arg, order)
		first := arg.Have(
			"multiply both sides of x ≤ y by s",
			"x * s ≤ y * s",
			By(xIn, yIn, sIn, xy, At(laws.operations, x, y, s)))
		secondSwapped := arg.Have(
			"multiply both sides of s ≤ t by y",
			"s * y ≤ t * y",
			By(sIn, tIn, yIn, st, At(laws.operations, s, t, y)))
		swapS := arg.Have(
			"multiplication commutes at s and y",
			"s * y = y * s",
			By(sIn, yIn, At(comm_monoid.CommOn.Read(laws.multiplication), s, y)))
		swapT := arg.Have(
			"multiplication commutes at t and y",
			"t * y = y * t",
			By(tIn, yIn, At(comm_monoid.CommOn.Read(laws.multiplication), t, y)))
		second := arg.Have(
			"y times s is below y times t",
			"y * s ≤ y * t",
			By(secondSwapped, swapS, swapT))
		arg.Show(
			"chain the two comparisons through y times s",
			By(
				xIn,
				yIn,
				sIn,
				tIn,
				first,
				second,
				At(laws.operations, arg.TermAs[A]("x * s"), arg.TermAs[A]("y * s"), arg.TermAs[A]("y * t")),
				At(comm_monoid.OpIn.Read(laws.multiplication), x, s),
				At(comm_monoid.OpIn.Read(laws.multiplication), y, s),
				At(comm_monoid.OpIn.Read(laws.multiplication), y, t)))
	}),
})}

// ScaledMul — scaled elements multiply: k copies of x times l copies of y are
// k·l copies of x·y, by interchanging the factors and CopiesMul.
var ScaledMul = scaledMulThm{family.Add(registry.ProofEntry{
	Name: "ScaledMul",
	Key:  "prop_b8591530546b365e",
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀x y:A. ∀k l:num.",
		Hypotheses: []string{"x ∈ S.carrier", "y ∈ S.carrier"},
		Conclusion: "«copies»(k) * x * («copies»(l) * y) = «copies»(k * l) * (x * y)",
		Abbrev:     Abbrev{{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"}},
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]],
		order Fact,
		x, y *Expr[A],
		k, l *Expr[Nat],
		xIn, yIn Fact,
	) {
		laws := readStrassenOrder(arg, order)
		interchange := arg.Have(
			"interchange the middle factors",
			"«copies»(k) * x * («copies»(l) * y) = «copies»(k) * «copies»(l) * (x * y)",
			By(
				xIn,
				yIn,
				order,
				CopiesIn.At(S, k),
				CopiesIn.At(S, l),
				At(
					comm_monoid.InterchangeOn.Read(laws.multiplication),
					arg.TermAs[A]("«copies»(k)"),
					x,
					arg.TermAs[A]("«copies»(l)"),
					y)))
		arg.Show(
			"the copies multiply",
			By(interchange, order, CopiesMul.At(S, k, l)))
	}),
})}

// ScaledPow — the n-th power of k copies of x is kⁿ copies of xⁿ: a power of a
// product, with CopiesPow.
var ScaledPow = scaledPowThm{family.Add(registry.ProofEntry{
	Name: "ScaledPow",
	Key:  "prop_8ddf50080a8a18f5",
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀x:A. ∀k n:num.",
		Hypotheses: []string{"x ∈ S.carrier"},
		Conclusion: "«power»(«copies»(k) * x, n) = «copies»(k ^ n) * «power»(x, n)",
		Abbrev: Abbrev{
			{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"},
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
		},
	}, func(arg *Argument, S *Expr[StrassenOps[A]], order Fact, x *Expr[A], k, n *Expr[Nat], xIn Fact) {
		laws := readStrassenOrder(arg, order)
		productPower := arg.Have(
			"a power of a product is the product of the powers",
			"«power»(«copies»(k) * x, n) = «power»(«copies»(k), n) * «power»(x, n)",
			By(
				xIn,
				order,
				CopiesIn.At(S, k),
				At(comm_monoid.MulPowOn.Read(laws.multiplication), arg.TermAs[A]("«copies»(k)"), x, n)))
		arg.Show(
			"the power of the copies is kⁿ copies",
			By(productPower, order, CopiesPow.At(S, k, n)))
	}),
})}

// CopiesMonotone — more copies of an element are larger: k ≤ l gives
// k copies of x below l copies of x, the order being exact on the naturals.
var CopiesMonotone = copiesMonotoneThm{family.Add(registry.ProofEntry{
	Name: "CopiesMonotone",
	Key:  "prop_1ed41fe475addf7e",
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀x:A. ∀k l:num.",
		Hypotheses: []string{"x ∈ S.carrier", "k ≤ l"},
		Conclusion: "«copies»(k) * x ≤ «copies»(l) * x",
		Abbrev:     Abbrev{{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"}},
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]],
		order Fact,
		x *Expr[A],
		k, l *Expr[Nat],
		xIn, kl Fact,
	) {
		laws := readStrassenOrder(arg, order)
		naturals := arg.Have(
			"k copies of the unit are below l copies",
			"«copies»(k) ≤ «copies»(l)",
			By(kl, At(laws.naturals, k, l)))
		arg.Show(
			"multiply both sides by x",
			By(
				xIn,
				order,
				CopiesIn.At(S, k),
				CopiesIn.At(S, l),
				naturals,
				At(laws.operations, arg.TermAs[A]("«copies»(k)"), arg.TermAs[A]("«copies»(l)"), x)))
	}),
})}

// CopiesNonzero — a positive number of copies of the unit is not zero: zero
// copies are zero, and the order on the naturals tells the counts apart.
var CopiesNonzero = copiesNonzeroThm{family.Add(registry.ProofEntry{
	Name: "CopiesNonzero",
	Key:  "prop_80f7a259be169d47",
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀k:num.",
		Hypotheses: []string{"0 < k"},
		Conclusion: "monoid_pow(S.add, S.zero, S.one, k) ≠ S.zero",
	}, func(arg *Argument, S *Expr[StrassenOps[A]], order Fact, k *Expr[Nat], positive Fact) {
		laws := readStrassenOrder(arg, order)
		zeroCopies := arg.Have(
			"zero copies are zero",
			"monoid_pow(S.add, S.zero, S.one, 0) = S.zero",
			By(comm_monoid.MonoidPowDef))
		reflexive := arg.Have(
			"k copies are below themselves",
			"monoid_pow(S.add, S.zero, S.one, k) ≤ monoid_pow(S.add, S.zero, S.one, k)",
			By(
				order,
				CopiesIn.At(S, k),
				At(laws.elements, arg.TermAs[A]("monoid_pow(S.add, S.zero, S.one, k)"))))
		arg.Show(
			"k copies below zero copies would make k at most zero",
			ByArith(zeroCopies, reflexive, positive, At(laws.naturals, k, arg.TermAs[Nat]("0"))))
	}),
})}

// BelowZeroIsZero — only zero lies below zero: an element x ≠ 0 is above the
// unit, and the unit is not below zero.
var BelowZeroIsZero = belowZeroIsZeroThm{family.Add(registry.ProofEntry{
	Name: "BelowZeroIsZero",
	Key:  "prop_f0c4076b118d616b",
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀x:A.",
		Hypotheses: []string{"x ∈ S.carrier", "x ≤ S.zero"},
		Conclusion: "x = S.zero",
	}, func(arg *Argument, S *Expr[StrassenOps[A]], order Fact, x *Expr[A], xIn, belowZero Fact) {
		zero := arg.TermAs[A]("S.zero")
		one := arg.TermAs[A]("S.one")
		laws := readStrassenOrder(arg, order)
		zeroCopies := arg.Have(
			"zero copies are zero",
			"monoid_pow(S.add, S.zero, S.one, 0) = S.zero",
			By(comm_monoid.MonoidPowDef))
		oneCopy := arg.Have(
			"one copy is the unit",
			"monoid_pow(S.add, S.zero, S.one, 1) = S.one",
			By(
				comm_monoid.IdentityIn.Read(laws.multiplication),
				At(comm_monoid.PowOneOn.Read(laws.addition), one)))
		unitNotBelowZero := arg.Have(
			"the unit is not below zero",
			"¬(S.one ≤ S.zero)",
			ByArith(zeroCopies, oneCopy, At(laws.naturals, arg.TermAs[Nat]("1"), arg.TermAs[Nat]("0"))))
		arg.Show(
			"a nonzero x would put the unit below zero",
			By(
				comm_monoid.IdentityIn.Read(laws.addition),
				comm_monoid.IdentityIn.Read(laws.multiplication),
				unitNotBelowZero,
				belowZero,
				xIn,
				At(laws.elements, x),
				At(laws.operations, one, x, zero)))
	}),
})}

// ZeroPow — every positive power of zero is zero, zero absorbing a product.
var ZeroPow = zeroPowThm{family.Add(registry.ProofEntry{
	Name: "ZeroPow",
	Key:  "prop_9aeeaf3531f4a540",
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀n:num.",
		Hypotheses: []string{"0 < n"},
		Conclusion: "monoid_pow(S.mul, S.one, S.zero, n) = S.zero",
	}, func(arg *Argument, S *Expr[StrassenOps[A]], order Fact, n *Expr[Nat], positive Fact) {
		zero := arg.TermAs[A]("S.zero")
		laws := readStrassenOrder(arg, order)
		previous := arg.TermAs[Nat]("n - 1")
		successor := arg.Have(
			"n is a successor",
			"n = suc(n - 1)",
			ByArith(positive))
		zeroIn := arg.Have(
			"zero lies in the carrier",
			"S.zero ∈ S.carrier",
			By(comm_monoid.IdentityIn.Read(laws.addition)))
		powerIn := arg.Have(
			"the previous power of zero lies in the carrier",
			"monoid_pow(S.mul, S.one, S.zero, n - 1) ∈ S.carrier",
			By(order, zeroIn, PowerIn.At(S, zero, previous)))
		commute := arg.Have(
			"zero commutes with the previous power",
			"S.zero * monoid_pow(S.mul, S.one, S.zero, n - 1) = "+
				"monoid_pow(S.mul, S.one, S.zero, n - 1) * S.zero",
			By(
				zeroIn,
				powerIn,
				At(
					comm_monoid.CommOn.Read(laws.multiplication),
					zero,
					arg.TermAs[A]("monoid_pow(S.mul, S.one, S.zero, n - 1)"))))
		expand := arg.Have(
			"the successor power",
			"monoid_pow(S.mul, S.one, S.zero, suc(n - 1)) = S.zero * monoid_pow(S.mul, S.one, S.zero, n - 1)",
			Simp(Fwd(comm_monoid.MonoidPowDef)),
			Refl())
		arg.Show(
			"zero absorbs the product",
			By(
				powerIn,
				commute,
				successor,
				expand,
				At(laws.elements, arg.TermAs[A]("monoid_pow(S.mul, S.one, S.zero, n - 1)"))))
	}),
})}

// strassenLaws holds the five conjuncts of a Strassen preorder's definition.
type strassenLaws struct {
	addition       Fact
	multiplication Fact
	elements       Fact
	operations     Fact
	naturals       Fact
}

// readStrassenOrder opens strassen_order_on at its definition into its five
// conjuncts: the two monoids, the laws at one element, the laws at three
// elements, and the order on the natural numbers.
func readStrassenOrder(a *Argument, order Fact) strassenLaws {
	laws := a.Conjuncts(
		a.Unfolded(order, StrassenOrderOn),
		"the additive monoid",
		"the multiplicative monoid",
		"zero, reflexivity, and natural bounds",
		"distributivity, transitivity, and monotonicity",
		"the order on the natural numbers",
	)
	return strassenLaws{laws[0], laws[1], laws[2], laws[3], laws[4]}
}
