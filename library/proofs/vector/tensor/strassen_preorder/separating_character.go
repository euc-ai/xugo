// separating_character.go — a character separating x from y when x is not
// asymptotically below y: a multiple with a gap of one unit, the extension
// of the asymptotic order that reverses the gap, and a multiplicative
// state of the extension; and the character of every Strassen preorder that
// separates its unit from zero.

package strassen_preorder

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/registry"
)

// SeparatingMultiple — if x is not asymptotically below y, some number n of
// copies has n·x ≰ n·y + 1. Otherwise n·x ≤ n·y + 1 for every n. For y ≠ 0
// the unit is below y, so n·x ≤ (n + 1)·y, which telescopes to
// xᵏ ≤ (k + 1)·yᵏ: linearly many copies, an asymptotic comparison. For
// y = 0, either x = 0 compares directly, or 1 ≤ x and 2·x ≤ 1 give 2 ≤ 1.
var SeparatingMultiple = separatingMultipleThm{family.Add(registry.ProofEntry{
	Name: "SeparatingMultiple",
	Key:  "prop_a1049c0643d2ca6f",
	Build: StrassenOrderOn.Law(Statement{
		Binders:    "∀x y:A.",
		Hypotheses: []string{"x ∈ S.carrier", "y ∈ S.carrier", "¬subexp_copies(S, x, y)"},
		Conclusion: "∃n:num. ¬(«copies»(n) * x ≤ «copies»(n) * y + S.one)",
		Abbrev: Abbrev{
			{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"},
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
		},
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]], order Fact,
		x, y *Expr[A],
		xIn, yIn, notBelow Fact,
	) {
		one := arg.TermAs[A]("S.one")
		laws := readStrassenOrder(arg, order)
		everyMultiple := arg.SupposeNot()
		unitIn := arg.Have(
			"the unit lies in the carrier",
			"S.one ∈ S.carrier",
			By(comm_monoid.IdentityIn.Read(laws.multiplication)))
		oneCopy := arg.Have(
			"one copy of the unit is the unit",
			"«copies»(1) = S.one",
			By(unitIn, At(comm_monoid.PowOneOn.Read(laws.addition), one)))
		arg.Cases(arg.TermAs[Bool]("y = S.zero"))
		arg.When(
			"y = 0",
			func(b *Argument, yZero Fact) {
				b.Cases(b.TermAs[Bool]("x = S.zero"))
				b.When(
					"x = 0 as well: x ≤ y outright",
					func(c *Argument, xZero Fact) {
						reflexive := c.Have(
							"x ≤ x",
							"x ≤ x",
							By(xIn, laws.elements.At(x)))
						c.Show(
							"so x is asymptotically below y",
							By(
								Normalized,
								notBelow,
								order,
								xIn,
								yIn,
								reflexive,
								xZero,
								yZero,
								AsymptoticExtendsOrder.At(S, x, y)))
					})
				b.Otherwise(
					"x ≠ 0: two copies of x would lie below the unit",
					func(c *Argument, xNonzero Fact) {
						two := c.TermAs[A]("«copies»(2)")
						twoIn := c.Have(
							"two copies of the unit and of x lie in the carrier",
							"«copies»(2) ∈ S.carrier ∧ «copies»(2) * x ∈ S.carrier",
							By(order, xIn, CopiesIn.At(S, c.TermAs[Nat]("2")), ScaledIn.At(S, x, c.TermAs[Nat]("2"))))
						unitBelowX := c.Have(
							"the unit is below the nonzero x",
							"S.one ≤ x",
							By(xNonzero, xIn, laws.elements.At(x)))
						vanishing := c.Have(
							"2·y = 0 and 0 + 1 = 1",
							"«copies»(2) * y = S.zero ∧ S.zero + S.one = S.one",
							By(
								twoIn,
								yZero,
								laws.elements.At(two),
								unitIn,
								At(comm_monoid.LeftIdentityOn.Read(laws.addition), one)))
						twoXBelowUnit := c.Have(
							"so 2·x ≤ 2·y + 1 = 1",
							"«copies»(2) * x ≤ S.one",
							By(everyMultiple, vanishing))
						twoBelowTwoX := c.Have(
							"2 = 1·2 ≤ x·2 = 2·x",
							"«copies»(2) ≤ «copies»(2) * x",
							By(
								twoIn,
								unitIn,
								xIn,
								unitBelowX,
								laws.operations.At(one, x, two),
								At(comm_monoid.LeftIdentityOn.Read(laws.multiplication), two),
								At(comm_monoid.CommOn.Read(laws.multiplication), x, two)))
						twoBelowOne := c.Have(
							"so two copies of the unit are below one",
							"«copies»(2) ≤ S.one",
							By(
								twoIn,
								unitIn,
								unitBelowX,
								twoBelowTwoX,
								twoXBelowUnit,
								laws.operations.At(two, c.TermAs[A]("«copies»(2) * x"), one)))
						c.Show(
							"but copies of the unit compare as their counts, and 2 ≰ 1",
							ByArith(twoBelowOne, oneCopy, laws.naturals.At(c.TermAs[Nat]("2"), c.TermAs[Nat]("1"))))
					})
			})
		arg.Otherwise(
			"y ≠ 0",
			func(b *Argument, yNonzero Fact) {
				unitBelowY := b.Have(
					"the unit is below the nonzero y",
					"S.one ≤ y",
					By(yIn, yNonzero, laws.elements.At(y)))
				steps := b.Have(
					"n·x ≤ n·y + 1 ≤ n·y + y = (n + 1)·y for every n",
					"∀n:num. «copies»(n) * x ≤ «copies»(n + 1) * y",
					Derive(func(c *Argument) {
						n := c.FixAs[Nat]("n")
						scaledX := c.TermAs[A]("«copies»(n) * x")
						scaledY := c.TermAs[A]("«copies»(n) * y")
						scaledIn := c.Have(
							"n·x, n·y and (n + 1)·y lie in the carrier",
							"«copies»(n) * x ∈ S.carrier ∧ «copies»(n) * y ∈ S.carrier ∧ «copies»(n + 1) * y ∈ S.carrier",
							By(
								order,
								xIn,
								yIn,
								ScaledIn.At(S, x, n),
								ScaledIn.At(S, y, n),
								ScaledIn.At(S, y, c.TermAs[Nat]("n + 1"))))
						plusUnit := c.Have(
							"n·y + 1 lies in the carrier",
							"«copies»(n) * y + S.one ∈ S.carrier",
							By(scaledIn, unitIn, At(comm_monoid.OpIn.Read(laws.addition), scaledY, one)))
						gap := c.Have(
							"n·x ≤ n·y + 1",
							"«copies»(n) * x ≤ «copies»(n) * y + S.one",
							By(everyMultiple))
						reflexive := c.Have(
							"n·y ≤ n·y",
							"«copies»(n) * y ≤ «copies»(n) * y",
							By(scaledIn, laws.elements.At(scaledY)))
						raised := c.Have(
							"n·y + 1 ≤ n·y + y",
							"«copies»(n) * y + S.one ≤ «copies»(n) * y + y",
							By(
								order,
								scaledIn,
								unitIn,
								yIn,
								unitBelowY,
								reflexive,
								AddComparisons.At(S, scaledY, scaledY, one, y)))
						oneY := c.Have(
							"one copy of y is y",
							"«copies»(1) * y = y",
							By(oneCopy, yIn, At(comm_monoid.LeftIdentityOn.Read(laws.multiplication), y)))
						added := c.Have(
							"n·y + y = (n + 1)·y",
							"«copies»(n) * y + y = «copies»(n + 1) * y",
							By(order, yIn, oneY, CopiesAdd.At(S, y, n, c.TermAs[Nat]("1"))))
						c.Show(
							"chain the comparisons",
							By(
								gap,
								raised,
								added,
								scaledIn,
								plusUnit,
								laws.operations.At(
									scaledX, c.TermAs[A]("«copies»(n) * y + S.one"), c.TermAs[A]("«copies»(n + 1) * y"))))
					}))
				powers := b.Have(
					"telescoping, xᵏ ≤ (k + 1)·yᵏ for every k",
					"∀k:num. «power»(x, k) ≤ «copies»(k + 1) * «power»(y, k)",
					Derive(func(c *Argument) {
						k := c.FixAs[Nat]("k")
						power := c.TermAs[A]("«power»(x, k)")
						onePower := c.Have(
							"one copy of xᵏ is xᵏ",
							"«copies»(1) * «power»(x, k) = «power»(x, k)",
							By(
								oneCopy,
								order,
								xIn,
								PowerIn.At(S, x, k),
								At(comm_monoid.LeftIdentityOn.Read(laws.multiplication), power)))
						shifted := c.Have(
							"1 + k = k + 1",
							"1 + k = k + 1",
							ByArith())
						c.Show(
							"telescope the steps from one copy",
							By(order, xIn, yIn, steps, onePower, shifted, TelescopeCopies.At(S, x, y, k, c.TermAs[Nat]("1"))))
					}))
				b.Show(
					"linearly many copies give an asymptotic comparison",
					By(notBelow, powers, AsymptoticOfLinearCopies.At(S, x, y)))
			})
	}),
})}

// CharacterFromGap — if n·x is not asymptotically below n·y + 1, a Strassen
// character puts y strictly below x. Extend the asymptotic order by the
// reversed comparison n·y + 1 ≤ n·x: the extension contains the order,
// adds, is carried by multiplication, and, as the asymptotic order cancels
// summands and nonzero factors, absorbs no copies of the unit. A
// multiplicative state of the extension normalized at the unit is then a
// character, and the reversed comparison gives f(y) < f(x).
var CharacterFromGap = characterFromGapThm{family.Add(registry.ProofEntry{
	Name: "CharacterFromGap",
	Key:  "prop_9b659c2cb6e5f1c1",
	Build: StrassenOrderOn.Law(Statement{
		Binders: "∀x y:A. ∀n:num.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"¬subexp_copies(S, «copies»(n) * x, «copies»(n) * y + S.one)",
		},
		Conclusion: "∃f:(A → real). strassen_character(S, f) ∧ f(y) < f(x)",
		Abbrev: Abbrev{
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
			{Name: "extended", Text: "λv w:A. ∃t:A. " +
				"    t ∈ S.carrier ∧ " +
				"    subexp_copies(S, " +
				"        v + monoid_pow(S.add, S.zero, S.one, n) * x * t, " +
				"        w + (monoid_pow(S.add, S.zero, S.one, n) * y + S.one) * t)"},
		},
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]], order Fact,
		x, y *Expr[A],
		n *Expr[Nat],
		xIn, yIn, gap Fact,
	) {
		zero := arg.TermAs[A]("S.zero")
		one := arg.TermAs[A]("S.one")
		asymptotic := arg.TermAs[StrassenOps[A]]("strassen_asymptotic(S)")
		extended := arg.TermAs[Fun2[A, A, Bool]]("«extended»")
		source := arg.TermAs[A]("«copies»(n) * x")
		target := arg.TermAs[A]("«copies»(n) * y + S.one")
		asymptoticOrder := arg.Have(
			"the asymptotic order is a Strassen preorder",
			"strassen_order_on(strassen_asymptotic(S))",
			By(order, AsymptoticStrassenOrder.At(S)))
		laws := readStrassenOrder(arg, order)
		asymptoticLaws := readStrassenOrder(arg, asymptoticOrder)
		zeroIn := arg.Have(
			"zero lies in the carrier",
			"S.zero ∈ S.carrier",
			By(comm_monoid.IdentityIn.Read(laws.addition)))
		unitIn := arg.Have(
			"the unit lies in the carrier",
			"S.one ∈ S.carrier",
			By(comm_monoid.IdentityIn.Read(laws.multiplication)))
		sidesIn := arg.Have(
			"n·x and n·y + 1 lie in the carrier",
			"«copies»(n) * x ∈ S.carrier ∧ «copies»(n) * y + S.one ∈ S.carrier",
			By(
				order,
				xIn,
				yIn,
				unitIn,
				ScaledIn.At(S, x, n),
				ScaledIn.At(S, y, n),
				At(comm_monoid.OpIn.Read(laws.addition), arg.TermAs[A]("«copies»(n) * y"), one)))
		containsAsymptotic := arg.Have(
			"the extension contains the asymptotic order",
			"∀v w:A. v ∈ S.carrier ∧ w ∈ S.carrier ∧ subexp_copies(S, v, w) ⇒ «extended»(v, w)",
			Derive(func(b *Argument) {
				v := b.FixAs[A]("v")
				w := b.FixAs[A]("w")
				given := b.Conjuncts(
					b.Assume(),
					"v lies in M",
					"w lies in M",
					"v ≲ w")
				b.Show(
					"a comparison extends with t = 0",
					By(
						asymptoticOrder,
						sidesIn,
						given[0],
						given[1],
						given[2],
						ExtensionContainsOrder.At(asymptotic, source, target, v, w)))
			}))
		containsOrder := arg.Have(
			"so it contains the order",
			"∀v w:A. v ∈ S.carrier ∧ w ∈ S.carrier ∧ v ≤ w ⇒ «extended»(v, w)",
			Derive(func(b *Argument) {
				v := b.FixAs[A]("v")
				w := b.FixAs[A]("w")
				given := b.Conjuncts(
					b.Assume(),
					"v lies in M",
					"w lies in M",
					"v ≤ w")
				b.Show(
					"an ordinary comparison is asymptotic",
					By(
						order,
						given[0],
						given[1],
						given[2],
						AsymptoticExtendsOrder.At(S, v, w),
						containsAsymptotic.At(v, w)))
			}))
		cancelSummand := arg.Have(
			"the asymptotic order cancels common summands",
			Statement{
				Binders: "∀v w j:A.",
				Hypotheses: []string{
					"v ∈ S.carrier",
					"w ∈ S.carrier",
					"j ∈ S.carrier",
					"subexp_copies(S, v + j, w + j)",
				},
				Conclusion: "subexp_copies(S, v, w)",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[A]("v")
				w := b.FixAs[A]("w")
				j := b.FixAs[A]("j")
				given := b.Conjuncts(
					b.Assume(),
					"v lies in M",
					"w lies in M",
					"j lies in M",
					"v + j ≲ w + j")
				b.Show(
					"cancel j",
					By(order, given[0], given[1], given[2], given[3], AsymptoticCancelSummand.At(S, v, w, j)))
			}))
		cancelFactor := arg.Have(
			"and common nonzero factors",
			Statement{
				Binders: "∀v w j:A.",
				Hypotheses: []string{
					"v ∈ S.carrier",
					"w ∈ S.carrier",
					"j ∈ S.carrier",
					"j ≠ S.zero",
					"subexp_copies(S, v * j, w * j)",
				},
				Conclusion: "subexp_copies(S, v, w)",
			},
			Derive(func(b *Argument) {
				v := b.FixAs[A]("v")
				w := b.FixAs[A]("w")
				j := b.FixAs[A]("j")
				given := b.Conjuncts(
					b.Assume(),
					"v lies in M",
					"w lies in M",
					"j lies in M",
					"j ≠ 0",
					"v·j ≲ w·j")
				b.Show(
					"cancel j",
					By(order, given[0], given[1], given[2], given[3], given[4], AsymptoticCancelFactor.At(S, v, w, j)))
			}))
		unabsorbed := arg.Have(
			"the extension absorbs no positive number of copies of the unit",
			"∀h:A. ∀k:num. h ∈ S.carrier ∧ 0 < k ⇒ ¬«extended»(«copies»(k) + h, h)",
			Derive(func(b *Argument) {
				h := b.FixAs[A]("h")
				k := b.FixAs[Nat]("k")
				given := b.Conjuncts(
					b.Assume(),
					"h lies in M",
					"k is positive")
				b.Show(
					"n·x ≰ n·y + 1 asymptotically",
					By(
						asymptoticOrder,
						sidesIn,
						given[0],
						given[1],
						gap,
						cancelSummand,
						cancelFactor,
						ExtensionExcludesExcess.At(asymptotic, source, target, h, k)))
			}))
		adds := arg.Have(
			"comparisons of the extension add",
			Statement{
				Binders: "∀x₁ y₁ x₂ y₂:A.",
				Hypotheses: []string{
					"x₁ ∈ S.carrier",
					"y₁ ∈ S.carrier",
					"x₂ ∈ S.carrier",
					"y₂ ∈ S.carrier",
					"«extended»(x₁, y₁)",
					"«extended»(x₂, y₂)",
				},
				Conclusion: "«extended»(x₁ + x₂, y₁ + y₂)",
			},
			Derive(func(b *Argument) {
				x1 := b.FixAs[A]("x₁")
				y1 := b.FixAs[A]("y₁")
				x2 := b.FixAs[A]("x₂")
				y2 := b.FixAs[A]("y₂")
				given := b.Conjuncts(
					b.Assume(),
					"x₁ lies in M",
					"y₁ lies in M",
					"x₂ lies in M",
					"y₂ lies in M",
					"x₁ ≤ y₁",
					"x₂ ≤ y₂")
				b.Show(
					"add the translates",
					By(
						asymptoticOrder,
						sidesIn,
						given[0],
						given[1],
						given[2],
						given[3],
						given[4],
						given[5],
						ExtensionAddComparisons.At(asymptotic, source, target, x1, y1, x2, y2)))
			}))
		carried := arg.Have(
			"multiplication carries the extension",
			Statement{
				Binders: "∀w v₁ v₂:A.",
				Hypotheses: []string{
					"w ∈ S.carrier",
					"v₁ ∈ S.carrier",
					"v₂ ∈ S.carrier",
					"«extended»(v₁, v₂)",
				},
				Conclusion: "«extended»(w * v₁, w * v₂)",
			},
			Derive(func(b *Argument) {
				w := b.FixAs[A]("w")
				v1 := b.FixAs[A]("v₁")
				v2 := b.FixAs[A]("v₂")
				given := b.Conjuncts(
					b.Assume(),
					"w lies in M",
					"v₁ lies in M",
					"v₂ lies in M",
					"v₁ ≤ v₂")
				b.Show(
					"multiply the translate by w",
					By(
						asymptoticOrder,
						sidesIn,
						given[0],
						given[1],
						given[2],
						given[3],
						ExtensionMulMonotone.At(asymptotic, source, target, v1, v2, w)))
			}))
		zeroReflexive := arg.Have(
			"0 ≤ 0 in the extension",
			"«extended»(S.zero, S.zero)",
			By(zeroIn, asymptoticLaws.elements.At(zero), containsAsymptotic.At(zero, zero)))
		boundsAt := arg.Have(
			"each point of the carrier lies between 0 and some number "+
				"of copies of the unit, and the counts can be 0 off it",
			"∀v:A. ∃k:num. "+
				"    (v ∈ S.carrier ⇒ «extended»(S.zero, v) ∧ «extended»(v, «copies»(k)) ∧ «extended»(v, v)) ∧ "+
				"    (v ∉ S.carrier ⇒ k = 0)",
			Derive(func(b *Argument) {
				v := b.FixAs[A]("v")
				b.Cases(b.TermAs[Bool]("v ∈ S.carrier"))
				b.When(
					"on the carrier, from the bounds of the asymptotic order",
					func(c *Argument, vIn Fact) {
						vLaws := c.Conjuncts(
							GroupPremises(vIn, asymptoticLaws.elements.At(v)),
							"v·0 = 0",
							"v ≲ v",
							"v ≠ 0 gives 1 ≲ v",
							"v is below some number of copies of the unit")
						k, belowCopies := c.UnpackAs[Nat](vLaws[3], "k")
						copiesIn := c.Have(
							"k copies of the unit lie in the carrier",
							"«copies»(k) ∈ S.carrier",
							By(order, CopiesIn.At(S, k)))
						aboveZero := c.Have(
							"0 ≲ 0 + v = v",
							"subexp_copies(S, S.zero, v)",
							By(
								Normalized,
								zeroIn,
								vIn,
								asymptoticLaws.operations.At(zero, v, zero),
								At(comm_monoid.LeftIdentityOn.Read(laws.addition), v)))
						c.Take(k)
						c.Show(
							"the three comparisons extend",
							By(
								vIn,
								zeroIn,
								copiesIn,
								aboveZero,
								belowCopies,
								vLaws[1],
								containsAsymptotic.At(zero, v),
								containsAsymptotic.At(v, c.TermAs[A]("«copies»(k)")),
								containsAsymptotic.At(v, v)))
					})
				b.Otherwise(
					"off the carrier the count is 0",
					func(c *Argument, notIn Fact) {
						c.Take(c.TermAs[Nat]("0"))
						c.Show(
							"nothing to compare",
							By(notIn))
					})
			}))
		K, bounded := arg.ObtainAs[Fun[A, Nat]](
			"choose the counts as one function K",
			"∃K:(A → num). ∀v:A. "+
				"    (v ∈ S.carrier ⇒ "+
				"        «extended»(S.zero, v) ∧ «extended»(v, «copies»(K(v))) ∧ «extended»(v, v)) ∧ "+
				"    (v ∉ S.carrier ⇒ K(v) = 0)",
			Named("K"),
			By(boundsAt))
		boundsOn := arg.Have(
			"the bounds on the carrier",
			"∀v:A. v ∈ S.carrier ⇒ «extended»(S.zero, v) ∧ «extended»(v, «copies»(K(v))) ∧ «extended»(v, v)",
			Derive(func(b *Argument) {
				v := b.FixAs[A]("v")
				vIn := b.Assume()
				b.Show(
					"read the bound at v",
					By(vIn, bounded.At(v)))
			}))
		boundsOff := arg.Have(
			"the counts vanish off the carrier",
			"∀v:A. v ∉ S.carrier ⇒ K(v) = 0",
			Derive(func(b *Argument) {
				v := b.FixAs[A]("v")
				notIn := b.Assume()
				b.Show(
					"read the bound at v",
					By(notIn, bounded.At(v)))
			}))
		f, multiplicative := arg.ObtainAs[Fun[A, Real]](
			"a multiplicative state f of the extension normalized at the unit",
			"∃f:(A → real). "+
				"    f ∈ strassen_states(S.carrier, S.add, S.zero, «extended») ∧ "+
				"    f(S.one) = &1 ∧ "+
				"    (∀v w:A. v ∈ S.carrier ∧ w ∈ S.carrier ⇒ f(v * w) = f(v) * f(w))",
			Named("f"),
			By(
				asymptoticOrder,
				zeroReflexive,
				adds,
				unabsorbed,
				boundsOn,
				boundsOff,
				carried,
				MultiplicativeState.At(asymptotic, extended, K)))
		fParts := arg.Conjuncts(
			multiplicative,
			"f is a state of the extension",
			"f(u) = 1",
			"f is multiplicative")
		reversedAtUnit := arg.Have(
			"the extension reverses the gap: (n·y + 1)·1 ≤ (n·x)·1",
			"«extended»((«copies»(n) * y + S.one) * S.one, «copies»(n) * x * S.one)",
			By(
				asymptoticOrder,
				sidesIn,
				unitIn,
				ExtensionReversesComparison.At(asymptotic, source, target, one)))
		reversed := arg.Have(
			"so n·y + 1 ≤ n·x in the extension",
			"«extended»(«copies»(n) * y + S.one, «copies»(n) * x)",
			By(
				reversedAtUnit,
				sidesIn,
				At(comm_monoid.RightIdentityOn.Read(laws.multiplication), source),
				At(comm_monoid.RightIdentityOn.Read(laws.multiplication), target)))
		arg.Take(f)
		arg.Show(
			"a multiplicative normalized state reversing the gap is a separating character",
			By(
				order,
				xIn,
				yIn,
				containsOrder,
				fParts[0],
				fParts[1],
				fParts[2],
				reversed,
				CharacterFromState.At(S, extended, x, y, n, f)))
	}),
})}

// SeparatingCharacter — if x is not asymptotically below y, a Strassen
// character takes a strictly larger value at x than at y. The asymptotic
// order is itself a Strassen preorder whose own asymptotic order adds
// nothing, so some multiple has n·x ≴ n·y + 1, and the character comes from
// that gap.
var SeparatingCharacter = separatingCharacterThm{family.Add(registry.ProofEntry{
	Name: "SeparatingCharacter",
	Key:  "prop_92a0b2fa25d86721",
	Reading: "If x is not asymptotically below y, some Strassen " +
		"character takes a strictly larger value at x than at y.",
	Build: StrassenOrderOn.Law(Statement{
		Binders: "∀x y:A.",
		Hypotheses: []string{
			"x ∈ S.carrier",
			"y ∈ S.carrier",
			"¬subexp_copies(S, x, y)",
		},
		Conclusion: "∃f:(A → real). strassen_character(S, f) ∧ f(y) < f(x)",
		Abbrev: Abbrev{
			{Name: "power", Text: "λv:A. λn:num. monoid_pow(S.mul, S.one, v, n)"},
			{Name: "copies", Text: "λn:num. monoid_pow(S.add, S.zero, S.one, n)"},
		},
	}, func(
		arg *Argument,
		S *Expr[StrassenOps[A]], order Fact,
		x, y *Expr[A],
		xIn, yIn, notBelow Fact,
	) {
		asymptotic := arg.TermAs[StrassenOps[A]]("strassen_asymptotic(S)")
		asymptoticOrder := arg.Have(
			"the asymptotic order is a Strassen preorder",
			"strassen_order_on(strassen_asymptotic(S))",
			By(order, AsymptoticStrassenOrder.At(S)))
		n, gap := arg.ObtainAs[Nat](
			"its own asymptotic order adds nothing, so some multiple has n·x ≴ n·y + 1",
			"∃n:num. ¬subexp_copies(S, «copies»(n) * x, «copies»(n) * y + S.one)",
			Named("n"),
			By(
				asymptoticOrder,
				xIn,
				yIn,
				notBelow,
				AsymptoticIdempotent.At(S, x, y),
				order,
				SeparatingMultiple.At(asymptotic, x, y)))
		arg.Show(
			"the gap gives the separating character",
			By(order, xIn, yIn, gap, CharacterFromGap.At(S, x, y, n)))
	}),
})}

// StrassenOrderHasCharacter — every Strassen preorder has a character: its unit is not
// asymptotically below zero, so a character separates the unit from zero.
var StrassenOrderHasCharacter = strassenOrderHasCharacterThm{family.Add(registry.ProofEntry{
	Name: "StrassenOrderHasCharacter",
	Key:  "prop_11d6b71825bf3eb2",
	Build: family.Theorem(Statement{
		Binders:    "∀S:strassen_ops(A).",
		Hypotheses: []string{"strassen_order_on(S)"},
		Conclusion: "∃f:(A → real). strassen_character(S, f)",
	}, func(a *Argument, S *Expr[StrassenOps[A]], order Fact) {
		laws := a.Conjuncts(
			a.Unfolded(order, StrassenOrderOn),
			"the additive monoid",
			"the multiplicative monoid",
			"element laws",
			"operation laws",
			"natural order")
		zero := a.TermAs[A]("S.zero")
		unit := a.TermAs[A]("S.one")
		one := a.TermAs[Nat]("1")
		unitIn := a.Have(
			"the unit belongs to the carrier",
			"S.one ∈ S.carrier",
			By(comm_monoid.IdentityIn.Read(laws[1])))
		oneCopy := a.Have(
			"one copy is the unit",
			"monoid_pow(S.add, S.zero, S.one, 1) = S.one",
			By(unitIn, At(comm_monoid.PowOneOn.Read(laws[0]), unit)))
		unitNonzero := a.Have(
			"the unit and zero are distinct",
			"S.one ≠ S.zero",
			ByArith(order, oneCopy, CopiesNonzero.At(S, one)))
		separated := a.Have(
			"the unit is not asymptotically below zero",
			"¬subexp_copies(S, S.one, S.zero)",
			By(order, unitIn, unitNonzero, AsymptoticBelowZeroIsZero.At(S, unit)))
		a.Show(
			"separate the unit and zero with a character",
			By(
				Normalized,
				order,
				unitIn,
				comm_monoid.IdentityIn.Read(laws[0]),
				separated,
				SeparatingCharacter.At(S, unit, zero)))
	}),
})}
