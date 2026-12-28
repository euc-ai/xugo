package quantile_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/registry"
)

// TreeLabelEntries — read in base 2^w, the tree label held in the lowest five
// entries of x has its size, root, depth, parent port and subtree total in
// entries 0 to 4 of x: the reduction mod (2^w)^5 keeps the five lowest entries,
// a division by 2^w moves the entries down by one, and the label is below
// 2^(5w), so its quotient by (2^w)^4 is below 2^w and is its own lowest entry.
var TreeLabelEntries = treeLabelEntriesThm{family.Add(registry.ProofEntry{
	Name: "TreeLabelEntries",
	Key:  "prop_abebb8f2acd6ab4e",
	Build: family.Theorem(Statement{
		Binders: "∀w x:num.",
		Conclusion: "rem(«tree label», 2 ^ w) = «entry»(x, 0) ∧ " +
			"rem(div(«tree label», 2 ^ w), 2 ^ w) = «entry»(x, 1) ∧ " +
			"rem(div(div(«tree label», 2 ^ w), 2 ^ w), 2 ^ w) = «entry»(x, 2) ∧ " +
			"rem(div(div(div(«tree label», 2 ^ w), 2 ^ w), 2 ^ w), 2 ^ w) = «entry»(x, 3) ∧ " +
			"div(div(div(div(«tree label», 2 ^ w), 2 ^ w), 2 ^ w), 2 ^ w) = «entry»(x, 4)",
		Abbrev: Abbrev{
			{Name: "tree label", Text: "rem(x, 2 ^ (5 * w))"},
		},
	}, func(a *Argument, w, x *Expr[Nat]) {
		two := a.TermAs[Nat]("2")
		five := a.TermAs[Nat]("5")
		one := a.TermAs[Nat]("1")
		zero := a.TermAs[Nat]("0")
		power := a.TermAs[Nat]("2 ^ w")
		label := a.TermAs[Nat]("«tree label»")
		once := a.TermAs[Nat]("div(«tree label», 2 ^ w)")
		twice := a.TermAs[Nat]("div(div(«tree label», 2 ^ w), 2 ^ w)")
		thrice := a.TermAs[Nat]("div(div(div(«tree label», 2 ^ w), 2 ^ w), 2 ^ w)")
		kept := a.Have(
			"the label keeps the five lowest entries of x",
			"∀j:num. j < 5 ⇒ «entry»(«tree label», j) = «entry»(x, j)",
			Derive(func(b *Argument) {
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				b.Show(
					"2^(5w) is (2^w)^5",
					By(
						below,
						nat_arith.MulSym.At(five, w),
						nat_arith.PowPow.At(two, w, five),
						nat_div_mod.DigitMod.At(power, five, x, j)))
			}))
		size := a.Have(
			"the size is entry 0 of the label, and so of x",
			"rem(«tree label», 2 ^ w) = «entry»(x, 0)",
			ByArith(kept.At(zero), nat_div_mod.DigitZero.At(power, label)))
		root := a.Have(
			"the root is entry 1 of the label, and so of x",
			"rem(div(«tree label», 2 ^ w), 2 ^ w) = «entry»(x, 1)",
			ByArith(
				kept.At(one),
				nat_div_mod.DigitShift.At(power, one, label, zero),
				nat_div_mod.DigitZero.At(power, once)))
		depth := a.Have(
			"the depth is entry 2 of the label, and so of x",
			"rem(div(div(«tree label», 2 ^ w), 2 ^ w), 2 ^ w) = «entry»(x, 2)",
			ByArith(
				kept.At(a.TermAs[Nat]("2")),
				nat_div_mod.DigitShift.At(power, one, once, zero),
				nat_div_mod.DigitShift.At(power, one, label, one),
				nat_div_mod.DigitZero.At(power, twice)))
		port := a.Have(
			"the parent port is entry 3 of the label, and so of x",
			"rem(div(div(div(«tree label», 2 ^ w), 2 ^ w), 2 ^ w), 2 ^ w) = «entry»(x, 3)",
			ByArith(
				kept.At(a.TermAs[Nat]("3")),
				nat_div_mod.DigitShift.At(power, one, twice, zero),
				nat_div_mod.DigitShift.At(power, one, once, one),
				nat_div_mod.DigitShift.At(power, one, label, a.TermAs[Nat]("2")),
				nat_div_mod.DigitZero.At(power, thrice)))
		nonzero := a.Have(
			"2^(5w) and 2^(4w) are not 0",
			"2 ^ (5 * w) ≠ 0 ∧ 2 ^ (4 * w) ≠ 0",
			ByArith())
		exponents := a.Have(
			"the exponents add up",
			"w + 4 * w = 5 * w ∧ w + 3 * w = 4 * w ∧ w + 2 * w = 3 * w ∧ w + w = 2 * w",
			ByArith())
		fiveFold := a.Have(
			"2^(5w) is 2^w·2^(4w)",
			"2 ^ (5 * w) = 2 ^ w * 2 ^ (4 * w)",
			By(exponents, nat_arith.PowAdd.At(two, w, a.TermAs[Nat]("4 * w"))))
		fourFold := a.Have(
			"2^(4w) is 2^w·2^(3w)",
			"2 ^ (4 * w) = 2 ^ w * 2 ^ (3 * w)",
			By(exponents, nat_arith.PowAdd.At(two, w, a.TermAs[Nat]("3 * w"))))
		threeFold := a.Have(
			"2^(3w) is 2^w·2^(2w)",
			"2 ^ (3 * w) = 2 ^ w * 2 ^ (2 * w)",
			By(exponents, nat_arith.PowAdd.At(two, w, a.TermAs[Nat]("2 * w"))))
		twoFold := a.Have(
			"2^(2w) is 2^w·2^w",
			"2 ^ (2 * w) = 2 ^ w * 2 ^ w",
			By(exponents, nat_arith.PowAdd.At(two, w, w)))
		below := a.Have(
			"the label is below 2^(5w)",
			"«tree label» < 2 ^ (5 * w)",
			By(nonzero, nat_div_mod.Division.At(x, a.TermAs[Nat]("2 ^ (5 * w)"))))
		top := a.Have(
			"so its quotient by 2^(4w) is below 2^w",
			"div(«tree label», 2 ^ (4 * w)) < 2 ^ w",
			ByArith(below, fiveFold, nonzero, nat_div_mod.Division.At(label, a.TermAs[Nat]("2 ^ (4 * w)"))))
		thriceDiv := a.Have(
			"three quotients by 2^w are one by 2^w·2^w·2^w",
			"div(div(div(«tree label», 2 ^ w), 2 ^ w), 2 ^ w) = div(«tree label», 2 ^ w * 2 ^ w * 2 ^ w)",
			By(
				nat_div_mod.DivDiv.At(label, power, power),
				nat_div_mod.DivDiv.At(label, a.TermAs[Nat]("2 ^ w * 2 ^ w"), power)))
		nested := a.Have(
			"2^(4w) is 2^w·(2^w·(2^w·2^w))",
			"2 ^ (4 * w) = 2 ^ w * (2 ^ w * (2 ^ w * 2 ^ w))",
			By(fourFold, threeFold, twoFold))
		product := a.Have(
			"the product of four 2^w",
			"2 ^ (4 * w) = 2 ^ w * 2 ^ w * 2 ^ w * 2 ^ w",
			ByArith(nested))
		quotients := a.Have(
			"four quotients by 2^w are one quotient by 2^(4w)",
			"div(div(div(div(«tree label», 2 ^ w), 2 ^ w), 2 ^ w), 2 ^ w) = div(«tree label», 2 ^ (4 * w))",
			By(thriceDiv, product, nat_div_mod.DivDiv.At(label, a.TermAs[Nat]("2 ^ w * 2 ^ w * 2 ^ w"), power)))
		total := a.Have(
			"the total is its own lowest entry, entry 4 of x",
			"div(div(div(div(«tree label», 2 ^ w), 2 ^ w), 2 ^ w), 2 ^ w) = «entry»(x, 4)",
			ByArith(
				kept.At(a.TermAs[Nat]("4")),
				nat_div_mod.DigitPowBase.At(two, w, label, a.TermAs[Nat]("4")),
				top,
				quotients,
				nat_div_mod.ModLessThan.At(a.TermAs[Nat]("div(«tree label», 2 ^ (4 * w))"), power)))
		a.Show(
			"the five entries",
			By(size, root, depth, port, total))
	}),
})}

// EntryBelow — every entry of a number in base 2^w is below 2^w: a digit lies
// below its base, and 2^w is not 0.
var EntryBelow = entryBelowThm{family.Add(registry.ProofEntry{
	Name: "EntryBelow",
	Key:  "prop_e864871b4146338f",
	Build: family.Theorem("∀w z j:num. «entry»(z, j) < 2 ^ w", func(a *Argument, w, z, j *Expr[Nat]) {
		a.Show(
			"a digit in base 2^w",
			By(nat_arith.PowTwoNonzero.At(w), nat_div_mod.DigitLess.At(a.TermAs[Nat]("2 ^ w"), z, j)))
	}),
})}

// NarrowWordRoom — a word of 2w + 12 bits holds 4096 times the square of 2^w:
// 2^(2w + 12) is 2^w·2^w·2^12, and the powers of 2 grow with the exponent.
var NarrowWordRoom = narrowWordRoomThm{family.Add(registry.ProofEntry{
	Name: "NarrowWordRoom",
	Key:  "prop_3b55c269926b1a0a",
	Build: family.Theorem(Statement{
		Binders:    "∀w E:num.",
		Hypotheses: []string{"2 * w + 12 ≤ E"},
		Conclusion: "4096 * (2 ^ w * 2 ^ w) ≤ 2 ^ E",
	}, func(a *Argument, w, E *Expr[Nat], wide Fact) {
		two := a.TermAs[Nat]("2")
		exponent := a.TermAs[Nat]("w + w + 12")
		bits := a.Have(
			"E is at least w + w + 12",
			"w + w + 12 ≤ E",
			ByArith(wide))
		grows := a.Have(
			"so 2^E is at least 2^(w + w + 12)",
			"2 ^ (w + w + 12) ≤ 2 ^ E",
			By(bits, nat_order.PowTwoMonotone.At(exponent, E)))
		a.Show(
			"which is 2^w·2^w·2^12",
			ByArith(
				grows,
				nat_arith.PowAdd.At(two, a.TermAs[Nat]("w + w"), a.TermAs[Nat]("12")),
				nat_arith.PowAdd.At(two, w, w)))
	}),
})}
