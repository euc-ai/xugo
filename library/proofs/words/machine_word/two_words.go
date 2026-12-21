package machine_word

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/registry"
)

// HighWordBelow — an input of 2w bits has a high word below 2^w.
var HighWordBelow = highWordBelowThm{family.Add(registry.ProofEntry{
	Name: "HighWordBelow",
	Key:  "prop_d33f53352da90e9e",
	Build: family.Theorem(Statement{
		Binders:    "∀w x:num.",
		Hypotheses: []string{"x < 2 ^ (2 * w)"},
		Conclusion: "div(x, 2 ^ w) < 2 ^ w",
	}, func(a *Argument, w, x *Expr[Nat], small Fact) {
		weight := a.TermAs[Nat]("2 ^ w")
		doubled := a.Have(
			"twice w is w plus w",
			"2 * w = w + w",
			ByArith())
		a.Do(doubled.Rw())
		square := a.Have(
			"2^(w + w) is the square of 2^w",
			"2 ^ (w + w) = 2 ^ w * 2 ^ w",
			By(nat_arith.PowAdd.At(a.TermAs[Nat]("2"), w, w)))
		a.Show(
			"x is below 2^w times 2^w",
			ByArith(
				small,
				square,
				nat_arith.PowTwoNonzero.At(w),
				nat_div_mod.LessEqRightDivEq.At(weight, x, weight)))
	}),
})}

// TwoWordsReduced — on an input of 2w bits, both w-bit words are their own residues modulo
// 2^w: the low word is a residue already, and the high word is below 2^w.
var TwoWordsReduced = twoWordsReducedThm{family.Add(registry.ProofEntry{
	Name: "TwoWordsReduced",
	Key:  "prop_3d3a2a43771cdb46",
	Build: family.Theorem(Statement{
		Binders:    "∀w x:num.",
		Hypotheses: []string{"x < 2 ^ (2 * w)"},
		Conclusion: "rem(rem(x, 2 ^ w), 2 ^ w) = rem(x, 2 ^ w) ∧ rem(div(x, 2 ^ w), 2 ^ w) = div(x, 2 ^ w)",
	}, func(a *Argument, w, x *Expr[Nat], small Fact) {
		weight := a.TermAs[Nat]("2 ^ w")
		a.Show(
			"a residue is reduced, and a number below the modulus is its own residue",
			By(
				small,
				At(HighWordBelow, w, x),
				nat_div_mod.ModModRefl.At(x, weight),
				nat_div_mod.ModLessThan.At(a.TermAs[Nat]("div(x, 2 ^ w)"), weight)))
	}),
})}
