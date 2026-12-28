// order.go — the integer power against the order of ℝ: a positive base keeps every power
// positive, and a base at least 1 makes the power grow with its exponent.

package real_zpow

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/registry"
)

// ZpowPos — an integer power of a positive real is positive: at a nonnegative exponent it is a
// natural power of x, at a negative one the inverse of a natural power of x.
var ZpowPos = zpowPosThm{family.Add(registry.ProofEntry{
	Name: "ZpowPos",
	Key:  "prop_a7364fa64ca917b7",
	Build: family.Theorem(Statement{
		Binders: "∀x:real. ∀n:int.",
		Hypotheses: []string{
			"&0 < x",
		},
		Conclusion: "&0 < real_zpow(x, n)",
	},
		func(a *Argument, x *Expr[Real], n *Expr[Int], positive Fact) {
			a.Cases(a.TermAs[Bool]("0 ≤ n"))
			a.When(
				"at a nonnegative exponent the power is the natural power x^n",
				func(b *Argument, nonnegative Fact) {
					b.Show(
						"a natural power of a positive real is positive",
						By(
							Normalized,
							nonnegative,
							positive,
							RealZpowDef.At(x, n),
							real_pow.PowPos.At(x, b.TermAs[Nat]("num_of_int(n)"))))
				})
			a.Otherwise(
				"at a negative exponent it is the inverse of the natural power x^(−n)",
				func(b *Argument, negative Fact) {
					b.Show(
						"the inverse of a positive real is positive",
						By(
							negative,
							positive,
							RealZpowDef.At(x, n),
							real_pow.PowPos.At(x, b.TermAs[Nat]("num_of_int(-n)")),
							real_order_field.InvPos.At(b.TermAs[Real]("x ^ num_of_int(-n)"))))
				})
		}),
})}

// ZpowMonoExp — over a base at least 1 the integer power grows with its exponent: x^n over x^m
// is x^(n − m), a natural power of x and so at least 1, and x^m is positive.
var ZpowMonoExp = zpowMonoExpThm{family.Add(registry.ProofEntry{
	Name: "ZpowMonoExp",
	Key:  "prop_f4303f01db340d9d",
	Build: family.Theorem(Statement{
		Binders: "∀x:real. ∀m n:int.",
		Hypotheses: []string{
			"&1 ≤ x",
			"m ≤ n",
		},
		Conclusion: "real_zpow(x, m) ≤ real_zpow(x, n)",
	},
		func(a *Argument, x *Expr[Real], m, n *Expr[Int], large, below Fact) {
			a.Show(
				"x^n over x^m is x^(n − m), a natural power of a base at least 1, and x^m is positive",
				ByArith(
					large,
					below,
					ZpowSub.At(x, n, m),
					RealZpowDef.At(x, a.TermAs[Int]("n - m")),
					real_pow.OneLessEqPow.At(x, a.TermAs[Nat]("num_of_int(n - m)")),
					ZpowPos.At(x, m)))
		}),
})}
