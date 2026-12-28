// integers.go — the integer power against the integers of ℝ: an integer to a nonnegative
// integer exponent is an integer.

package real_zpow

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegerClosedUnderZpow — an integer to a nonnegative integer exponent is an integer: there the
// power is the natural power, and a natural power of an integer is the image of the same power
// of its integer part.
var IntegerClosedUnderZpow = integerClosedUnderZpowThm{family.Add(registry.ProofEntry{
	Name: "IntegerClosedUnderZpow",
	Key:  "prop_852ebd9cc439f275",
	Build: family.Theorem(Statement{
		Binders: "∀x:real. ∀n:int.",
		Hypotheses: []string{
			"integer(x)",
			"0 ≤ n",
		},
		Conclusion: "integer(real_zpow(x, n))",
	},
		func(a *Argument, x *Expr[Real], n *Expr[Int], integral, nonnegative Fact) {
			a.Show(
				"x^n is the natural power of x, the image of the natural power of its integer part",
				By(
					Normalized,
					integral,
					nonnegative,
					RealZpowDef.At(x, n),
					real_int.IntOfRealMembership.At(x),
					real_int.PowBridge.At(a.TermAs[Int]("int_of_real(x)"), a.TermAs[Nat]("num_of_int(n)")),
					real_int.RepresentativeIsInteger.At(a.TermAs[Int]("int_of_real(x) ^ num_of_int(n)"))))
		}),
})}
