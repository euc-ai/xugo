// definitions.go — the chapter's definitional layer: the integer
// power.
//
// ℤ's multiplication is a commutative monoid with unit 1
// (int_ring.MulMonoid), and its power is that monoid's: xⁿ is 1
// multiplied by x, n times. The exponent stays a natural: ℤ is not
// closed under negative powers.

package int_pow

import (
	"github.com/euc-ai/xugo/library/registry"
)

// IntPowDef — xⁿ is the monoid power of ℤ's multiplication.
var IntPowDef = intPowDefThm{family.Define(registry.DefEntry{
	Name:      "IntPowDef",
	Key:       "prop_eec0786f8eff3c4",
	Const:     "int_pow",
	Type:      "int → num → int",
	Equations: []string{"∀x:int. ∀n:num. int_pow(x, n) = monoid_pow(int_mul, &1, x, n)"},
})}
