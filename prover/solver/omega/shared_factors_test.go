package omega

import (
	"testing"

	"github.com/euc-ai/xugo/ext"
	"github.com/stretchr/testify/require"
)

// TestSharedFactors: the two sides of a comparison are read by the factors
// of each base — up to the order and the grouping of the products, a base
// under the part of its exponent both sides hold, a literal never shared —
// and a side that is one of the other's factors leaves the empty product,
// 1.
func TestSharedFactors(t *testing.T) {
	x, y, z, w, n := numVar("x"), numVar("y"), numVar("z"), numVar("w"), numVar("n")
	two := Numeral(2)
	spell := func(factors []Term) string { return ext.PrintTerm(natDomain.productOf(factors)) }
	for _, row := range []struct {
		name                string
		l, r                Term
		shared, left, right Term
	}{
		{"a left factor", star(x, y), star(x, z), x, y, z},
		{"the factor on opposite sides", star(x, y), star(z, x), x, y, z},
		{"another grouping", star(star(x, y), w), star(w, star(x, z)), star(x, w), y, z},
		{"a repeated factor, shared once", star(x, x), star(x, y), x, x, y},
		{"a repeated factor, shared twice", star(star(x, x), y), star(x, star(z, x)), star(x, x), y, z},
		{"a square against two factors", star(star(x, y), z), star(natPow(w, 2), x), x, star(y, z), star(w, w)},
		{"a power and a lower power of its base", natPow(x, 1000), star(natPow(x, 850), y), natPow(x, 850), natPow(x, 150), y},
		{"a power and its base", natPow(x, 3), star(x, y), x, star(x, x), y},
		{"two powers at symbolic exponents", expT(x, n), expT(x, plus(n, Numeral(1))), expT(x, n), Numeral(1), x},
		{"exponents as their author spelled them", expT(x, star(plus(n, Numeral(1)), w)), expT(x, star(n, w)),
			expT(x, star(n, w)), expT(x, w), Numeral(1)},
		{"a literal to a literal exponent is a coefficient", star(natPow(two, 3), x), star(natPow(two, 5), x),
			x, natPow(two, 3), natPow(two, 5)},
		{"powers of two bases", star(natPow(x, 5), natPow(y, 2)), star(natPow(y, 7), natPow(x, 3)),
			star(star(star(star(x, x), x), y), y), star(x, x), star(star(star(star(y, y), y), y), y)},
		{"the other side's own factor", star(x, y), x, x, y, Numeral(1)},
		{"a literal is a coefficient", star(two, star(x, y)), star(two, star(x, z)), x, star(two, y), star(two, z)},
	} {
		shared, left, right := natDomain.sharedFactors(row.l, row.r)
		require.Equal(t, ext.PrintTerm(row.shared), spell(shared), "%s: the shared factors", row.name)
		require.Equal(t, ext.PrintTerm(row.left), spell(left), "%s: what is left of the left side", row.name)
		require.Equal(t, ext.PrintTerm(row.right), spell(right), "%s: what is left of the right side", row.name)
	}
	shared, _, _ := natDomain.sharedFactors(star(x, y), star(z, w))
	require.Empty(t, shared, "two products with no factor in common share none")
	shared, _, _ = natDomain.sharedFactors(star(two, y), star(two, z))
	require.Empty(t, shared, "a literal alone is not a shared factor")
}
