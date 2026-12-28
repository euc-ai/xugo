package engine

import (
	"testing"

	"github.com/stretchr/testify/require"
)

// TestByArith_PowersInMonomials: a power is one factor of its monomial
// whatever its exponent (omega's monomial.go), so powers of one base
// multiply by adding exponents, a power of a power multiplies them, and no
// exponent is past the reading. The rows are the steps a chapter met and
// closed by citing an exponent law — certified_separator's label bounds
// among them — at literal exponents past the 32 factors a power used to be
// unrolled to, over ℕ and ℝ, over an atom, a product and a sum.
func TestByArith_PowersInMonomials(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	q := []string{"strip_quant"}
	qi := []string{"strip_quant", "strip_imp"}
	runByArithRows(t, byArithEngine(t), []byArithRow{
		{"P¹⁰⁰·P⁵⁰", "∀P:num. P ^ 100 * P ^ 50 = P ^ 150", q, nil},
		{"(P¹⁰)⁵", "∀P:num. (P ^ 10) ^ 5 = P ^ 50", q, nil},
		{"(P⁵)²⁰", "∀P:num. (P ^ 5) ^ 20 = P ^ 100", q, nil},
		{"P²⁰·P¹³, one past the old unrolling", "∀P:num. P ^ 20 * P ^ 13 = P ^ 33", q, nil},
		{"P¹⁵⁰·P⁸⁵⁰", "∀P:num. P ^ 150 * P ^ 850 = P ^ 1000", q, nil},
		{"a product's power", "∀P Q:num. (P * Q) ^ 300 = P ^ 300 * Q ^ 300", q, nil},
		{"a sum too large to expand, as a base",
			"∀M n:num. (M + n + 2) ^ 100 * (M + n + 2) ^ 50 = (M + n + 2) ^ 150", q, nil},
		{"a power of that base's power", "∀M n:num. ((M + n + 2) ^ 10) ^ 5 = (M + n + 2) ^ 50", q, nil},
		{"a sum's eighth power by fourth powers", "∀a b:num. (a + b) ^ 8 = (a + b) ^ 4 * (a + b) ^ 4", q, nil},
		{"a literal base past the bound a power is computed to", "10 ^ 600 * 10 ^ 400 = 10 ^ 1000", nil, nil},
		{"over ℝ", "∀x:real. x ^ 20 * x ^ 13 = x ^ 33", q, nil},
		{"over ℝ, a hundred", "∀x y:real. (x * y) ^ 100 * x ^ 50 = x ^ 150 * y ^ 100", q, nil},
		{"over ℤ", "∀u:int. u ^ 100 * u ^ 50 = u ^ 150", q, nil},
		{"a bound scaled by a power", "∀P Q:num. Q ^ 20 ≤ P ^ 100 ⇒ Q ^ 20 * P ^ 50 ≤ P ^ 150", qi, []int{0}},
		{"a bound raised by a power that is at least one", "∀P:num. 1 ≤ P ^ 850 ⇒ P ^ 150 ≤ P ^ 1000", qi, []int{0}},
		{"the label bound's last step",
			"∀P Q:num. Q ^ 20 ≤ P ^ 100 ∧ 1 ≤ P ^ 850 ⇒ Q ^ 20 * (P ^ 10) ^ 5 ≤ P ^ 1000", qi, []int{0}},
	})
}

// TestByArith_SymbolicExponents: a power at a symbolic exponent is its
// base's factor under the exponent's normal form over num, so the exponent
// laws need no cite: exponents equal by num's own ring are one exponent,
// they add under a product and multiply under a power, a product's power
// distributes, and a literal base keeps the literal part of its exponent
// as a coefficient. Exponents equal only under the hypotheses are met by
// the close's last reading (omega's atom_arguments.go).
func TestByArith_SymbolicExponents(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	q := []string{"strip_quant"}
	qi := []string{"strip_quant", "strip_imp"}
	runByArithRows(t, byArithEngine(t), []byArithRow{
		{"exponents equal by num's ring", "∀x n:num. x ^ (n + 1 + 1) = x ^ (n + 2)", q, nil},
		{"exponents commuted", "∀x m n:num. x ^ (m + n) = x ^ (n + m)", q, nil},
		{"the step law", "∀x n:num. x * x ^ n = x ^ (n + 1)", q, nil},
		{"the step law at suc", "∀x n:num. x * x ^ n = x ^ suc(n)", q, nil},
		{"the sum law", "∀x m n:num. x ^ m * x ^ n = x ^ (m + n)", q, nil},
		{"a literal base's step", "∀n:num. 2 * 2 ^ n = 2 ^ (n + 1)", q, nil},
		{"a literal base's doubling", "∀n:num. 2 ^ n + 2 ^ n = 2 ^ (n + 1)", q, nil},
		{"a power of a power", "∀x m n:num. (x ^ m) ^ n = x ^ (m * n)", q, nil},
		{"a power of a product", "∀x y n:num. (x * y) ^ n = x ^ n * y ^ n", q, nil},
		{"over ℝ, the step law", "∀x:real. ∀n:num. x * x ^ n = x ^ (n + 1)", q, nil},
		{"over ℝ, the sum law", "∀x:real. ∀m n:num. x ^ m * x ^ n = x ^ (m + n)", q, nil},
		{"over ℝ, a power of a product", "∀x y:real. ∀n:num. (x * y) ^ n = x ^ n * y ^ n", q, nil},
		{"over ℤ, the step law", "∀u:int. ∀n:num. u * u ^ n = u ^ (n + 1)", q, nil},
		{"a bound carried one step", "∀x:real. ∀n:num. &0 ≤ x ∧ x ^ n ≤ &5 ⇒ x ^ (n + 1) ≤ &5 * x", qi, []int{0}},
		{"exponents equal under a bound", "∀k w:num. k ≤ w ⇒ 2 ^ (k + (w - k)) = 2 ^ w", qi, []int{0}},
		{"a word split at a bit", "∀k w:num. k ≤ w ⇒ 2 ^ k * 2 ^ (w - k) = 2 ^ w", qi, []int{0}},
	})
}

// TestByArith_PowerEquationsAndCasts: what reads a power as a factor reads
// it so wherever a product was read by its factors. An equation between
// two monomials holds at every monomial a side of it divides (omega's
// monomial_congruence.go); a cast of a power is the power of the cast, so
// a product of such casts and the cast of the product's power are one
// monomial (cast_basis.go); and the inverse of a power is the product of
// the inverses of the factors its exponent unrolls to, so a quotient by a
// power is cleared factor by factor (quotient_basis.go). The first rows
// are the steps of disk_compression and dirichlet_l_function that rest on
// each.
func TestByArith_PowerEquationsAndCasts(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	q := []string{"strip_quant"}
	qi := []string{"strip_quant", "strip_imp"}
	runByArithRows(t, byArithEngine(t), []byArithRow{
		{"the excess of two powers over two, factored",
			"∀t:real. ∀i j n:num. t ^ n = t ^ i * t ^ (n - i) ∧ t ^ (n - 1) = t ^ i * t ^ (n - 1 - i) ∧ " +
				"t ^ j = t ^ n * t ^ (n - 1 - i) ⇒ " +
				"t ^ i + t ^ j - t ^ n - t ^ (n - 1) = t ^ i * (&1 - t ^ (n - i)) * (&1 - t ^ (n - 1 - i))", qi, []int{0}},
		{"a power equation times a cofactor",
			"∀x y:real. ∀a b c:num. x ^ c = x ^ a * x ^ b ⇒ y * x ^ a * x ^ b = y * x ^ c", qi, []int{0}},
		{"a power equation times a power",
			"∀x:real. ∀a b c d:num. x ^ c = x ^ a * x ^ b ⇒ x ^ a * x ^ d * x ^ b = x ^ c * x ^ d", qi, []int{0}},
		{"the same over ℕ",
			"∀x a b c d:num. x ^ c = x ^ a * x ^ b ⇒ x ^ a * x ^ d * x ^ b = x ^ c * x ^ d", qi, []int{0}},
		{"the same over ℤ",
			"∀u:int. ∀a b c d:num. u ^ c = u ^ a * u ^ b ⇒ u ^ a * u ^ d * u ^ b = u ^ c * u ^ d", qi, []int{0}},
		{"a product of powers of two, each under its cast",
			"∀h E H:num. ∀c Z p q:real. " +
				"real_of_num(2) ^ h * real_of_num(2) ^ E * real_of_num(2) ^ (H - (h + E)) = real_of_num(2) ^ H ⇒ " +
				"c * p - c * q - &2 ^ h * (&2 ^ E * c * Z * &2 ^ (H - (h + E))) = c * (p - q - &2 ^ H * Z)", qi, []int{0}},
		{"a scaled equation of powers of two",
			"∀a b B:num. ∀Q S z:real. &2 ^ a * (&2 ^ b * Q) = &2 ^ a * (S + &2 ^ B * z) ⇒ " +
				"&2 ^ (a + b) * Q = &2 ^ a * S + &2 ^ (B + a) * z", qi, []int{0}},
		{"casts of powers multiply", "∀a b:num. ∀x:real. x * &(2 ^ (a + b)) = x * &(2 ^ a) * &(2 ^ b)", q, nil},
		{"a cast of a square", "∀x:num. ∀y:real. y * &(x ^ 2) = y * &x * &x", q, nil},
		{"over ℤ, casts of powers multiply",
			"∀a b:num. ∀x:int. x * int_of_num(2 ^ (a + b)) = x * int_of_num(2 ^ a) * int_of_num(2 ^ b)", q, nil},
		{"a power of two beside a real", "∀x:real. ∀n:num. x * &2 ^ (n + 1) = &2 * x * &2 ^ n", q, nil},
		{"a bound scaled by a cast of a power", "∀x n:num. ∀y:real. y ≤ &1 ⇒ y * &(x ^ n) ≤ &(x ^ n)", qi, []int{0}},
		{"a bound scaled by a power of two", "∀n:num. ∀y:real. y ≤ &1 ⇒ y * &2 ^ n ≤ &2 ^ n", qi, []int{0}},
		{"a nonnegative multiple of a cast of a power", "∀x n:num. ∀y:real. &0 ≤ y ⇒ &0 ≤ y * &(x ^ n)", qi, []int{0}},
		{"two errors over powers of two",
			"∀A w:num. (real_of_num(2) ^ ((A + 1) * w) = real_of_num(2) ^ (A * w) * real_of_num(2) ^ w ∧ " +
				"real_of_num(2) ^ (A * w + 1) = real_of_num(2) ^ (A * w) * real_of_num(2) ^ 1 ∧ " +
				"real_of_num(2) ^ 1 ≤ real_of_num(2) ^ w) ∧ real_of_num(0) < real_of_num(2) ^ (A * w) ⇒ " +
				"real_of_num(1) / real_of_num(2) ^ ((A + 1) * w) + real_of_num(1) / real_of_num(2) ^ (A * w + 1) ≤ " +
				"real_of_num(1) / real_of_num(2) ^ (A * w)", qi, []int{0}},
		{"quotients by powers of one base",
			"∀x:real. ∀a b:num. &0 < x ^ a ∧ &2 ≤ x ^ b ⇒ &1 / x ^ (a + b) + &1 / (&2 * x ^ a) ≤ &1 / x ^ a", qi, []int{0}},
		{"a quotient by a product of powers", "∀x:real. ∀a b:num. &1 / x ^ (a + b) = &1 / x ^ a * (&1 / x ^ b)", q, nil},
	})
}

// TestByArith_EquationsAtMultiples: an equation that holds a product is
// read at every monomial the product divides, both sides times the
// cofactor, whatever its other side is — a number, a sum, another
// monomial — and at a structure ring as at a number carrier (omega's
// monomial_congruence.go, structure_ring.go equationsAtMultiples). The
// first row is plane_norm's step from `c² = 1`, the complex rows are
// lattice_poisson's from `i² = −1`.
func TestByArith_EquationsAtMultiples(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	qi := []string{"strip_quant", "strip_imp"}
	runByArithRows(t, byArithEngine(t), []byArithRow{
		{"a square that is one, under a product",
			"∀c y:real. c * c = &1 ⇒ c * y * -c = -y", qi, []int{0}},
		{"stated as a product, met as a power",
			"∀c y:real. c * c = &1 ⇒ y = c ^ 2 * y", qi, []int{0}},
		{"stated as a power, met as a product",
			"∀c y:real. c ^ 2 = &1 ⇒ c * y * -c = -y", qi, []int{0}},
		{"a product inside a higher power",
			"∀c y:real. c * c = &1 ⇒ c ^ 3 * y = c * y", qi, []int{0}},
		{"a product that equals a sum",
			"∀c d y:real. c * c = d + &1 ⇒ c * y * c = d * y + y", qi, []int{0}},
		{"a product of two bases",
			"∀c d y:real. c * d = &1 ⇒ d * y * c = y", qi, []int{0}},
		{"a sum that equals a product, times a cofactor",
			"∀p r u v e:real. p + r = u * v ⇒ (p + r) * e = u * v * e", qi, []int{0}},
		{"under an ordering",
			"∀c y z:real. c * c = &1 ∧ y ≤ z ⇒ c * y * c ≤ z", qi, []int{0}},
		{"over ℤ",
			"∀c y:int. c * c = int_of_num(1) ⇒ c * y * c = y", qi, []int{0}},
		{"over ℕ",
			"∀c y:num. c * c = 1 ⇒ c * y * c = y", qi, []int{0}},
		{"over ℂ, the square of −iy",
			"∀y:real. complex_mul(complex_i, complex_i) = complex_neg(complex_of_real(&1)) ∧ " +
				"complex_of_real(y * y) = complex_mul(complex_of_real(y), complex_of_real(y)) ⇒ " +
				"complex_mul(complex_mul(complex_neg(complex_i), complex_of_real(y)), complex_mul(complex_neg(complex_i), complex_of_real(y))) = " +
				"complex_neg(complex_of_real(y * y))", qi, []int{0}},
		{"over ℂ, i² times a square",
			"∀z:complex. complex_mul(complex_i, complex_i) = complex_neg(complex_of_real(&1)) ⇒ " +
				"complex_add(complex_mul(complex_mul(complex_i, z), complex_mul(complex_i, z)), complex_mul(z, z)) = complex_of_real(&0)", qi, []int{0}},
		{"over ℂ, a sum that equals a product, times a cofactor",
			"∀p r u v e:complex. complex_add(p, r) = complex_mul(u, v) ⇒ " +
				"complex_mul(complex_add(p, r), e) = complex_mul(complex_mul(u, v), e)", qi, []int{0}},
	})
}

// TestByArith_PowersNotIdentified: what the readings do not say. Two
// powers at exponents that differ, or of bases that differ, are two
// unknowns; exponents that are equal under no hypothesis are not made so.
func TestByArith_PowersNotIdentified(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	e := byArithEngine(t)
	idx := func(i int) *int { return &i }
	q := []string{"strip_quant"}
	qi := []string{"strip_quant", "strip_imp"}
	for _, row := range []struct {
		stmt   string
		strips []string
		why    string
	}{
		{"∀P:num. P ^ 100 * P ^ 50 = P ^ 151", q, "false at P = 2"},
		{"∀x m n:num. x ^ m = x ^ n", q, "false at x = 2, m = 0, n = 1"},
		{"∀x y n:num. x ^ n = y ^ n", q, "false at x = 1, y = 2, n = 1"},
		{"∀x m n:num. (x ^ m) ^ n = x ^ (m + n)", q, "false at x = 2, m = 2, n = 2"},
		{"∀k w:num. 2 ^ k * 2 ^ (w - k) = 2 ^ w", q, "false at k = 1, w = 0"},
		{"∀k w:num. w ≤ k ⇒ 2 ^ k * 2 ^ (w - k) = 2 ^ w", qi, "false at k = 1, w = 0"},
		{"∀x y:real. ∀a b c:num. x ^ c = x ^ a * x ^ b ⇒ y * x ^ a = y * x ^ c", qi, "false at x = 2, a = 0, b = c = 1, y = 1"},
		{"∀n:num. ∀y:real. y ≤ &1 ⇒ y * &2 ^ n ≤ &2 ^ (n + 1) - &2", qi, "false at n = 0, y = 1"},
		{"∀x:real. ∀a b:num. &1 / x ^ (a + b) = &1 / x ^ a + &1 / x ^ b", q, "false at x = 1"},
		{"∀c y:real. c * c = &1 ⇒ c * y = y", qi, "false at c = -1, y = 1"},
		{"∀x a u:real. x * x = a ⇒ x * u = a * u", qi, "false at x = 2, a = 4, u = 1"},
		{"∀z:complex. complex_mul(complex_i, complex_i) = complex_neg(complex_of_real(&1)) ⇒ complex_mul(complex_i, z) = complex_neg(z)", qi, "false at z = 1"},
	} {
		var hyps []ByHypSpec
		if len(row.strips) == 2 {
			hyps = []ByHypSpec{{HypIndex: idx(0)}}
		}
		res := byArithOutcome(t, e, row.stmt, row.strips, hyps)
		require.False(t, res.Success, "%s closed, and it is %s", row.stmt, row.why)
		for _, d := range res.Diagnostics {
			require.NotContains(t, d.Message, "Should not happen", "the kernel refused a step the closer built")
		}
	}
}
