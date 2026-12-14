// definitions.go — the reciprocal roots of the numerator of a curve, and the Weil
// conjectures as one predicate on a point-count function, so that the chapter
// states the package once and its theorems say where it holds.

package weil_curve

import (
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/formal_series"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	_ "github.com/euc-ai/xugo/library/proofs/complex/finite_spectrum"
	_ "github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// CurveReciprocalRootsDef — curve_reciprocal_roots(R, k, A₀, A₁, A₀₁, a): a is an
// indexed family of 2g nonzero complex numbers, g the genus of the curve, whose
// reciprocal product, the product of the factors 1 − a(i)T, is the numerator of
// its zeta function read in ℂ. A root is listed as often as its multiplicity, so
// the roots are the reciprocals of the numerator's zeros.
var CurveReciprocalRootsDef = curveReciprocalRootsDefThm{family.Define(registry.DefEntry{
	Name:  "CurveReciprocalRootsDef",
	Key:   "prop_d1317d716ed21e0d",
	Const: "curve_reciprocal_roots",
	Type:  "ring_ops(A) → set(A) → set(A) → set(A) → set(A) → (num → complex) → bool",
	Equations: []string{
		"∀R:ring_ops(A). ∀k A₀ A₁ A₀₁:set(A). ∀a:(num → complex). " +
			"    curve_reciprocal_roots(R, k, A₀, A₁, A₀₁, a) ⇔ " +
			"    (∀i:num. i < 2 * curve_genus(R, k, A₀, A₁, A₀₁) ⇒ a(i) ≠ complex_of_real(real_of_num(0))) ∧ " +
			"    (λn:num. complex_of_real(real_of_int(curve_zeta_numerator(R, k, A₀, A₁, A₀₁, n)))) = " +
			"    reciprocal_product(2 * curve_genus(R, k, A₀, A₁, A₀₁), a)",
	},
})}

// WeilConjecturesDef — weil_conjectures(q, g, N, P): the integer polynomial P is the
// Weil numerator for the point counts N of a curve of genus g over a field of q
// elements. P has constant term one, degree 2g and top coefficient q^g; (1 − T)(1 − qT)
// times the formal exponential of Σ N(m) T^m / m is P read in ℝ; the coefficients of P
// are reciprocal; P read in ℂ is the product of 2g factors 1 − a_i T whose a_i have
// modulus √q and whose power sums are q^m + 1 − N(m); and N(m) lies within 2g·√(q^m)
// of q^m + 1.
var WeilConjecturesDef = weilConjecturesDefThm{family.Define(registry.DefEntry{
	Name:  "WeilConjecturesDef",
	Key:   "prop_1e527dad9450bc35",
	Const: "weil_conjectures",
	Type:  "num → num → (num → num) → (num → int) → bool",
	Reading: "N is read at positive m only: its value at zero is no part of " +
		"the predicate, so two count functions agreeing on the positive integers " +
		"satisfy it together (WeilConjecturesOfAgreeingCounts). No hypothesis is " +
		"placed on q; for a curve q is the size of its finite field of constants.",
	Abbrev: Abbrev{
		{Name: "1−T", Text: "vec_sub(real_sub, " +
			"    basis_vector(real_of_num(0), real_of_num(1), 0), " +
			"    basis_vector(real_of_num(0), real_of_num(1), 1))"},
		{Name: "1−qT", Text: "vec_sub(real_sub, " +
			"    basis_vector(real_of_num(0), real_of_num(1), 0), " +
			"    vec_scalar_mul(real_mul, real_of_num(q), basis_vector(real_of_num(0), real_of_num(1), 1)))"},
		{Name: "expOfCounts", Text: "formal_exp_zero(real_ring, " +
			"    λm:num. COND(m = 0, real_of_num(0), real_of_num(N(m)) / real_of_num(m)))"},
	},
	Equations: []string{
		"∀q g:num. ∀N:(num → num). ∀P:(num → int). " +
			"    weil_conjectures(q, g, N, P) ⇔ " +
			"    polynomial_over(int_of_num(0), 𝕌, P) ∧ " +
			"    P(0) = int_of_num(1) ∧ " +
			"    polynomial_degree(int_of_num(0), P) = 2 * g ∧ " +
			"    P(2 * g) = int_of_num(q) ^ g ∧ " +
			"    polynomial_mul(real_add, " +
			"        real_of_num(0), " +
			"        real_mul, " +
			"        polynomial_mul(real_add, real_of_num(0), real_mul, «1−T», «1−qT»), " +
			"        «expOfCounts») = " +
			"    (λn:num. real_of_int(P(n))) ∧ " +
			"    (∀j:num. j ≤ 2 * g ⇒ int_of_num(q) ^ g * P(j) = int_of_num(q) ^ j * P(2 * g - j)) ∧ " +
			"    (∃a:(num → complex). " +
			"        (λn:num. complex_of_real(real_of_int(P(n)))) = reciprocal_product(2 * g, a) ∧ " +
			"        (∀i:num. i < 2 * g ⇒ complex_abs(a(i)) = real_sqrt(real_of_num(q))) ∧ " +
			"        (∀m:num. " +
			"            0 < m ⇒ " +
			"            complex_of_real(real_of_num(N(m))) = " +
			"            complex_sub(complex_of_real(real_of_num(q ^ m + 1)), " +
			"                finite_power_sum(2 * g, a, m)))) ∧ " +
			"    (∀m:num. " +
			"        0 < m ⇒ " +
			"        real_abs(real_of_num(N(m)) - real_of_num(q ^ m + 1)) ≤ " +
			"        real_of_num(2 * g) * real_sqrt(real_of_num(q ^ m)))",
	},
})}
