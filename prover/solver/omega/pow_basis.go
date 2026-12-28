package omega

// The pow basis: a power is read as the monomial it denotes, so a power
// and a written-out product meet as one unknown in the linear layer instead
// of standing as two unrelated atoms: `real_pow(x, 2)` is `x * x`, and
// `x * real_pow(x, n)` is `real_pow(x, n + 1)` (monomial.go).
//
// A literal exponent auto-unfolds only up to c ≤ 1 in the simp step
// (real_ops.go realPowSimp, int.go intPowSimp): a complex base to a high power
// explodes the TERM, and the corpus wants `real_pow(x, 2)` left as written.
// Reading it in the basis costs no term growth at all — only the linear form
// is read — so the pow handlers (sign, base and exponent monotonicity, the
// of_num bridge) go on meeting the spelling the author wrote, while linarith
// stops seeing `real_pow(x, 2) ≤ y` and `x * x ≤ y` as facts about different
// things.
//
// The proof half is each ring's: the unfolds at zero and at one (powUnfold),
// the law of a sum of exponents (powAdd), which two powers of one base
// multiply by and a literal power is squared along, and, for a symbolic
// exponent over a power or over a product, the laws of a power's power and of
// a product's power (powPow, mulPow). ℤ's bundle has no law of a product's
// power: int_pow.MulPow is proved through ℤ's own arithmetic, which a law of
// that arithmetic cannot rest on.
//
// The wiring is an init rather than a struct literal because each ring names
// its own domain: naming the ring back inside the domain's literal would be an
// initialization cycle (the same reason polyMul is wired here-style).
func init() {
	natRing.powUnfold, natRing.powAdd = natPowChainUnfold, powAdd
	natRing.powPow, natRing.mulPow = natPowPow, natMulPow
	natRing.powZero, natRing.powOne = natPowZero, natPowOne
	natDomain.powerOfPower, natDomain.powerOfProduct = true, true

	realRing.powUnfold, realRing.powAdd = realPowUnfold, realPowAdd
	realRing.powPow, realRing.mulPow = realPowPow, realMulPow
	realDomain.powerOfPower, realDomain.powerOfProduct = true, true

	intRing.powUnfold, intRing.powAdd = intPowUnfold, intPowAdd
	intRing.powPow = intPowPow
	intDomain.powerOfPower = true
}
