package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_product"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/registry"
)

// RawWidthBound — the coefficient of the hundredth power depends only
// on the fixed primes. Each of the two contributions from the splitting
// prime is bounded by the logarithm of its original power.
var RawWidthBound = rawWidthBoundThm{family.Add(registry.ProofEntry{
	Name: "RawWidthBound",
	Key:  "prop_8cdd6305327357cb",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). ∀x:real. ∀G:num. ∀F:set(num). ∀p d a₁ a₂ n:num. ∀δ:complex.",
		Hypotheses: []string{
			"nf_host(E)",
			"digit_frame(E, x, G, F, p, d, a₁, a₂, δ)",
			"1 ≤ G",
		},
		Conclusion: "&0 ≤ «width» ∧ «width» ≤ (&3 + &2 * log(&«P»)) * &G ^ 100",
		Abbrev: Abbrev{
			{Name: "P", Text: "Π_{q∈F} q"},
			{Name: "k", Text: "a₁ - n * (2 * window_far_leaves(x))"},
			{Name: "H", Text: "raw_modulus(x, F, p, a₁, a₂, n)"},
			{Name: "width", Text: "raw_width(G, p, d, «H»)"},
		},
	},
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			x *Expr[Real],
			G *Expr[Nat],
			F *Expr[Set[Nat]],
			p, d, a1, a2, n *Expr[Nat],
			δ *Expr[Complex],
			host, frame, large Fact,
		) {
			data := a.Unfolded(frame, DigitFrameDef)
			prime := a.Have(
				"A splitting prime is an unramified rational prime",
				"nat_prime(p)",
				By(data, number_field_places.NfSplitDef.At(E, p), number_field_places.NfUnramifiedDef.At(E, p)))
			factors := a.Have(
				"Each fixed prime is at least two",
				"∀q:num. q ∈ F ⇒ 2 ≤ q",
				By(data, nat_prime.PrimeAtLeastTwo))
			product := a.Have(
				"The product is at least one even for the empty set",
				"1 ≤ «P»",
				ByArith(
					data,
					factors,
					nat_product.NatProductLowerBound.At(F, a.TermAs[Fun[Nat, Nat]]("λq:num. q"), a.TermAs[Nat]("2"))))
			bases := a.Have(
				"Both bases are at least one",
				"&1 ≤ &p ∧ &1 ≤ &«P»",
				ByArith(prime, product, nat_prime.PrimeAtLeastTwo.At(p)))
			splitPrime := a.TermAs[Real]("&p")
			fixedPrimes := a.TermAs[Real]("&«P»")
			signs := a.Have(
				"Their logarithms are nonnegative",
				"&0 ≤ log(&p) ∧ &0 ≤ log(&«P»)",
				By(bases, real_exp_log.LogNonneg.At(splitPrime), real_exp_log.LogNonneg.At(fixedPrimes)))
			modulus := a.Have(
				"Factor the modulus at the remaining exponent",
				"&«H» = &p ^ «k» * &«P» ^ a₂",
				ByArith(RawModulusDef.At(x, F, p, a1, a2, n)))
			positive := a.Have(
				"Both bases lie in the logarithm's domain",
				"&0 < &p ∧ &0 < &«P»",
				ByArith(bases))
			k := a.TermAs[Nat]("«k»")
			powers := a.Have(
				"Both factors stay positive when an exponent vanishes",
				"&0 < &p ^ «k» ∧ &0 < &«P» ^ a₂",
				By(positive, real_pow.PowPos.At(splitPrime, k), real_pow.PowPos.At(fixedPrimes, a2)))
			logarithm := a.Have(
				"Separate the contributions of the splitting prime and the fixed primes",
				"log(&«H») = &«k» * log(&p) + &a₂ * log(&«P»)",
				By(
					modulus,
					positive,
					powers,
					real_exp_log.LogMul.At(a.TermAs[Real]("&p ^ «k»"), a.TermAs[Real]("&«P» ^ a₂")),
					real_exp_log.LogPow.At(splitPrime, k),
					real_exp_log.LogPow.At(fixedPrimes, a2)))
			size := a.Have(
				"The frame bounds the positive digit count by the batch size after scaling by the degree",
				"0 < d ∧ 4 * nf_degree(E) * d ≤ calibration_batch(G)",
				By(data))
			fraction := a.Have(
				"The digit count contributes at most one copy of the logarithm",
				"&0 ≤ &d / &calibration_batch(G) ∧ &d / &calibration_batch(G) ≤ &1",
				ByArith(host, size, number_field_places.DegreePositive.At(E)))
			weights := a.Have(
				"Read the exponent bounds from the frame",
				"&G ^ 100 ≤ &a₁ * log(&p) ∧ &a₁ * log(&p) ≤ &3 / &2 * &G ^ 100 ∧ a₂ ≤ 2 * G ^ 99",
				By(data))
			exponents := a.Have(
				"The original exponent is positive and truncation can only decrease it",
				"«k» ≤ a₁ ∧ 1 ≤ a₁",
				ByArith(weights, large, real_pow.OneLessEqPow.At(a.TermAs[Real]("&G"), a.TermAs[Nat]("100"))))
			auxiliary := a.Have(
				"Twice the original exponent covers both terms involving the splitting prime",
				"(&d / &calibration_batch(G) + &«k») * log(&p) ≤ &3 * &G ^ 100",
				ByArith(fraction, exponents, signs, weights))
			fixedExponent := a.Have(
				"Use the same power of G for the fixed primes",
				"&a₂ ≤ &2 * &G ^ 100",
				ByArith(weights, large))
			fixed := a.Have(
				"Multiply the exponent bound by the fixed logarithm",
				"&a₂ * log(&«P») ≤ &2 * log(&«P») * &G ^ 100",
				ByArith(signs, fixedExponent))
			a.Show(
				"Add the two nonnegative contributions to the width",
				ByArith(
					fraction,
					signs,
					logarithm,
					auxiliary,
					fixed,
					RawWidthDef.At(G, p, d, a.TermAs[Nat]("«H»"))))
		}),
})}
