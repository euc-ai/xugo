package relative_primes

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/registry"
)

// FiniteLogAbsLaws — the logarithmic absolute value at a prime P of a number
// field sends the rational prime p under P to −log p, and a nonzero element
// lies in the localization at P exactly when its value is at most zero. The
// value is minus the order at P times the positive constant log p / e(P): p
// has order e(P), and the localization holds the elements of nonnegative
// order.
var FiniteLogAbsLaws = finiteLogAbsLawsThm{family.Add(registry.ProofEntry{
	Name: "FiniteLogAbsLaws",
	Key:  "prop_d58ed26133a47cfc",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"x ∈ K.carrier",
			"x ≠ &0",
		},
		Conclusion: "nf_log_abs(K, P, complex_of_real(&nf_below(K, P))) = -log(&nf_below(K, P)) ∧ " +
			"(x ∈ nf_localized(K, K, P) ⇔ nf_log_abs(K, P, x) ≤ &0)",
	},
		func(
			a *Argument,
			K *Expr[FieldOps[Complex]],
			P *Expr[Set[Complex]],
			x *Expr[Complex],
			host, prime, xInK, xNonzero Fact,
		) {
			below := a.TermAs[Nat]("nf_below(K, P)")
			pInC := a.TermAs[Complex]("complex_of_real(&nf_below(K, P))")
			xOrder := a.TermAs[Int]("nf_order(K, P, x)")
			place := GroupPremises(host, prime, number_field_places.FinitePlaceData.At(K, P))
			ramification := a.Have(
				"the rational prime p under P has order e(P) at P",
				"nf_order(K, P, complex_of_real(&nf_below(K, P))) = &nf_e(K, P)",
				ByArith(
					place,
					nat_prime.PrimeAtLeastTwo.At(below),
					number_field_places.NaturalScalarInIntegers.At(K, below),
					number_field_places.HostOperations.At(K),
					number_field_places.IntegralOrder.At(K, P, pInC),
					number_field_places.NfEDef.At(K, P),
					int_embed.NumOfIntSection.At(a.TermAs[Int]("nf_order(K, P, complex_of_real(&nf_below(K, P)))"))))
			scale := a.Have(
				"log p / e(P) is positive",
				"&0 < log(&nf_below(K, P)) / &nf_e(K, P)",
				ByArith(
					place,
					nat_prime.PrimeAtLeastTwo.At(below),
					real_exp_log.LogPos.At(a.TermAs[Real]("&nf_below(K, P)"))))
			sign := a.Have(
				"x has value at most zero exactly when its order is nonnegative",
				"nf_log_abs(K, P, x) ≤ &0 ⇔ &0 ≤ real_of_int(nf_order(K, P, x))",
				ByArith(scale, number_field_places.NfLogAbsDef.At(K, P, x)))
			a.Do(SplitConjAll(
				Case(
					"p has order e(P), so its value is −log p",
					ByArith(
						place,
						ramification,
						number_field_places.NfLogAbsDef.At(K, P, pInC),
						real_int.OfNumBridge.At(a.TermAs[Nat]("nf_e(K, P)")))),
				Case(
					"the localization holds the elements of nonnegative order",
					By(
						Normalized,
						host,
						prime,
						xInK,
						xNonzero,
						number_field_places.HostOperations.At(K),
						LocalizationByOrder.At(K, P, x),
						sign,
						real_int.LessEqBridge.At(a.TermAs[Int]("int_of_num(0)"), xOrder),
						real_int.OfNumBridge.At(a.TermAs[Nat]("0"))))))
		}),
})}
