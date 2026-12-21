package rational_double_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/phase_schedule"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/rational_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/short_row"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/int_num/quadratic_residue"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/nat_num/prime_asymptotics"
	"github.com/euc-ai/xugo/library/proofs/nat_num/prime_distribution"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/registry"
)

var SquarePlusOneBelowTarget = squarePlusOneBelowTargetThm{family.Add(registry.ProofEntry{
	Name: "SquarePlusOneBelowTarget",
	Key:  "prop_5b64295da926eab",
	Reading: "For an even number A > 0 and a target t with exp(t/2) ≥ 2·(A + 1) there is a " +
		"multiple n of A such that log(n² + 1) is at most t and falls short of it by at most 4·(A + " +
		"1)·exp(−t/2). Every prime factor of n² + 1 is congruent to 1 modulo 4 and does not divide A.",
	Deps: []registry.EntryLike{
		real_archimedean.NaturalFloor,
		real_exp_log.LogLessIff,
		real_exp_log.ExpTangent,
		quadratic_residue.LegendreMinusOne,
		nat_prime.PrimeOddUnlessTwo,
	},
	Build: family.Card(Statement{
		Binders: "∀A:num. ∀t:real.",
		Hypotheses: []string{
			"0 < A",
			"2 ∣ A",
			"&2 * (&A + &1) ≤ exp(t / &2)",
		},
		Conclusion: "∃n:num. " +
			"    0 < n ∧ " +
			"    A ∣ n ∧ " +
			"    log(&(n ^ 2 + 1)) ≤ t ∧ " +
			"    t ≤ log(&(n ^ 2 + 1)) + &4 * (&A + &1) * exp(-(t / &2)) ∧ " +
			"    (∀p:num. nat_prime(p) ∧ p ∣ n ^ 2 + 1 ⇒ p ≡ 1 (mod 4) ∧ ¬(p ∣ A))",
	},
		"Put r = exp(t/2) and let n be the largest multiple of A that is at most r − 1, so that r − 1 "+
			"− A < n ≤ r − 1 and n > r/2. Then n² + 1 ≤ r², and t − log(n² + 1) < 2·log(r/n) ≤ 2·(r − n)/n "+
			"< 4·(A + 1)/r. A prime p dividing n² + 1 does not divide n, hence not A; it is odd because n "+
			"is even, and n² ≡ −1 modulo p makes −1 a square modulo p, which forces p ≡ 1 modulo 4."),
})}

var RationalFillerPartitionSupply = rationalFillerPartitionSupplyThm{family.Add(registry.ProofEntry{
	Name: "RationalFillerPartitionSupply",
	Key:  "prop_8a68d60c29e9c6b7",
	Reading: "For the rational field with the Gaussian field as coefficient field, every positive " +
		"width b, every truncation k and every height x have a supply of filler partitions. The " +
		"truncation is not compared with anything: the forbidden primes are avoided by divisibility.",
	Deps: []registry.EntryLike{
		SquarePlusOneBelowTarget,
		rational_window.GaussianFieldAutomorphisms,
		rational_window.GaussianPrimeSplitting,
		rational_window.GaussianSplitPrimePlaces,
		phase_schedule.WindowMarkLengths,
		nat_prime.FactorizationExists,
		real_exp_log.LogProduct,
	},
	Build: family.Card(Statement{
		Binders: "∀b:real. ∀k:num. ∀x:real.",
		Hypotheses: []string{
			"&0 < b",
		},
		Conclusion: "filler_partition_supply( " +
			"    double_window_of(modular_base, gaussian_field, b, permutation_identity, x), k)",
	},
		"Both labels restrict to the identity of the rationals, so the length a group i owes a pair, "+
			"log P(i) − log P(i − 1) less the mark length of i plus that of i − 1, depends only on "+
			"whether the leaf is the leaf 0 or a far leaf, and lies within log 2 + b of the span. For "+
			"each group and each of the two classes of leaves take the n of the square-plus-one step at "+
			"that target t with A twice the product of the forbidden primes; A ≤ 2·exp((log G)⁴) puts "+
			"the error 4·(A + 1)·exp(−t/2) below the slack for large G. Each prime factor p of n² + 1, "+
			"with its multiplicity, is one step: p is congruent to 1 modulo 4 and outside the forbidden "+
			"set, the step gives both labels a filler of length log p on every leaf of the class, the "+
			"last one lengthened by t − log(n² + 1), and its multiplier there is p, which generates the "+
			"product of the two primes above p; on the other class it is 1. The multipliers of a group "+
			"on a leaf multiply to n² + 1, and p ≤ exp(t) ≤ P(i) once log P(i − 1) exceeds b."),
})}

var RationalShortRowAdmissible = rationalShortRowAdmissibleThm{family.Add(registry.ProofEntry{
	Name: "RationalShortRowAdmissible",
	Key:  "prop_56e3af2c4d8a254e",
	Reading: "The inverse of the row denominator is a nonzero element of the Gaussian " +
		"field. Its order at every prime of that field is exactly minus the pole the band " +
		"allows there, at either label, so it uses every allowed pole and is integral " +
		"elsewhere. At both embeddings its logarithm is minus the logarithm of the denominator.",
	Deps: []registry.EntryLike{
		short_row.ShortRowPoleValue,
		rational_window.GaussianFieldHost,
		rational_window.GaussianFieldAutomorphisms,
		rational_window.GaussianPrimeSplitting,
		valuation_tilt.UnramifiedFrobenius,
		number_field_places.OrderProduct,
		number_field_places.IntegralOrder,
		number_field_places.EmbeddingsFixRationals,
		number_field_places.Places,
	},
	Build: family.Card(Statement{
		Binders: "∀b x δ:real. ∀n:num.",
		Hypotheses: []string{
			"&0 ≤ δ",
		},
		Conclusion: "«row» ∈ gaussian_field.carrier ∧ " +
			"«row» ≠ &0 ∧ " +
			"(∀σ:permutation(complex). ∀P:set(complex). " +
			"    σ ∈ nf_group(gaussian_field).carrier ∧ nf_prime(gaussian_field, P) ⇒ " +
			"    nf_order(gaussian_field, P, «row») = " +
			"    -&short_row_pole( " +
			"        double_window_of(modular_base, gaussian_field, b, permutation_identity, x), " +
			"        σ, " +
			"        δ, " +
			"        n, " +
			"        P)) ∧ " +
			"(∀u:(complex → complex). " +
			"    u ∈ nf_embeddings(gaussian_field) ⇒ " +
			"    log(|u(«row»)|) = -log(&rational_row_denominator(b, x, δ, n)))",
		Abbrev: Abbrev{
			{Name: "row", Text: "complex_of_real(&1 / &rational_row_denominator(b, x, δ, n))"},
		},
	},
		"The denominator D is a positive odd number, so 1/D is a nonzero rational number, fixed by "+
			"both embeddings. Let P be a prime of the field above p. The order of 1/D at P is minus the "+
			"exponent of p in D times the ramification index of P. At p = 2 the exponent is zero, and so "+
			"is the allowed pole, 2 being ramified. An odd p is unramified, and the exponent of p in D "+
			"is 1 if p lies in the first range plus the number of far leaves if it lies in the second. "+
			"Both elements of the group restrict to the identity of the rationals, and so does φ⁻¹σ for "+
			"the Frobenius element φ of P, so the closed form of the allowed pole is the same number."),
})}

var RationalRowDenominatorSize = rationalRowDenominatorSizeThm{family.Add(registry.ProofEntry{
	Name: "RationalRowDenominatorSize",
	Key:  "prop_8dbad3e8699eea28",
	Reading: "For every positive width, every tolerance η and every sufficiently small " +
		"band ratio, on every band from some index on the logarithm of the row denominator " +
		"is at most the lower end z of the band times the depth drop Δ of the rational " +
		"field with the Gaussian field as coefficient field, and at least z·(Δ − η).",
	Deps: []registry.EntryLike{
		prime_asymptotics.PsiAsymptotic,
		prime_distribution.PsiLinearBound,
		prime_distribution.MangoldtPrimePower,
		double_window.WindowOrderWidthMass,
		rational_window.RationalBaseGalois,
		rational_window.GaussianFieldHost,
		real_exp_log.LogProduct,
	},
	Build: family.Card(Statement{
		Binders: "∀b x η:real.",
		Hypotheses: []string{
			"&0 < b",
			"&0 < η",
		},
		Conclusion: "∃δ₀:real. " +
			"    &0 < δ₀ ∧ " +
			"    (∀δ:real. " +
			"        &0 < δ ∧ δ < δ₀ ⇒ " +
			"        ∃n₀:num. ∀n:num. " +
			"            n₀ ≤ n ⇒ " +
			"            exp(&n * δ) * («drop» - η) ≤ log(&rational_row_denominator(b, x, δ, n)) ∧ " +
			"            log(&rational_row_denominator(b, x, δ, n)) ≤ exp(&n * δ) * «drop»)",
		Abbrev: Abbrev{
			{Name: "drop", Text: "window_depth_drop( " +
				"    double_window_of(modular_base, gaussian_field, b, permutation_identity, x))"},
		},
	},
		"Let θ(y) be the sum of log p over the primes p ≤ y. By the prime number theorem ψ(y) = y + "+
			"o(y), and ψ exceeds θ by the proper prime powers, at most ψ(√y)·log y/log 2 in all, so θ(y) = "+
			"y + o(y) at real y. With z = exp(n·δ) and M far leaves, the logarithm of the denominator is "+
			"θ(z) − θ(z·exp(δ − b)) plus M times θ(z·exp(−x)) − θ(z·exp(δ − x − b)) once every range "+
			"starts above 2, hence z·(1 − exp(δ − b))·(1 + M·exp(−x)) + o(z) at a fixed δ < b. The depth "+
			"drop is Δ = (1 − exp(−b))·(1 + M·exp(−x)), the base field having degree one, so the main term "+
			"is z·Δ·(1 − (exp δ − 1)/(exp b − 1)). That factor is below 1, and above 1 − η/Δ for small δ."),
})}

var RationalShortRowSupply = rationalShortRowSupplyThm{family.Add(registry.ProofEntry{
	Name: "RationalShortRowSupply",
	Key:  "prop_52fe4cc411b6332f",
	Reading: "For the rational field with the Gaussian field as coefficient field, " +
		"every positive width b and every height x have a supply of short rows: on every " +
		"large band the inverse of the row denominator is a short row at both labels.",
	Deps: []registry.EntryLike{
		RationalShortRowAdmissible,
		RationalRowDenominatorSize,
	},
	Build: family.Card(Statement{
		Binders: "∀b x:real.",
		Hypotheses: []string{
			"&0 < b",
		},
		Conclusion: "short_row_supply( " +
			"    double_window_of(modular_base, gaussian_field, b, permutation_identity, x))",
	},
		"Given η, take δ₀ and, for δ below it, the index n₀ of the estimate of the denominator D. On a "+
			"band of index n ≥ n₀ the row 1/D has at every prime exactly the allowed pole, at either label, "+
			"and at both embeddings its logarithm is −log D ≤ z·(η − Δ), z the lower end of the band."),
})}
