package double_window

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/nat_num/prime_distribution"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/registry"
)

var WindowKernelSupport = windowKernelSupportThm{family.Add(registry.ProofEntry{
	Name: "WindowKernelSupport",
	Key:  "prop_24351f9ca59a119",
	Reading: "The window kernel of width b vanishes at every shift of absolute " +
		"value at least b, so a prime power on the edge of a band contributes nothing.",
	Deps: []registry.EntryLike{},
	Build: family.Card(Statement{
		Binders: "∀b v:real.",
		Hypotheses: []string{
			"b ≤ |v|",
		},
		Conclusion: "window_kernel(b, v) = &0",
	},
		"The positive part of b minus the absolute value "+
			"of v is zero, so the second factor is 1 − exp(0)."),
})}

var WindowBandCorrelation = windowBandCorrelationThm{family.Add(registry.ProofEntry{
	Name: "WindowBandCorrelation",
	Key:  "prop_262a4f963139d307",
	Reading: "The reciprocal-frequency mass du/u² of the overlap of the bands of " +
		"width b at heights w and x is exp(−(x + w)/2) times the window kernel at x − w.",
	Deps: []registry.EntryLike{
		lebesgue_riemann.LebesgueIntegralInterval,
	},
	Build: family.Card(
		"∀b x w:real. "+
			"    lebesgue_integrable(λu:real. "+
			"            COND(exp(w) ≤ u ∧ u < exp(w + b) ∧ exp(x) ≤ u ∧ u < exp(x + b), &1 / u ^ 2, &0)) ∧ "+
			"    lebesgue_integral(λu:real. "+
			"            COND(exp(w) ≤ u ∧ u < exp(w + b) ∧ exp(x) ≤ u ∧ u < exp(x + b), &1 / u ^ 2, &0)) = "+
			"    exp(-((x + w) / &2)) * window_kernel(b, x - w)",
		"The two bands meet in an interval that is empty unless the heights differ by less than b. "+
			"When w ≤ x < w + b it runs from exp(x) to exp(w + b) and the integral of 1/u² is exp(−x) "+
			"− exp(−w − b); the other order is symmetric. Compare with the kernel in each case."),
})}

var FrobPowerWeightTotal = frobPowerWeightTotalThm{family.Add(registry.ProofEntry{
	Name: "FrobPowerWeightTotal",
	Key:  "prop_8f91571c3170dfdc",
	Reading: "At a prime unramified in a Galois field the Frobenius power " +
		"weights are nonnegative and sum to one over the group, for every power j.",
	Deps: []registry.EntryLike{
		galois_primes.FrobeniusWeight,
		galois_primes.PrimeWeightSum,
		galois_primes.GaloisPrimeAction,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀p j:num.",
		Hypotheses: []string{
			"nf_galois(K)",
			"nf_unramified(K, p)",
		},
		Conclusion: "(∀c:permutation(complex). &0 ≤ frob_power_weight(K, c, p, j)) ∧ " +
			"Σ_{c∈nf_group(K).carrier} frob_power_weight(K, c, p, j) = &1",
	},
		"Each element d of the group has exactly one j-th power, so the sum over c of the weights "+
			"is the sum over d of the Frobenius weights. Every prime above p has exactly one Frobenius "+
			"element, so that sum is the sum of the weights of the primes above p, which is one."),
})}

var FrobPowerWeightFirst = frobPowerWeightFirstThm{family.Add(registry.ProofEntry{
	Name:    "FrobPowerWeightFirst",
	Key:     "prop_56e2f7c8dfc11c4f",
	Reading: "The first Frobenius power weight of a group element is its Frobenius weight.",
	Deps:    []registry.EntryLike{},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀c:permutation(complex). ∀p:num.",
		Hypotheses: []string{
			"c ∈ nf_group(K).carrier",
		},
		Conclusion: "frob_power_weight(K, c, p, 1) = nf_frob_weight(K, c, p)",
	},
		"The first power of a permutation is the permutation, so the index set is the singleton of c."),
})}

var WindowPrimeSumFinite = windowPrimeSumFiniteThm{family.Add(registry.ProofEntry{
	Name: "WindowPrimeSumFinite",
	Key:  "prop_1d6dee08c9fa755f",
	Reading: "At a height x only the finitely many prime powers p^j with j·log " +
		"p < x + b can contribute, and the prime sum is the sum of their terms.",
	Deps: []registry.EntryLike{
		WindowKernelSupport,
	},
	Build: family.Card(
		"∀K:field_ops(complex). ∀b:real. ∀k:num. ∀c:permutation(complex). ∀x:real. "+
			"    finite({q:prod(num, num) | "+
			"            nat_prime(fst(q)) ∧ k < fst(q) ∧ 0 < snd(q) ∧ &snd(q) * log(&fst(q)) < x + b}) ∧ "+
			"    window_prime_sum(K, b, k, c, x) = "+
			"    Σ_{q∈{q:prod(num, num) | nat_prime(fst(q)) ∧ k < fst(q) ∧ 0 < snd(q) ∧ &snd(q) * log(&fst(q)) < x + b}} window_term(K, b, c, x, fst(q), snd(q))",
		"A prime is at least 2, so j·log p < x + b bounds both p and j. A term "+
			"with j·log p ≥ x + b has its kernel at a shift at most −b, where the "+
			"kernel vanishes, and for b ≤ 0 the kernel vanishes everywhere."),
})}

var WindowPrimeSumBound = windowPrimeSumBoundThm{family.Add(registry.ProofEntry{
	Name: "WindowPrimeSumBound",
	Key:  "prop_83b50d9483502e3d",
	Reading: "The prime sum is nonnegative and at most ψ(N) wherever exp(x + b) ≤ N, so it " +
		"is bounded on every compact interval, uniformly in the group element and the truncation.",
	Deps: []registry.EntryLike{
		WindowPrimeSumFinite,
		FrobPowerWeightTotal,
		prime_distribution.MangoldtPrimePower,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀b:real. ∀k:num. ∀c:permutation(complex). ∀x:real. ∀N:num.",
		Hypotheses: []string{
			"nf_galois(K)",
			"&0 ≤ b",
			"exp(x + b) ≤ &N",
		},
		Conclusion: "&0 ≤ window_prime_sum(K, b, k, c, x) ∧ " +
			"window_prime_sum(K, b, k, c, x) ≤ chebyshev_psi(N)",
	},
		"Every term is nonnegative and at most log p: the weight is a probability, the kernel "+
			"is at most 1 − exp(−b) and the square root is at least one. The contributing pairs "+
			"give distinct prime powers below exp(x + b), whose von Mangoldt values are those log p."),
})}

var WindowPrimeSumEmpty = windowPrimeSumEmptyThm{family.Add(registry.ProofEntry{
	Name: "WindowPrimeSumEmpty",
	Key:  "prop_c265eb8cefe2c4f5",
	Reading: "Where no prime above the truncation has logarithm below x " +
		"+ b the prime sum is empty, and the double-window error is negative.",
	Deps: []registry.EntryLike{
		WindowKernelSupport,
		number_field_places.DegreePositive,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀b:real. ∀k:num. ∀c:permutation(complex). ∀x:real.",
		Hypotheses: []string{
			"nf_galois(K)",
			"&0 < b",
			"∀p:num. nat_prime(p) ∧ k < p ⇒ x + b ≤ log(&p)",
		},
		Conclusion: "window_prime_sum(K, b, k, c, x) = &0 ∧ window_error(K, b, k, c, x) < &0",
	},
		"Every term has j·log p ≥ log p ≥ x + b, so its kernel vanishes. The error is then "+
			"minus the main term, which is positive because b·(1 − exp(−b)) and the degree are."),
})}

var WindowTruncationChange = windowTruncationChangeThm{family.Add(registry.ProofEntry{
	Name: "WindowTruncationChange",
	Key:  "prop_7c1d1e6370e8b57b",
	Reading: "Raising the truncation from k to k' lowers the prime sum by at most the sum over " +
		"the primes k < p ≤ k' of log p/(√p − 1), uniformly in the height and the group element.",
	Deps: []registry.EntryLike{
		WindowPrimeSumFinite,
		FrobPowerWeightTotal,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀b:real. ∀k k':num. ∀c:permutation(complex). ∀x:real.",
		Hypotheses: []string{
			"nf_galois(K)",
			"&0 ≤ b",
			"k ≤ k'",
		},
		Conclusion: "window_prime_sum(K, b, k', c, x) ≤ window_prime_sum(K, b, k, c, x) ∧ " +
			"window_prime_sum(K, b, k, c, x) ≤ " +
			"window_prime_sum(K, b, k', c, x) + " +
			"Σ_{p∈{p:num | nat_prime(p) ∧ k < p ∧ p ≤ k'}} log(&p) / (real_sqrt(&p) - &1)",
	},
		"The two sums differ by the terms of the primes k < p ≤ k'. Each is "+
			"nonnegative and at most log p times p^(−j/2), the weight and the kernel "+
			"being at most one, and the geometric series over j ≥ 1 sums to 1/(√p − 1)."),
})}

var WindowErrorBoundTruncation = windowErrorBoundTruncationThm{family.Add(registry.ProofEntry{
	Name: "WindowErrorBoundTruncation",
	Key:  "prop_26580231ad135c5f",
	Reading: "A uniform bound of the double-window error at one truncation " +
		"gives one at every other: the same constant at a larger truncation, " +
		"and the constant plus the discarded primes' series at a smaller one.",
	Deps: []registry.EntryLike{
		WindowTruncationChange,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀b:real. ∀k k':num. ∀C:real.",
		Hypotheses: []string{
			"nf_galois(K)",
			"&0 ≤ b",
			"k ≤ k'",
		},
		Conclusion: "(window_error_bound(K, b, k, C) ⇒ window_error_bound(K, b, k', C)) ∧ " +
			"(window_error_bound(K, b, k', C) ⇒ " +
			"    window_error_bound(K, " +
			"        b, " +
			"        k, " +
			"        C + Σ_{p∈{p:num | nat_prime(p) ∧ k < p ∧ p ≤ k'}} log(&p) / (real_sqrt(&p) - &1)))",
	},
		"The error is the prime sum minus a term that does not depend on the truncation. Apply the "+
			"two inequalities between the prime sums at k and at k' at each group element and height."),
})}

var WindowTreeRounding = windowTreeRoundingThm{family.Add(registry.ProofEntry{
	Name: "WindowTreeRounding",
	Key:  "prop_6d03f619699ea68d",
	Reading: "At a positive height the tree has positive depth, and " +
		"the number of far leaves divided by exp(x/2) lies in [1, 2).",
	Deps: []registry.EntryLike{},
	Build: family.Card(Statement{
		Binders: "∀x:real.",
		Hypotheses: []string{
			"&0 < x",
		},
		Conclusion: "0 < window_tree_depth(x) ∧ &1 ≤ window_rounding(x) ∧ window_rounding(x) < &2",
	},
		"The powers of two are unbounded, so a least n with exp(x/2) ≤ 2^n exists. It is not zero "+
			"because exp(x/2) > 1, and by minimality 2^(n−1) < exp(x/2), which is the upper bound."),
})}

var WindowLeafShares = windowLeafSharesThm{family.Add(registry.ProofEntry{
	Name: "WindowLeafShares",
	Key:  "prop_b783dd7cbb37f34",
	Reading: "The leaf shares sum to one: the near leaf holds one half and the far " +
		"leaves share the other half equally, each holding 1/2^(n + 1) at tree depth n.",
	Deps: []registry.EntryLike{},
	Build: family.Card(
		"∀x:real. "+
			"    Σ_{l∈0 .. window_far_leaves(x)} window_leaf_share(x, l) = &1 ∧ "+
			"    Σ_{l∈1 .. window_far_leaves(x)} window_leaf_share(x, l) = &1 / &2 ∧ "+
			"    (∀l:num. "+
			"        0 < l ∧ l ≤ window_far_leaves(x) ⇒ "+
			"        window_leaf_share(x, l) = &1 / &2 ^ (window_tree_depth(x) + 1))",
		"The number M of far leaves is a power of two, so it is positive and 2·M "+
			"is two to the depth plus one. The M far shares 1/(2·M) add up to one half."),
})}

var WindowBandWidthMass = windowBandWidthMassThm{family.Add(registry.ProofEntry{
	Name: "WindowBandWidthMass",
	Key:  "prop_e0990a3356f84629",
	Reading: "Over a Galois field E containing K a band of width b at height x has " +
		"logarithmic width [E:K]·b and reciprocal-frequency mass [E:K]·exp(−x)·(1 − exp(−b)).",
	Deps: []registry.EntryLike{
		galois_correspondence.RestrictionOnto,
		galois_correspondence.RestrictionKernel,
		galois_correspondence.CorrespondenceDegree,
		lebesgue_riemann.LebesgueIntegralInterval,
	},
	Build: family.Card(Statement{
		Binders: "∀K E:field_ops(complex). ∀b:real. ∀c:permutation(complex). ∀x:real.",
		Hypotheses: []string{
			"nf_galois_tower(K, E)",
			"c ∈ nf_group(K).carrier",
			"&0 ≤ b",
		},
		Conclusion: "window_profile_width(E, window_band(K, b, c, x)) = " +
			"&extension_degree(E, K.carrier, E.carrier) * b ∧ " +
			"window_profile_mass(E, window_band(K, b, c, x)) = " +
			"&extension_degree(E, K.carrier, E.carrier) * exp(-x) * (&1 - exp(-b))",
	},
		"Restriction maps the group of E onto the group of K with kernel the group of E "+
			"over K, so exactly [E:K] labels restrict to c. Each contributes the integral "+
			"of 1/u, respectively 1/u², over the frequencies from exp(x) to exp(x + b)."),
})}

var WindowOrderWidthMass = windowOrderWidthMassThm{family.Add(registry.ProofEntry{
	Name: "WindowOrderWidthMass",
	Key:  "prop_ce9c8643d6ec8482",
	Reading: "The order profile has logarithmic width [E:K]·b·(1 + M) and " +
		"reciprocal-frequency mass [E:K]·(1 − exp(−b))·(1 + M·exp(−x)), M the " +
		"number of far leaves, and the depth drop is that mass over [E:ℚ].",
	Deps: []registry.EntryLike{
		WindowBandWidthMass,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window.",
		Hypotheses: []string{
			"nf_galois_tower(𝒲.base, 𝒲.host)",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"&0 ≤ 𝒲.width",
		},
		Conclusion: "window_order_width(𝒲) = " +
			"&extension_degree(𝒲.host, 𝒲.base.carrier, 𝒲.host.carrier) * " +
			"𝒲.width * " +
			"(&1 + &window_far_leaves(𝒲.offset)) ∧ " +
			"window_order_mass(𝒲) = " +
			"&extension_degree(𝒲.host, 𝒲.base.carrier, 𝒲.host.carrier) * " +
			"(&1 - exp(-𝒲.width)) * " +
			"(&1 + &window_far_leaves(𝒲.offset) * exp(-𝒲.offset)) ∧ " +
			"window_depth_drop(𝒲) = " +
			"(&1 - exp(-𝒲.width)) * (&1 + &window_far_leaves(𝒲.offset) * exp(-𝒲.offset)) / &nf_degree(𝒲.base)",
	},
		"The order profile is the near band plus M times the far band, and both integrals "+
			"are linear. The near band is the band of the identity at height zero. The degree "+
			"of E over ℚ is [E:K] times that of K, which cancels in the depth drop."),
})}

var WeightedWindowSumFinite = weightedWindowSumFiniteThm{family.Add(registry.ProofEntry{
	Name: "WeightedWindowSumFinite",
	Key:  "prop_6254d2c4df27cf6f",
	Reading: "At a height x only the finitely many prime powers p^j with j·log p < x + " +
		"b can contribute, and the window sum of a weight is the sum of their terms. " +
		"Nothing is asked of the weight or of the width. For b ≤ 0 the kernel is " +
		"identically zero and both sides are zero, and for x + b ≤ 0 the finite set is empty.",
	Deps: []registry.EntryLike{
		WindowKernelSupport,
	},
	Build: family.Card(
		"∀w:(num → num → real). ∀b:real. ∀k:num. ∀x:real. "+
			"    finite({q:prod(num, num) | "+
			"            nat_prime(fst(q)) ∧ k < fst(q) ∧ 0 < snd(q) ∧ &snd(q) * log(&fst(q)) < x + b}) ∧ "+
			"    weighted_window_sum(w, b, k, x) = "+
			"    Σ_{q∈{q:prod(num, num) | nat_prime(fst(q)) ∧ k < fst(q) ∧ 0 < snd(q) ∧ &snd(q) * log(&fst(q)) < x + b}} log(&fst(q)) / "+
			"    real_sqrt(&fst(q) ^ snd(q)) * "+
			"    w(fst(q), snd(q)) * "+
			"    window_kernel(b, x - &snd(q) * log(&fst(q)))",
		"A prime is at least 2, so j·log p < x + b bounds both p and j. A term with j·log p ≥ "+
			"x + b has its kernel at a shift at most −b, where the kernel vanishes, and for b ≤ 0 "+
			"the kernel vanishes everywhere. The weight is a factor of each term and plays no part."),
})}

var WeightedWindowSumBound = weightedWindowSumBoundThm{family.Add(registry.ProofEntry{
	Name: "WeightedWindowSumBound",
	Key:  "prop_fc93726c47ff1152",
	Reading: "Where the weight is at most M in absolute value on the powers of the primes " +
		"above the truncation, the window sum is at most M·ψ(N) in absolute value wherever " +
		"exp(x + b) ≤ N, so it is bounded on every compact interval of heights. The bound is " +
		"asked at the pairs the sum reads and nowhere else, and it makes M nonnegative. The " +
		"contributing prime powers lie strictly below exp(x + b) and ψ(N) sums up to N, so " +
		"the bound has room; at b = 0 the kernel vanishes and the statement reads 0 ≤ M·ψ(N).",
	Deps: []registry.EntryLike{
		WeightedWindowSumFinite,
		prime_distribution.MangoldtPrimePower,
	},
	Build: family.Card(Statement{
		Binders: "∀w:(num → num → real). ∀M b:real. ∀k:num. ∀x:real. ∀N:num.",
		Hypotheses: []string{
			"∀p j:num. nat_prime(p) ∧ k < p ∧ 0 < j ⇒ |w(p, j)| ≤ M",
			"&0 ≤ b",
			"exp(x + b) ≤ &N",
		},
		Conclusion: "|weighted_window_sum(w, b, k, x)| ≤ M * chebyshev_psi(N)",
	},
		"Every term is at most M·log p in absolute value: the kernel lies between 0 and 1 "+
			"− exp(−b) and the square root is at least one. The contributing pairs give "+
			"distinct prime powers below exp(x + b), whose von Mangoldt values are those log p."),
})}

var WeightedWindowSumContinuous = weightedWindowSumContinuousThm{family.Add(registry.ProofEntry{
	Name: "WeightedWindowSumContinuous",
	Key:  "prop_eaab8c36251af14b",
	Reading: "The window sum of a weight is a continuous function of the height, whatever " +
		"the weight. Near a height the sum runs over one finite set of prime powers, and the " +
		"kernel is continuous in its shift at every width, being identically zero for b ≤ 0.",
	Deps: []registry.EntryLike{
		WeightedWindowSumFinite,
	},
	Build: family.Card(
		"∀w:(num → num → real). ∀b:real. ∀k:num. real_continuous_on(𝕌, weighted_window_sum(w, b, k))",
		"On a bounded interval of heights the sum runs over one finite set of prime powers, "+
			"and each term is a constant times the kernel at a translate, which is continuous."),
})}

var WeightedWindowSumLinear = weightedWindowSumLinearThm{family.Add(registry.ProofEntry{
	Name: "WeightedWindowSumLinear",
	Key:  "prop_3f6237d44f5094fa",
	Reading: "The window sum is linear in the weight and reads it only at the powers p^j, j ≥ 1, " +
		"of the primes above the truncation: a weight that is s·u + t·v at those pairs has the window " +
		"sum s times that of u plus t times that of v. With s = 1 and t = 0 it says that two weights " +
		"that agree at those pairs have the same window sum. No bound is asked of the weights, each " +
		"sum being finite at every height. The three sums run over one finite set, which depends on " +
		"b, k and x alone, and the hypothesis is read on that set; at a width b ≤ 0 the three are zero.",
	Deps: []registry.EntryLike{
		WeightedWindowSumFinite,
	},
	Build: family.Card(Statement{
		Binders: "∀w u v:(num → num → real). ∀s t b:real. ∀k:num. ∀x:real.",
		Hypotheses: []string{
			"∀p j:num. nat_prime(p) ∧ k < p ∧ 0 < j ⇒ w(p, j) = s * u(p, j) + t * v(p, j)",
		},
		Conclusion: "weighted_window_sum(w, b, k, x) = " +
			"s * weighted_window_sum(u, b, k, x) + t * weighted_window_sum(v, b, k, x)",
	},
		"At a height x the three sums run over one finite set of contributing pairs, at each "+
			"of which the terms satisfy the same linear relation, and a finite sum is linear."),
})}

var WeightedWindowCoeffPrimePower = weightedWindowCoeffPrimePowerThm{family.Add(registry.ProofEntry{
	Name: "WeightedWindowCoeffPrimePower",
	Key:  "prop_3bacb9a7e40c4dea",
	Reading: "The coefficient of a weight at a power p^j, j ≥ 1, of a prime p above " +
		"the truncation is w(p, j)·log p, and the coefficient at every other number is zero.",
	Deps: []registry.EntryLike{
		prime_distribution.PrimePowerChosenBase,
	},
	Build: family.Card(
		"∀w:(num → num → real). ∀k:num. "+
			"    (∀p j:num. "+
			"        nat_prime(p) ∧ k < p ∧ 0 < j ⇒ "+
			"        weighted_window_coeff(w, k, p ^ j) = w(p, j) * log(&p)) ∧ "+
			"    (∀n:num. "+
			"        (∀p j:num. nat_prime(p) ∧ k < p ∧ 0 < j ⇒ n ≠ p ^ j) ⇒ "+
			"        weighted_window_coeff(w, k, n) = &0)",
		"A number is a positive power of at most one prime, with one exponent, so the index set of the "+
			"coefficient at p^j is the single pair (p, j), and it is empty at a number that is no such power."),
})}

var WindowPrimeSumWeighted = windowPrimeSumWeightedThm{family.Add(registry.ProofEntry{
	Name: "WindowPrimeSumWeighted",
	Key:  "prop_7e890b57d9ef2645",
	Reading: "The prime sum of K at c is the window sum of the weight frob_power_weight(K, " +
		"c), and its Dirichlet coefficient is the coefficient of that weight. Both hold for " +
		"every K, c, width and truncation: they are the definitions read side by side.",
	Deps: []registry.EntryLike{},
	Build: family.Card(
		"∀K:field_ops(complex). ∀b:real. ∀k:num. ∀c:permutation(complex). ∀x:real. ∀n:num. "+
			"    window_prime_sum(K, b, k, c, x) = weighted_window_sum(frob_power_weight(K, c), b, k, x) ∧ "+
			"    window_coeff(K, k, c, n) = weighted_window_coeff(frob_power_weight(K, c), k, n)",
		"Unfold the definitions. The window term is the summand of the weighted sum at this weight, "+
			"pair by pair, and the two coefficients have the same index set and the same summand."),
})}

var WindowHigherPowersBound = windowHigherPowersBoundThm{family.Add(registry.ProofEntry{
	Name: "WindowHigherPowersBound",
	Key:  "prop_e591792ff8ecc1b3",
	Reading: "For a Galois field and a width b ≥ 0 the powers j ≥ 2 add to the first-power " +
		"sum a nonnegative amount of at most 10·(exp(b) − 1), at every height, truncation and " +
		"group element. The Galois hypothesis is what puts every power weight between 0 and 1, " +
		"and at b = 0 the two sums and the bound are zero. A c outside the group and a prime " +
		"ramified in K are covered, the power weight being zero there. The constant 10 is " +
		"twice the 5 of the bound ψ(n) ≤ 5·n, read at the integer part of exp((x + b)/2).",
	Deps: []registry.EntryLike{
		WindowPrimeSumFinite,
		FrobPowerWeightTotal,
		prime_distribution.MangoldtPrimePower,
		prime_distribution.PsiLinearBound,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀b:real. ∀k:num. ∀c:permutation(complex). ∀x:real.",
		Hypotheses: []string{
			"nf_galois(K)",
			"&0 ≤ b",
		},
		Conclusion: "window_first_sum(K, b, k, c, x) ≤ window_prime_sum(K, b, k, c, x) ∧ " +
			"window_prime_sum(K, b, k, c, x) ≤ window_first_sum(K, b, k, c, x) + &10 * (exp(b) - &1)",
	},
		"The difference is the sum of the terms with j ≥ 2, each nonnegative: a power weight is a "+
			"probability at an unramified prime and zero at a ramified one. A contributing term has "+
			"its shift x − j·log p of absolute value below b, so its kernel is at most 1 − exp(−b), "+
			"the square root of p^j exceeds exp((x − b)/2), and p^⌊j/2⌋ is below exp((x + b)/2). Each "+
			"pair (p, ⌊j/2⌋) comes from at most two exponents j, so the logarithms of the "+
			"contributing primes add up to at most twice ψ at the integer part of exp((x + b)/2), "+
			"which is at most 10·exp((x + b)/2); the product of the three bounds is 10·(exp(b) − 1)."),
})}

var WindowErrorFromComparison = windowErrorFromComparisonThm{family.Add(registry.ProofEntry{
	Name: "WindowErrorFromComparison",
	Key:  "prop_a8d0dce935de6794",
	Reading: "The comparison of the first prime sum of the tree model, for a cover of degree s " +
		"and an archimedean constant κ ≥ 0, bounds the double-window error by a remainder in the " +
		"rounding ratio and the height, hence by a constant free of the height. The error is that of " +
		"the whole prime sum: the powers j ≥ 2 of the primes, which the comparison leaves out, cost " +
		"the term 10·(exp(b) − 1), and the constant is (1 − exp(−b))·(log 2 + 5·κ) plus that term, " +
		"free of the degree of K as well. The comparison is assumed at the one height x, positive so " +
		"that the rounding ratio lies in [1, 2); nothing is asked of c or of the truncation. The " +
		"positivity of s is load-bearing, the comparison being divided by s times the rounding " +
		"ratio, and so is that of x: at a negative height the tree has one far leaf and the ratio " +
		"exp(−x/2) is unbounded. The width could be zero, and no upper bound of it is needed.",
	Deps: []registry.EntryLike{
		WindowTreeRounding,
		WindowHigherPowersBound,
		number_field_places.DegreePositive,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀b:real. " +
			"∀k:num. " +
			"∀c:permutation(complex). " +
			"∀x:real. " +
			"∀s:num. " +
			"∀κ:real.",
		Hypotheses: []string{
			"nf_galois(K)",
			"&0 < b",
			"&0 < x",
			"0 < s",
			"&0 ≤ κ",
			"&s * window_rounding(x) * window_first_sum(K, b, k, c, x) ≤ " +
				"«mass» * " +
				"(log(exp(&2 * b / &nf_degree(K)) + exp(&2 * &window_far_leaves(x) * b / &nf_degree(K))) / &2) + " +
				"&2 * &s * (&1 - exp(-b)) * κ * (&1 + window_rounding(x) ^ 2)",
		},
		Conclusion: "window_error(K, b, k, c, x) ≤ «remainder» ∧ " +
			"«remainder» ≤ (&1 - exp(-b)) * log(&2) + &5 * (&1 - exp(-b)) * κ + &10 * (exp(b) - &1)",
		Abbrev: Abbrev{
			{Name: "mass", Text: "&s * (&1 - exp(-b)) * (&1 + &window_far_leaves(x) * exp(-x))"},
			{Name: "remainder", Text: "b * " +
				"(&1 - exp(-b)) / " +
				"&nf_degree(K) * " +
				"(window_rounding(x) - &2 - exp(-(x / &2))) + " +
				"(&1 - exp(-b)) / &2 * (&1 / window_rounding(x) + exp(-(x / &2))) * log(&2) + " +
				"&2 * (&1 - exp(-b)) * κ * (window_rounding(x) + &1 / window_rounding(x)) + " +
				"&10 * (exp(b) - &1)"},
		},
	},
		"Write a = exp(x/2), M for the number of far leaves, r = M/a and m for the degree of K. "+
			"The logarithm of exp(2b/m) + exp(2Mb/m) is 2Mb/m plus the logarithm of 1 + exp(−2(M − "+
			"1)b/m), which lies between 0 and log 2 because M ≥ 1. Divide the comparison by s·r. "+
			"The mass over s·r is (1 − exp(−b))·(1/r + 1/a), M·exp(−x) being r/a, and times Mb/m it "+
			"is the main coefficient b·(1 − exp(−b))/m times a + r, since M/r = a and M/a = r. The "+
			"prime sum exceeds the first sum by at most 10·(exp(b) − 1), and the main term of the "+
			"error removes a + 2 + 1/a, which leaves r − 2 − 1/a. With 1 ≤ r < 2 and a > 1 that "+
			"factor is negative, 1/r + 1/a is at most 2 and r + 1/r is at most 5/2."),
})}
