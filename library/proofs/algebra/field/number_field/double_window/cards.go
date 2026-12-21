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

var WindowPrimeSumContinuous = windowPrimeSumContinuousThm{family.Add(registry.ProofEntry{
	Name:    "WindowPrimeSumContinuous",
	Key:     "prop_b5d0ea1baf00bfc1",
	Reading: "The prime sum is a continuous function of the height.",
	Deps: []registry.EntryLike{
		WindowPrimeSumFinite,
	},
	Build: family.Card(
		"∀K:field_ops(complex). ∀b:real. ∀k:num. ∀c:permutation(complex). "+
			"    real_continuous_on(𝕌, window_prime_sum(K, b, k, c))",
		"On a bounded interval of heights the sum runs over one finite set of prime powers, "+
			"and each term is a constant times the kernel at a translate, which is continuous."),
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

var WindowPrimeSumSeries = windowPrimeSumSeriesThm{family.Add(registry.ProofEntry{
	Name: "WindowPrimeSumSeries",
	Key:  "prop_519f324188eb0ac8",
	Reading: "The prime sum is the sum over n of its Dirichlet " +
		"coefficient at n, divided by √n, times the kernel at x − log n.",
	Deps: []registry.EntryLike{
		WindowPrimeSumFinite,
	},
	Build: family.Card(
		"∀K:field_ops(complex). ∀b:real. ∀k:num. ∀c:permutation(complex). ∀x:real. "+
			"    window_prime_sum(K, b, k, c, x) = "+
			"    Σ_{n∈{n:num | 0 < n}} window_coeff(K, k, c, n) / "+
			"    real_sqrt(&n) * "+
			"    window_kernel(b, x - log(&n))",
		"Group the finitely many contributing pairs (p, j) by the value n = p^j. "+
			"Then log n = j·log p and √n is the square root of p^j, and the "+
			"coefficient at n collects the weight times log p of the one pair over n."),
})}

var WindowCoeffPrimePower = windowCoeffPrimePowerThm{family.Add(registry.ProofEntry{
	Name: "WindowCoeffPrimePower",
	Key:  "prop_98802deb00d6dcfa",
	Reading: "The Dirichlet coefficient at a power p^j, j ≥ 1, of a prime p above the truncation " +
		"is the Frobenius power weight times log p, and the coefficient at every other number is zero.",
	Deps: []registry.EntryLike{
		prime_distribution.PrimePowerChosenBase,
	},
	Build: family.Card(
		"∀K:field_ops(complex). ∀k:num. ∀c:permutation(complex). "+
			"    (∀p j:num. "+
			"        nat_prime(p) ∧ k < p ∧ 0 < j ⇒ "+
			"        window_coeff(K, k, c, p ^ j) = frob_power_weight(K, c, p, j) * log(&p)) ∧ "+
			"    (∀n:num. "+
			"        (∀p j:num. nat_prime(p) ∧ k < p ∧ 0 < j ⇒ n ≠ p ^ j) ⇒ window_coeff(K, k, c, n) = &0)",
		"A number is a positive power of at most one prime, with one exponent, so the index set of the "+
			"coefficient at p^j is the single pair (p, j), and it is empty at a number that is no such power."),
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

var WindowBandsDisjoint = windowBandsDisjointThm{family.Add(registry.ProofEntry{
	Name: "WindowBandsDisjoint",
	Key:  "prop_b6e7759ffb352a4c",
	Reading: "At a height at least the width no slot lies in both the near " +
		"band and the far band, so at most one of the two rows is active at a slot.",
	Deps: []registry.EntryLike{},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀b:real. " +
			"∀c:permutation(complex). " +
			"∀x:real. " +
			"∀g:permutation(complex). " +
			"∀u:real.",
		Hypotheses: []string{
			"b ≤ x",
		},
		Conclusion: "window_band(K, b, permutation_identity, &0, g, u) * window_band(K, b, c, x, g, u) = " +
			"&0",
	},
		"A frequency of the near band is below exp(b) and one of the far band is at least exp(x)."),
})}

var WindowMarkOrders = windowMarkOrdersThm{family.Add(registry.ProofEntry{
	Name: "WindowMarkOrders",
	Key:  "prop_4fc2bae49b2db9c5",
	Reading: "The marks of the first packet add up to the near band and those of the second to " +
		"the number of far leaves times the far band, so all marks together are the order profile.",
	Deps: []registry.EntryLike{},
	Build: family.Card(
		"∀𝒲:double_window. ∀g:permutation(complex). ∀u:real. "+
			"    Σ_{l∈0 .. window_far_leaves(𝒲.offset)} window_mark(𝒲, 1, l, g, u) = "+
			"    window_band(𝒲.base, 𝒲.width, permutation_identity, &0, g, u) ∧ "+
			"    Σ_{l∈0 .. window_far_leaves(𝒲.offset)} window_mark(𝒲, 2, l, g, u) = "+
			"    &window_far_leaves(𝒲.offset) * window_band(𝒲.base, 𝒲.width, 𝒲.frobenius, 𝒲.offset, g, u)",
		"The first packet marks leaf 0 alone. The second marks the leaves 1 to M, each on the far band."),
})}

var WindowBandWidthMass = windowBandWidthMassThm{family.Add(registry.ProofEntry{
	Name: "WindowBandWidthMass",
	Key:  "prop_b2c75880990e8d13",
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
			"nf_galois(K)",
			"nf_galois(E)",
			"K.carrier ⊆ E.carrier",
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
	Key:  "prop_c0430ad601beb40a",
	Reading: "The order profile has logarithmic width [E:K]·b·(1 + M) and " +
		"reciprocal-frequency mass [E:K]·(1 − exp(−b))·(1 + M·exp(−x)), M the " +
		"number of far leaves, and the depth drop is that mass over [E:ℚ].",
	Deps: []registry.EntryLike{
		WindowBandWidthMass,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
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

var WindowErrorFromComparison = windowErrorFromComparisonThm{family.Add(registry.ProofEntry{
	Name: "WindowErrorFromComparison",
	Key:  "prop_c909e0a72a2faf11",
	Reading: "The scalar comparison of the tree model, for a cover of degree " +
		"s and an archimedean constant κ ≥ 0, bounds the double-window error by " +
		"terms in the rounding ratio alone, hence by a constant free of the height.",
	Deps: []registry.EntryLike{
		WindowTreeRounding,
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
			"&s * window_rounding(x) * window_prime_sum(K, b, k, c, x) ≤ " +
				"«width» * «mass» / &(nf_degree(K) * s) + " +
				"«mass» * " +
				"(log(&1 + " +
				"        exp(-(&2 * b / &nf_degree(K))) + " +
				"        exp(-(&2 * &window_far_leaves(x) * b / &nf_degree(K)))) / " +
				"    &2) + " +
				"&2 * &s * (&1 - exp(-b)) * κ * (&1 + window_rounding(x) ^ 2)",
		},
		Conclusion: "window_error(K, b, k, c, x) ≤ «remainder» ∧ " +
			"«remainder» ≤ " +
			"b * (&1 - exp(-b)) / (&2 * &nf_degree(K)) + (&1 - exp(-b)) * log(&3) + &5 * (&1 - exp(-b)) * κ",
		Abbrev: Abbrev{
			{Name: "width", Text: "&s * b * (&1 + &window_far_leaves(x))"},
			{Name: "mass", Text: "&s * (&1 - exp(-b)) * (&1 + &window_far_leaves(x) * exp(-x))"},
			{Name: "remainder", Text: "b * " +
				"(&1 - exp(-b)) / " +
				"&nf_degree(K) * " +
				"(window_rounding(x) + &1 / window_rounding(x) - &2) + " +
				"(&1 - exp(-b)) / &2 * (&1 / window_rounding(x) + exp(-(x / &2))) * log(&3) + " +
				"&2 * (&1 - exp(-b)) * κ * (window_rounding(x) + &1 / window_rounding(x))"},
		},
	},
		"Write a = exp(x/2), M for the number of far leaves and r = M/a. Divide the comparison "+
			"by s·r. The first term becomes the main coefficient times (1 + M)(1 + M/a²)·a/M = a + "+
			"1/a + r + 1/r, and the main term of the error removes a + 2 + 1/a. The logarithm is at "+
			"most log 3 and nonnegative. With 1 ≤ r < 2 and a > 1 every remaining factor is bounded."),
})}
