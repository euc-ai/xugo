package dedekind_euler

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/dedekind_zeta"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/complex/dirichlet_series"
	"github.com/euc-ai/xugo/library/proofs/complex/prime_tauberian"
	"github.com/euc-ai/xugo/library/proofs/nat_num/prime_distribution"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/registry"
)

var NfPowerCountBound = nfPowerCountBoundThm{family.Add(registry.ProofEntry{
	Name: "NfPowerCountBound",
	Key:  "prop_c431b9e984bcba42",
	Reading: "At a prime p the prime-power count of a number field K at (p, j) is at most the " +
		"degree of K, for every j, zero included. The primality of p is load-bearing: at a product " +
		"of two primes the count runs over the primes above both and can exceed the degree. At p = " +
		"0 every prime of K lies above p. A ramified prime is covered: each residue degree f is at " +
		"most e·f, and the products e·f over the primes above p sum to the degree.",
	Deps: []registry.EntryLike{
		number_field_places.PrimeDegreeSum,
		number_field_places.FinitePlaceData,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀p j:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nat_prime(p)",
		},
		Conclusion: "nf_power_count(K, p, j) ≤ nf_degree(K)",
	},
		"The primes above p are finitely many, and the products e·f of their ramification "+
			"indices and residue degrees sum to the degree. The count sums f over some of "+
			"them, and f is at most e·f because every ramification index is at least one."),
})}

var SplitPowerCount = splitPowerCountThm{family.Add(registry.ProofEntry{
	Name: "SplitPowerCount",
	Key:  "prop_6d3b4b97eb7673e4",
	Reading: "At a prime p unramified in a Galois number field K the count at (p, 1), the " +
		"number of primes above p of residue degree one, is the degree of K when p splits " +
		"completely and zero otherwise. Unramified is load-bearing: nf_split is false at a " +
		"ramified prime, where the primes above p can all have residue degree one and the " +
		"count is then positive. Galois is load-bearing too: in a cubic field that is not " +
		"normal an unramified prime with two primes above it, of residue degrees 1 and 2, does " +
		"not split completely and has the count 1. For the rational field both sides are 1.",
	Deps: []registry.EntryLike{
		number_field_places.PrimeDegreeSum,
		number_field_places.FinitePlaceData,
		relative_primes.RationalPrimeFibre,
		galois_primes.GaloisPrimeAction,
		galois_primes.ConjugatePrimeIndexAndDegree,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num.",
		Hypotheses: []string{
			"nf_galois(K)",
			"nf_unramified(K, p)",
		},
		Conclusion: "nf_power_count(K, p, 1) = COND(nf_split(K, p), nf_degree(K), 0)",
	},
		"The count at j = 1 sums the residue degree over the primes above p of residue degree one, so "+
			"it is their number. The group of K permutes the primes above p transitively and conjugate "+
			"primes share their residue degree, so all of them have one degree f; every ramification "+
			"index being one, their number times f is the degree. If f = 1 the prime splits completely "+
			"and the count is the degree, and otherwise p does not split and no prime is counted."),
})}

var SplitFrobeniusWeight = splitFrobeniusWeightThm{family.Add(registry.ProofEntry{
	Name: "SplitFrobeniusWeight",
	Key:  "prop_2f40f8b0745d527c",
	Reading: "In a Galois number field K the Frobenius weight of the identity at p is 1 when p " +
		"splits completely in K and 0 otherwise: the indicator of the completely split primes is the " +
		"weight nf_frob_weight(K, permutation_identity). It holds at every natural number p, both " +
		"sides being 0 where p is not a prime unramified in K. Galois is load-bearing: in a field " +
		"that is not normal the weight of the identity at an unramified prime is the number of the " +
		"primes above it of residue degree one over the degree, 1/3 at a prime of a cubic field with " +
		"one such prime above it. What Galois gives is that the residue degrees above an unramified " +
		"prime are equal, so that the primes of residue degree one are all of them or none; in ℚ(∛2) " +
		"at p = 5 the weight is 1/3 and the prime does not split completely. At p = 1, where no prime " +
		"lies above, nf_split is false only because it carries nat_prime(p) through nf_unramified.",
	Deps: []registry.EntryLike{
		SplitPowerCount,
		number_field_places.NfFrobWeightDef,
		number_field_places.PrimeDegreeSum,
		number_field_places.DegreePositive,
		galois_primes.FrobeniusWeight,
		galois_primes.UnramifiedFrobenius,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀p:num.",
		Hypotheses: []string{
			"nf_galois(K)",
		},
		Conclusion: "nf_frob_weight(K, permutation_identity, p) = COND(nf_split(K, p), &1, &0)",
	},
		"Where p is not a prime unramified in K the weight is 0 by its definition and nf_split is "+
			"false. At an unramified p take a prime P above p, the degree being positive. The identity is "+
			"conjugate to itself alone, so its weight is 1 when the identity is the Frobenius element of P "+
			"and 0 otherwise. The Frobenius element of P has the residue degree of P as its order, so it "+
			"is the identity exactly when that degree is one; and by the count at (p, 1) the primes above "+
			"p of residue degree one are all of them when p splits completely and none of them otherwise."),
})}

var NfMangoldtPrimePower = nfMangoldtPrimePowerThm{family.Add(registry.ProofEntry{
	Name: "NfMangoldtPrimePower",
	Key:  "prop_aa82727c674fd666",
	Reading: "The von Mangoldt function of K at a power p^j, j ≥ 1, of a prime " +
		"p is the prime-power count at (p, j) times log p, and it is zero at every " +
		"number that is no such power, 0 and 1 among them. Nothing is asked of K.",
	Deps: []registry.EntryLike{
		prime_distribution.PrimePowerChosenBase,
	},
	Build: family.Card(
		"∀K:field_ops(complex). "+
			"    (∀p j:num. "+
			"        nat_prime(p) ∧ 0 < j ⇒ nf_mangoldt(K, p ^ j) = &nf_power_count(K, p, j) * log(&p)) ∧ "+
			"    (∀n:num. (∀p j:num. nat_prime(p) ∧ 0 < j ⇒ n ≠ p ^ j) ⇒ nf_mangoldt(K, n) = &0)",
		"A number is a positive power of at most one prime, with one exponent, so the index set of the "+
			"function at p^j is the single pair (p, j), and it is empty at a number that is no such power."),
})}

var NfMangoldtBound = nfMangoldtBoundThm{family.Add(registry.ProofEntry{
	Name: "NfMangoldtBound",
	Key:  "prop_257cbb12c77377bc",
	Reading: "The von Mangoldt function of a number field K is nonnegative and at most the degree " +
		"of K times the von Mangoldt function of the integers, at every n. The host hypothesis enters " +
		"through the bound on the prime-power count. At n = 0 and n = 1 both functions are zero.",
	Deps: []registry.EntryLike{
		NfMangoldtPrimePower,
		NfPowerCountBound,
		prime_distribution.MangoldtPrimePower,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀n:num.",
		Hypotheses: []string{
			"nf_host(K)",
		},
		Conclusion: "&0 ≤ nf_mangoldt(K, n) ∧ nf_mangoldt(K, n) ≤ &nf_degree(K) * von_mangoldt(n)",
	},
		"At a power p^j of a prime with j ≥ 1 the function is the count at (p, j) times log p: a "+
			"natural number at most the degree, times a logarithm that is not negative, and the von "+
			"Mangoldt function of the integers is log p there. At every other n both functions vanish."),
})}

var DedekindLogDerivative = dedekindLogDerivativeThm{family.Add(registry.ProofEntry{
	Name: "DedekindLogDerivative",
	Key:  "prop_4486979dbff21313",
	Reading: "For a number field K and Re s > 1 the Dedekind zeta function does not vanish at s, " +
		"the Dirichlet series of the von Mangoldt function of K converges there, and the derivative " +
		"of the zeta function at s is minus the zeta function times that series: the series is minus " +
		"the logarithmic derivative, written without dividing. The ramified primes are included. The " +
		"coefficient at p^j collects f·log p from each prime above p whose residue degree f divides " +
		"j, with j ≥ 1 because each such prime enters at the positive multiples of f. The value 0 " +
		"that dedekind_zeta has at s = 1, in place of the pole, lies outside the half-plane.",
	Deps: []registry.EntryLike{
		dedekind_zeta.DedekindContinuation,
		number_field_places.IntegralIdealFactorization,
		number_field_places.IdealFactorizationNorm,
		ideal_norm.IdealNormMultiplicative,
		number_field_places.ResidueDegree,
		NfPowerCountBound,
		NfMangoldtPrimePower,
		NfMangoldtBound,
		dirichlet_series.LogBoundedCoefficientsConverge,
		dirichlet_series.DirichletSeriesDerivative,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀s:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"&1 < re(s)",
		},
		Conclusion: "dedekind_zeta(K, s) ≠ complex_of_real(&0) ∧ " +
			"dirichlet_sums(«mangoldt», s, dirichlet_series(«mangoldt», s)) ∧ " +
			"complex_derivative_at(dedekind_zeta(K), " +
			"    s, " +
			"    -(dedekind_zeta(K, s) * dirichlet_series(«mangoldt», s)))",
		Abbrev: Abbrev{
			{Name: "mangoldt", Text: "λn:num. complex_of_real(nf_mangoldt(K, n))"},
		},
	},
		"For Re s > 1 the zeta function is the sum of N(I)^(−s) over the nonzero ideals, absolutely. "+
			"Every nonzero ideal is a product of prime powers in one way and the norm is multiplicative, so "+
			"the sum over the ideals whose primes lie above the primes up to N is the finite product of the "+
			"factors 1/(1 − N(P)^(−s)), and it tends to the zeta function as N grows. A prime above p has "+
			"norm p^f, and the residue degrees above p sum to at most the degree d; so on Re s ≥ σ₀ > 1 the "+
			"logarithms of the factors above p and their derivatives are bounded by constants times "+
			"d·p^(−σ₀) and d·log p·p^(−σ₀). The product is therefore the exponential of a convergent series, "+
			"which has no zero, and it is differentiated term by term. Minus the logarithmic derivative of "+
			"the factor of P is the sum over l ≥ 1 of f·log p·p^(−f·l·s), which puts f·log p at each power "+
			"p^(f·l); collected at p^j these are the count at (p, j) times log p. The series converges "+
			"because its coefficients are at most d times those of the von Mangoldt function of the integers."),
})}

var DedekindNonzeroOnLine = dedekindNonzeroOnLineThm{family.Add(registry.ProofEntry{
	Name: "DedekindNonzeroOnLine",
	Key:  "prop_323ebf1e835e003b",
	Reading: "The Dedekind zeta function of a number field has no zero on the line Re s = 1. " +
		"The point s = 1 is excluded: dedekind_zeta has the value 0 there, in place of the pole, " +
		"so the statement would be false without the exclusion. Nothing is asked of K beyond " +
		"being a number field: the argument uses that the coefficients of minus the logarithmic " +
		"derivative are not negative and that (s − 1)·ζ(s) is entire and nonzero at 1.",
	Deps: []registry.EntryLike{
		DedekindLogDerivative,
		NfMangoldtBound,
		dedekind_zeta.DedekindContinuation,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀s:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"re(s) = &1",
			"s ≠ complex_of_real(&1)",
		},
		Conclusion: "dedekind_zeta(K, s) ≠ complex_of_real(&0)",
	},
		"Write D for the series of the von Mangoldt function of K, which has coefficients that "+
			"are not negative and is minus the logarithmic derivative of the zeta function on Re s "+
			"> 1. For σ > 1 and a real t the real part of 3·D(σ) + 4·D(σ + i·t) + D(σ + 2·i·t) is "+
			"a sum of terms that are not negative, 3 + 4·cos v + cos 2v being 2·(1 + cos v)². The "+
			"function (s − 1)·ζ(s) is entire and nonzero at 1, so the zeta function has a simple "+
			"pole at 1 and is holomorphic at 1 + i·t and at 1 + 2·i·t for t ≠ 0. If it vanished at "+
			"1 + i·t to the order r ≥ 1, then σ − 1 times that real part would tend, as σ "+
			"decreases to 1, to 3 − 4·r less the order of the zero at 1 + 2·i·t, a negative number."),
})}

var SplitPrimeAsymptotics = splitPrimeAsymptoticsThm{family.Add(registry.ProofEntry{
	Name: "SplitPrimeAsymptotics",
	Key:  "prop_2e2f5a112b90cfc",
	Reading: "For a Galois number field K the sum of log p over the primes p ≤ x " +
		"that split completely in K is x/[K:ℚ] + o(x). The weight is the indicator " +
		"of nf_split, false at every ramified prime. For the rational field it is " +
		"the prime number theorem. Galois is load-bearing: in a cubic field that is " +
		"not normal the primes that split completely have the density 1/6, not 1/3.",
	Deps: []registry.EntryLike{
		SplitPowerCount,
		NfPowerCountBound,
		NfMangoldtPrimePower,
		NfMangoldtBound,
		DedekindLogDerivative,
		DedekindNonzeroOnLine,
		dedekind_zeta.DedekindContinuation,
		number_field_lattice.DiscriminantRamification,
		prime_distribution.MangoldtPrimePowersConverge,
		dirichlet_series.DirichletSeriesHolomorphic,
		prime_tauberian.PrimeTauberian,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_galois(K)",
		},
		Conclusion: "(λx:real. tauberian_sum(λp:num. COND(nf_split(K, p), &1, &0), x) / x) ⟶ " +
			"&1 / &nf_degree(K) (at +∞)",
	},
		"Write n for the degree and Z for the entire function (s − 1)·ζ(s), nonzero at 1. On Re "+
			"s > 1 the series of the von Mangoldt function of K is minus the logarithmic derivative "+
			"of the zeta function, 1/(s − 1) − Z′/Z. Its terms at the primes are the counts at (p, "+
			"1) times log p: n·log p at a completely split prime, 0 at every other unramified prime, "+
			"and at most n·log p at the finitely many ramified primes. Its terms at the higher prime "+
			"powers are at most n times those of the von Mangoldt function of the integers, whose "+
			"series over the proper prime powers converges absolutely on Re s > 1/2. So the series "+
			"of log p over the split primes is (1/n)/(s − 1) plus a function holomorphic on the open "+
			"set where Re s > 1/2 and Z ≠ 0; that set holds the closed half-plane Re s ≥ 1, the zeta "+
			"function having no zero to the right of the line or on it. The prime Tauberian theorem "+
			"at the weights 0 and 1 gives the sum over p ≤ x within ε·x of x/n for large x."),
})}

var SplitPrimeBands = splitPrimeBandsThm{family.Add(registry.ProofEntry{
	Name: "SplitPrimeBands",
	Key:  "prop_502bba128e441b37",
	Reading: "For a Galois number field K the primes that split completely in K have the " +
		"density 1/[K:ℚ] on bands: for every δ > 0, past some point the sum of log(p)/p over " +
		"the split primes p of a band (A, B] differs from log(B/A)/[K:ℚ] by at most δ·(2 + " +
		"log(B/A)), uniformly in the band's length. The weight is the indicator of nf_split, " +
		"false at every ramified prime. Galois is load-bearing, through the asymptotics alone: " +
		"in a cubic field that is not normal the primes that split completely have the density " +
		"1/6, not 1/3. For the rational field it is the band form of the prime number theorem.",
	Deps: []registry.EntryLike{
		SplitPrimeAsymptotics,
		prime_tauberian.TauberianBandDensity,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex).",
		Hypotheses: []string{
			"nf_galois(K)",
		},
		Conclusion: "prime_band_density(λp:num. COND(nf_split(K, p), &1, &0), &1 / &nf_degree(K))",
	},
		"The sum of log p over the split primes up to x is x/[K:ℚ] + o(x). That is "+
			"the Tauberian density 1/[K:ℚ] of the indicator of the split primes, and a "+
			"prime weight with a Tauberian density has the same density on bands."),
})}

var SplitPrimeIntervals = splitPrimeIntervalsThm{family.Add(registry.ProofEntry{
	Name: "SplitPrimeIntervals",
	Key:  "prop_c346a41b87c94393",
	Reading: "For a Galois number field E and a ratio ρ > 1, every interval (X, ρ·X] with X " +
		"large holds a prime that splits completely in E. The threshold depends on E and on ρ, " +
		"and nothing is said of how many such primes the interval holds. Galois is asked for " +
		"the route alone, the claim holding for every number field through its Galois closure; " +
		"for the rational field it says that every (X, ρ·X] with X large holds a prime. The " +
		"threshold is not uniform in ρ: the density is read at a δ chosen from ρ and the degree.",
	Deps: []registry.EntryLike{
		SplitPrimeBands,
		prime_tauberian.PrimeBandDensityDef,
		number_field_places.DegreePositive,
		real_exp_log.LogPos,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀ρ:real.",
		Hypotheses: []string{
			"nf_galois(E)",
			"&1 < ρ",
		},
		Conclusion: "∃M:real. ∀X:real. M ≤ X ⇒ ∃p:num. nf_split(E, p) ∧ X < &p ∧ &p ≤ ρ * X",
	},
		"Write e for the degree, which is positive, and take δ > 0 with δ·(2 + log ρ) < log(ρ)/e, the "+
			"logarithm of ρ being positive. Let M be the positive threshold of the band density of the split "+
			"primes at δ. For X ≥ M the band (X, ρ·X] has ratio ρ, so the sum of log(p)/p over its split "+
			"primes is within δ·(2 + log ρ) of log(ρ)/e: it is positive, and the band holds a split prime."),
})}
