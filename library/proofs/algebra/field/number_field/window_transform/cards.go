package window_transform

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/complex/cauchy_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/dirichlet_series"
	"github.com/euc-ai/xugo/library/proofs/complex/holomorphic_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/riemann_zeta"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/nat_num/prime_distribution"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/registry"
)

var WindowKernelTransform = windowKernelTransformThm{family.Add(registry.ProofEntry{
	Name: "WindowKernelTransform",
	Key:  "prop_41aa17602c72251f",
	Reading: "For a positive width the integral over the line of the window kernel at " +
		"v times exp(−z·v) converges for every complex z and is the window transform at z.",
	Deps: []registry.EntryLike{
		double_window.WindowKernelSupport,
		lebesgue_riemann.LebesgueIntegralInterval,
	},
	Build: family.Card(Statement{
		Binders: "∀b:real. ∀z:complex.",
		Hypotheses: []string{
			"&0 < b",
		},
		Conclusion: "complex_integrable(𝕌, «lebesgueSets», lebesgue_outer_measure, «integrand») ∧ " +
			"complex_measure_integral(𝕌, «lebesgueSets», lebesgue_outer_measure, «integrand») = " +
			"window_transform(b, z)",
		Abbrev: Abbrev{
			{Name: "integrand", Text: "λv:real. " +
				"    complex_of_real(window_kernel(b, v)) * exp(-(z * complex_of_real(v)))"},
		},
	},
		"The kernel is the correlation with itself of the band exp(−u/2) on 0 ≤ u < b, "+
			"so its transform is the product of the band's transforms at z and at −z. Each "+
			"is an elementary integral over the interval from 0 to b, equal to the window "+
			"factor at 1/2 + z, respectively at 1/2 − z, the removable value included."),
})}

var WindowTransformStrip = windowTransformStripThm{family.Add(registry.ProofEntry{
	Name: "WindowTransformStrip",
	Key:  "prop_e90dbc1b6fd5d19d",
	Reading: "The window transform of a positive width b is entire, takes the value b·(1 " +
		"− exp(−b)) at 1/2, and has no zero whose real part lies strictly between −1/2 and 1/2.",
	Deps: []registry.EntryLike{},
	Build: family.Card(Statement{
		Binders: "∀b:real.",
		Hypotheses: []string{
			"&0 < b",
		},
		Conclusion: "holomorphic_on(𝕌, window_transform(b)) ∧ " +
			"window_transform(b, complex_of_real(&1 / &2)) = complex_of_real(b * (&1 - exp(-b))) ∧ " +
			"(∀z:complex. -(&1 / &2) < re(z) ∧ re(z) < &1 / &2 ⇒ window_transform(b, z) ≠ complex_of_real(&0))",
	},
		"The window factor is the power series of (1 − exp(−w·b))/w, entire in w. At z = "+
			"1/2 the two arguments are 1 and 0. In the open strip both arguments have positive "+
			"real part, so they are nonzero and the exponentials have modulus below one."),
})}

var WindowCenteredSumTransform = windowCenteredSumTransformThm{family.Add(registry.ProofEntry{
	Name: "WindowCenteredSumTransform",
	Key:  "prop_4d0c4d7f3b803071",
	Reading: "On Re z > 1/2 the Laplace transform of the centered prime sum at a " +
		"group element converges and is the window transform times the Dirichlet " +
		"series of the coefficients at z + 1/2, minus the main coefficient over z − 1/2.",
	Deps: []registry.EntryLike{
		WindowKernelTransform,
		double_window.WindowPrimeSumSeries,
		double_window.FrobPowerWeightTotal,
		complex_measure_integral.UnorderedSumIntegral,
		dirichlet_series.LogBoundedCoefficientsConverge,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀b:real. ∀k:num. ∀c:permutation(complex). ∀z:complex.",
		Hypotheses: []string{
			"nf_galois(K)",
			"&0 < b",
			"b ≤ &1 / &10",
			"c ∈ nf_group(K).carrier",
			"&1 / &2 < re(z)",
		},
		Conclusion: "laplace_integrable(window_centered_sum(K, b, k, c), z) ∧ " +
			"dirichlet_sums(«coefficients», «point», dirichlet_series(«coefficients», «point»)) ∧ " +
			"laplace_transform(window_centered_sum(K, b, k, c), z) = " +
			"window_transform(b, z) * dirichlet_series(«coefficients», «point») - " +
			"complex_of_real(b * (&1 - exp(-b)) / &nf_degree(K)) / (z - complex_of_real(&1 / &2))",
		Abbrev: Abbrev{
			{Name: "coefficients", Text: "λn:num. complex_of_real(window_coeff(K, k, c, n))"},
			{Name: "point", Text: "z + complex_of_real(&1 / &2)"},
		},
	},
		"A prime is at least 2 and b < log 2, so the kernel at x − log n is supported in x > "+
			"0 and its integral against exp(−z·x) is n^(−z) times the window transform. The "+
			"coefficients are at most log n, so on Re z > 1/2 the sum over n converges absolutely "+
			"and may be integrated term by term. The main term exp(x/2) integrates to 1/(z − 1/2)."),
})}

var WindowGroupSumTransform = windowGroupSumTransformThm{family.Add(registry.ProofEntry{
	Name: "WindowGroupSumTransform",
	Key:  "prop_91dfe8ca20f93ef",
	Reading: "On Re z > 1/2 the transforms of the centered prime sums, added over the group, are " +
		"the window transform times the logarithmic derivative series of the zeta function at z + " +
		"1/2 less the Euler terms of the primes up to the truncation, minus b·(1 − exp(−b))/(z − 1/2).",
	Deps: []registry.EntryLike{
		WindowCenteredSumTransform,
		double_window.FrobPowerWeightTotal,
		prime_distribution.MangoldtPrimePower,
		dirichlet_series.DirichletSumsFiniteSum,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀b:real. ∀k:num. ∀z:complex.",
		Hypotheses: []string{
			"nf_galois(K)",
			"&0 < b",
			"b ≤ &1 / &10",
			"∀p:num. nat_prime(p) ∧ k < p ⇒ nf_unramified(K, p)",
			"&1 / &2 < re(z)",
		},
		Conclusion: "Σ_{c∈nf_group(K).carrier} laplace_transform(window_centered_sum(K, b, k, c), z) = " +
			"window_transform(b, z) * " +
			"(dirichlet_series(λn:num. complex_of_real(von_mangoldt(n)), «point») - " +
			"    Σ_{p∈{p:num | nat_prime(p) ∧ p ≤ k}} complex_of_real(log(&p)) * " +
			"    complex_cpow(complex_of_real(&p), -(«point»)) / " +
			"    (complex_of_real(&1) - complex_cpow(complex_of_real(&p), -(«point»)))) - " +
			"complex_of_real(b * (&1 - exp(-b))) / (z - complex_of_real(&1 / &2))",
		Abbrev: Abbrev{
			{Name: "point", Text: "z + complex_of_real(&1 / &2)"},
		},
	},
		"Add the transforms of the single elements. The group has as many elements as the degree, "+
			"so the main terms add up to b·(1 − exp(−b))/(z − 1/2). At a prime above the truncation "+
			"the power weights sum to one, so the coefficients add up to the von Mangoldt function on "+
			"the powers of those primes; the powers of a prime p ≤ k form the geometric series removed."),
})}

var ZetaNegativeOnRealSegment = zetaNegativeOnRealSegmentThm{family.Add(registry.ProofEntry{
	Name: "ZetaNegativeOnRealSegment",
	Key:  "prop_6e34debf6bb88273",
	Reading: "At a real σ strictly between 0 and 1 the Riemann zeta function " +
		"is real and at most −σ/(1 − σ), so it has no zero on that segment.",
	Deps: []registry.EntryLike{
		riemann_zeta.XiSums,
	},
	Build: family.Card(Statement{
		Binders: "∀σ:real.",
		Hypotheses: []string{
			"&0 < σ",
			"σ < &1",
		},
		Conclusion: "im(riemann_zeta(complex_of_real(σ))) = &0 ∧ " +
			"re(riemann_zeta(complex_of_real(σ))) ≤ -(σ / (&1 - σ))",
	},
		"The regularized series is one plus terms whose partial sums to N are (N + 1)^(1−σ) "+
			"− (1 − σ)·Σ_{n ≤ N} n^(−σ). Comparing the sum with 1 plus the integral of t^(−σ) "+
			"from 1 to N bounds it below by (N + 1)^(1−σ) − N^(1−σ) + σ > σ. In the limit the "+
			"numerator is at least σ, and zeta is that numerator over the negative number σ − 1."),
})}

var WindowGroupSumContinuation = windowGroupSumContinuationThm{family.Add(registry.ProofEntry{
	Name: "WindowGroupSumContinuation",
	Key:  "prop_2acb602ee2edca94",
	Reading: "The group sum of the transforms of the centered prime sums, defined on Re z > " +
		"1/2, has a holomorphic continuation to an open set that contains every positive real point.",
	Deps: []registry.EntryLike{
		WindowGroupSumTransform,
		WindowTransformStrip,
		ZetaNegativeOnRealSegment,
		riemann_zeta.ZetaMangoldt,
		riemann_zeta.ZetaHolomorphic,
		riemann_zeta.ZetaContinuation,
		riemann_zeta.ZetaNonzeroRight,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀b:real. ∀k:num.",
		Hypotheses: []string{
			"nf_galois(K)",
			"&0 < b",
			"b ≤ &1 / &10",
			"∀p:num. nat_prime(p) ∧ k < p ⇒ nf_unramified(K, p)",
		},
		Conclusion: "∃U:set(complex). ∃g:(complex → complex). " +
			"    U ∈ complex_topology ∧ " +
			"    (∀x:real. &0 < x ⇒ complex_of_real(x) ∈ U) ∧ " +
			"    (∀z:complex. &1 / &2 < re(z) ⇒ z ∈ U) ∧ " +
			"    holomorphic_on(U, g) ∧ " +
			"    (∀z:complex. " +
			"        &1 / &2 < re(z) ⇒ " +
			"        g(z) = Σ_{c∈nf_group(K).carrier} laplace_transform(window_centered_sum(K, b, k, c), z))",
	},
		"On Re z > 1/2 the group sum is the window transform times the logarithmic derivative of zeta "+
			"at z + 1/2, less finitely many Euler terms holomorphic on Re z > −1/2, minus B/(z − 1/2) "+
			"with B the value of the window transform at 1/2. The logarithmic derivative is meromorphic "+
			"on the right half-plane with a simple pole of residue one at 1, which the last term cancels, "+
			"and its other poles are zeros of zeta, of which the real segment between 1/2 and 1 has none."),
})}

var LogBucketComparison = logBucketComparisonThm{family.Add(registry.ProofEntry{
	Name: "LogBucketComparison",
	Key:  "prop_514f59654384beb2",
	Reading: "For a measurable R with 0 ≤ R(x) ≤ u + v·exp(x/2) on x ≥ 0 the bucket " +
		"series converges at a real point exactly where the Laplace integral does, and " +
		"on Re z > −1/2 the series minus the transform is a holomorphic function.",
	Deps: []registry.EntryLike{
		holomorphic_integral.HolomorphicIntegral,
		dirichlet_series.DominatedSeriesHolomorphic,
	},
	Build: family.Card(Statement{
		Binders: "∀R:(real → real). ∀u v:real.",
		Hypotheses: []string{
			"lebesgue_measurable_function(R)",
			"∀x:real. &0 ≤ x ⇒ &0 ≤ R(x) ∧ R(x) ≤ u + v * exp(x / &2)",
		},
		Conclusion: "(∀n:num. &0 ≤ log_bucket(R, n)) ∧ " +
			"(∀σ:real. " +
			"    (∃l:complex. dirichlet_sums(«buckets», complex_of_real(σ), l)) ⇔ " +
			"    laplace_integrable(R, complex_of_real(σ))) ∧ " +
			"(∃D:(complex → complex). " +
			"    holomorphic_on({z:complex | -(&1 / &2) < re(z)}, D) ∧ " +
			"    (∀z:complex. " +
			"        -(&1 / &2) < re(z) ∧ laplace_integrable(R, z) ⇒ " +
			"        dirichlet_sums(«buckets», z, laplace_transform(R, z) + D(z))))",
		Abbrev: Abbrev{
			{Name: "buckets", Text: "λn:num. complex_of_real(log_bucket(R, n))"},
		},
	},
		"On the bucket from log n to log(n + 1) the ratio of exp(−σ·x) to n^(−σ) lies between "+
			"two positive constants depending on σ alone, so the nonnegative series and the "+
			"integral converge together. The difference n^(−z) − exp(−z·x) is of size n^(−Re z − "+
			"1) there, locally uniformly in z, and R is of size √n on a bucket of length at most "+
			"1/n, so the differences are dominated by n^(−Re z − 3/2), summable on Re z > −1/2."),
})}

var WindowErrorBoundHolomorphy = windowErrorBoundHolomorphyThm{family.Add(registry.ProofEntry{
	Name: "WindowErrorBoundHolomorphy",
	Key:  "prop_a9f7cc7fe402a9b9",
	Reading: "If the double-window error of a Galois field is bounded above uniformly " +
		"over the group and the heights, the Laplace transform of the centered prime sum at " +
		"each group element converges absolutely and is holomorphic on the right half-plane.",
	Deps: []registry.EntryLike{
		dirichlet_series.LandauSingularity,
		WindowCenteredSumTransform,
		WindowGroupSumContinuation,
		LogBucketComparison,
		double_window.WindowPrimeSumContinuous,
		double_window.WindowPrimeSumEmpty,
		cauchy_integral.IdentityTheorem,
		holomorphic_integral.HolomorphicIntegral,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀b:real. ∀k:num. ∀C:real. ∀c:permutation(complex).",
		Hypotheses: []string{
			"nf_galois(K)",
			"&0 < b",
			"b ≤ &1 / &10",
			"∀p:num. nat_prime(p) ∧ k < p ⇒ nf_unramified(K, p)",
			"window_error_bound(K, b, k, C)",
			"c ∈ nf_group(K).carrier",
		},
		Conclusion: "(∀z:complex. &0 < re(z) ⇒ laplace_integrable(window_centered_sum(K, b, k, c), z)) ∧ " +
			"holomorphic_on({z:complex | &0 < re(z)}, laplace_transform(window_centered_sum(K, b, k, c)))",
	},
		"Choose a constant above every centered sum; the deficits are nonnegative and their sum "+
			"R over the group is at most a constant plus a multiple of exp(x/2). Its transform is a "+
			"constant over z minus the group sum, which continues near every positive real point. "+
			"Were the bucket series of R divergent at a positive real point, the infimum of its "+
			"real points of convergence would be a positive real point through which the series, "+
			"corrected by the holomorphic bucket error, continues, against Landau's theorem. So the "+
			"transform of R converges on the right half-plane, each centered sum is dominated by a "+
			"constant plus R, and differentiation under the integral gives holomorphy."),
})}
