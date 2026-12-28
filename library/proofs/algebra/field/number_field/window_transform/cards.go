package window_transform

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/dedekind_euler"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/dedekind_zeta"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/complex/cauchy_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_exp"
	"github.com/euc-ai/xugo/library/proofs/complex/dirichlet_series"
	"github.com/euc-ai/xugo/library/proofs/complex/laplace_transform"
	"github.com/euc-ai/xugo/library/proofs/complex/riemann_zeta"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/nat_num/prime_distribution"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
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

var WindowTransformPositive = windowTransformPositiveThm{family.Add(registry.ProofEntry{
	Name: "WindowTransformPositive",
	Key:  "prop_734f76eee0a835a8",
	Reading: "At a real point the window transform of a positive width is a " +
		"positive real number. It holds at every real σ, not in the strip alone: each " +
		"factor (1 − exp(−w·b))/w is positive at every real w, with the value b at w = 0.",
	Deps: []registry.EntryLike{
		complex_exp.ExpOfReal,
		real_exp_log.ExpLessIff,
	},
	Build: family.Card(Statement{
		Binders: "∀b σ:real.",
		Hypotheses: []string{
			"&0 < b",
		},
		Conclusion: "im(window_transform(b, complex_of_real(σ))) = &0 ∧ " +
			"&0 < re(window_transform(b, complex_of_real(σ)))",
	},
		"At a real σ the two arguments 1/2 + σ and 1/2 − σ are real. At a real w other "+
			"than 0 the factor is (1 − exp(−w·b))/w, the complex exponential of a real number "+
			"being the real one, and its numerator has the sign of w; at w = 0 the factor is b."),
})}

var NfMangoldtWeightedCoeff = nfMangoldtWeightedCoeffThm{family.Add(registry.ProofEntry{
	Name: "NfMangoldtWeightedCoeff",
	Key:  "prop_60c1cf82472b545",
	Reading: "The von Mangoldt function of K is the coefficient of the weight nf_power_count(K) " +
		"at the truncation 0, which keeps every prime. It holds for every K and every n.",
	Deps: []registry.EntryLike{
		nat_prime.PrimeAtLeastTwo,
	},
	Build: family.Card(
		"∀K:field_ops(complex). ∀n:num. "+
			"    nf_mangoldt(K, n) = "+
			"    weighted_window_coeff(λp j:num. real_of_num(nf_power_count(K, p, j)), 0, n)",
		"Unfold both sides. The index sets differ by the condition 0 < "+
			"p, which every prime satisfies, and the summands are the same."),
})}

var WeightedWindowSumTransform = weightedWindowSumTransformThm{family.Add(registry.ProofEntry{
	Name: "WeightedWindowSumTransform",
	Key:  "prop_e0d75f1fad0dd335",
	Reading: "For a weight bounded on the powers of the primes above the truncation, a " +
		"width 0 < b ≤ 1/10 and Re z > 1/2, the Laplace transform of the window sum converges " +
		"absolutely and is the window transform at z times the Dirichlet series of the " +
		"coefficients at z + 1/2, which converges. The bound of the width keeps every kernel " +
		"in x > 0: a prime is at least 2 and b < log 2, so the lower limit of the integral " +
		"cuts no term. The bound M is asked at the pairs the sum reads and nowhere else. With " +
		"Re z > 1/2 it is what makes the transforms of the terms absolutely summable, so that " +
		"the sum is integrated term by term; any width below log 2 would serve in place of 1/10.",
	Deps: []registry.EntryLike{
		WindowKernelTransform,
		double_window.WeightedWindowSumFinite,
		double_window.WeightedWindowSumContinuous,
		double_window.WeightedWindowCoeffPrimePower,
		complex_measure_integral.UnorderedSumIntegral,
		dirichlet_series.LogBoundedCoefficientsConverge,
	},
	Build: family.Card(Statement{
		Binders: "∀w:(num → num → real). ∀M b:real. ∀k:num. ∀z:complex.",
		Hypotheses: []string{
			"∀p j:num. nat_prime(p) ∧ k < p ∧ 0 < j ⇒ |w(p, j)| ≤ M",
			"&0 < b",
			"b ≤ &1 / &10",
			"&1 / &2 < re(z)",
		},
		Conclusion: "laplace_integrable(weighted_window_sum(w, b, k), z) ∧ " +
			"dirichlet_sums(«coefficients», «point», dirichlet_series(«coefficients», «point»)) ∧ " +
			"laplace_transform(weighted_window_sum(w, b, k), z) = " +
			"window_transform(b, z) * dirichlet_series(«coefficients», «point»)",
		Abbrev: Abbrev{
			{Name: "coefficients", Text: "λn:num. complex_of_real(weighted_window_coeff(w, k, n))"},
			{Name: "point", Text: "z + complex_of_real(&1 / &2)"},
		},
	},
		"The kernel at x − j·log p is supported in x > 0, and its integral against exp(−z·x) is "+
			"p^(−j·z) times the window transform. The terms are dominated by M·log p·p^(−j/2) times "+
			"the kernel, whose integrals against exp(−Re z·x) are summable on Re z > 1/2, so the "+
			"sum over the pairs is integrated term by term. Grouping the pairs by n = p^j gives the "+
			"Dirichlet series of the coefficients, which are at most M·log n in absolute value."),
})}

var BudgetSumTransform = budgetSumTransformThm{family.Add(registry.ProofEntry{
	Name: "BudgetSumTransform",
	Key:  "prop_4d4e1c87e6b52567",
	Reading: "For a number field K in ℂ, a width 0 < b ≤ 1/10, a real a and a truncation: on Re " +
		"z > 1/2 the Laplace transform of the centered window sum of the budget weight of K at a, 1 " +
		"+ a − a·nf_power_count(K), converges and is a function holomorphic on the right half-plane " +
		"plus the window transform times a bracket, (1 + a) times the von Mangoldt series minus a " +
		"times the von Mangoldt series of K minus 1/(z − 1/2), the series read at z + 1/2. The " +
		"bracket is what continues without a pole at z = 1/2: its first two terms have the residues " +
		"1 + a and a there. Neither a sign of a nor a budget is asked, and K enters through the " +
		"bound of its prime-power counts at the primes. The holomorphic part is (W − W(1/2))/(z − " +
		"1/2) less W times the part of the two series at the primes up to the truncation, W the " +
		"window transform: the main term has the coefficient W(1/2) = b·(1 − exp(−b)), which removes " +
		"the singularity at 1/2, and the part at finitely many primes is holomorphic on Re z > −1/2.",
	Deps: []registry.EntryLike{
		dedekind_euler.NfBudgetWeightDef,
		dedekind_euler.NfPowerCountBound,
		dedekind_euler.NfMangoldtPrimePower,
		dedekind_euler.NfMangoldtBound,
		WeightedWindowSumTransform,
		NfMangoldtWeightedCoeff,
		WindowTransformStrip,
		double_window.WeightedWindowCoeffPrimePower,
		prime_distribution.MangoldtPrimePower,
		dirichlet_series.LogBoundedCoefficientsConverge,
		dirichlet_series.DirichletSeriesHolomorphic,
		cauchy_integral.RemovableSingularity,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀b a:real. ∀k:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"&0 < b",
			"b ≤ &1 / &10",
		},
		Conclusion: "∃A:(complex → complex). " +
			"    holomorphic_on({z:complex | &0 < re(z)}, A) ∧ " +
			"    (∀z:complex. " +
			"        &1 / &2 < re(z) ⇒ " +
			"        laplace_integrable(«centered», z) ∧ " +
			"        laplace_transform(«centered», z) = " +
			"        A(z) + " +
			"        window_transform(b, z) * " +
			"        (complex_of_real(&1 + a) * " +
			"            dirichlet_series(λn:num. complex_of_real(von_mangoldt(n)), " +
			"                z + complex_of_real(&1 / &2)) - " +
			"            complex_of_real(a) * " +
			"            dirichlet_series(λn:num. complex_of_real(nf_mangoldt(K, n)), " +
			"                z + complex_of_real(&1 / &2)) - " +
			"            complex_of_real(&1) / (z - complex_of_real(&1 / &2))))",
		Abbrev: Abbrev{
			{Name: "centered", Text: "λx:real. " +
				"    weighted_window_sum(nf_budget_weight(K, a), b, k, x) - b * (&1 - exp(-b)) * exp(x / &2)"},
		},
	},
		"The count of K is at most the degree at a prime, so the weight is bounded there and the "+
			"transform of its window sum is the window transform W times the Dirichlet series of the "+
			"coefficients, (1 + a − a·N(p, j))·log p at the powers of the primes above k. The von "+
			"Mangoldt function of K is N(p, j)·log p at p^j and is at most the degree times that of "+
			"the integers, so its series converges on Re s > 1, and the series of the coefficients "+
			"is (1 + a) times the von Mangoldt series minus a times that of K, less the terms of the "+
			"primes up to k, which form a function E holomorphic on Re z > −1/2. The main term "+
			"integrates to B/(z − 1/2) with B = b·(1 − exp(−b)), the value of W at 1/2, so A = (W − "+
			"B)/(z − 1/2) − W·E, the quotient being holomorphic because W is entire."),
})}

var BudgetRealZeros = budgetRealZerosThm{family.Add(registry.ProofEntry{
	Name: "BudgetRealZeros",
	Key:  "prop_e7db06ca60457d72",
	Reading: "Under a budget of the weight of K at a, 1 + a − a·nf_power_count(K), with a > 0, " +
		"at a width 0 < b ≤ 1/10, the Dedekind zeta function of the number field K has no real zero " +
		"strictly between 1/2 and 1. The sign of a carries it: the term of K enters the budget with " +
		"a minus sign, so a real zero would make the transform of a nonnegative function negative. " +
		"Irrationality of a, a bound of a by the degree, and any condition on the truncation, the " +
		"constant or the exponent of the budget are not asked. The budget speaks of the heights " +
		"above b alone, and the bound of the width covers the rest: 2·b < log 2, so the window sum " +
		"vanishes on [0, b] and the deficit at the constant max(C, 0) is nonnegative on x ≥ 0.",
	Deps: []registry.EntryLike{
		BudgetSumTransform,
		WindowTransformPositive,
		ZetaNegativeOnRealSegment,
		dedekind_euler.NfBudgetWeightDef,
		dedekind_euler.NfPowerCountBound,
		dedekind_euler.DedekindLogDerivative,
		laplace_transform.LaplacePositivity,
		double_window.WindowBudgetDef,
		double_window.WeightedWindowSumBound,
		double_window.WeightedWindowSumContinuous,
		riemann_zeta.ZetaMangoldt,
		riemann_zeta.ZetaHolomorphic,
		riemann_zeta.ZetaContinuation,
		riemann_zeta.ZetaNonzeroRight,
		dedekind_zeta.DedekindContinuation,
		cauchy_integral.ZeroFactor,
		cauchy_integral.ZerosFiniteInClosedDisc,
		cauchy_integral.IdentityTheorem,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀b a C:real. ∀k r:num. ∀σ:real.",
		Hypotheses: []string{
			"nf_host(K)",
			"&0 < b",
			"b ≤ &1 / &10",
			"&0 < a",
			"window_budget(nf_budget_weight(K, a), b, k, C, r)",
			"&1 / &2 < σ",
			"σ < &1",
		},
		Conclusion: "dedekind_zeta(K, complex_of_real(σ)) ≠ complex_of_real(&0)",
	},
		"The budget speaks of the heights above b. On 0 ≤ x ≤ b the window sum is bounded, the weight "+
			"being bounded at the primes, so with a larger constant C′ the deficit R(x) = C′·(1 + x)^r minus "+
			"the centered sum is nonnegative on x ≥ 0. On Re z > 1/2 its transform is a function holomorphic "+
			"on the right half-plane plus W(z)·((1 + a)·Q′/Q − a·J′/J) at z, by the logarithmic derivatives "+
			"of the two zeta functions, where W is the window transform, Q(z) = (z − 1/2)·ζ(z + 1/2) and "+
			"J(z) is the regularized zeta function of K at z + 1/2. Q has no zero at a positive real point "+
			"and J none at a real point from 1/2 on. If J vanished at a real point of (0, 1/2), take the "+
			"rightmost one, c, of order m ≥ 1: by the positivity theorem the transform of R converges and "+
			"equals this continuation at every real σ > c, where it is nonnegative, while σ − c times the "+
			"continuation tends to −a·m·W(c), which is negative because W is positive at real points."),
})}

var BudgetDeficitHolomorphy = budgetDeficitHolomorphyThm{family.Add(registry.ProofEntry{
	Name: "BudgetDeficitHolomorphy",
	Key:  "prop_11a6bdf8a3591f2e",
	Reading: "Under a budget of the weight of K at a, 1 + a − a·nf_power_count(K), with a > 0, " +
		"at a width 0 < b ≤ 1/10, the Laplace transform of the centered window sum of the weight " +
		"converges absolutely at every z with Re z > 0 and is holomorphic on the right half-plane. " +
		"The centered sum is the window sum less b·(1 − exp(−b))·exp(x/2), the function the budget " +
		"bounds from above; nothing bounds it from below, and the convergence comes from the " +
		"positivity of the deficit. The continuation is needed at the positive real points alone, " +
		"and there it meets no zero: the Riemann zeta function is negative between 1/2 and 1 and " +
		"that of K has no real zero there by the budget. So a rational a > 0 serves here.",
	Deps: []registry.EntryLike{
		BudgetSumTransform,
		BudgetRealZeros,
		ZetaNegativeOnRealSegment,
		dedekind_euler.NfBudgetWeightDef,
		dedekind_euler.NfPowerCountBound,
		dedekind_euler.DedekindLogDerivative,
		laplace_transform.LaplacePositivity,
		double_window.WindowBudgetDef,
		double_window.WeightedWindowSumBound,
		double_window.WeightedWindowSumContinuous,
		riemann_zeta.ZetaMangoldt,
		riemann_zeta.ZetaHolomorphic,
		riemann_zeta.ZetaContinuation,
		riemann_zeta.ZetaNonzeroRight,
		dedekind_zeta.DedekindContinuation,
		cauchy_integral.IdentityTheorem,
		complex_measure_integral.ComplexIntegrableDominated,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀b a C:real. ∀k r:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"&0 < b",
			"b ≤ &1 / &10",
			"&0 < a",
			"window_budget(nf_budget_weight(K, a), b, k, C, r)",
		},
		Conclusion: "(∀z:complex. &0 < re(z) ⇒ laplace_integrable(«centered», z)) ∧ " +
			"holomorphic_on({z:complex | &0 < re(z)}, laplace_transform(«centered»))",
		Abbrev: Abbrev{
			{Name: "centered", Text: "λx:real. " +
				"    weighted_window_sum(nf_budget_weight(K, a), b, k, x) - b * (&1 - exp(-b)) * exp(x / &2)"},
		},
	},
		"The budget speaks of the heights above b, and on 0 ≤ x ≤ b the window sum is bounded, so with "+
			"a constant C′ large enough the deficit C′·(1 + x)^r minus the centered sum is nonnegative on "+
			"x ≥ 0. Its transform continues holomorphically to a neighbourhood of every positive real "+
			"point: the regularized zeta functions of ℚ and of K have no zero at the real points from 1/2 "+
			"on, the segment between 1/2 and 1 being free of zeros of K by the budget. The positivity "+
			"theorem at u = 0 gives the convergence and the holomorphy of the transform of the deficit on "+
			"the right half-plane, and the transform of the polynomial C′·(1 + x)^r is elementary."),
})}

var BudgetZeroFree = budgetZeroFreeThm{family.Add(registry.ProofEntry{
	Name: "BudgetZeroFree",
	Key:  "prop_c82e17fa8c7ae822",
	Reading: "Under a budget of the weight of K at a, 1 + a − a·nf_power_count(K), with a " +
		"positive and irrational, at a width 0 < b ≤ 1/10, neither the Riemann zeta function nor " +
		"the Dedekind zeta function of the number field K has a zero whose real part lies strictly " +
		"between 1/2 and 1. Irrationality separates the two integer orders of vanishing: a rational " +
		"a = p/q would allow the orders p and p + q. A bound of a by the degree of K is not asked " +
		"here; it is what lets a Galois field supply the budget. That the window transform has no " +
		"zero in the open strip is load-bearing: where it does not vanish, the orders m and n of " +
		"the two functions at a point satisfy m = a·(n − m). For the rational field the weight is 1 " +
		"and m = n, so the relation gives m = 0 for every a and irrationality is idle.",
	Deps: []registry.EntryLike{
		BudgetSumTransform,
		BudgetDeficitHolomorphy,
		WindowTransformStrip,
		dedekind_euler.DedekindLogDerivative,
		riemann_zeta.ZetaMangoldt,
		riemann_zeta.ZetaHolomorphic,
		riemann_zeta.ZetaContinuation,
		riemann_zeta.ZetaNonzeroRight,
		dedekind_zeta.DedekindContinuation,
		cauchy_integral.ZeroFactor,
		cauchy_integral.IdentityTheorem,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀b a C:real. ∀k r:num. ∀z:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"&0 < b",
			"b ≤ &1 / &10",
			"&0 < a",
			"¬rational(a)",
			"window_budget(nf_budget_weight(K, a), b, k, C, r)",
			"&1 / &2 < re(z)",
			"re(z) < &1",
		},
		Conclusion: "riemann_zeta(z) ≠ complex_of_real(&0) ∧ dedekind_zeta(K, z) ≠ complex_of_real(&0)",
	},
		"Write Q(w) = (w − 1/2)·ζ(w + 1/2) and J(w) for the regularized zeta function of K at w + "+
			"1/2, both holomorphic on the right half-plane and not identically zero. On Re w > 1/2 the "+
			"transform T of the centered sum satisfies (T − A)·Q·J = W·(a·Q·J′ − (1 + a)·Q′·J), with W "+
			"the window transform and A holomorphic on the right half-plane, by the logarithmic "+
			"derivatives of the two zeta functions. T is holomorphic on the right half-plane under the "+
			"budget, so the identity continues there. At a point w₀ with 0 < Re w₀ < 1/2 let m and n "+
			"be the orders of Q and J. If m + n > 0 the left side vanishes to order m + n, and the "+
			"coefficient of order m + n − 1 on the right is a nonzero number times a·n − (1 + a)·m, W "+
			"having no zero in the strip. So m = a·(n − m), which for an irrational a forces m = n = 0."),
})}
