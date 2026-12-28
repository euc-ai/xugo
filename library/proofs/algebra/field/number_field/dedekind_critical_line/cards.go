package dedekind_critical_line

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/cyclic_reciprocity"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/dedekind_euler"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/dedekind_zeta"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/discriminant"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/galois_double_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/galois_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/hecke_analysis"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ideal_norm"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/relative_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/ring_of_integers"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/window_transform"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	"github.com/euc-ai/xugo/library/proofs/complex/cauchy_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/riemann_zeta"
	"github.com/euc-ai/xugo/library/proofs/nat_num/prime_asymptotics"
	"github.com/euc-ai/xugo/library/proofs/real/rational"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_field"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/difference_comparison"
	"github.com/euc-ai/xugo/library/registry"
)

var RationalIdealSeries = rationalIdealSeriesThm{family.Add(registry.ProofEntry{
	Name: "RationalIdealSeries",
	Key:  "prop_22309e4cb048b682",
	Reading: "The rational image in ℝ is a number field whose nonzero integral " +
		"ideals correspond bijectively to positive integers n via (n), with norm n.",
	Deps: []registry.EntryLike{
		real_field.FieldOn,
		rational_image.RationalEmbedding,
		number_field.NumberFieldDef,
		number_field.NumberFieldScalars,
		ring_of_integers.IntegralNormInInt,
		field_norm.FieldNormScalar,
		ideal_norm.PrincipalIdealIndexAbsNorm,
	},
	Build: family.Card(
		"number_field(rational_host) ∧ "+
			"nf_integers(rational_host).carrier = integer_image(real_ring) ∧ "+
			"(∀n:num. "+
			"    0 < n ⇒ "+
			"    nf_ideals(rational_host, n) = {ideal_span(nf_integers(rational_host), {real_of_num(n)})}) ∧ "+
			"(∀I:set(real). "+
			"    ring_ideal(nf_integers(rational_host), I) ∧ I ≠ {real_of_num(0)} ⇒ "+
			"    ∃n:num. 0 < n ∧ I ∈ nf_ideals(rational_host, n))",
		"The basis {1} gives degree one and the norm of an element is the element itself, "+
			"identifying the integer ring. Choose the least positive ideal element and use division "+
			"with remainder for generation and uniqueness. Compute the principal ideal index."),
})}

var WindowErrorUniformBound = windowErrorUniformBoundThm{family.Add(registry.ProofEntry{
	Name: "WindowErrorUniformBound",
	Key:  "prop_c4feda55e75fdda9",
	Reading: "Let K be a Galois number field inside a Galois number field E with no real " +
		"embedding, the width positive and at most 1/10, and the truncation at least every prime " +
		"ramified in E. Assume that the primes splitting completely in E are dense enough in every " +
		"interval (X, 2X], that the primes splitting completely in K have the band density one over " +
		"the degree of K and all primes the band density one, and the supply of block partitions of " +
		"fillers at every element of the group of K and every height above the width. Then one " +
		"constant bounds the double-window error of K from above at every element of the group of K " +
		"and every height above the width. The hypotheses are those of the comparison of the first " +
		"prime sum, on the fields, the width and the truncation alone, so the constant does not " +
		"depend on the element or the height; nothing is claimed below the width. It is a formal " +
		"consequence of that comparison, whose constant κ gives the bound (1 − exp(−b))·(log 2 + " +
		"5·κ) + 10·(exp(b) − 1): a height at which no prime above the truncation is at most exp(x + " +
		"b), where the comparison says nothing, has an empty prime sum and a negative error.",
	Deps: []registry.EntryLike{
		difference_comparison.DifferenceComparison,
		double_window.WindowErrorFromComparison,
		double_window.WindowPrimeSumEmpty,
		double_window.WindowErrorBoundDef,
		field_extension.ExtensionDegreePositive,
		relative_primes.ExtensionFinite,
		relative_primes.ExtensionSubfield,
		field.CarrierSubfield,
		real_exp_log.ExpLog,
		real_exp_log.ExpLessIff,
		real_exp_log.LogPos,
	},
	Build: family.Card(Statement{
		Binders: "∀K E:field_ops(complex). ∀b:real. ∀k:num.",
		Hypotheses: []string{
			"nf_galois_tower(K, E)",
			"nf_real_places(E) = ∅",
			"&0 < b",
			"b ≤ &1 / &10",
			"∀p:num. nat_prime(p) ∧ k < p ⇒ nf_unramified(E, p)",
			"split_prime_supply(E)",
			"prime_band_density(λp:num. COND(nf_split(K, p), &1, &0), &1 / &nf_degree(K))",
			"prime_band_density(λp:num. &1, &1)",
			"∀c:permutation(complex). ∀x:real. " +
				"    c ∈ nf_group(K).carrier ∧ b < x ⇒ " +
				"    block_filler_partition_supply(double_window_of(K, E, b, c, x), k)",
		},
		Conclusion: "∃C:real. window_error_bound(K, b, k, C)",
	},
		"Take κ from the comparison of the first prime sum and let C be (1 − exp(−b))·log 2 + 5·(1 "+
			"− exp(−b))·κ + 10·(exp(b) − 1), which is not negative. At an element c and a height x "+
			"above b, either no prime above the truncation is at most exp(x + b), and then every such "+
			"prime p has log p ≥ x + b, the prime sum is empty and the error negative; or some prime "+
			"above the truncation is at most exp(x + b), and then the comparison holds at c and x. It "+
			"is there the hypothesis of the passage from the comparison to the error, read at s the "+
			"degree of E over K, which is positive, and at the height x, which is positive because the "+
			"width is: the error is at most C. Comparing exp(x + b) with the truncation does not "+
			"decide between the two cases: an interval above the truncation may hold no prime."),
})}

var GaloisWindowErrorBound = galoisWindowErrorBoundThm{family.Add(registry.ProofEntry{
	Name: "GaloisWindowErrorBound",
	Key:  "prop_99be61dbf1b83ad1",
	Reading: "Every Galois number field L has a width between 0 and 1/10, a truncation above " +
		"which every prime is unramified in L, and one constant that bounds the double-window error " +
		"of L at that width and truncation from above, at every element of the group of L and every " +
		"height above the width. The width and the truncation depend on L alone: the width is read " +
		"off two primes that split completely in a Galois field with no real embedding in which the " +
		"ideals of L become principal, and the truncation lies above them. The truncation taken is " +
		"at least the greater of the two primes and at least the absolute values of the " +
		"discriminants of that field and of L, which are not zero, so that a prime above it is " +
		"unramified in both fields; the statement keeps of this that it is unramified in L.",
	Deps: []registry.EntryLike{
		WindowErrorUniformBound,
		galois_window.PrincipalizingHost,
		galois_window.SplitPrimePair,
		galois_window.SplitPrimeSupply,
		dedekind_euler.SplitPrimeBands,
		prime_asymptotics.PrimeBands,
		galois_double_window.GaloisFillerPartitionSupply,
		number_field_lattice.DiscriminantRamification,
		number_field_places.HostIntegralBasis,
		discriminant.IntegralBasisDiscriminantIndependent,
		number_field_places.DegreePositive,
		real_exp_log.LogPos,
		number_field_places.NfGaloisDef,
		number_field_places.NfAboveDef,
		number_field_places.NfPrimeDef,
		ring_ideal.PrimeIdealDef,
	},
	Build: family.Card(Statement{
		Binders: "∀L:field_ops(complex).",
		Hypotheses: []string{
			"nf_galois(L)",
		},
		Conclusion: "∃b:real. ∃k:num. ∃C:real. " +
			"    &0 < b ∧ " +
			"    b ≤ &1 / &10 ∧ " +
			"    (∀p:num. nat_prime(p) ∧ k < p ⇒ nf_unramified(L, p)) ∧ " +
			"    window_error_bound(L, b, k, C)",
	},
		"Let E be a Galois number field with no real embedding that contains L and in which every "+
			"ideal of the integers of L generates a principal ideal, and e its degree, which is "+
			"positive. Take primes p < q that split completely in E with e·log(q/p) ≤ 1/10 and put b = "+
			"e·log(q/p), positive because q/p exceeds 1. The discriminants of E and of L are nonzero "+
			"integers: take k at least q and at least their absolute values, so that a prime above k "+
			"divides neither discriminant and is unramified in E and in L. The uniform bound for L "+
			"inside E at b and k asks four more things, each as a member concludes it: the count of "+
			"the split primes of E in the intervals (X, 2X]; the band density of the primes that split "+
			"completely in L; the band density of all primes; and the supply of block partitions at "+
			"every element and height, which holds at the width e·log(q/p) and the truncation k ≥ q "+
			"because a prime of L above p or q is an ideal of the integers of L, hence principal in E."),
})}

var GaloisBudget = galoisBudgetThm{family.Add(registry.ProofEntry{
	Name: "GaloisBudget",
	Key:  "prop_f6dda8808240cd12",
	Reading: "For a number field F inside a Galois field K, a uniform bound C of the " +
		"double-window error of K, at a width b and a truncation above which every prime is " +
		"unramified in K, gives the budget of the weight of F at a, 1 + a − a·nf_power_count(F), with " +
		"the constant [K:ℚ]·C + 3·b·(1 − exp(−b)) and the exponent 0, for every a with 0 < a and " +
		"a·[F:ℚ] < 1. The bound of a makes the weight a combination of the Frobenius power weights of " +
		"K with positive coefficients, 1 + a − a·[F:ℚ] on the group of K over F and 1 + a off it, " +
		"which is what lets the upper bounds of the single elements be added; irrationality of a is " +
		"not asked. For F the rational field the weight is 1, and for F = K the group of K over F is " +
		"the identity alone. The constant C may have either sign, the coefficients being positive and " +
		"adding up to the degree of K, and of the width positivity alone is asked, no upper bound.",
	Deps: []registry.EntryLike{
		dedekind_euler.NfBudgetWeightDef,
		galois_window.FrobeniusPowerCount,
		double_window.WindowBudgetDef,
		double_window.WindowErrorBoundDef,
		double_window.WeightedWindowSumLinear,
		double_window.WindowPrimeSumWeighted,
		double_window.FrobPowerWeightTotal,
		galois_window.GaloisSubfieldEmbeddings,
		galois_primes.RelativeGaloisGroup,
		galois_correspondence.GaloisTower,
		field_extension.TowerLaw,
	},
	Build: family.Card(Statement{
		Binders: "∀F K:field_ops(complex). ∀b a C:real. ∀k:num.",
		Hypotheses: []string{
			"nf_host(F)",
			"nf_galois(K)",
			"F.carrier ⊆ K.carrier",
			"&0 < b",
			"∀p:num. nat_prime(p) ∧ k < p ⇒ nf_unramified(K, p)",
			"window_error_bound(K, b, k, C)",
			"&0 < a",
			"a * &nf_degree(F) < &1",
		},
		Conclusion: "window_budget(nf_budget_weight(F, a), " +
			"    b, " +
			"    k, " +
			"    &nf_degree(K) * C + &3 * (b * (&1 - exp(-b))), " +
			"    0)",
	},
		"At a prime p above the truncation and j ≥ 1 the count of F is [F:ℚ] times the sum over the "+
			"group H of K over F of the Frobenius power weights of K, and the weights sum to one over the "+
			"group of K. So the weight is the sum over the group of ω(g) times the power weight at g, with "+
			"ω(g) = 1 + a − a·[F:ℚ] on H and 1 + a off it. The ω(g) are positive and add up to the degree "+
			"of K, the order of H being [K:ℚ]/[F:ℚ]. By linearity the centered sum of the weight is the "+
			"sum of ω(g) times the centered prime sum at g, and above the width each of these is at most C "+
			"+ 3·b·(1 − exp(−b))/[K:ℚ], the centered sum exceeding the error by at most the second term."),
})}

var RightHalfStripZeroFree = rightHalfStripZeroFreeThm{family.Add(registry.ProofEntry{
	Name: "RightHalfStripZeroFree",
	Key:  "prop_5178bcb32b83d4f3",
	Reading: "For every number field F, neither the Riemann zeta function nor the " +
		"Dedekind zeta function of F has a zero whose real part lies strictly between 1/2 " +
		"and 1. The field may stand in any type: its zeta function is that of a host in ℂ.",
	Deps: []registry.EntryLike{
		number_field_places.FieldHost,
		number_field_places.DegreePositive,
		dedekind_zeta.DedekindContinuation,
		rational.IrrationalBetween,
		GaloisWindowErrorBound,
		GaloisBudget,
		window_transform.BudgetZeroFree,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(A). ∀z:complex.",
		Hypotheses: []string{
			"number_field(F)",
			"&1 / &2 < re(z)",
			"re(z) < &1",
		},
		Conclusion: "riemann_zeta(z) ≠ complex_of_real(&0) ∧ dedekind_zeta(F, z) ≠ complex_of_real(&0)",
	},
		"Transfer F to a complex host K inside a Galois field L. The uniform double-window "+
			"bound of L, at its width and truncation, gives the budget of the weight of K at an "+
			"irrational a between 0 and 1/[K:ℚ], and the criterion of one budget excludes the zeros "+
			"of both functions in the right half of the strip. The zeta function of F is that of K."),
})}

var DedekindCriticalLine = dedekindCriticalLineThm{family.Add(registry.ProofEntry{
	Name: "DedekindCriticalLine",
	Key:  "prop_f38d4263e361ec12",
	Reading: "For every number field F, every zero s of its " +
		"Dedekind zeta function with 0 < Re s < 1 satisfies Re s = 1/2.",
	Deps: []registry.EntryLike{
		RightHalfStripZeroFree,
		dedekind_zeta.DedekindContinuation,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(A). ∀z:complex.",
		Hypotheses: []string{
			"number_field(F)",
			"&0 < re(z)",
			"re(z) < &1",
			"dedekind_zeta(F, z) = complex_of_real(&0)",
		},
		Conclusion: "re(z) = &1 / &2",
	},
		"A zero with real part above 1/2 contradicts the zero-free right half "+
			"of the strip. A zero z with real part below 1/2 reflects, by the "+
			"Dedekind continuation, to the zero 1 − z, whose real part is above 1/2."),
})}

var ZetaZeroReflection = zetaZeroReflectionThm{family.Add(registry.ProofEntry{
	Name: "ZetaZeroReflection",
	Key:  "prop_aabf44752a16cbce",
	Reading: "A zero z of the Riemann zeta function in " +
		"the open critical strip reflects to the zero 1 − z.",
	Deps: []registry.EntryLike{
		RationalIdealSeries,
		dedekind_zeta.DedekindContinuation,
		riemann_zeta.ZetaContinuation,
		riemann_zeta.ZetaSums,
		cauchy_integral.IdentityTheorem,
	},
	Build: family.Card(Statement{
		Binders: "∀z:complex.",
		Hypotheses: []string{
			"&0 < re(z)",
			"re(z) < &1",
			"riemann_zeta(z) = complex_of_real(&0)",
		},
		Conclusion: "riemann_zeta(complex_of_real(&1) - z) = complex_of_real(&0)",
	},
		"Reindex the rational ideal series to identify the regularizations on Re s > 1. For a "+
			"target s choose R > max(2,∣s∣²/(2 Re s)). The disk D(R,R) contains s and 2 inside the "+
			"right half-plane. Apply the identity theorem to identify the two zeta functions at z "+
			"and at 1 − z, and reflect the zero by the Dedekind continuation of the rational host."),
})}

var RiemannHypothesis = riemannHypothesisThm{family.Add(registry.ProofEntry{
	Name:    "RiemannHypothesis",
	Key:     "prop_3e7a4c449deee6c6",
	Reading: "Every zero of the Riemann zeta function in the open critical strip has real part 1/2.",
	Deps: []registry.EntryLike{
		ZetaZeroReflection,
		RightHalfStripZeroFree,
		RationalIdealSeries,
	},
	Build: family.Card(Statement{
		Binders: "∀z:complex.",
		Hypotheses: []string{
			"&0 < re(z)",
			"re(z) < &1",
			"riemann_zeta(z) = complex_of_real(&0)",
		},
		Conclusion: "re(z) = &1 / &2",
	},
		"A zero with real part above 1/2 contradicts the zero-free right half of the strip, the "+
			"first half of the joint statement read at the rational image in ℝ, which is a number field. "+
			"A zero z with real part below 1/2 reflects to the zero 1 − z, whose real part is above 1/2."),
})}

var CyclicHeckeCriticalLine = cyclicHeckeCriticalLineThm{family.Add(registry.ProofEntry{
	Name: "CyclicHeckeCriticalLine",
	Key:  "prop_e296269bf669f500",
	Reading: "Every zero in the open strip of a Hecke L-function supplied " +
		"by a character of the given cyclic extension lies on the critical line.",
	Deps: []registry.EntryLike{
		DedekindCriticalLine,
		cyclic_reciprocity.CyclicCharacters,
		hecke_analysis.HeckeContinue,
		hecke_analysis.HeckeEuler,
		dedekind_zeta.DedekindContinuation,
		hecke_analysis.FiniteEulerCorrection,
	},
	Build: family.Card(Statement{
		Binders: "∀F E:field_ops(complex). " +
			"∀ψ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"∀ρ:(permutation(complex) → complex). " +
			"∀s:complex.",
		Hypotheses: []string{
			"nf_cyclic(F, E)",
			"finite_hecke(F, ψ)",
			"group_character(nf_relative_group(F, E), ρ)",
			"finite({P:set(complex) | " +
				"        nf_prime(F, P) ∧ " +
				"        (∃W:set(complex). ∃g:permutation(complex). " +
				"            W ∈ nf_fibre(F, E, P) ∧ nf_frobenius(F, E, P, W, g) ∧ hecke_value(F, ψ, P) ≠ ρ(g))})",
			"&0 < re(s)",
			"re(s) < &1",
			"hecke_l(F, ψ, s) = &0",
		},
		Conclusion: "re(s) = &1 / &2",
	},
		"Compare the cyclic character product with the upper zeta function on Re s > 1. Finite Euler "+
			"corrections are invertible in the strip. Continue the identity and use holomorphy of each "+
			"factor there to lift zeros to the upper zeta function. Apply the Dedekind critical-line theorem."),
})}
