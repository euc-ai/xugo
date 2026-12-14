package prime_excess

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/dedekind_zeta"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/frobenius_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/complex/holomorphic_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/lattice_poisson"
	"github.com/euc-ai/xugo/library/proofs/complex/path_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/residue"
	"github.com/euc-ai/xugo/library/proofs/complex/riemann_zeta"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/measure/product_measure"
	"github.com/euc-ai/xugo/library/proofs/probability/finite_probability"
	"github.com/euc-ai/xugo/library/proofs/probability/normal_distribution"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/registry"
)

var GaussianVerticalLine = gaussianVerticalLineThm{family.Add(registry.ProofEntry{
	Name: "GaussianVerticalLine",
	Key:  "prop_6365104ccc6146c2",
	Reading: "The Gaussian vertical integrals on Re s = 2 truncated at heights " +
		"±n converge to the smoothed prime sum with the stated unordered summation.",
	Deps: []registry.EntryLike{
		frobenius_primes.CyclicPrimeSeries,
		lattice_poisson.GaussianTransform,
		product_coordinates.FiniteProductLebesgue,
		holomorphic_integral.HolomorphicIntegral,
		complex_measure_integral.ComplexDominatedConvergenceAE,
		lebesgue_riemann.LebesgueIntegralInterval,
		path_integral.ComplexHasIntegralDef,
		path_integral.PathIntegralDef,
		product_measure.ProductIntegral,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀g:permutation(complex). ∀v t:real.",
		Hypotheses: []string{
			"nf_galois(K)",
			"g ∈ nf_group(K).carrier",
			"&0 < v",
		},
		Conclusion: "(λn:num. complex_integral(frob_integrand(K, g, v, t), -real_of_num(n), &n)) ⟶ " +
			"frob_smoothed(K, g, v, t) ∧ " +
			"unordered_complex_sums({p:num | nat_prime(p)}, " +
			"    λp:num. complex_of_real(frob_mass(K, g, p) * frob_gaussian(v, t - log(&p))), " +
			"    frob_smoothed(K, g, v, t)) ∧ " +
			"(∃C:real. ∀y:real. |frob_integrand(K, g, v, t, y)| ≤ C * exp(-v * y ^ 2 / &2))",
	},
		"N24 · §3.2 · Primes/Gaussian/Proof. Extend the real and imaginary integrands by zero off the "+
			"interval. Pass to Lebesgue integration and interchange sums using absolute convergence and a "+
			"common Gaussian bound. Complete the square and use the one-dimensional Fourier transform."),
})}

var FixedRectangle = fixedRectangleThm{family.Add(registry.ProofEntry{
	Name: "FixedRectangle",
	Key:  "prop_2762a453940ad0b6",
	Reading: "A fixed rectangle containing the selected pole gives a common Gaussian " +
		"contour shift for all g and variance coefficients in [c,2c]. For ∣t−T∣ ≤ δT/20 " +
		"the residue approximation has error at most exp((2δ−1/2)T) eventually.",
	Deps: []registry.EntryLike{
		frobenius_primes.CyclicPrimeSeries,
		residue.RectangleIndex,
		residue.ResidueTheorem,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀d c:real. ∀z:complex.",
		Hypotheses: []string{
			"nf_galois(K)",
			"&0 < d",
			"d < real_of_num(1) / &1000",
			"frob_pole(K, z)",
			"real_of_num(1) / &2 + &10 * d < re(z)",
			"&0 < c",
			"&2 * c ≤ d ^ 2 / real_of_num(10) ^ 12",
		},
		Conclusion: "∃S:set(complex). ∃M:real. " +
			"    frob_rectangle(K, d, c, z, S) ∧ " +
			"    (∀g:permutation(complex). ∀T t a:real. " +
			"        g ∈ nf_group(K).carrier ∧ M ≤ T ∧ c ≤ a ∧ a ≤ &2 * c ∧ |t - T| ≤ d * T / &20 ⇒ " +
			"        |frob_smoothed(K, g, a * T, t) - " +
			"        module_sum(complex_add, complex_of_real(&0), S ∪ {complex_of_real(&1)}, λw:complex. frob_residue(K, g, w) * frob_kernel(a * T, t, w))| ≤ " +
			"        exp((d * &2 - &1 / &2) * T))",
	},
		"N12 · §3.2 · Primes/Gaussian/Contour. Choose H above the pole with cH² ≥ 32 "+
			"and avoid the finite bad heights. Take the left edge between 1/2 + δ/2 and 1/2 "+
			"+ δ, avoiding poles. Use compactness on three sides and absolute convergence "+
			"with Gaussian decay outside. Enlarge slightly to compute the winding numbers."),
})}

var AveragedConverse = averagedConverseThm{family.Add(registry.ProofEntry{
	Name: "AveragedConverse",
	Key:  "prop_777936f051b1c4ad",
	Reading: "Under the critical-line hypothesis for K, every permitted " +
		"logarithmic interval of length ℓ contains a dilation whose weighted prime " +
		"mass is at most the logarithmic measure of E times 1/[K:ℚ] + C m^(δ/1000)/√X.",
	Deps: []registry.EntryLike{
		dedekind_zeta.DedekindContinuation,
		frobenius_primes.CyclicPrimeSeries,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀g:permutation(complex). ∀l:real.",
		Hypotheses: []string{
			"nf_galois(K)",
			"g ∈ nf_group(K).carrier",
			"&0 < l",
			"∀z:complex. &0 < re(z) ∧ re(z) < &1 ∧ dedekind_zeta(K, z) = &0 ⇒ re(z) = real_of_num(1) / &2",
		},
		Conclusion: "∃C:real. " +
			"    &0 < C ∧ " +
			"    (∀X m d u:real. ∀E:set(real). " +
			"        real_of_num(1) ≤ X ∧ " +
			"        real_of_num(1) ≤ m ∧ " +
			"        &0 < d ∧ " +
			"        d < &1 / &1000 ∧ " +
			"        lebesgue_measurable(E) ∧ " +
			"        (∀x:real. x ∈ E ⇒ &0 < x ∧ |log(x)| ≤ d * log(m) / &1000) ∧ " +
			"        |u| ≤ d * log(m) / &1000 ∧ " +
			"        |u + l| ≤ d * log(m) / &1000 ⇒ " +
			"        ∃t:real. " +
			"            u ≤ t ∧ " +
			"            t ≤ u + l ∧ " +
			"            real_sum({p:num | nat_prime(p) ∧ exp(t) * &p / X ∈ E}, frob_mass(K, g)) ≤ " +
			"            lebesgue_integral(λx:real. COND(x ∈ E, &1 / x, &0)) * " +
			"            (&1 / &nf_degree(K) + C * exp(d * log(m) / &1000) / real_sqrt(X)))",
	},
		"N17 · Theorem 3.1 · strengthened paper statement. Average over the dilations "+
			"using a compactly supported smooth weight. Establish the required global "+
			"estimates for its explicit formula and then choose a point below the average. "+
			"The fixed-rectangle estimate alone controls only the earlier Gaussian windows."),
})}

var ExplicitFormula = explicitFormulaThm{family.Add(registry.ProofEntry{
	Name: "ExplicitFormula",
	Key:  "prop_85690232e6ed8d8d",
	Reading: "One finite pole list yields a periodic Gaussian window and an " +
		"explicit formula with main term b/[K:ℚ]. The error is at most exp((3δ−1/2)T) " +
		"for ∣u∣ ≤ δT/50, R ≥ δT/1000 and all allowed variance coefficients.",
	Deps: []registry.EntryLike{
		frobenius_primes.CyclicPrimeSeries,
		FixedRectangle,
		holomorphic_integral.HolomorphicIntegral,
		GaussianVerticalLine,
		product_coordinates.FiniteProductLebesgue,
		residue.LogDerivativeAtZero,
		normal_distribution.NormalDensityExpTilt,
		product_measure.ProductIntegral,
		lebesgue_riemann.LebesgueIntegralInterval,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀d c:real. ∀z:complex.",
		Hypotheses: []string{
			"nf_galois(K)",
			"&0 < d",
			"d < real_of_num(1) / &1000",
			"frob_pole(K, z)",
			"real_of_num(1) / &2 + &10 * d < re(z)",
			"&0 < c",
			"&2 * c ≤ d ^ 2 / real_of_num(10) ^ 12",
		},
		Conclusion: "∃S:set(complex). " +
			"    frob_rectangle(K, d, c, z, S) ∧ " +
			"    (∀b:real. " +
			"        &0 < b ⇒ " +
			"        ∃M:real. ∀g:permutation(complex). ∀T u a R:real. " +
			"            g ∈ nf_group(K).carrier ∧ " +
			"            M ≤ T ∧ " +
			"            c ≤ a ∧ " +
			"            a ≤ &2 * c ∧ " +
			"            |u| ≤ d * T / &50 ∧ " +
			"            d * T / &1000 ≤ R ⇒ " +
			"            frob_periodic(b, frob_window(b, a * T)) ∧ " +
			"            |frob_window_sum(K, g, T, u, R, frob_window(b, a * T)) - " +
			"            b / &nf_degree(K) - " +
			"            re(module_sum(complex_add, complex_of_real(&0), S, λw:complex. frob_residue(K, g, w) * (exp(complex_of_real(b) * (w - &1)) - &1) / (w - &1) * frob_kernel(a * T, T - u, w)))| ≤ " +
			"            exp((d * &3 - &1 / &2) * T))",
	},
		"N13 · §3.2 · Primes/Gaussian/Proof. Invert on Re s = 2, shift on the fixed "+
			"rectangle and integrate over a window of length b. Separate the pole at one, "+
			"include multiplicities through residues and pad the common list with zeros. "+
			"Gaussian domination absorbs the linear factor from complex differentiation."),
})}

var SmoothedExcess = smoothedExcessThm{family.Add(registry.ProofEntry{
	Name: "SmoothedExcess",
	Key:  "prop_bbe94997e1862cf0",
	Reading: "A pole to the right of the critical line yields one class and fixed " +
		"scale parameters giving positive smoothed excess on a full batch of dilations for " +
		"all sufficiently large b. The weight sums to one on every logarithmic period orbit.",
	Deps: []registry.EntryLike{
		frobenius_primes.SubfieldResidues,
		ExplicitFormula,
		FixedRectangle,
		riemann_zeta.ZetaContinuation,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀z:complex. ∀q:num.",
		Hypotheses: []string{
			"nf_galois(K)",
			"frob_pole(K, z)",
			"nat_prime(q)",
		},
		Conclusion: "∃g:permutation(complex). ∃j N:num. ∃c:real. " +
			"    g ∈ nf_group(K).carrier ∧ " +
			"    100000 ≤ j ∧ " +
			"    &0 < c ∧ " +
			"    (∀b:num. " +
			"        N ≤ b ⇒ " +
			"        ∃W:set(prod(real, real)). ∃f:(real → real). frob_signal(K, g, q, c, b, b ^ j, W, f))",
	},
		"N14 · Lemma 3.5 · Primes/Select/Proof. Fix a small positive variance interval, then the "+
			"rectangle, then a coefficient avoiding ties between nonconjugate poles. For a nonreal "+
			"pole choose a nonzero residue and phase window. At real points use the alternating series "+
			"for ζ and the zero residue sum to select a positive residue. Renormalize after truncation."),
})}

var CommonBand = commonBandThm{family.Add(registry.ProofEntry{
	Name: "CommonBand",
	Key:  "prop_5e251ea93f7b8b11",
	Reading: "The smoothed signal yields one fundamental band and a trimmed core satisfying " +
		"all scale constraints and the required excess simultaneously for the selected dilations.",
	Deps: []registry.EntryLike{
		SmoothedExcess,
		finite_probability.FiniteHoeffding,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀g:permutation(complex). ∀q j:num. ∀c:real.",
		Hypotheses: []string{
			"nf_galois(K)",
			"g ∈ nf_group(K).carrier",
			"nat_prime(q)",
			"100000 ≤ j",
			"&0 < c",
		},
		Conclusion: "∃N:num. ∀b m:num. ∀W:set(prod(real, real)). ∀f:(real → real). " +
			"    N ≤ b ∧ m = b ^ j ∧ (∃u:num. m = q ^ u) ∧ frob_signal(K, g, q, c, b, m, W, f) ⇒ " +
			"    ∃L I:set(prod(real, real)). " +
			"        regular_scale(q, j, c, b, m, L, I, W) ∧ prime_excess_at(K, q, b, m, I, W, g)",
	},
		"N15 · Lemma 3.3 · Primes/Round/Proof. Subdivide the logarithmic circle and choose one "+
			"lift per cell. Control the losses simultaneously on a finite dilation net. Use the "+
			"core buffer to pass from the net to the entire band and verify each scale condition."),
})}

var PrimeTarget = primeTargetThm{family.Add(registry.ProofEntry{
	Name: "PrimeTarget",
	Key:  "prop_cc71abb3525231f",
	Reading: "A counterexample in a number field yields one fixed Galois " +
		"field with the density property. For every prime q some fixed " +
		"automorphism and scale parameters give excess at arbitrarily large scales.",
	Deps: []registry.EntryLike{
		number_field_places.FieldHost,
		dedekind_zeta.DedekindContinuation,
		frobenius_primes.SubfieldResidues,
		frobenius_primes.WeightedChebotarev,
		CommonBand,
		SmoothedExcess,
	},
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(complex). ∀z:complex.",
		Hypotheses: []string{
			"nf_host(F)",
			"&0 < re(z)",
			"re(z) < &1",
			"dedekind_zeta(F, z) = complex_of_real(&0)",
			"re(z) ≠ &1 / &2",
		},
		Conclusion: "∃K:field_ops(complex). " +
			"    nf_galois(K) ∧ " +
			"    prime_density(K) ∧ " +
			"    (∀q:num. " +
			"        nat_prime(q) ⇒ " +
			"        ∃g:permutation(complex). ∃j:num. ∃c:real. " +
			"            100000 ≤ j ∧ " +
			"            &0 < c ∧ " +
			"            (∀d:num. ∃b m:num. ∃L I W:set(prod(real, real)). " +
			"                regular_scale(q, j, c, b, m, L, I, W) ∧ " +
			"                d ≤ b ∧ " +
			"                prime_excess_at(K, q, b, m, I, W, g)))",
	},
		"N16 · §3.1 · Primes/Theorem. Reflect the zero into Re s > 1/2 and take a "+
			"normal closure in ℂ. The subfield identity supplies a nonzero residue. Fix q, "+
			"take b through powers of q and use the common-band margin to retain excess b/m."),
})}
