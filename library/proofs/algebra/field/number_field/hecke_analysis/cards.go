package hecke_analysis

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/dedekind_zeta"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/idele_class"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/unit_theorem"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_power_series"
	"github.com/euc-ai/xugo/library/proofs/complex/dirichlet_series"
	"github.com/euc-ai/xugo/library/proofs/complex/gamma_factors"
	"github.com/euc-ai/xugo/library/proofs/complex/holomorphic_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/lattice_poisson"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/measure/product_measure"
	"github.com/euc-ai/xugo/library/registry"
)

var RayUnitDomain = rayUnitDomainThm{family.Add(registry.ProofEntry{
	Name: "RayUnitDomain",
	Key:  "prop_54751964f1e1de9",
	Reading: "Ray units have finite index among the units. Their logarithms " +
		"have a bounded fundamental region on the weighted zero-sum hyperplane.",
	Deps: []registry.EntryLike{
		idele_class.RayClass,
		unit_theorem.UnitLattice,
		product_coordinates.LinearChange,
		product_measure.ProductIntegral,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀I:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"ring_ideal(nf_integers(K), I)",
			"I ≠ {complex_of_real(&0)}",
		},
		Conclusion: "finite(left_cosets(complex_mul, nf_units(K), ray_units(K, I))) ∧ " +
			"(∃R:real. ∀t:((complex → complex) → real). " +
			"    real_sum(nf_arch(K), λu:(complex → complex). real_of_num(nf_mult(u)) * t(u)) = &0 ⇒ " +
			"    ∃x:complex. " +
			"        x ∈ ray_units(K, I) ∧ " +
			"        (∀u:(complex → complex). u ∈ nf_arch(K) ⇒ |log(|u(x)|) - t(u)| ≤ R)) ∧ " +
			"(∃n:num. ∃u:(num → complex → complex). ∃B:set(num → real). " +
			"    nf_unit_strip(K, n, u, ray_units(K, I), B))",
	},
		"H07 · §3 · Arith/Adele/Global. Take the kernel of the finite residue and "+
			"signature maps and use the unit lattice. Account for the finite torsion "+
			"multiplicity in unfolding the orbits. Separate radial and logarithmic "+
			"coordinates before interchanging absolutely convergent sums and integrals."),
})}

var RayCosetSum = rayCosetSumThm{family.Add(registry.ProofEntry{
	Name: "RayCosetSum",
	Key:  "prop_a679267f87fb36cb",
	Reading: "A ray class with a finite modulus and positivity at real places has " +
		"an ideal series indexed by ray-unit orbits in a translate of an ideal lattice.",
	Deps: []registry.EntryLike{
		idele_class.RayClass,
		idele_class.FiniteHecke,
		number_field_places.Places,
		number_field_lattice.MinkowskiLattice,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). ∀I J:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"ring_ideal(nf_integers(K), I)",
			"I ≠ {complex_of_real(&0)}",
			"ring_ideal(nf_integers(K), J)",
			"J ≠ {complex_of_real(&0)}",
			"∃x:complex. x ∈ J ∧ x - complex_of_real(&1) ∈ I",
		},
		Conclusion: "(∃a:complex. " +
			"    a ∈ J ∧ " +
			"    a - complex_of_real(&1) ∈ I ∧ " +
			"    (∀x:complex. " +
			"        x ∈ J ∧ x - complex_of_real(&1) ∈ I ⇔ x - a ∈ ideal_mul(nf_integers(K), J, I))) ∧ " +
			"(∀x y:complex. " +
			"    x ∈ ray_slice(K, I, J) ∧ y ∈ ray_slice(K, I, J) ⇒ " +
			"    (image(K.mul(x), nf_integers(K).carrier) = image(K.mul(y), nf_integers(K).carrier) ⇔ " +
			"        x / y ∈ ray_units(K, I))) ∧ " +
			"(∀s:complex. " +
			"    &1 < re(s) ⇒ " +
			"    ∃T:set(complex). ∃A:set(set(complex)). ∃v:complex. " +
			"        T ⊆ ray_slice(K, I, J) ∧ " +
			"        (∀x:complex. x ∈ ray_slice(K, I, J) ⇒ ∃t:complex. t ∈ T ∧ x / t ∈ ray_units(K, I)) ∧ " +
			"        (∀x y:complex. x ∈ T ∧ y ∈ T ∧ x / y ∈ ray_units(K, I) ⇒ x = y) ∧ " +
			"        A = " +
			"        {B:set(complex) | " +
			"            ring_ideal(nf_integers(K), B) ∧ " +
			"            (∃x:complex. " +
			"                x ∈ ray_slice(K, I, J) ∧ " +
			"                ideal_mul(nf_integers(K), J, B) = image(K.mul(x), nf_integers(K).carrier))} ∧ " +
			"        unordered_complex_sums(A, " +
			"            λB:set(complex). " +
			"                complex_cpow(complex_of_real(&number_ideal_norm(field_ring(K), B)), -s), " +
			"            v) ∧ " +
			"        unordered_complex_sums(T, " +
			"            λx:complex. " +
			"                complex_cpow(complex_of_real( " +
			"                        |field_norm(field_ring(K), rational_image(K), x)| / " +
			"                        &number_ideal_norm(field_ring(K), J)), " +
			"                    -s), " +
			"            v))",
	},
		"H05 · §3 · Arith/Thesis/LocalHaar. Take an integral representative J of the "+
			"inverse class. Write JI = (x), with x in J, congruent to one modulo the modulus "+
			"and positive at every real embedding. The Chinese remainder theorem gives one "+
			"coset of the product ideal. Exclude zero and expand positivity by sign characters."),
})}

var FiniteEulerCorrection = finiteEulerCorrectionThm{family.Add(registry.ProofEntry{
	Name: "FiniteEulerCorrection",
	Key:  "prop_b24a2045f35fa77",
	Reading: "A finite product of integer powers of 1−αN^(−s), with N > 1 and ∣α∣ ≤ 1, is " +
		"holomorphic and nonzero on Re s > 0. It preserves local orders and logarithmic residues.",
	Deps: []registry.EntryLike{
		idele_class.FiniteHecke,
		complex_power_series.ExpScaledDerivative,
		complex_power_series.AbsExp,
	},
	Build: family.Card(Statement{
		Binders: "∀S:set(A). ∀a:(A → complex). ∀N:(A → num). ∀k:(A → int).",
		Hypotheses: []string{
			"finite(S)",
			"∀x:A. x ∈ S ⇒ 1 < N(x) ∧ |a(x)| ≤ &1",
		},
		Conclusion: "∃f:(complex → complex). " +
			"    holomorphic_on({z:complex | &0 < re(z)}, f) ∧ " +
			"    (∀z:complex. " +
			"        &0 < re(z) ⇒ " +
			"        f(z) ≠ &0 ∧ " +
			"        f(z) = " +
			"        complex_product(S, " +
			"            λx:A. " +
			"                group_zpow(field_units(complex_field_ops), " +
			"                    complex_of_real(&1) - a(x) * complex_cpow(complex_of_real(&N(x)), -z), " +
			"                    k(x)))) ∧ " +
			"    (∀z:complex. ∀u:(complex → complex). ∀r:real. " +
			"        &0 < re(z) ∧ &0 < r ∧ holomorphic_on({s:complex | |s - z| < r}, u) ∧ u(z) ≠ &0 ⇒ " +
			"        ∀m:num. " +
			"            complex_zero_order(λs:complex. " +
			"                    f(s) * u(s) * monoid_pow(complex_mul, complex_of_real(&1), s - z, m), " +
			"                z) = " +
			"            m ∧ " +
			"            complex_pole_order(λs:complex. " +
			"                    f(s) * u(s) / monoid_pow(complex_mul, complex_of_real(&1), s - z, m), " +
			"                z) = " +
			"            m ∧ " +
			"            complex_residue(hecke_log_derivative(λs:complex. " +
			"                        f(s) * u(s) * monoid_pow(complex_mul, complex_of_real(&1), s - z, m)), " +
			"                z) = " +
			"            complex_of_real(&m) ∧ " +
			"            complex_residue(hecke_log_derivative(λs:complex. " +
			"                        f(s) * u(s) / monoid_pow(complex_mul, complex_of_real(&1), s - z, m)), " +
			"                z) = " +
			"            -complex_of_real(&m))",
	},
		"H48 · §3 · LFunction/EulerFactors. Use the real logarithm of N. On Re "+
			"s ≥ δ > 0 each factor has modulus at least 1−N^(−δ). Check removal and "+
			"restoration of the finite factors in both directions, including α = 0."),
})}

var RayThetaPoisson = rayThetaPoissonThm{family.Add(registry.ProofEntry{
	Name: "RayThetaPoisson",
	Key:  "prop_4bcaf8880ec75fe8",
	Reading: "Poisson inversion for the shifted Gaussian lattice sums of the real signature " +
		"terms identifies the zero modes and gives exponential remainder bounds at both ends.",
	Deps: []registry.EntryLike{
		RayCosetSum,
		lattice_poisson.GaussianPoisson,
		dedekind_zeta.IdealTheta,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀M N:(num → num → real). ∀t b:(num → real). ∀J:set(num). ∀x:(num → real).",
		Hypotheses: []string{
			"determinant(real_ring, n, M) ≠ &0",
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, M(i), N(j)) = COND(i = j, &1, &0)",
			"∀j:num. j < n ⇒ &0 < t(j)",
			"J ⊆ {i:num | i < n}",
		},
		Conclusion: "(J ≠ ∅ ⇒ poisson_dual(n, t, J, λj:num. real_of_num(0)) = &0) ∧ " +
			"(∃C d:real. " +
			"    &0 < d ∧ " +
			"    (∀r:real. " +
			"        &1 ≤ r ⇒ " +
			"        |poisson_period(n, M, λj:num. r * t(j), J, b, x) - " +
			"        COND((λj:num. COND(j < n, -x(j), &0)) ∈ poisson_lattice(n, M) ∧ J = ∅, complex_of_real(&1), &0)| ≤ " +
			"        C * exp(-d * r ^ 2))) ∧ " +
			"(∃C d:real. " +
			"    &0 < d ∧ " +
			"    (∀r:real. " +
			"        &1 ≤ r ⇒ " +
			"        |complex_of_real(|determinant(real_ring, n, M)| / r ^ n) * " +
			"        poisson_period(n, M, λj:num. t(j) / r, J, b, x) - " +
			"        COND((λj:num. COND(j < n, b(j), &0)) ∈ poisson_lattice(n, N) ∧ J = ∅, poisson_phase(n, x, b) / complex_of_real(real_product({i:num | i < n}, t)), &0)| ≤ " +
			"        C * exp(-d * r ^ 2)))",
	},
		"H06 · §3 · Arith/Thesis/Poisson. Multiply by a coordinate at each odd real place and "+
			"use ordinary Gaussians elsewhere. Apply shifted Gaussian summation with the phase "+
			"intact. The odd dual zero mode vanishes. For the even mode retain the covolume factor."),
})}

var HeckeEuler = heckeEulerThm{family.Add(registry.ProofEntry{
	Name: "HeckeEuler",
	Key:  "prop_bb0c142581bc5bce",
	Reading: "For Re s > 1 the Hecke series converges absolutely to a nonzero " +
		"Euler product. The real parity terms admit their Gaussian Mellin formulas.",
	Deps: []registry.EntryLike{
		idele_class.FiniteHecke,
		RayCosetSum,
		RayUnitDomain,
		gamma_factors.GammaFactors,
		dedekind_zeta.DedekindContinuation,
		holomorphic_integral.HolomorphicIntegral,
		FiniteEulerCorrection,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"∀s:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"finite_hecke(K, χ)",
			"&1 < re(s)",
		},
		Conclusion: "dirichlet_sums(hecke_coeff(K, χ), s, dirichlet_series(hecke_coeff(K, χ), s)) ∧ " +
			"dirichlet_series(hecke_coeff(K, χ), s) ≠ &0 ∧ " +
			"(λn:num. " +
			"    complex_product( " +
			"        {P:set(complex) | nf_prime(K, P) ∧ number_ideal_norm(field_ring(K), P) ≤ n}, " +
			"        λP:set(complex). " +
			"            complex_inv(complex_of_real(&1) - " +
			"                hecke_value(K, χ, P) * " +
			"                complex_cpow(complex_of_real(&number_ideal_norm(field_ring(K), P)), -s)))) ⟶ " +
			"dirichlet_series(hecke_coeff(K, χ), s) ∧ " +
			"(∀x:real. ∀k:num. " +
			"    x ≠ &0 ∧ k ≤ 1 ⇒ " +
			"    (λn:num. " +
			"        complex_integral(λt:real. " +
			"                complex_of_real((t * x) ^ k * exp(-π * (t * x) ^ 2)) * " +
			"                complex_cpow(complex_of_real(t), s - &1), " +
			"            real_of_num(1) / &suc(n), " +
			"            &suc(n))) ⟶ " +
			"    complex_of_real((x / |x|) ^ k / &2) * " +
			"    complex_cpow(complex_of_real(|x|), -s) * " +
			"    gamma_real_place(s + complex_of_real(&k))) ∧ " +
			"(∃R:real. " +
			"    real_sums(λn:num. |hecke_coeff(K, χ, suc(n)) * complex_cpow(complex_of_real(&suc(n)), -s)|, " +
			"        R))",
	},
		"H08 · §3 · Arith/Thesis/Unfold. Expand by unique ideal factorization and unfold the "+
			"ray-unit orbits. Separate the two real parities and count complex places twice. Match the "+
			"factors outside the modulus and restore the finite corrections to the primitive series."),
})}

var HeckeContinue = heckeContinueThm{family.Add(registry.ProofEntry{
	Name: "HeckeContinue",
	Key:  "prop_b435b5c51990ae3d",
	Reading: "Every nontrivial finite-order Hecke character has a holomorphic " +
		"L-function on Re s > 0 agreeing with its Dirichlet series on Re s > 1.",
	Deps: []registry.EntryLike{
		RayThetaPoisson,
		RayUnitDomain,
		HeckeEuler,
		gamma_factors.GammaFactors,
		holomorphic_integral.HolomorphicIntegral,
		FiniteEulerCorrection,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"finite_hecke(K, χ)",
			"¬hecke_trivial(K, χ)",
		},
		Conclusion: "holomorphic_on({s:complex | &0 < re(s)}, hecke_l(K, χ)) ∧ " +
			"(∀s:complex. &1 < re(s) ⇒ dirichlet_sums(hecke_coeff(K, χ), s, hecke_l(K, χ, s)))",
	},
		"H09 · §3 · Arith/Thesis/Continuation. The even zero modes have equal residues "+
			"at one across ray classes, so orthogonality cancels them. Odd terms lack this "+
			"pole. Exponential decay absorbs one logarithmic derivative on compacts. Divide "+
			"out the gamma factors and restore the nonvanishing finite Euler corrections."),
})}

var RealAtOne = realAtOneThm{family.Add(registry.ProofEntry{
	Name:    "RealAtOne",
	Key:     "prop_cfaa17581a24cbfb",
	Reading: "For a nontrivial real Hecke character χ, L(1,χ) is nonzero.",
	Deps: []registry.EntryLike{
		HeckeContinue,
		dedekind_zeta.DedekindContinuation,
		HeckeEuler,
		dirichlet_series.LandauSingularity,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"finite_hecke(K, χ)",
			"¬hecke_trivial(K, χ)",
			"∀x:prod(set(complex) → complex, (complex → complex) → complex). " +
				"    x ∈ idele_carrier(K) ⇒ im(χ(x)) = &0",
		},
		Conclusion: "hecke_l(K, χ, &1) ≠ &0",
	},
		"H10 · §3 · Arith/Thesis/Positive. A zero would make ζ_K L(χ) regular along [1/2,∞). Its "+
			"Euler expansion has nonnegative coefficients, and the square-ideal subseries diverges "+
			"at 1/2. The abscissa lies in [1/2,1], contradicting Landau’s singularity theorem."),
})}

var BoundaryNonzero = boundaryNonzeroThm{family.Add(registry.ProofEntry{
	Name: "BoundaryNonzero",
	Key:  "prop_c1f1cb9794d4a365",
	Reading: "On Re s = 1 every Hecke factor is nonzero " +
		"except at the trivial character’s simple pole at one.",
	Deps: []registry.EntryLike{
		RealAtOne,
		HeckeContinue,
		dedekind_zeta.DedekindContinuation,
		FiniteEulerCorrection,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex). " +
			"∀s:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"finite_hecke(K, χ)",
			"re(s) = &1",
		},
		Conclusion: "hecke_l(K, χ, s) = &0 ⇔ s = &1 ∧ hecke_trivial(K, χ)",
	},
		"H11 · §3 · Arith/Thesis/Nonvanishing. Apply 3 + 4 cos θ + cos(2θ) ≥ 0 to the "+
			"logarithms of the Euler products from the right. At height zero use "+
			"nonvanishing at one for the exceptional nontrivial real character with χ² = 1."),
})}

var PrimeSeries = primeSeriesThm{family.Add(registry.ProofEntry{
	Name: "PrimeSeries",
	Key:  "prop_338305457b53800d",
	Reading: "The degree-one prime series weighted by a finite Hecke character and log p continues " +
		"to Re s > 1/2 with simple poles of residue −ord L. The trivial pole at one contributes +1.",
	Deps: []registry.EntryLike{
		BoundaryNonzero,
		HeckeEuler,
		FiniteEulerCorrection,
	},
	Build: family.Card(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀χ:(prod(set(complex) → complex, (complex → complex) → complex) → complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"finite_hecke(K, χ)",
		},
		Conclusion: "∃f r:(complex → complex). " +
			"    simple_residues(f, r) ∧ " +
			"    (∀s:complex. " +
			"        &1 < re(s) ⇒ " +
			"        unordered_complex_sums({P:set(complex) | nf_prime(K, P) ∧ nf_f(K, P) = 1}, " +
			"            λP:set(complex). " +
			"                hecke_value(K, χ, P) * " +
			"                complex_of_real(log(&nf_below(K, P))) * " +
			"                complex_cpow(complex_of_real(&nf_below(K, P)), -s), " +
			"            f(s))) ∧ " +
			"    (∀z:complex. " +
			"        &1 / &2 < re(z) ⇒ " +
			"        r(z) = " +
			"        COND(hecke_trivial(K, χ) ∧ z = &1, " +
			"            complex_of_real(&1), " +
			"            -complex_of_real(&complex_zero_order(hecke_l(K, χ), z))))",
	},
		"H18 · §3 · Primes/Hecke. Subtract higher powers, larger residue degrees and finitely "+
			"many bad primes from −L′/L. The differences converge normally on compact subsets of Re "+
			"s > 1/2. The later change from 1/p to (p−1)/p² also gives a holomorphic error there."),
})}
