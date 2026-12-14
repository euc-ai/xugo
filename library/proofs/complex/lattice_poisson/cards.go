package lattice_poisson

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/complex/cauchy_integral"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_exp"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_power_series"
	"github.com/euc-ai/xugo/library/proofs/complex/holomorphic_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/complex_measure_integral"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_riemann"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/topology/complete_metric"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/matrix_norm"
	"github.com/euc-ai/xugo/library/registry"
)

var GaussianTransform = gaussianTransformThm{family.Add(registry.ProofEntry{
	Name: "GaussianTransform",
	Key:  "prop_c8213c7d274810f7",
	Reading: "The one-dimensional Fourier transform of the Gaussian and of its " +
		"linear-coordinate multiple has the explicit scaled Gaussian form in the 2π convention.",
	Deps: []registry.EntryLike{
		product_coordinates.FiniteProductLebesgue,
		holomorphic_integral.HolomorphicIntegral,
		lebesgue_riemann.GaussianIntegral,
		complex_measure_integral.ComplexIntegralScale,
		complex_exp.AbsExpIOfReal,
		cauchy_integral.IdentityTheorem,
	},
	Build: family.Card(Statement{
		Binders: "∀t y:real. ∀b:bool.",
		Hypotheses: []string{
			"&0 < t",
		},
		Conclusion: "(λn:num. " +
			"    complex_integral(λx:real. " +
			"            complex_of_real(COND(b, t * x, &1) * exp(-π * (t * x) ^ 2)) * " +
			"            exp(-complex_i * complex_of_real(&2 * π * y * x)), " +
			"        -real_of_num(n), " +
			"        &n)) ⟶ " +
			"COND(b, -complex_i * complex_of_real(y / t), &1) * complex_of_real(exp(-π * (y / t) ^ 2) / t) ∧ " +
			"(∀n:num. ∀a u:(num → real). ∀J:set(num). " +
			"    (∀j:num. j < n ⇒ &0 < a(j)) ⇒ " +
			"    complex_integrable({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
			"        borel_sets(euclidean_topology(n)), " +
			"        product_lebesgue(n), " +
			"        λx:(num → real). poisson_gaussian(n, a, J, x) * poisson_phase(n, x, λj:num. -u(j))) ∧ " +
			"    complex_measure_integral({x:num → real | vec⟨n⟩(real_of_num(0), x)}, " +
			"        borel_sets(euclidean_topology(n)), " +
			"        product_lebesgue(n), " +
			"        λx:(num → real). poisson_gaussian(n, a, J, x) * poisson_phase(n, x, λj:num. -u(j))) = " +
			"    poisson_dual(n, a, J, u))",
	},
		"Z13 · §1 · Arith/Thesis/Poisson. Complete the square for a real exponential parameter and "+
			"use holomorphic uniqueness to extend to complex parameters. Differentiate in the frequency "+
			"for the linear multiplier. Multiply the coordinate formulas for the archimedean factors."),
})}

var PeriodicUniqueness = periodicUniquenessThm{family.Add(registry.ProofEntry{
	Name: "PeriodicUniqueness",
	Key:  "prop_b33f6c795f213c9b",
	Reading: "Continuous ℤᵈ-periodic functions are uniquely " +
		"determined by their integer Fourier coefficients.",
	Deps: []registry.EntryLike{
		product_coordinates.FiniteProductLebesgue,
		product_coordinates.LinearChange,
		complex_exp.AbsExpIOfReal,
		complex_exp.EulerOfReal,
		real_trigonometry.SinAbsLessEqOne,
		complete_metric.HeineCantor,
		complex_power_series.ExpAdd,
		complex_power_series.ExpScaledDerivative,
		real_trigonometry.SinPositivePi,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀f:((num → real) → complex). ∀x:(num → real).",
		Hypotheses: []string{
			"∀x:(num → real). ∀ε:real. " +
				"    &0 < ε ⇒ " +
				"    ∃r:real. &0 < r ∧ (∀y:(num → real). (∀i:num. i < n ⇒ |x(i) - y(i)| < r) ⇒ |f(x) - f(y)| < ε)",
			"∀x:(num → real). ∀k:(num → int). f(λj:num. x(j) + real_of_int(k(j))) = f(x)",
			"∀k:(num → int). k ∈ poisson_indices(n) ⇒ poisson_coef(n, f, k) = &0",
		},
		Conclusion: "f(x) = &0",
	},
		"Z15 · §1 · Arith/Thesis/Poisson. Convolve the difference on the unit box with "+
			"the product of one-dimensional Fejér kernels. The finite expansion vanishes "+
			"by the coefficient hypothesis. Normalization and tail bounds give uniform "+
			"approximation. Split translated periodic boxes coordinate by coordinate."),
})}

var LatticePeriodization = latticePeriodizationThm{family.Add(registry.ProofEntry{
	Name: "LatticePeriodization",
	Key:  "prop_549631fdce893750",
	Reading: "Periodized shifted and modulated Gaussians and the corresponding " +
		"dual sums converge absolutely and locally uniformly. Their Fourier " +
		"coefficients carry the dual frequencies and inverse determinant factor.",
	Deps: []registry.EntryLike{
		number_field_lattice.MinkowskiLattice,
		GaussianTransform,
		product_coordinates.LinearChange,
		matrix_norm.CompactInjectiveMatrixBounds,
		determinant.DeterminantMultiplicative,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀M N:(num → num → real). ∀t b:(num → real). ∀J:set(num). ∀k:(num → int).",
		Hypotheses: []string{
			"determinant(real_ring, n, M) ≠ &0",
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, M(i), N(j)) = COND(i = j, &1, &0)",
			"∀j:num. j < n ⇒ &0 < t(j)",
			"k ∈ poisson_indices(n)",
		},
		Conclusion: "complex_of_real(|determinant(real_ring, n, M)|) * " +
			"poisson_coef(n, λx:(num → real). poisson_period(n, M, t, J, b, poisson_linear(n, M, x)), k) = " +
			"poisson_dual(n, t, J, λj:num. poisson_linear(n, N, λi:num. real_of_int(k(i)), j) - b(j)) ∧ " +
			"(∀a R ε:real. " +
			"    &0 < a ∧ &0 < R ∧ &0 < ε ⇒ " +
			"    ∃F:set(num → real). " +
			"        finite(F) ∧ " +
			"        (∀S:set(num → real). ∀u x:(num → real). " +
			"            finite(S) ∧ " +
			"            S ⊆ poisson_lattice(n, M) ∖ F ∧ " +
			"            (∀j:num. j < n ⇒ a ≤ u(j) ∧ u(j) ≤ R ∧ |x(j)| ≤ R) ⇒ " +
			"            real_sum(S, λy:(num → real). |poisson_gaussian(n, u, J, λj:num. y(j) + x(j))|) < " +
			"            ε) ∧ " +
			"        (∀S:set(num → real). ∀u x:(num → real). " +
			"            finite(S) ∧ " +
			"            S ⊆ poisson_lattice(n, N) ∖ F ∧ " +
			"            (∀j:num. j < n ⇒ a ≤ u(j) ∧ u(j) ≤ R ∧ |x(j)| ≤ R) ⇒ " +
			"            real_sum(S, λy:(num → real). |poisson_dual(n, u, J, λj:num. y(j) - x(j))|) < ε))",
	},
		"Z14 · §1 · Arith/Thesis/Poisson. Estimate shells using the minimum stretches of M and its "+
			"inverse transpose. Translate a fundamental domain over all space and change variables. Evaluate "+
			"at the inverse-transpose image of the integer frequency and retain the phase and 1/∣det M∣."),
})}

var GaussianPoisson = gaussianPoissonThm{family.Add(registry.ProofEntry{
	Name: "GaussianPoisson",
	Key:  "prop_63adff40304aa568",
	Reading: "Poisson summation holds for shifted and modulated Gaussians with the required " +
		"polynomial factors on a full lattice, including the dual lattice, phases and covolume.",
	Deps: []registry.EntryLike{
		number_field_lattice.MinkowskiLattice,
		GaussianTransform,
		LatticePeriodization,
		PeriodicUniqueness,
		product_coordinates.LinearChange,
		product_coordinates.FiniteProductLebesgue,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀M N:(num → num → real). ∀t b:(num → real). ∀J:set(num). ∀x:(num → real).",
		Hypotheses: []string{
			"determinant(real_ring, n, M) ≠ &0",
			"∀i j:num. i < n ∧ j < n ⇒ poisson_dot(n, M(i), N(j)) = COND(i = j, &1, &0)",
			"∀j:num. j < n ⇒ &0 < t(j)",
		},
		Conclusion: "unordered_complex_sums(poisson_lattice(n, N), " +
			"    λy:(num → real). poisson_dual(n, t, J, λj:num. y(j) - b(j)) * poisson_phase(n, x, y), " +
			"    complex_of_real(|determinant(real_ring, n, M)|) * poisson_period(n, M, t, J, b, x))",
	},
		"Z06 · §1 · Arith/Thesis/Poisson. Transform in orthogonal coordinates and compute the Fourier "+
			"coefficients of the periodization. Identify the continuous periodic functions by uniqueness, "+
			"then evaluate at the shift. Absolute convergence allows termwise phases and volume factors."),
})}
