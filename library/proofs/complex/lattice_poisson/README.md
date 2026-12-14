# lattice_poisson — Fourier inversion and Poisson summation for lattices

Transform in orthogonal coordinates and compute the Fourier coefficients of the periodization. Identify the continuous periodic functions by uniqueness, then evaluate at the shift. Absolute convergence allows termwise phases and volume factors.

Follow the [proof route for Z06](../../../erh_card_graph.md#z06) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `PoissonIndicesDef` | `poisson_indices`: num → set(num → int) |
| `PoissonDotDef` | `poisson_dot`: num → (num → real) → (num → real) → real |
| `PoissonLinearDef` | `poisson_linear`: num → (num → num → real) → (num → real) → (num → real) |
| `PoissonLatticeDef` | `poisson_lattice`: num → (num → num → real) → set(num → real) |
| `PoissonPhaseDef` | `poisson_phase`: num → (num → real) → (num → real) → complex |
| `PoissonGaussianDef` | `poisson_gaussian`: num → (num → real) → set(num) → (num → real) → complex |
| `PoissonDualDef` | `poisson_dual`: num → (num → real) → set(num) → (num → real) → complex |
| `PoissonPeriodDef` | `poisson_period`: num → (num → num → real) → (num → real) → set(num) → (num → real) → (num → real) → complex |
| `PoissonCoefDef` | `poisson_coef`: num → ((num → real) → complex) → (num → int) → complex |

## Members

| Member | Statement |
|---|---|
| `GaussianTransform` | [Z13](../../../erh_card_graph.md#z13) The one-dimensional Fourier transform of the Gaussian and of its linear-coordinate multiple has the explicit scaled Gaussian form in the 2π convention. — card |
| `PeriodicUniqueness` | [Z15](../../../erh_card_graph.md#z15) Continuous ℤᵈ-periodic functions are uniquely determined by their integer Fourier coefficients. — card |
| `LatticePeriodization` | [Z14](../../../erh_card_graph.md#z14) Periodized shifted and modulated Gaussians and the corresponding dual sums converge absolutely and locally uniformly. Their Fourier coefficients carry the dual frequencies and inverse determinant factor. — card |
| `GaussianPoisson` | [Z06](../../../erh_card_graph.md#z06) Poisson summation holds for shifted and modulated Gaussians with the required polynomial factors on a full lattice, including the dual lattice, phases and covolume. — card |
