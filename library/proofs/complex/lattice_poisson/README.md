# lattice_poisson — Fourier inversion and Poisson summation for lattices

Transform in orthogonal coordinates and compute the Fourier coefficients of the periodization. Identify the continuous periodic functions by uniqueness, then evaluate at the shift. Absolute convergence allows termwise phases and volume factors.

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
| `LatticeThetaDef` | `lattice_theta`: num → (num → num → real) → (num → real) → complex |

## Members

| Member | Statement |
|---|---|
| `GaussianExponentialIntegral` | A Gaussian of width 1/t against a real exponential e^{2πcx} integrates to e^{π(c/t)²}/t. |
| `GaussianLaplaceTransform` | At a complex parameter z the Gaussian of width 1/t against e^{2πxz} integrates to e^{πz²/t²}/t, and its 2πx-moment to 2πz/t² times that. |
| `GaussianFourierLine` | The Lebesgue Fourier transform of the Gaussian and of its multiple by tx is the scaled Gaussian, times −i(y/t) for the multiple. |
| `GaussianFourierWindows` | The window integrals of the Gaussian and of its multiple by tx against e^{−2πiyx} converge to their Fourier transforms. |
| `GaussianContinuous` | The Gaussian x ↦ e^{−π(tx)²} is continuous. |
| `ExpLineContinuous` | The complex exponential along a line through 0 has continuous real and imaginary parts. |
| `GaussianWaveContinuous` | The Gaussian, or its multiple by tx, times e^{−2πiyx} has continuous real and imaginary parts. |
| `PoissonDualStep` | The dual Gaussian on n + 1 coordinates is the one on n coordinates times the factor of coordinate n. |
| `PoissonIntegrandStep` | The Gaussian times the phase on n + 1 coordinates is the same on the first n coordinates times the one-dimensional factor at coordinate n. |
| `GaussianProductTransform` | For positive widths, the n-dimensional Gaussian times the phase e^{−2πi⟨x, u⟩} is integrable on ℝⁿ with the dual Gaussian as its integral. |
| `GaussianTransform` | The one-dimensional Fourier transform of the Gaussian and of its linear-coordinate multiple has the explicit scaled Gaussian form in the 2π convention, and in every dimension the product of such Gaussians against a phase is integrable with the dual Gaussian as its integral. |
| `CosNearInteger` | For 0 < r ≤ 1/2, a number within a half of an integer m with cos 2πs within 2 sin²(πr) of 1 lies within r of m. |
| `CoordinatewiseContinuous` | A real function on ℝⁿ continuous in the coordinates is continuous on ℝⁿ. |
| `EuclideanContinuousMeasurable` | A continuous real function on ℝⁿ is Borel measurable. |
| `EuclideanContinuousCubeBound` | A continuous real function on ℝⁿ is bounded on the unit cube. |
| `PhaseMeasurable` | The phase e^{−2πi⟨x, c⟩} is Borel measurable on ℝⁿ. |
| `CubeIntegrable` | A measurable complex function bounded on the unit cube, cut off to the cube, is integrable. |
| `CoefficientIntegrable` | For f continuous in the coordinates, f·e^{−2πi⟨y, c⟩} cut off to the unit cube is integrable. |
| `CosAsPhases` | cos 2π(s − t) is the average of e^{2πis}e^{−2πit} and its conjugate. |
| `KernelAnnihilated` | If the integer Fourier coefficients of f vanish, f integrates to 0 over the unit cube against every power of a + b·Σ_{j<n} cos 2π(x_j − y_j). |
| `NearModuloLattice` | A ℤⁿ-periodic function close to f(x) near x stays close at every y with each cos 2π(x_j − y_j) near 1. |
| `PeakedIntegralPositive` | A weight u·p^{2m} on the cube whose peak dominates has positive integral. |
| `KernelAwayFromPeak` | The cosine kernel exceeds 1 in modulus only where every cos 2π(x_j − y_j) lies within ε(n+1) of 1. |
| `KernelPeak` | Within η of x in every coordinate the cosine kernel is at least 1 + ε/2. |
| `RealPartNearPeak` | For w within ∣c∣/2 of c, re(c̄w) exceeds ∣c∣²/2. |
| `PeriodicUniqueness` | Continuous ℤᵈ-periodic functions are uniquely determined by their integer Fourier coefficients. |
| `IndexProductSumBound` | Over a finite set of integer index vectors of dimension n, the products of a nonnegative h whose finite sums are at most H add up to at most Hⁿ. |
| `GaussianEnvelope` | With widths in [a, R] and shifts within R, the Gaussian at y + x and the dual Gaussian at y − x are at most a fixed power times a Gaussian in y. |
| `IntegerGaussianSum` | Finite sums of e^{−δm²} over integers are at most 2/(1 − e^{−δ}). |
| `LatticeStretch` | When the columns of P and Q are dual, ∣v∣² ≤ (Σ ∣columns of Q∣²)·∣Pv∣². |
| `LatticeGaussianSum` | Gaussian sums over finite parts of the lattice of P are bounded by (2/(1 − e^{−δ/(1+B)}))ⁿ. |
| `LatticeTails` | The periodized Gaussians and the dual sums have uniformly small tails outside one finite set of lattice points. |
| `ColumnForm` | When the columns of P and Q are dual, column i of Q recovers v(i) from Pv. |
| `DualForms` | When the columns of P and Q are dual, ⟨Pv, Qw⟩ = ⟨v, w⟩. |
| `LatticeIndexing` | When the columns of P and Q are dual, m ↦ Pm is one-to-one on the integer index vectors. |
| `ShiftedGaussianSums` | Over finite parts of the lattice, the moduli of the shifted Gaussians with widths in [a, R] and shifts within R add up to at most one explicit bound. |
| `IntegerSumBelow` | A sum of n integers is an integer. |
| `CutMatrixAct` | M cut to its n × n block acts on vectors as the linear map of M. |
| `LinearAdd` | The linear map of M is additive. |
| `DualPhase` | At M(x + l) with l an integer vector, the dual phase is the phase times the character e^{−2πi⟨x, k⟩}. |
| `LatticePeriodization` | Periodized shifted and modulated Gaussians and the corresponding dual sums converge absolutely and locally uniformly. Their Fourier coefficients carry the dual frequencies and inverse determinant factor. |
| `ContinuousOperations` | Sums, differences and products of functions on ℝⁿ continuous in the coordinates are continuous. |
| `ContinuousComposite` | A function of the line with continuous parts, composed with a continuous real function on ℝⁿ, is continuous. |
| `DotContinuous` | A linear form ⟨c, x⟩ is continuous in the coordinates of x. |
| `WaveContinuous` | The modulated Gaussian at a point whose coordinates move continuously is continuous. |
| `FiniteSumContinuous` | A finite sum of continuous functions on ℝⁿ is continuous. |
| `SumContinuous` | A sum of continuous functions with uniformly small tails on boxes converges and is continuous. |
| `PeriodizationContinuous` | The periodized modulated Gaussian, read in lattice coordinates, is continuous. |
| `LatticeTranslate` | Translating by a lattice point permutes the lattice. |
| `PeriodizationPeriodic` | The periodized modulated Gaussian, read in lattice coordinates, is ℤⁿ-periodic. |
| `UnitIntervalCharacter` | The character e^{2πisd} cut to [0, 1] is measurable and integrable on the line, with integral 1 or 0 as d is 0 or not. |
| `CubeCharacterIntegral` | An integer character cut to the unit cube integrates to 1 when it is trivial and to 0 otherwise. |
| `PhaseCoefficient` | The Fourier coefficients of the phase of an index are 1 at that index and 0 at every other. |
| `IndicesCountable` | The index vectors are countable. |
| `FourierSeries` | A Fourier series with bounded absolute coefficient sums converges everywhere to a continuous periodic function with those Fourier coefficients. |
| `ShiftedDualSums` | Over finite parts of the dual lattice, the moduli of the shifted dual Gaussians with widths in [a, R] and shifts within R add up to at most one explicit bound. |
| `GaussianPoisson` | Poisson summation holds for shifted and modulated Gaussians with the required polynomial factors on a full lattice, including the dual lattice, phases and covolume. |

## Gaussian series over a lattice (lattice_theta.go)

The theta series of the lattice of M at widths t is the series of exp(−π Σ (t_j y_j)²) over its points. For a real matrix M with dual matrix N: Gaussian Poisson summation over the lattice of M and the lattice of N, the decay of the lattice's theta series under scaling, and the lattice a set of coordinate vectors fills when N reads it integrally. At the origin with no linear factors the Gaussian and the dual Gaussian are plain exponentials.

| Member | Statement |
|---|---|
| `PoissonDotSelfNonneg` | The form of a vector with itself is nonnegative. |
| `PoissonDotComm` | The form is symmetric. |
| `PoissonLinearZero` | A matrix sends the origin to the origin. |
| `PoissonGaussianPlain` | The Gaussian of widths t with no linear factor is exp(−π Σ (t_j y_j)²). |
| `PoissonDualPlain` | For positive widths t, Π t_j times the dual Gaussian with no linear factor is exp(−π Σ (y_j/t_j)²). |
| `LatticeThetaCongruence` | The theta series of a lattice reads its widths only below the dimension. |
| `GaussianLatticePoisson` | Poisson summation: the theta series of the dual lattice at the inverse widths is the covolume times the product of the widths times the lattice's theta series. |
| `LatticeThetaDecay` | A lattice's Gaussian series, widths at least δ and scaled by a ≥ 1, is 1 up to C·exp(−d a²), uniformly. |
| `IntegralCoordinatesLattice` | Coordinates tested integrally by a matrix inverse to M fill exactly the lattice of M. |
