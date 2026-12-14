# prime_excess — prime sums and excess on simultaneous dilations

Reflect the zero into Re s > 1/2 and take a normal closure in ℂ. The subfield identity supplies a nonzero residue. Fix q, take b through powers of q and use the common-band margin to retain excess b/m.

Follow the [proof route for N16](../../../../../erh_card_graph.md#n16) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `FrobGaussianDef` | `frob_gaussian`: real → real → real |
| `FrobKernelDef` | `frob_kernel`: real → real → complex → complex |
| `FrobSmoothedDef` | `frob_smoothed`: field_ops(complex) → permutation(complex) → real → real → complex |
| `FrobIntegrandDef` | `frob_integrand`: field_ops(complex) → permutation(complex) → real → real → real → complex |
| `FrobPoleDef` | `frob_pole`: field_ops(complex) → complex → bool |
| `FrobRectangleDef` | `frob_rectangle`: field_ops(complex) → real → real → complex → set(complex) → bool |
| `FrobWindowDef` | `frob_window`: real → real → real → real |
| `FrobWindowSumDef` | `frob_window_sum`: field_ops(complex) → permutation(complex) → real → real → real → (real → real) → real |
| `FrobPeriodicDef` | `frob_periodic`: real → (real → real) → bool |
| `FrobDilationsDef` | `frob_dilations`: real → num → num → set(prod(real, real)) → bool |
| `FrobSignalDef` | `frob_signal`: field_ops(complex) → permutation(complex) → num → real → num → num → set(prod(real, real)) → (real → real) → bool |

## Members

| Member | Statement |
|---|---|
| `GaussianVerticalLine` | [N24](../../../../../erh_card_graph.md#n24) The Gaussian vertical integrals on Re s = 2 truncated at heights ±n converge to the smoothed prime sum with the stated unordered summation. — card |
| `FixedRectangle` | [N12](../../../../../erh_card_graph.md#n12) A fixed rectangle containing the selected pole gives a common Gaussian contour shift for all g and variance coefficients in [c,2c]. For ∣t−T∣ ≤ δT/20 the residue approximation has error at most exp((2δ−1/2)T) eventually. — card |
| `AveragedConverse` | [N17](../../../../../erh_card_graph.md#n17) Under the critical-line hypothesis for K, every permitted logarithmic interval of length ℓ contains a dilation whose weighted prime mass is at most the logarithmic measure of E times 1/[K:ℚ] + C m^(δ/1000)/√X. — card |
| `ExplicitFormula` | [N13](../../../../../erh_card_graph.md#n13) One finite pole list yields a periodic Gaussian window and an explicit formula with main term b/[K:ℚ]. The error is at most exp((3δ−1/2)T) for ∣u∣ ≤ δT/50, R ≥ δT/1000 and all allowed variance coefficients. — card |
| `SmoothedExcess` | [N14](../../../../../erh_card_graph.md#n14) A pole to the right of the critical line yields one class and fixed scale parameters giving positive smoothed excess on a full batch of dilations for all sufficiently large b. The weight sums to one on every logarithmic period orbit. — card |
| `CommonBand` | [N15](../../../../../erh_card_graph.md#n15) The smoothed signal yields one fundamental band and a trimmed core satisfying all scale constraints and the required excess simultaneously for the selected dilations. — card |
| `PrimeTarget` | [N16](../../../../../erh_card_graph.md#n16) A counterexample in a number field yields one fixed Galois field with the density property. For every prime q some fixed automorphism and scale parameters give excess at arbitrarily large scales. — card |
