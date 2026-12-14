# erh_upper — arithmetic control of the gain per lane

Approach the endpoint in finitely many passes with gaps m^(−2j/J). Use the preceding exact legs as free reads and charge only the uncovered angular excess. Choose J large relative to ω, move the last O(m⁻²) distance by the alphabet bound and interpolate back to shallower depths.

Follow the [proof route for U16](../../../../erh_card_graph.md#u16) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `SensorIndependentDef` | `sensor_independent`: set(num) → (num → complex) → ((num → real) → num → num → num) → bool |
| `SensorExactDef` | `sensor_exact`: set(num) → ((num → real) → num → num → num) → (num → complex) → ((num → real) → num → num → num) → bool |
| `SensorDecoderDef` | `sensor_decoder`: set(complex) → num → bool |
| `AngularLowDef` | `angular_low`: field_ops(complex) → num → num → num → num → num → set(num) → ((num → real) → num → num → num) → set(num) → (num → (num → complex)) → (num → real) → (num → real) → (num → real) → (num → set(num → real)) → (num → set(prod(real, real))) → real → real → real → bool |
| `AngularAdmissibleDef` | `angular_admissible`: field_ops(complex) → num → num → num → set(prod(real, real)) → num → num → set(num) → ((num → real) → num → num → num) → set(num) → (num → (num → complex)) → (num → real) → (num → real) → (num → real) → (num → set(num → real)) → (num → set(prod(real, real))) → (num → (num → complex)) → real → real → real → bool |
| `SensorCatalystDef` | `sensor_catalyst`: (site_tensor(complex, num → real) → real) → prod(set(num), prod((num → num), prod((num → (num → complex)), (num → real)))) → (num → real) → (num → complex) → set(num) → (num → complex) → ((num → real) → num → num → num) → real → (num → real) → bool |

## Members

| Member | Statement |
|---|---|
| `CatalystLower` | [U20](../../../../erh_card_graph.md#u20) Reduction at the growing split prime separates independent integral labels of log width at most Rm. Their capped catalyst has net pressure at least log(#Z)/100 up to an error tending to zero at fixed m. — card |
| `SharedInterpolation` | [U21](../../../../erh_card_graph.md#u21) For B = m³ copies a single interpolation index decodes an exact output. At every scale the amplified pressure plus the catalyst costs at most the enlarged wire price and O(m) extra. The resulting pressure increment is uniformly O(m⁻²). — card |
| `ExactCopies` | [U14](../../../../erh_card_graph.md#u14) For every positive ε, sufficiently large excess scales give an output price at most the initial price plus the low charge and (4+ε)n for every admissible family. — card |
| `ArithmeticBound` | [U15](../../../../erh_card_graph.md#u15) A Galois field with prime density and fixed digit data admits a single geometric price pair for which all admissible gains are at most five on sufficiently large excess scales for each choice of parameters. — card |
| `DeepBudget` | [U16](../../../../erh_card_graph.md#u16) Under a weighted angular budget MnX^(1−ω) at coefficient τ, the same prices give the per-lane upper bound 5 at every depth in (0, 3τ/4], with unchanged low legs and tag test. — card |
