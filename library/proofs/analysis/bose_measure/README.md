# bose_measure — measures arising from radial scaling

Right differences of hinges recover the projections away from zero. Coordinate projections give the second moment. Take symmetric second differences of the compensated exponential integral, dominated by the squared norm. Apply `FiniteFourierUniqueness` to the resulting finite weighted measure and remove the weight away from zero.

## Definitions

| Member | Statement |
|---|---|
| `BoseHingesDef` | `bose_hinges`: (set(num → real) → extended_nonneg_real) → bool |
| `BoseMassDef` | `bose_mass`: (set(num → real) → extended_nonneg_real) |

## Members

| Member | Statement |
|---|---|
| `FiniteFourierUniqueness` | Two finite positive Borel measures on the plane with identical Fourier transforms agree. — card |
| `BoseMeasure` | The Bose measure on the punctured plane has unit projection density Σₙ≥₁ n exp(−n∣y∣) away from zero, the specified hinge integral, a finite second moment and an exponential tail. — card |
| `HingeUniqueness` | All positive-threshold hinge integrals in all directions determine the Bose measure on the punctured plane, even with infinite mass near the origin. — card |
