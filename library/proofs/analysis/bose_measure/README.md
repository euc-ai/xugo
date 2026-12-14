# bose_measure — measures arising from radial scaling

Right differences of hinges recover the projections away from zero. Coordinate projections give the second moment. Take symmetric second differences of the compensated exponential integral, dominated by the squared norm. Apply P15 to the resulting finite weighted measure and remove the weight away from zero.

Follow the [proof route for P17](../../../erh_card_graph.md#p17) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `BoseHingesDef` | `bose_hinges`: (set(num → real) → extended_nonneg_real) → bool |
| `BoseMassDef` | `bose_mass`: (set(num → real) → extended_nonneg_real) |

## Members

| Member | Statement |
|---|---|
| `FiniteFourierUniqueness` | [P15](../../../erh_card_graph.md#p15) Two finite positive Borel measures on the plane with identical Fourier transforms agree. — card |
| `BoseMeasure` | [P16](../../../erh_card_graph.md#p16) The Bose measure on the punctured plane has unit projection density Σₙ≥₁ n exp(−n∣y∣) away from zero, the specified hinge integral, a finite second moment and an exponential tail. — card |
| `HingeUniqueness` | [P17](../../../erh_card_graph.md#p17) All positive-threshold hinge integrals in all directions determine the Bose measure on the punctured plane, even with infinite mass near the origin. — card |
