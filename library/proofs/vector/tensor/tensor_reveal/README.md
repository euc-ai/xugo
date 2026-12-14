# tensor_reveal — label tensors and the cost of revealing a signal

Pass to tensor powers, interpolate using a borrowed diagonal label and eliminate the auxiliary label after degeneration. Measure diversity by diagonal prices throughout.

Follow the [proof route for R02](../../../../erh_card_graph.md#r02) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `SignalPriceDef` | `signal_price`: ring_ops(A) → (site_tensor(A, num → real) → real) → set(num) → ((num → real) → num → num → num) → real |
| `SignalCodeDef` | `signal_code`: set(num) → (num → B) → num → num |
| `SignalCopyDef` | `signal_copy`: set(num) → ((num → real) → num → num → num) → (num → B) → set(num → real) → (num → real) → num → (num → num) |
| `DecodesSignalDef` | `decodes_signal`: set(num) → ((num → real) → num → num → num) → (num → B) → set(num → real) → bool |
| `DigitAxisDef` | `digit_axis`: real → (num → real) |
| `DigitPlaneDef` | `digit_plane`: (num → real) → bool |
| `CenteredLabelsDef` | `centered_labels`: set(num) → ((num → real) → num → num → num) → bool |
| `LabelTensorDef` | `label_tensor`: ring_ops(A) → set(num) → ((num → real) → num → num → num) → site_tensor(A, num → real) |
| `LabelHoldsDef` | `label_holds`: set(num) → ((num → real) → num → num → num) → (num → real) → (num → A) → bool |

## Members

| Member | Statement |
|---|---|
| `CenteredCopies` | [R01](../../../../erh_card_graph.md#r01) Adding copies of a signal at finitely many sites where the centered labels already decode it preserves the price. — card |
| `Reveal` | [R02](../../../../erh_card_graph.md#r02) Revealing a d-valued signal from a nonempty set S to a finite superset T costs at most the increase in shared-bit diversity times log₂ d. — card |
