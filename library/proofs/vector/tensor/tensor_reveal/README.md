# tensor_reveal — label tensors and the cost of revealing a signal

Tensor powers turn tuples of signal values into numbered labels: the copy transport reads a copied label back to its original label, the decoded signal at the old sites and the appended signal at the copied sites, and survives tensor powers (`PoweredCopyTransport`). The polynomial curve borrows a larger numbered diagonal on the copied sites T and returns a diagonal on the decoding sites S, with one label per powered signal value; the alphabet diagonal, one site carrying the signal alphabet, enumerates the powered signal tuples. On the common site set J of both tensors, the Fourier sum selects the affine balance of the digits, the Fourier length L being at most two above the cutoff B. Within that balance the quadratic degree — the penalty Σ_T(g − h)², weighted by card(I)·b² + 1, plus the deviation of the returned digits — vanishes exactly when the copied digits agree with the decoded signal and the returned digits agree with their pivot. The spectral comparison through the algebraic closure, the price of a tensor power (`spectral_prices.TensorPowerPrice`) and the removal of the fixed overhead then bound the cost per tensor-power factor. [Copy transport](copy_transport.go), [Polynomial curve](polynomial_curve.go), [Digits](digit_selection.go), [Fourier selection](fourier.go), [Numeric curve](numeric_curve.go), [Powered comparison](powered_comparison.go), [Prices](prices.go), [Reveal](reveal.go)

A label tensor on finitely many rows is a tensor on J, and nonzero over a ring whose one is not zero ([label_tensors.go](label_tensors.go)). `CenteredCopies` compares the label tensors before and after the copies by mutual restriction ([centered_copies.go](centered_copies.go)). On the sites the original support and the copies cover, an original label and its copied label distinguish the same rows, so there are relabelling maps φ from original to copied labels and ψ back. Each preserves the indicator coefficients on index tuples, so each gives a site restriction, and two mutual restrictions have the same price.

In the [padded comparison](reveal.go), both products have the required format.
Only the returned product must be nonzero. Its power has a nonzero base
and its numbered diagonal a nonempty alphabet. The [price calculation](prices.go)
needs the nonzero base to price the power and the nonempty alphabet to
price the diagonal.

## Definitions

| Member | Statement |
|---|---|
| `SignalPriceDef` | `signal_price`: ring_ops(A) → (site_tensor(A, num → real) → real) → set(num) → ((num → real) → num → num → num) → real |
| `SignalCodeDef` | `signal_code`: set(num) → (num → B) → num → num |
| `SignalCopyDef` | `signal_copy`: set(num) → ((num → real) → num → num → num) → (num → B) → set(num → real) → (num → real) → num → (num → num) |
| `DecodesSignalDef` | `decodes_signal`: set(num) → ((num → real) → num → num → num) → (num → B) → set(num → real) → bool |
| `DigitAxisDef` | `digit_axis`: real → (num → real) |
| `CenteredLabelsDef` | `centered_labels`: set(num) → ((num → real) → num → num → num) → bool |
| `LabelTensorDef` | `label_tensor`: ring_ops(A) → set(num) → ((num → real) → num → num → num) → site_tensor(A, num → real) |

## Members

| Member | Statement |
|---|---|
| `LabelTensorOn` | Finitely many rows of labels, at least one, padded with the zero label off a finite J, make a label tensor on J. |
| `LabelTensorNonzero` | Over a ring whose one is not zero, the label tensor of a nonempty set of rows is nonzero. |
| `CenteredCopies` | Appending an already decoded signal at finitely many sites preserves spectral price by mutual restriction. |
| `SignalAlphabet` | The encoded labels on a finite nonempty set of rows form a finite nonempty alphabet with one label per signal value. |
| `BoundedFourierSelector` | Over an algebraically closed field, every cutoff B has a Fourier length L at most two above it and nonzero in the field, with an element ω whose Fourier sum over j < L selects equal indices up to B. |
| `PoweredCopyTransport` | Tensor powers preserve the projection of copied labels to old labels. The coefficient rule compares the common decoded label at the pivot with the appended label at every copied site. |
| `Reveal` | Revealing a d-valued signal from a nonempty set S to a finite superset T costs at most the increase in shared-bit diversity times log₂ d. |
