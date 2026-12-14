# tensor_spectrum_geometry — the spectrum of a tensor format and its geometry

Pass to an algebraic closure, realize polynomial degenerations and count the extra direct sums used by interpolation. Apply scalar extension with the same field embedding and read the original tensor prices back along it.

Follow the [proof route for G03](../../../../erh_card_graph.md#g03) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `SiteNonzeroDef` | `site_nonzero`: ring_ops(A) → site_tensor(A, B) → bool |
| `CompactSpectrumDef` | `compact_spectrum`: ring_ops(A) → set(B) → set(site_tensor(A, B) → real) |
| `SpectrumTopologyDef` | `spectrum_topology`: ring_ops(A) → set(B) → set(set(site_tensor(A, B) → real)) |
| `SitePowerDef` | `site_power`: ring_ops(A) → site_tensor(A, B) → num → site_tensor(A, B) |
| `PowerCopiesDef` | `power_copies`: ring_ops(A) → set(B) → site_tensor(A, B) → site_tensor(A, B) → num → num → bool |

## Members

| Member | Statement |
|---|---|
| `JointMotion` | [G05](../../../../erh_card_graph.md#g05) Moving the legs of a nonzero tensor changes its price by at most the sum of displacements weighted by log dimensions, in consistent units. Motion with a common interpolation parameter is jointly convex. — card |
| `SpectralComparison` | [G01](../../../../erh_card_graph.md#g01) On a finite set of at least two sites, the normalized tensor spectrum is compact and nonempty. Spectral comparison is equivalent to restriction of powers with subexponentially many copies. Strict comparison eventually gives restriction without extra copies. — card |
| `ScalarExtension` | [G02](../../../../erh_card_graph.md#g02) Every spectral point on fixed finite sites extends along a field embedding into an algebraically closed field, preserving the price of every tensor transported coefficient by coefficient. — card |
| `Degeneration` | [G03](../../../../erh_card_graph.md#g03) In a fixed format the spectral upper bound for restrictions of a tensor extends to their Zariski closure. — card |
