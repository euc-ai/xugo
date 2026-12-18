# spectral_extension — extending spectral metrics and choosing spectral points

Realize finite batches of midpoints by `FiniteMidpointExtension`. Compactness makes the choices compatible and `CATComparison` supplies the completion. For rescaled limits extend each finite configuration separately and use `FamilySpectralLimit` with basepoints. Tangent cones are the fixed-space case.

## Members

| Member | Statement |
|---|---|
| `StandardSpectrum` | Over a finite field on fixed finite sites a countable family of tensors separates the compact spectrum, whose topology is metrizable. — card |
| `SimultaneousBounds` | On finitely many sites over a finite field, compatible upper and lower log-price bounds with a strictly positive finite controlling sum admit a simultaneous fit by a finite nonnegative measure. — card |
| `ProportionalPoint` | An exact spectral fit on a positive-width subset is almost everywhere proportional on all its nonzero tensors. The width ratio λ integrates to one. For one nonnegative cost of integral at most M, a point satisfies λ>0 and cost at most λM. — card |
| `FamilySpectralLimit` | A countable family of pointed complete CAT(0) spectral spaces over one field admits a complete geodesic spectral ultralimit at arbitrary positive scales, preserving finite tensor prices on bounded sections. — card |
| `SpectralExtension` | A metric spectral configuration embeds in a complete geodesic CAT(0) spectral space on the fixed host, preserving all finite tensor prices. — card |
