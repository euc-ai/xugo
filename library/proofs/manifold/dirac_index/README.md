# dirac_index — the twisted Spin Dirac operator and its index

A Spin structure `σ:spin_structure_ops(A)` on an oriented even-dimensional manifold `M:manifold_ops(A)` with its lifted metric connection `spinor_connection(M, σ)` determines the twisted Dirac operator `spin_dirac_operator(M, σ, E, Δ)` as the sum of Clifford multiplication `c(e_j)` composed with the tensor-product covariant derivative along local orthonormal tangent frames. Its principal symbol `spin_dirac_symbol(M, σ, E)` is `i c(xi sharp)`, mapping even spinors twisted by `E` to odd spinors twisted by `E`.

The A-hat class `a_hat_class(M)` is the constant-one formal square root of `tangent_todd_class(M)`; the root identity identifies it with the usual product $\frac{x/2}{\sinh(x/2)}$. `TwistedDiracIndex` states the index directly in terms of `analytic_index.elliptic_operator_index` (independent of Sobolev localization and order), equating it with the integral of `twisted_dirac_character(M, E)`. Spin-c and arbitrary Clifford modules are distinct extensions and no formula for them is asserted here.

## Members

| Member | Statement or role |
|---|---|
| `directionalDerivativeDef` | Definition of `complex_directional_derivative` |
| `oneFormPairingDef` | Definition of `complex_form_pairing` |
| `covariantDerivativeDef` | Definition of `projected_covariant_derivative` |
| `tensorConnectionDef` | Definition of `tensor_projection_connection` |
| `cliffordMatrixDef` | Definition of `spinor_clifford_matrix` |
| `OperatorDef` | Definition of `spin_dirac_operator` |
| `SymbolDef` | Definition of `spin_dirac_symbol` |
| `AHatDef` | Definition of `a_hat_class` |
| `IntegrandDef` | Definition of `twisted_dirac_character` |
| `AHatSquare` | The A-hat class is the unique constant-one formal square root of the tangent Todd class — card |
| `DiracElliptic` | The concrete twisted Spin Dirac operator is first-order elliptic with the displayed symbol — card |
| `TwistedDiracIndex` | The elliptic index of the twisted Spin Dirac operator equals the integral of A-hat times the twisting Chern character — card |
