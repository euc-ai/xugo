# dedekind_zeta — Dedekind zeta functions and reflection across the critical line

Remove the completion factors and multiply by s−1. The reciprocal gamma factors remove the pole at zero and are nonzero throughout the strip. Use the identity theorem for uniqueness and transport, then apply reflection and conjugation symmetry.

Follow the [proof route for N04](../../../../../erh_card_graph.md#n04) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `NfThetaDef` | `nf_theta`: field_ops(complex) → set(complex) → ((complex → complex) → real) → complex |
| `NfCompletionFactorDef` | `nf_completion_factor`: field_ops(complex) → complex → complex |
| `NfDirichletDef` | `nf_dirichlet`: field_ops(A) → complex → complex |
| `NfContinuationDef` | `nf_continuation`: field_ops(A) → (complex → complex) → bool |
| `DedekindRegularDef` | `dedekind_regular`: field_ops(A) → (complex → complex) |
| `DedekindZetaDef` | `dedekind_zeta`: field_ops(A) → complex → complex |
| `NfOrbitMellinDef` | `nf_orbit_mellin`: field_ops(complex) → complex → complex → complex |
| `NfClassSectionDef` | `nf_class_section`: field_ops(complex) → set(set(complex)) → bool |
| `NfThetaIntegrandDef` | `nf_theta_integrand`: field_ops(complex) → num → (num → complex → complex) → set(num → real) → complex → set(complex) → (num → real) → complex |

## Members

| Member | Statement |
|---|---|
| `IdealTheta` | [Z08](../../../../../erh_card_graph.md#z08) The multiparameter ideal theta series transforms by inversion of the scales and passage to the dual ideal, with explicit volume and zero-vector factors. — card |
| `ZetaUnfold` | [Z09](../../../../../erh_card_graph.md#z09) For Re s > 1 the theta Mellin integral over ideal classes and a unit fundamental domain equals the ideal Dirichlet series times its discriminant and archimedean factors. — card |
| `ZetaFunctionalEquation` | [Z10](../../../../../erh_card_graph.md#z10) The completed Dedekind zeta function has a meromorphic continuation symmetric under s ↦ 1−s with simple poles only at zero and one. Multiplication by s(s−1) yields an entire function nonzero at both endpoints. — card |
| `DedekindContinuation` | [N04](../../../../../erh_card_graph.md#n04) The unique entire regularization of the Dedekind series is nonzero at one. It determines the zeta function, its simple pole and the reflection of zeros in the open strip. — card |
