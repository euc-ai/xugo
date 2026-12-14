# idele_class — ideles and their classes

Read finitely many local conditions from the open kernel. Minimize the congruence depth at each finite place, keeping the real signature conditions. Compare the resulting primitive Euler values with those for a larger modulus.

Follow the [proof route for H04](../../../../../erh_card_graph.md#h04) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `IdeleCarrierDef` | `idele_carrier`: field_ops(complex) → set(prod(set(complex) → complex, (complex → complex) → complex)) |
| `IdeleDiagonalDef` | `idele_diagonal`: field_ops(complex) → complex → prod(set(complex) → complex, (complex → complex) → complex) |
| `IdeleGroupDef` | `idele_group`: field_ops(complex) → group_ops(prod(set(complex) → complex, (complex → complex) → complex)) |
| `IdelePrincipalDef` | `idele_principal`: field_ops(complex) → set(prod(set(complex) → complex, (complex → complex) → complex)) |
| `IdeleNormDef` | `idele_norm`: field_ops(complex) → field_ops(complex) → prod(set(complex) → complex, (complex → complex) → complex) → prod(set(complex) → complex, (complex → complex) → complex) |
| `IdeleLevelDef` | `idele_level`: field_ops(complex) → (set(complex) → num) → set(prod(set(complex) → complex, (complex → complex) → complex)) |
| `IdeleRayDef` | `idele_ray`: field_ops(complex) → (set(complex) → num) → set(prod(set(complex) → complex, (complex → complex) → complex)) |
| `IdeleNormGroupDef` | `idele_norm_group`: field_ops(complex) → field_ops(complex) → set(prod(set(complex) → complex, (complex → complex) → complex)) |
| `FiniteHeckeDef` | `finite_hecke`: field_ops(complex) → (prod(set(complex) → complex, (complex → complex) → complex) → complex) → bool |
| `IdelePlaceDef` | `idele_place`: field_ops(complex) → set(complex) → complex → prod(set(complex) → complex, (complex → complex) → complex) |
| `HeckeUnramifiedDef` | `hecke_unramified`: field_ops(complex) → (prod(set(complex) → complex, (complex → complex) → complex) → complex) → set(complex) → bool |
| `IdeleUniformizerDef` | `idele_uniformizer`: field_ops(complex) → set(complex) → prod(set(complex) → complex, (complex → complex) → complex) |
| `HeckeValueDef` | `hecke_value`: field_ops(complex) → (prod(set(complex) → complex, (complex → complex) → complex) → complex) → set(complex) → complex |
| `HeckeTrivialDef` | `hecke_trivial`: field_ops(complex) → (prod(set(complex) → complex, (complex → complex) → complex) → complex) → bool |
| `HeckeDepthDef` | `hecke_depth`: field_ops(complex) → (prod(set(complex) → complex, (complex → complex) → complex) → complex) → set(complex) → num → bool |
| `HeckeConductorDef` | `hecke_conductor`: field_ops(complex) → (prod(set(complex) → complex, (complex → complex) → complex) → complex) → set(complex) → num |

## Members

| Member | Statement |
|---|---|
| `IdeleNormQuotient` | [H02](../../../../../erh_card_graph.md#h02) The idèle norm is a group homomorphism, sends diagonal elements to diagonal norms and composes in towers. Principal idèles have modulus one. — card |
| `RayClass` | [H03](../../../../../erh_card_graph.md#h03) The idèle quotient for a ray modulus with real sign conditions is finite and has ideal representatives. A subgroup containing the ray subgroup and almost all prime uniformizers is the whole group. — card |
| `FiniteHecke` | [H04](../../../../../erh_card_graph.md#h04) A finite-order continuous Hecke character factors through a ray quotient. Its conductor has finite support and detects precisely the ramified finite places. — card |
