# idele_class — ideles and their classes

The idèles of a number field form an abelian group under coordinatewise multiplication (`IdeleGroupAbelian`), and a nonzero element of the field placed on the diagonal is an idèle (`IdeleDiagonalIn`). Coordinates are zero outside their sets of places, so two idèles that agree at every finite prime and every embedding are equal. [Idèle group](idele_group.go)

The idèle norm multiplies the local norms above each finite prime and the components above each archimedean embedding. Every finite prime where the norm has a nonunit component is the contraction of a prime where the original idèle has a nonunit component, so the norm of an idèle is an idèle. The local decomposition and the embedding formula identify the norm of a diagonal idèle.

In a tower the chosen maps of completions compose. Grouping the factors by their intermediate places then gives the composite norm. Every nonzero element of the base field satisfies the multiplicative product formula. [Idèle norm](idele_norm.go). The facts about one completion, about lifts and local norms in a tower, and about products in ℂ that these proofs use are gathered in [preliminaries.go](preliminaries.go).

A finite Hecke character is trivial on a level subgroup given by a finitely supported modulus and the real sign conditions. At each finite prime the conductor takes the least local depth on which the character is trivial. Replacing the finitely many exceptional local components by one preserves the character value and puts the idèle in the given level. This puts the conductor level and its product with the principal idèles in the kernel, so the character descends to the ray quotient at its conductor; of `RayClass` the proof uses only that the ray is a subgroup. [Finite Hecke proof](finite_hecke.go)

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
| `IdeleGroupAbelian` | The idèles of a number field form an abelian group under coordinatewise multiplication. |
| `IdeleDiagonalIn` | A nonzero element of a number field, placed on the diagonal, is an idèle. |
| `IdeleNormQuotient` | The idèle norm is a group homomorphism, sends diagonal elements to diagonal norms and composes in towers; every nonzero element of the base field satisfies the multiplicative product formula. |
| `RayClass` | The idèle quotient for a ray modulus with real sign conditions is finite and has ideal representatives. A subgroup containing the ray subgroup and almost all prime uniformizers is the whole group. — card |
| `FiniteHecke` | A character of the idèle group of finite level, trivial on the principal idèles, is ramified at only finitely many primes. Its conductor has finite support, is the least depth at each prime and vanishes exactly at the unramified primes; its ray subgroup lies in the kernel, and the character factors through the ray quotient. A finite-order Hecke character (`finite_hecke`) is one such. |
