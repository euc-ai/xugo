# number_field_lattice — trace duality, discriminants and embedded ideal lattices

Partition half the body by translates of a fundamental domain. Overlap gives two points whose nonzero difference is a lattice vector in the full body. Count each complex place as two real dimensions.

Follow the [proof route for Z03](../../../../../erh_card_graph.md#z03) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `NfDualDef` | `nf_dual`: field_ops(complex) → set(complex) → set(complex) |
| `NfDiscriminantDef` | `nf_discriminant`: field_ops(complex) → real |
| `NfArchDef` | `nf_arch`: field_ops(complex) → set(complex → complex) |
| `NfMultDef` | `nf_mult`: (complex → complex) → num |
| `NfRealPlacesDef` | `nf_real_places`: field_ops(complex) → set(complex → complex) |
| `NfVolumeDef` | `nf_volume`: field_ops(complex) → set(complex) → real |

## Members

| Member | Statement |
|---|---|
| `TraceIdealDual` | [Z11](../../../../../erh_card_graph.md#z11) For each nonzero fractional ideal I, its trace dual is invertible and equals 𝒪_K* I⁻¹. Trace duality induces an involution on ideal classes. — card |
| `TraceDeterminant` | [Z12](../../../../../erh_card_graph.md#z12) The integral trace matrix is nonsingular with basis-independent determinant, and [𝒪_K*:𝒪_K] equals the absolute discriminant. — card |
| `DiscriminantRamification` | [N25](../../../../../erh_card_graph.md#n25) Every rational prime outside the integral discriminant is unramified. The exceptional primes form a finite set. — card |
| `MinkowskiLattice` | [Z02](../../../../../erh_card_graph.md#z02) An ideal gives a full Minkowski lattice in the real and paired complex coordinates. Its trace dual has reciprocal covolume for the self-dual measure. — card |
| `ConvexBody` | [Z03](../../../../../erh_card_graph.md#z03) A centrally symmetric convex body of volume greater than 2^d times the lattice covolume contains a nonzero lattice point. In particular, embedding boxes give simultaneous size bounds. — card |
