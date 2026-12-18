# unit_theorem — the logarithmic unit lattice and balanced generators

Rescale the embedding box along the target while preserving volume. Small elements generate ideals of bounded norm. Divide by finitely many representatives to obtain units: every target in the weighted zero-sum hyperplane lies within M·(∣log d∣ + E) of the logarithms of a unit, place by place, with M the total weight of the places, d the box constant and E a bound for the logarithms of the representatives. Discreteness and relative density give a basis of the unit logarithms: the units are the roots of unity times signed powers of r₁ + r₂ − 1 of them, and the coordinates in that basis cut out a Borel fundamental strip of bounded spread.

## Definitions

| Member | Statement |
|---|---|
| `NfUnitsDef` | `nf_units`: field_ops(complex) → set(complex) |
| `NfRootsDef` | `nf_roots`: field_ops(complex) → set(complex) |
| `NfCoverDef` | `nf_cover`: field_ops(complex) → real → bool |
| `NfArchChartDef` | `nf_arch_chart`: field_ops(complex) → num → (num → complex → complex) → bool |
| `NfUnitStripDef` | `nf_unit_strip`: field_ops(complex) → num → (num → complex → complex) → set(complex) → set(num → real) → bool |
| `NfUnitBasisDef` | `nf_unit_basis(K, n, u, ε)`: u lists the places, and the units ε(0), …, ε(n − 2) have logarithm vectors that, with 𝟙, form a nonsingular matrix and span the logarithm vectors of all units over ℤ. |

## Members

| Member | Statement |
|---|---|
| `UnitInverse` | A unit of 𝒪_K is an algebraic integer with an inverse among the algebraic integers. |
| `UnitOrderZero` | A unit has order 0 at every prime. |
| `UnitLogSum` | The place-weighted logarithms of a unit sum to 0. |
| `UnitLogBox` | A bounded logarithmic box holds finitely many units. |
| `RootOfUnityIntegral` | A root of unity in the field is an algebraic integer. |
| `RootsAreUnits` | A root of unity is a unit of absolute value 1 at every place. |
| `UnitsOnCircleAreRoots` | A unit of absolute value 1 at every place is a root of unity. |
| `UnitLog` | The roots of unity are finitely many and are the units of absolute value 1 at every place; the weighted logarithms of a unit sum to 0; a bounded logarithmic box holds finitely many units. |
| `NormOverEmbeddings` | The norm of an element of the host field over ℚ is the product of its images under the embeddings into ℂ. |
| `PrincipalNormLog` | The norm of the principal ideal of a nonzero algebraic integer x is Π_u ∣u(x)∣^{m_u}: log N(x𝒪) = Σ m_u log∣u(x)∣. |
| `EmbeddingAbsPositive` | An embedding does not vanish at a nonzero element of the field. |
| `PlaceLogMul` | At an embedding, log∣u(xy)∣ = log∣u(x)∣ + log∣u(y)∣ for nonzero x, y. |
| `BalancedInteger` | Every target in the weighted zero-sum hyperplane has a nonzero algebraic integer x with ∣u(x)∣ ≤ D·exp(t(u)) at every place, for one constant D ≥ 1 of the field. |
| `BoundedNormAssociates` | The nonzero integers whose principal ideals have norm at most B are, up to a unit factor, finitely many. |
| `UnitCover` | The unit logarithms are relatively dense in the weighted zero-sum hyperplane: nf_cover(K, R) for some R. |
| `UnitProduct` | A product of two units of 𝒪_K is a unit. |
| `UnitInverseIn` | A unit is a nonzero element of K whose inverse in K is again a unit. |
| `UnitPowerIn` | A power xⁿ of a unit is a unit. |
| `UnitPower` | A power xⁿ of a unit is a unit, with log∣u(xⁿ)∣ = n·log∣u(x)∣ at every embedding. |
| `UnitLogInverse` | At an embedding the inverse of a unit has the opposite logarithm. |
| `UnitZpow` | A signed power xᵏ of a unit is a unit, with log∣u(xᵏ)∣ = k·log∣u(x)∣. |
| `UnitOneIn` | 1 is a unit. |
| `UnitOne` | 1 is a unit with logarithm 0 at every embedding. |
| `UnitPowerProduct` | A finite product Π f(j)^k(j) of signed powers of units is a unit, with logarithm Σ k(j)·log∣u(f(j))∣. |
| `ArchEnumeration` | The places are listed without repetition as u(0), …, u(n − 1), n ≥ 1, and a sum over the places is the sum along the list. |
| `UnitLogBasis` | The places can be listed and units ε(0), …, ε(n − 2) chosen whose logarithm vectors, with 𝟙, are independent and span the logarithm vectors of all units over ℤ. |
| `UnitGenerators` | From such a basis, the units are the roots of unity times products of signed powers of n − 1 distinct units. |
| `UnitStrip` | From such a basis, the unit lattice has a Borel fundamental strip of bounded spread, invariant along 𝟙. |
| `UnitLattice` | Unit logarithms approximate every target in the weighted zero-sum hyperplane within a fixed radius; the units are the roots of unity times signed powers of r₁ + r₂ − 1 units; and the unit lattice has a Borel fundamental strip of bounded spread. |
