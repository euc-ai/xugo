# hecke_analysis — ray characters, lattice sums and Hecke functions

Subtract higher powers, larger residue degrees and finitely many bad primes from −L′/L. The differences converge normally on compact subsets of Re s > 1/2. The later change from 1/p to (p−1)/p² also gives a holomorphic error there.

## Definitions

| Member | Statement |
|---|---|
| `HeckeTermDef` | `hecke_term`: field_ops(complex) → (prod(set(complex) → complex, (complex → complex) → complex) → complex) → set(complex) → complex |
| `HeckeCoeffDef` | `hecke_coeff`: field_ops(complex) → (prod(set(complex) → complex, (complex → complex) → complex) → complex) → num → complex |
| `HeckeLDef` | `hecke_l`: field_ops(complex) → (prod(set(complex) → complex, (complex → complex) → complex) → complex) → (complex → complex) |
| `SimpleResiduesDef` | `simple_residues`: (complex → complex) → (complex → complex) → bool |
| `RayUnitsDef` | `ray_units`: field_ops(complex) → set(complex) → set(complex) |
| `RaySliceDef` | `ray_slice`: field_ops(complex) → set(complex) → set(complex) → set(complex) |
| `HeckeLogDerivativeDef` | `hecke_log_derivative`: (complex → complex) → complex → complex |

## Members

| Member | Statement |
|---|---|
| `RayUnitDomain` | Ray units have finite index among the units. Their logarithms have a bounded fundamental region on the weighted zero-sum hyperplane. — card |
| `RayCosetSum` | A ray class with a finite modulus and positivity at real places has an ideal series indexed by ray-unit orbits in a translate of an ideal lattice. — card |
| `FiniteEulerCorrection` | A finite product of integer powers of 1−αN^(−s), with N > 1 and ∣α∣ ≤ 1, is holomorphic and nonzero on Re s > 0. It preserves local orders and logarithmic residues. — card |
| `RayThetaPoisson` | Poisson inversion for the shifted Gaussian lattice sums of the real signature terms identifies the zero modes and gives exponential remainder bounds at both ends. — card |
| `HeckeEuler` | For Re s > 1 the Hecke series converges absolutely to a nonzero Euler product. The real parity terms admit their Gaussian Mellin formulas. — card |
| `HeckeContinue` | Every nontrivial finite-order Hecke character has a holomorphic L-function on Re s > 0 agreeing with its Dirichlet series on Re s > 1. — card |
| `RealAtOne` | For a nontrivial real Hecke character χ, L(1,χ) is nonzero. — card |
| `BoundaryNonzero` | On Re s = 1 every Hecke factor is nonzero except at the trivial character’s simple pole at one. — card |
| `PrimeSeries` | The degree-one prime series weighted by a finite Hecke character and log p continues to Re s > 1/2 with simple poles of residue −ord L. The trivial pole at one contributes +1. — card |
