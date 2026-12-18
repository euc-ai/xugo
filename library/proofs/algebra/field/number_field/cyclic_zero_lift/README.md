# cyclic_zero_lift — cyclic lifting of zeta zeros

Compare traces of all unramified Frobenius powers using cyclic marks. Newton identities recover the local polynomials. In the resulting zeta product identity the finite corrections never vanish. A cyclic fixed-field factor therefore vanishes, and cyclic character factorization transfers the zero upstairs.

## Definitions

| Member | Statement |
|---|---|
| `NfMarksDef` | `nf_marks`: field_ops(complex) → set(permutation(complex)) → permutation(complex) → num |

## Members

| Member | Statement |
|---|---|
| `CyclicMarks` | A positive integer multiple of the permutation character on G/H is an integral combination of permutation characters for cyclic subgroups, written with nonnegative coefficients on each side. — card |
| `CyclicZeroLift` | A zero of ζ_k with 1/2 < Re ρ < 1 lifts to a zero of ζ_K in a Galois overfield. — card |
