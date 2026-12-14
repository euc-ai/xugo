# frobenius_primes — Frobenius weights on fixed frequency bands

Use a(p) = p w_g(p)/log p so the original weight is the jump of the logarithmic sum divided by p. Apply partial summation to each fixed band and remove ramified primes. For the identity class use [1,2] scaled by exp(−m²) to obtain a prime with m² ≤ log ℓ ≤ 2m².

Follow the [proof route for N07](../../../../../erh_card_graph.md#n07) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `FrobMassDef` | `frob_mass`: field_ops(complex) → permutation(complex) → num → real |
| `FrobContinuationDef` | `frob_continuation`: field_ops(complex) → permutation(complex) → (complex → complex) → (complex → complex) → bool |
| `FrobSeriesDef` | `frob_series`: field_ops(complex) → permutation(complex) → (complex → complex) |
| `FrobResidueDef` | `frob_residue`: field_ops(complex) → permutation(complex) → (complex → complex) |

## Members

| Member | Statement |
|---|---|
| `CyclicPrimeSeries` | [N05](../../../../../erh_card_graph.md#n05) For a Galois field K and g in its group, the Frobenius series D_g is meromorphic on Re s > 1/2 with at most simple poles. On Re s ≥ 1 the sole residue is 1/[K:ℚ] at one, and residues respect conjugation. — card |
| `SubfieldResidues` | [N06](../../../../../erh_card_graph.md#n06) For a subfield k of K and H = Gal(K/k), the sum of Frobenius residues over H times [k:ℚ] equals −ord ζ_k in the right half of the strip. A zero there forces a nonzero residue. — card |
| `WeightedChebotarev` | [N07](../../../../../erh_card_graph.md#n07) Every Galois number field satisfies the fixed-band density lower bounds and has the required growing completely split primes with degree-one reduction maps. — card |
