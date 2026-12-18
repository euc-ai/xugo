# local_fields — completions of number fields and their local invariants

The completion of a number field at a nonzero prime and its residue tower. At a nonzero prime P of a number field K the order at P is a valuation, and field_completion's completion at it is an adic model of K at P — the completion, its valuation and the embedding of K, with a uniformizer of order one; the chosen completion is one such model. The residue tower comes next: the integers of K and the valuation ring of the completion agree modulo every power of P, the valuation ring has N(P)ʳ classes modulo the r-th ideal, and it is sequentially compact. The relative completion over an extension of K, the completion at a prime above P, is local_field_extension's.

## Definitions

| Member | Statement |
|---|---|
| `AdicModelDef` | `adic_model`: field_ops(complex) → set(complex) → field_ops(complex) → (complex → int) → (complex → complex) → bool |
| `AdicFieldDef` | `adic_field`: field_ops(complex) → set(complex) → field_ops(complex) |
| `AdicOrderDef` | `adic_order`: field_ops(complex) → set(complex) → (complex → int) |
| `AdicMapDef` | `adic_map`: field_ops(complex) → set(complex) → (complex → complex) |
| `AdicIdealDef` | `adic_ideal`: field_ops(complex) → set(complex) → num → set(complex) |
| `AdicUnitsDef` | `adic_units`: field_ops(complex) → set(complex) → set(complex) |

## Members

| Member | Statement |
|---|---|
| `AdicNumberFieldValuation` | A number field in ℂ is a field on which the order at a nonzero prime is a valuation. |
| `AdicCompletionModelExists` | The completion of a number field at the order of a nonzero prime is an adic model of the field at the prime. |
| `AdicModelChosen` | The chosen completion, order and embedding at a nonzero prime form an adic model. |
| `AdicUniformizer` | An element of order one at the prime gives a uniformizer of the completion: a nonzero unit of order one. |
| `NumberFieldUniformizer` | At a nonzero prime of a number field some nonzero element has order exactly one: an element of the exponent-one product outside the exponent-two product, by unique factorization of ideals. |
| `AdicCompletion` | At each finite place the completion admits a dense field embedding, a complete discrete valuation and a uniformizer of order one. |
| `AdicOrderOnto` | Every integer is the order of a nonzero element of the completion. |
| `AdicSequentiallyDense` | Every point of the completion is the limit of a sequence of the field. |
| `IntegersDedekindAtPrime` | The integers of a number field form a Dedekind subring of it, in which a nonzero prime is a nonzero, maximal, invertible ideal. |
| `PrimePowerByOrder` | A nonzero integer lies in Pʳ exactly when its order at P is at least r. |
| `AdicIdealOfIntegers` | An integer maps into the r-th ideal of the completion exactly when it lies in Pʳ. |
| `AdicIntegersDense` | Every element of the valuation ring is congruent to an integer modulo the r-th ideal. |
| `PrimePowerNorm` | The integers have finitely many classes modulo Pʳ, N(P)ʳ of them. |
| `AdicIdealCosets` | Congruence modulo the n-th ideal is an equivalence on the valuation ring. |
| `AdicCosetCount` | The valuation ring has finitely many classes modulo the r-th ideal, N(P)ʳ of them. |
| `AdicResidueRefine` | Among infinitely many terms of a sequence of the valuation ring, infinitely many are congruent to one element modulo the n-th ideal. |
| `AdicCauchySubsequence` | Every sequence of the valuation ring has a Cauchy subsequence. |
| `AdicIntegersCompact` | The valuation ring of the completion is sequentially compact. |
| `LocalResidueTower` | Reduction from the global integers gives compatible isomorphisms 𝒪_F/𝔭ʳ ≅ 𝒪ᵥ/𝔭ᵥʳ. The finite quotients yield compactness of the closed unit ball. |
