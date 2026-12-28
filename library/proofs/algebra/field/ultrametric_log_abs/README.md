# ultrametric_log_abs — the logarithm of a non-archimedean absolute value on a field

An absolute value |·| on a field K is non-archimedean when the absolute value of a sum is at most the larger of the summands', |a + b| ≤ max(|a|, |b|). Its logarithm ν = log |·| is a real function on the nonzero elements that turns products into sums and satisfies ν(a + b) ≤ max(ν(a), ν(b)): it is the negative of a valuation, and an element is integral where ν is at most zero. `ultrametric_log_abs(K, ν)` says so for the field record K and the function ν. Zero is outside every clause, so the value ν takes at zero is never read, and the trivial valuation is ν identically zero.

The predicate is a structure on the pair (constitution §"Structures"): K is a field, which is its first axiom, and the product and ultrametric clauses are the other two. The laws below read them at the structure fact: ν vanishes at one, which is a nonzero element and its own square, and so ν at an inverse is minus ν at the element. The tensor functionals of a valued field (`tensor_functional`) carry this structure as their first part, and the integral elements, zero and the elements where ν is at most zero, form a subring and a commutative ring (`IntegralElementsSubring`, `IntegralElementsRing`).

## The structure and its axioms

| Member | Statement |
|---|---|
| `UltrametricLogAbs` | `ultrametric_log_abs`: field_ops(A) → (A → real) → bool — K is a field, and on its nonzero elements ν turns products into sums and a nonzero sum has value at most the larger of the summands' |
| `LogAbsField` | The structure is carried by a field. |
| `LogAbsProduct` | On nonzero elements, ν(a · b) = ν(a) + ν(b). |
| `LogAbsUltrametric` | For nonzero a, b with a + b nonzero, ν(a + b) ≤ max(ν(a), ν(b)). |

## One and inverses ([ultrametric_log_abs.go](ultrametric_log_abs.go))

| Member | Statement |
|---|---|
| `LogAbsOne` | ν vanishes at one. |
| `LogAbsInverse` | ν at the inverse of a nonzero element is minus its value there. |

## Scaling ([scaling.go](scaling.go))

| Member | Statement |
|---|---|
| `LogAbsScale` | A nonnegative multiple t·ν of the logarithm of a non-archimedean absolute value is again one, that of the t-th power of the absolute value. |

## Integral elements ([integral_elements.go](integral_elements.go))

| Member | Statement |
|---|---|
| `IntegralElementsSubring` | For ν the logarithm of a non-archimedean absolute value on K, the elements of K that are zero or where ν is at most zero (the valuation at least zero) form a subring. |
| `IntegralElementsRing` | For ν the logarithm of a non-archimedean absolute value on K, the integral elements form a commutative ring under the field's operations. |
