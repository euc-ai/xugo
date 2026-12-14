# digit_assembly — assembling digits with a common lane count

Reuse the three blocks with a common lane count. The accumulated digit error tends to zero and the log carry count is negligible compared with √log m. The positive main term grows on that scale. Fix the size exponent before choosing the target.

Choose C by D12, then apply C08 to this exponent and intersect the two eventual scale ranges. Fix the position and profile before taking the lane threshold from D12. Below half the terminal exponent, promote the complete low digit to the larger bound by D29. At and above half, pass the seed with its actual observable and lane count to C08. Use the projected observable and all the upgraded witnesses together. The same bound works in both branches.

Follow the [proof route for D17](../../../../erh_card_graph.md#d17) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `DigitProductDef` | `digit_product`: set(num) → ((num → real) → num → num → num) → set(num) → ((num → real) → num → num → num) → set(num) → ((num → real) → num → num → num) → (num → num) → (num → num) → bool |
| `ReusedDigitDef` | `reused_digit`: field_ops(complex) → num → (num → complex) → (num → complex → num) → num → num → set(prod(real, real)) → num → ((num → real) → real) → (site_tensor(complex, num → real) → real) → (site_tensor(num, num → real) → real) → num → num → real → num → set(num) → ((num → real) → num → num → num) → set(num) → (num → num → complex) → (num → real) → (num → real) → (num → real) → (num → set(num → real)) → (num → set(prod(real, real))) → ((num → real) → num → num → num) → (num → num → complex) → (num → num → complex) → bool |
| `DigitBlocksDef` | `digit_blocks`: num → num → num → num → (num → num) → bool |
| `AssemblyLegDef` | `assembly_leg`: num → num → (num → real) |
| `ThreeShareAssemblyDef` | `three_share_assembly`: field_ops(complex) → num → set(complex) → (num → complex) → (num → complex → num) → (num → num → complex) → real → num → num → num → num → (num → set(num)) → (num → ((num → real) → num → num → num)) → (num → set(num)) → (num → (num → num → complex)) → (num → (num → real)) → (num → (num → real)) → (num → (num → real)) → (num → (num → set(num → real))) → (num → (num → set(prod(real, real)))) → (num → ((num → real) → num → num → num)) → (num → (num → num → complex)) → (num → (num → num → complex)) → set(num) → ((num → real) → num → num → num) → set(num) → (num → num → complex) → (num → real) → (num → real) → (num → real) → (num → set(num → real)) → (num → set(prod(real, real))) → (num → num → complex) → bool |

## Members

| Member | Statement |
|---|---|
| `FullDigitMono` | [D29](../../../../erh_card_graph.md#d29) Increasing the common full-digit bound preserves all witnesses at the same position, profile, precision and lane count. — card |
| `CarryRead` | [D15](../../../../erh_card_graph.md#d15) An independent carry perturbs the full-scale read by at most the extrapolated error and the auxiliary read cost — card |
| `DigitTheorem` | [D13](../../../../erh_card_graph.md#d13) One uniform constant supplies a full digit at every allowed position and aperture profile on all sufficiently large scales and lane counts. Both price errors are at most Cn/R and the excess width is at most C u log⁴(2+R), with u=m below the midpoint and u=1 above it. — card |
| `BlockReuse` | [D24](../../../../erh_card_graph.md#d24) Three head circuits suffice for all positions with unchanged low data, initial price, precision and joint read — card |
| `CarryBox` | [D25](../../../../erh_card_graph.md#d25) A common integral carry alphabet has log cardinality at most A(1+log log m)⁸ and hence negligible cost on the square-root log scale — card |
| `AdmissibleAssembly` | [D14](../../../../erh_card_graph.md#d14) Assemble independent reused digits, the two output labels, three shares and the exact carry into one admissible family — card |
| `AssemblyEstimate` | [D16](../../../../erh_card_graph.md#d16) Uniform constants C and κ>0 give one admissible assembly on every sufficiently large scale whose net price gain is at least nκ√log m. — card |
| `GainLowerBound` | [D17](../../../../erh_card_graph.md#d17) For digit primes q≥10⁶ and any admissible pair of geometric prices, one size exponent works for every target gain on all sufficiently large scales. — card |
