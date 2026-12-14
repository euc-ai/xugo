# radon_representation — positive functionals and representation by measures

Use P26 on the compact support to separate levels of a test function. Bound the functional and the P28 integral between the same lower and upper sums. Recover signed tests by linearity. Approximate open sets by cutoffs and use regularity for uniqueness. On compact spaces the total mass is Λ(1).

Follow the [proof route for P14](../../../erh_card_graph.md#p14) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `TestLinearDef` | `test_linear`: set(A → real) → ((A → real) → real) → bool |
| `RadonTestsDef` | `radon_tests`: set(set(A)) → set(A → real) |
| `RadonOuterDef` | `radon_outer`: set(set(A)) → ((A → real) → real) → set(A) → extended_nonneg_real |
| `PositiveRadonDef` | `positive_radon`: set(set(A)) → (set(A) → extended_nonneg_real) → bool |

## Members

| Member | Statement |
|---|---|
| `PositiveExtension` | [P13](../../../erh_card_graph.md#p13) A finite sublinear functional on a real function space has a dominated linear functional attaining equality at a prescribed h. If the sublinear functional is monotone, the extension is positive. — card |
| `CompactCutoffs` | [P26](../../../erh_card_graph.md#p26) A finite open cover of a compact set in a second-countable locally compact metric space admits a subordinate continuous partition of unity with compact supports. — card |
| `PositiveOuterMeasure` | [P27](../../../erh_card_graph.md#p27) A positive functional on compactly supported continuous functions defines a metric outer measure. Its open-set mass is countably subadditive and additive on disjoint open sets. — card |
| `RadonRegularity` | [P28](../../../erh_card_graph.md#p28) The outer measure of P27 restricts to a locally finite Borel measure that is outer regular and inner regular by compact sets. — card |
| `RadonRepresentation` | [P14](../../../erh_card_graph.md#p14) Every positive linear functional on compactly supported continuous functions of a second-countable locally compact metric space is integration against a unique locally finite regular Borel measure. — card |
