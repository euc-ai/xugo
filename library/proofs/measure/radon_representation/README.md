# radon_representation — positive functionals and representation by measures

Use `CompactCutoffs` on the compact support to separate levels of a test function. Bound the functional and the `RadonRegularity` integral between the same lower and upper sums. Recover signed tests by linearity. Approximate open sets by cutoffs and use regularity for uniqueness. On compact spaces the total mass is Λ(1).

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
| `DominatedExtensionStep` | A linear functional dominated by a sublinear functional on a subspace extends by one more direction with the domination kept. |
| `DominatedExtension` | Hahn–Banach on a space of real functions: a sublinear functional dominates a linear functional on the whole space that agrees with it at a prescribed h. |
| `PositiveExtension` | A finite sublinear functional on a real function space has a dominated linear functional attaining equality at a prescribed h. If the sublinear functional is monotone, the extension is positive. |
| `CompactCutoffs` | A finite open cover of a compact set in a locally compact metrizable space carries a partition of unity on the set by test functions, each supported in its cover member. |
| `CompactShrinking` | A compact set covered by open sets of a locally compact Hausdorff space is covered by open pieces, one inside each cover member, each inside a compact subset of that member. |
| `CutoffFunction` | In a normal, locally compact Hausdorff space, a compact set inside an open set has a continuous cutoff with values in [0, 1], equal to 1 on the compact set and vanishing off a compact subset of the open set. |
| `ContinuousRealFiniteSum` | A finite sum of continuous real functions is continuous. |
| `PositiveOuterMeasure` | A positive functional on compactly supported continuous functions defines a metric outer measure. Its open-set mass is countably subadditive and additive on disjoint open sets. — card |
| `RadonRegularity` | The outer measure of `PositiveOuterMeasure` restricts to a locally finite Borel measure that is outer regular and inner regular by compact sets. — card |
| `RadonRepresentation` | Every positive linear functional on compactly supported continuous functions of a second-countable locally compact metric space is integration against a unique locally finite regular Borel measure. — card |
