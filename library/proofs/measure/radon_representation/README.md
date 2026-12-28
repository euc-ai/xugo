# radon_representation — positive functionals and representation by measures

The chapter proves the representation of a positive linear functional on the test functions of a locally compact metric space, the continuous real functions that vanish off a compact set (`radon_tests`), as integration against a measure. A positive functional (`positive_functional(T, L)`) is one linear on the tests (`test_linear`) and nonnegative at every nonnegative test; the chapter reads the two halves as `PositiveFunctionalLinear` and `PositiveFunctionalNonneg`.

It first proves its tools. The Hahn–Banach extension for a space of real functions gives a linear functional below a sublinear one and equal to it at a prescribed function, positive when the sublinear one is monotone (`PositiveExtension`). In a locally compact space an open cover of a compact set shrinks to open pieces inside compact subsets of its members, a compact set inside an open set has a cutoff function, and a finite open cover of a compact set carries a partition of unity by test functions, each supported in its cover member (`CompactCutoffs`).

A positive functional L then gives every open set W a mass: the supremum of L(f) over the tests f with values in [0, 1] and support in W. The mass grows with the set, is subadditive and countably subadditive on open sets, and is additive on disjoint ones. The outer measure of a set (`radon_outer`) is the infimum of the masses of the open sets around it, so it lies below each of those masses and above each of their lower bounds. It is countably subadditive, and on two sets at positive distance it is additive, which makes it a metric outer measure (`PositiveOuterMeasure`). On a locally compact metrizable space every open set is Carathéodory measurable for it, read straight from L: for an open set V and any set U, the mass of V ∩ U and the outer measure of a part of V off U add to at most the mass of V (`MassSplitByOpen`). So it is a measure on the Borel sets, and it is outer regular. A compact set has finite outer measure. A Borel set inside a compact set is approximated from within by compact sets cut out of the compact set by open sets around its rest, and on a second-countable space the space is exhausted by an increasing sequence of compact sets, so every Borel set is inner regular by compact sets. Together these make it a positive Radon measure (`RadonRegularity`). L is integration against its outer measure, and this asks no countability of the space: a test is integrable for every measure on the Borel sets of a Hausdorff space that is finite on compact sets (`TestIntegrable`). The value of L at a test with values in [0, 1] that vanishes off a closed set C is at most the outer measure of C (`TestBelowOuter`), and the outer measure of a set on which a nonnegative test is at least 1 is at most the value of L at that test (`OuterBelowTest`). So a test with values in [0, 1] that vanishes off a compact set C and is 1 on a compact set D has its value under L between the outer measures of D and C, and its integral, the test lying between the indicators of D and C, between the same two. A nonnegative test is cut into such layers, and a test is the difference of two nonnegative ones, so on a locally compact metrizable space every test is integrable with integral its value under L (`TestIntegral`). Two positive Radon measures that integrate every test alike agree on compact sets, by a cutoff inside each open set around one, and so on the Borel sets (`RadonUnique`). The measure is therefore the only one (`RadonRepresentation`).

## Definitions

| Member | Statement |
|---|---|
| `TestLinearDef` | `test_linear`: set(A → real) → ((A → real) → real) → bool |
| `RadonTestsDef` | `radon_tests`: set(set(A)) → set(A → real) |
| `RadonOuterDef` | `radon_outer`: set(set(A)) → ((A → real) → real) → set(A) → extended_nonneg_real |
| `PositiveRadonDef` | `positive_radon`: set(set(A)) → (set(A) → extended_nonneg_real) → bool |
| `PositiveFunctionalDef` | `positive_functional`: set(set(A)) → ((A → real) → real) → bool |

## Members

### Positive extension ([positive_extension.go](positive_extension.go))

| Member | Statement |
|---|---|
| `DominatedExtensionStep` | A linear functional dominated by a sublinear functional on a subspace extends by one more direction with the domination kept. |
| `DominatedExtension` | Hahn–Banach on a space of real functions: a sublinear functional dominates a linear functional on the whole space that agrees with it at a prescribed h. |
| `PositiveExtension` | A finite sublinear functional on a real function space has a dominated linear functional attaining equality at a prescribed h. If the sublinear functional is monotone, the extension is positive. |

### Cutoffs ([cutoffs.go](cutoffs.go))

| Member | Statement |
|---|---|
| `CompactShrinking` | A compact set covered by open sets of a locally compact Hausdorff space is covered by open pieces, one inside each cover member, each inside a compact subset of that member. |
| `CutoffFunction` | In a normal, locally compact Hausdorff space, a compact set inside an open set has a continuous cutoff with values in [0, 1], equal to 1 on the compact set and vanishing off a compact subset of the open set. |
| `ContinuousRealFiniteSum` | A finite sum of continuous real functions is continuous. |
| `CompactCutoffs` | A finite open cover of a compact set in a locally compact metrizable space carries a partition of unity on the set by test functions, each supported in its cover member. |

### Test functions ([test_functions.go](test_functions.go))

| Member | Statement |
|---|---|
| `TestCombination` | A linear combination c·f + g of two test functions is a test function. |
| `TestSum` | The sum of two test functions is a test function. |
| `TestSupportCompact` | The support of a test function on a Hausdorff space, the closure of the set where it is nonzero, is compact. |
| `TestBounded` | A test function is bounded. |
| `TestIntegrable` | A test function is integrable for a measure on the Borel sets of a Hausdorff space that is finite on compact sets. |
| `PositiveFunctionalLinear` | A positive functional is linear on the tests: its value at c·f + g is c·L(f) + L(g). |
| `PositiveFunctionalNonneg` | A positive functional is nonnegative at a nonnegative test. |
| `TestMonotone` | A positive linear functional on the test functions is monotone: a test below another has the smaller value. |
| `DisjointTestsBelowMass` | In a Hausdorff space, two tests subordinate to W that are never both nonzero have values adding to at most the mass of W. |

### The outer measure ([outer_measure.go](outer_measure.go))

| Member | Statement |
|---|---|
| `MassUpper` | The value of L at a test subordinate to a set W lies below the mass of W. |
| `OpenMassSubadditive` | The mass of the union of two open sets is at most the sum of their masses. |
| `MassMono` | The mass grows with the set. |
| `OpenMassAdditive` | The mass is additive on disjoint open sets. |
| `OpenMassCountablySubadditive` | The mass of the union of a sequence of open sets is at most the sum of their masses. |
| `OuterBelowOpenMass` | The outer measure of a set lies below the mass of each open set around it. |
| `OuterAboveLowerBound` | A lower bound of the masses of the open sets around a set lies below its outer measure. |
| `OuterCountablySubadditive` | The outer measure of a countable union is at most the sum of the outer measures. |
| `OuterApartSuperadditive` | The outer measures of two sets at positive distance add to at most the outer measure of their union. |
| `PositiveOuterMeasure` | A positive functional on compactly supported continuous functions defines a metric outer measure: an outer measure additive on sets at positive distance. |
| `TestBelowOuter` | The value of L at a test with values in [0, 1] that vanishes off a closed set C is at most the outer measure of C. |
| `OuterBelowTest` | For a positive functional L, the outer measure of a set C of the space is at most L(h) for a nonnegative test h that is at least 1 on C. |

### Open sets and the Borel measure ([open_sets.go](open_sets.go))

| Member | Statement |
|---|---|
| `OuterOfOpen` | On an open set the outer measure is the mass. |
| `RadonOuterMeasureOn` | On a metrizable, locally compact space the outer measure of a positive functional is an outer measure on the space. |
| `MassSplitByOpen` | In a Hausdorff space, for a set U, an open set V and a part s of V off U, the mass of V ∩ U and the outer measure of s add to at most the mass of V. |
| `OpenCaratheodory` | On a metrizable, locally compact space every open set is Carathéodory measurable for the outer measure of a positive functional. |
| `BorelCaratheodory` | On a metrizable, locally compact space every Borel set is Carathéodory measurable for the outer measure of a positive functional. |
| `OuterRegular` | The outer measure of any set is the infimum of the outer measures of the open sets around it. |
| `BorelMeasure` | On a metrizable, locally compact space the outer measure of a positive functional is a measure on the Borel sets. |

### Compact sets ([compact_sets.go](compact_sets.go))

| Member | Statement |
|---|---|
| `CompactOuterFinite` | On a metrizable, locally compact space a compact set has finite outer measure. |
| `OuterApproxWithin` | A set of finite outer measure has, for each e > 0, an open set around it whose mass exceeds its outer measure by at most e. |
| `CompactInnerApprox` | For a Borel set B and a compact set C, the outer measure of B ∩ C is at most the supremum of the outer measures of the compact subsets of B. |
| `InnerRegular` | On a second-countable, locally compact metrizable space the outer measure of a Borel set is the supremum of the outer measures of its compact subsets. |

### Regularity ([regularity.go](regularity.go))

| Member | Statement |
|---|---|
| `RadonRegularity` | The outer measure of a positive functional restricts to a Borel measure, finite on compact sets, that is outer regular and inner regular by compact sets. |

### Representation ([representation.go](representation.go))

| Member | Statement |
|---|---|
| `TestIntegral` | On a locally compact metrizable space every test f is integrable against the outer measure of a positive functional L, and its integral is L(f). |
| `RadonUnique` | Two positive Radon measures on a locally compact metrizable space that integrate every test alike agree on the Borel sets. |
| `RadonRepresentation` | Every positive linear functional on the compactly supported continuous functions of a second-countable locally compact metrizable space is integration against a positive Radon measure, a Borel measure that is finite on compact sets, outer regular and inner regular by compact sets; and two such measures agree on every Borel set. |
