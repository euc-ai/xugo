# k_theory — virtual differences of finite complex projection bundles

K⁰ is the Grothendieck group of finite projection bundles. A representative is a `virtual_bundle(A)` record constructed by `mk_virtual(E, F)` with fields `pos` and `neg`, read as [E]−[F]. Two virtual bundles are equivalent when E⊕F′ and E′⊕F become isomorphic after addition of the same bundle. Thus cancellation is not assumed for the bundle monoid.

Addition, multiplication and pullback descend to sets of equivalent representatives. Compact Hausdorff bases give homotopy invariance; the dimension difference at a point identifies its ring with the integers. The relative compact-support theory is a separate chapter.

## Members

| Member | Statement or role |
|---|---|
| `VirtualBundleData` | Record `virtual_bundle(A)` with constructor `mk_virtual` and fields `pos`, `neg` |
| `virtualDef` | Definition of `k_virtual_bundle` |
| `StableDef` | Definition of `k_stable_equivalent` |
| `ClassDef` | Definition of `k_class` |
| `addRepresentativeDef` | Definition of `k_virtual_add` |
| `multiplyRepresentativeDef` | Definition of `k_virtual_multiply` |
| `AddDef` | Definition of `k_add` |
| `NegateDef` | Definition of `k_negate` |
| `MultiplyDef` | Definition of `k_multiply` |
| `RingDef` | Definition of `k_ring` |
| `PullbackDef` | Definition of `k_pullback` |
| `RankDef` | Definition of `k_rank` |
| `StableEquivalence` | Stable virtual-bundle equivalence is an equivalence relation — card |
| `ClassEquality` | Virtual classes agree exactly under stable equivalence — card |
| `OperationsDescend` | The virtual addition, inverse and product descend to classes — card |
| `CommutativeRing` | The K group and product form a commutative ring for every topology — card |
| `PullbackHomomorphism` | Continuous pullback is a ring homomorphism — card |
| `PullbackComposition` | Pullback respects composition — card |
| `HomotopyInvariance` | Homotopic maps induce the same K-theory pullback — card |
| `PointNormalization` | K theory of a point is the integers, with a trivial line mapping to one — card |
