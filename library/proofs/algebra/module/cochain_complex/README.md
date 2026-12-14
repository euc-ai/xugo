# cochain_complex — cochain complexes, cohomology, cochain maps and homotopies, and alternating coface complexes

Cochain complexes use the same `complex_ops(A,B)` records as
[chain_complex](../chain_complex/README.md), with
`Q.d(n)` going from degree n to n+1. Every cocycle is in the kernel
of this coboundary. Coboundaries at degree zero are the zero submodule;
at n+1 they are the image of `Q.d(n)`. Cohomology is their quotient,
with operations in `cohomology_module(Q,n)`.

## Cochain complexes and their cohomology

| member | statement |
|---|---|
| `CochainComplex` | `cochain_complex(R, Q)` — a structure, its subject `Q`; `CochainModules`, `CochainCoboundaryHom`, `CochainCoboundaryTwice` its axioms |
| `CocyclesDef`, `CoboundariesDef`, `CohomologyDef`, `CohomologyModuleDef` | cocycles, coboundaries (`{0}` at degree 0), cohomology |
| `CochainMapDef`, `CochainHomotopyDef`, `CohomologyMapDef` | cochain maps, cochain homotopies, the map on cohomology |
| `CochainHomotopyEquivalenceDef` | `cochain_homotopy_equivalence(R, Q, Q', f, g)` ⇔ cochain maps both ways, both composites cochain homotopic to the identities |
| `CochainCoboundaryIn` | the coboundary maps `Q.terms(n)` into `Q.terms(n + 1)` (`coboundary_values.go`) |
| `CochainMapIn` | a law of cochain_map: a cochain map carries each term of its source into the term of its target in the same degree |
| `CoboundariesSucc` | `coboundaries(Q, n+1) = image(Q.d(n), Q.terms(n))` |
| `CocyclesSubmodule` | cocycles form a submodule of `Q.terms(n)` |
| `CoboundariesSubsetCocycles` | `coboundaries(Q, n) ⊆ cocycles(Q, n)` |
| `CoboundariesSubmodule` | the coboundaries form a submodule of the cocycles |
| `CocycleGroup` | the cocycles form a group under the addition, the coboundaries a subgroup of it |
| `InCohomology` | a class of `cohomology(Q, n)` is exactly the coset of a cocycle by the coboundaries |
| `CohomologyClassCarrier` | the cohomology module has the classes as its carrier and the class of the coboundaries as its zero |
| `CochainExactAtDef` | `cochain_exact_at(X, m)` ⇔ `cocycles(X, m) = coboundaries(X, m)`: X is exact in degree m |
| `CohomologyTrivialIffExact` | one class ⇔ `cochain_exact_at(Q, n)`, every cocycle a coboundary, the twin of `HomologyTrivialIffExact` |
| `CocyclesKernel` | cocycles are the kernel of the coboundary map, for arbitrary complex records |
| `AlternatingCofaceComplex` | a complex whose differential is the alternating sum $\sum_{i \le n+1} (-1)^i \delta(n, i)$ of linear cofaces satisfying $\delta(n+1, j) \circ \delta(n, i) = \delta(n+1, i) \circ \delta(n, j-1)$ for `i < j` is a cochain complex (`coface_complex.go`): the square of the differential cancels in pairs, each composite negated `j + i` times (`module.AlternatingSignSmul`, `finite_sum.ModuleSumAlternatingPairsCancel`) |
| `CofaceCochainMap` | linear maps between two alternating coface complexes that commute with each coface form a cochain map (`coface_maps.go`): they carry the alternating sum of the cofaces to the alternating sum of their images |
| `SupportedComplexDef` | `supported_complex(M, d)` carries the degree modules on families supported at one index and puts the differential at the next index. |
| `SupportedCochainModule` | for modules `M(j)`, the families that lie in `M(n)` at `n` and vanish elsewhere form, under the operations of the `M(j)` degree by degree, a module that evaluation at `n` carries isomorphically onto `M(n)`; putting a vector at `n` is its linear inverse (`supported_cochains.go`, by `module_homomorphism.TransportedModuleIsomorphism`) |
| `SupportedCofaces` | linear cofaces between the `M(n)` lift to the supported cochains, `u` going to `δ(n, i, u(n))` put at `n + 1`: each degree is a module, the lifts are linear, and the differential that puts `d(n, u(n))` at `n + 1`, for `d(n)` the alternating sum of the cofaces, is the alternating sum of the lifts |
| `SupportedCofaceComplex` | linear cofaces between modules `M(n)` that satisfy the cosimplicial identities make the supported cochains a cochain complex under their alternating sum: `AlternatingCofaceComplex` on the lifts, a complex over one type whose degrees have operations of their own |
| `SupportedCofaceCochainMap` | linear maps `φ(n)` from `M(n)` to `N(n)` commuting with the cofaces make the map applying `φ(m)` at every degree `m` a cochain map between the supported complexes: `CofaceCochainMap` on the lifts |
| `CofaceCochainHomotopy` | linear operators $h(n, i)$, $i \le n$, from degree $n+1$ of one alternating coface complex to degree $n$ of another, satisfying the cosimplicial homotopy identities with the cofaces, make $H(m) = \sum_{i < m} (-1)^i h(m-1, i)$ a cochain homotopy from $f$ to $g$, where $h(n, 0) \circ \delta(n, 0) = f(n)$ and $h(n, n) \circ \delta(n, n+1) = g(n)$ (`coface_homotopy.go`): the composites pair off against $d'H$ and telescope to the two ends; the Čech refinement maps are homotopic this way |
| `CochainMapHom`, `CochainMapSquare` | the degreewise homomorphisms and commuting squares of a cochain map |
| `CochainMapIdentity`, `CochainMapCompose` | the identity is a cochain map, and cochain maps compose |
| `CochainMapInverse` | maps of the terms back, inverse to a cochain map in every degree, form a cochain map |
| `CohomologyModuleOn` | cohomology is a module |
| `CochainMapCocycles` | a cochain map carries cocycles to cocycles and coboundaries to coboundaries |
| `ContractingHomotopyAcyclic` | maps `h(n)` from degree n+1 to degree n with `d ∘ h + h ∘ d` the identity in degree n+1 and `h(n+1)` keeping zero leave no cohomology in degree n+1 |
| `FirstCodegeneracyPrimitive`, `LastCodegeneracyPrimitive` | over modules `M(k)` whose `d(k)` is the alternating sum of cofaces δ(k, i), maps `s : M(n + 1) → M(n)` and a linear `t : M(n + 2) → M(n + 1)` forming an extra codegeneracy make a cocycle `x` of degree n + 1 a coboundary (`codegeneracy_contraction.go`): with `t ∘ δ(n + 1, 0) = id` and `t ∘ δ(n + 1, i + 1) = δ(n, i) ∘ s`, `x = d(s(x))` (`module.AlternatingSumFirstTerm`); with `t ∘ δ(n + 1, n + 2) = id` and `t ∘ δ(n + 1, i) = δ(n, i) ∘ s` for `i ≤ n + 1`, `x = d((−1)^(n+1)·s(x))` — t carries the vanishing coboundary of x to that of s(x) plus the signed last coface |
| `FirstCodegeneracyAcyclic`, `LastCodegeneracyAcyclic` | a cochain complex whose differential is the alternating sum of cofaces, with such an extra codegeneracy between degrees n + 2, n + 1 and n, has no cohomology in degree n + 1 |
| `RetractAcyclic` | a retract of a cochain complex with no cohomology in degree n, by cochain maps, has none there |
| `CoboundaryLift` | along a cochain map onto in each degree, a coboundary lifts to a coboundary |
| `CohomologyMapCoset` | the map on cohomology carries the class of `u` to the class of `f(n)(u)` |
| `CohomologyMapHom` | the map on cohomology is a homomorphism |
| `HomotopicSameCohomologyMap` | homotopic cochain maps agree on cohomology |
| `CohomologyMapIdentity`, `CohomologyMapCompose` | the map on cohomology keeps identities and composites |
| `CohomologyMapCongruence` | cochain maps that agree on the terms have the same map on cohomology |
| `CochainHomotopyCongruence` | a cochain homotopy between two maps is one between any two maps that agree with them on the terms |
| `CochainHomotopyEquivalenceIsomorphism` | a cochain homotopy equivalence is an isomorphism on cohomology |
| `CohomologyZeroClass` | the zero of a degree is a cocycle and its class, the coboundaries, is a class |
| `CohomologyClassEq` | two cocycles have one class exactly when they differ by a coboundary (`cohomology_bijections.go`) |
| `CocycleOperations` | the cocycles of a degree are closed under sums, negatives and scalar multiples |
| `CohomologyClassOperations` | the operations of the cohomology module are those of representative cocycles |
| `CohomologyClassDifference` | two cocycles have the same class exactly when their difference is a coboundary |
| `CochainMapCoboundaryDifference` | a cochain map carries two cochains differing by a coboundary to two differing by a coboundary |
| `TrivialKernelReflectsCocycle` | a cochain map with no kernel one degree up reflects cocycles |
| `CochainMapTransportsExactness` | a cochain map onto in degree n and one-to-one in degree n + 1 carries exactness in degree n from its source to its target |
| `CocycleOwnClass`, `CohomologyClassOfMember` | a cocycle lies in its own class, and a member of a class is a cocycle whose class it is (`cocycle_representatives.go`) |
| `CohomologyClassRepresentative` | every class has a cocycle in it |
| `DegreeZeroClassSingleton` | in degree 0 the class of a cocycle is the cocycle alone |
| `DegreeZeroClassImage` | a cochain map carries the degree-zero class of a cocycle to the degree-zero class of its image |
| `CohomologyMapRepresentative` | a cochain map carries a member of a class into the image class |
| `CohomologyInducedIsomorphism` | a linear map on the cocycles, onto with the coboundaries for kernel, induces an isomorphism from cohomology, computed on any member of a class |
| `CohomologyMapClass`, `CohomologyMapZero` | a cochain map carries classes to classes and the zero class to the zero class |
| `CohomologyMapRetract`, `CohomologyMapBijective` | cochain maps inverse on the cocycles of a degree are inverse bijections of its classes |
| `CochainIsomorphismInverse`, `CochainMapCohomologyIsomorphism` | a cochain map whose terms are isomorphisms has the termwise inverses as a cochain map back, and induces an isomorphism of the cohomology modules in every degree (`cohomology_isomorphisms.go`) |
| `CohomologyMapFixesClasses` | a cochain endomorphism that fixes the cocycles of a degree fixes its classes |
| `CohomologyMapIsomorphism` | cochain maps inverse on the cocycles of a degree give an isomorphism of its cohomology modules |
| `CohomologyMapSquare` | a square of cochain maps commuting on the cocycles commutes on the classes |
| `IsomorphicCohomologyExact` | two complexes with isomorphic cohomology in degree n are exact there together |
| `CohomologyZeroCocycles` | taking classes is an isomorphism of the degree-zero cocycles of a cochain complex onto its zeroth cohomology |
| `CohomologyZeroInducedIsomorphism` | an isomorphism from the 0-cocycles onto a module induces one from the cohomology in degree zero (`row_comparison.go`) |
| `QuotientComplexDef`, `QuotientComplexClassDef`, `QuotientComplexMapDef` | `quotient_complex(Q, N)`, the quotient of a complex by a family N of subsets on the graded host `num → set(B)`: a class of degree n holds a coset of `N(n)` at n and `N(m)` at every other degree m; `quotient_complex_class(Q, N, n, u)`, the class of u; `quotient_complex_map(Q', N', g, n, γ)`, the map of quotients a map g of the complexes induces (`quotient_complex.go`) |
| `CochainSubcomplexDef` | `cochain_subcomplex(R, Q, N)`: N is a subcomplex of the cochain complex Q — Q a cochain complex, each `N(n)` a submodule of `complex_module(Q, n)`, and `Q.d(n)` carrying `N(n)` into `N(n + 1)` |
| `SubcomplexDef` | `subcomplex(Q, N)`: the complex with the operations and coboundary of Q on the degrees `N(n)`, `pack_complex(Q.add, Q.zero, Q.neg, Q.smul, N, Q.d)` (`quotient_complex.go`) |
| `QuotientDegreeProjection` | For a family of submodules N(j) of the degree modules, taking classes in degree n is a surjective linear map with kernel N(n). Evaluation at n identifies it with the ordinary quotient projection. |
| `QuotientDegreeMap` | Degreewise linear maps carrying N(j) into N′(j) induce linear maps of the quotient modules taking the class of u to the class of its image. |
| `QuotientCochainComplex` | for a subcomplex N of a cochain complex Q (`cochain_subcomplex(R, Q, N)`), `quotient_complex(Q, N)` is a cochain complex and taking classes is a cochain map onto it with kernel `N(n)` in degree n; a cochain map g carrying N into a subcomplex N′ of Q′ induces the cochain map `λn. quotient_complex_map(Q′, N′, g, n)` of the quotients, which takes the class of u to the class of `g(n, u)` |
| `ProductCochainComplexDef` | `product_cochain_complex(P, Q)`: the direct product of two cochain complexes, whose degree-n module is `product_module(complex_module(P, n), complex_module(Q, n))` with componentwise differential `(P.d(n), Q.d(n))` (`product_complex.go`) |
| `ProductCochainComplex` | the direct product `product_cochain_complex(P, Q)` of two cochain complexes over R is a cochain complex over R, and the coordinate projections `λq. fst` and `λq. snd` are cochain maps — card |
| `ProductCochainCohomologyIso` | for two cochain complexes P, Q over R and any degree k, the projection pair `s ↦ (cohomology_map(P, λq. fst, k, s), cohomology_map(Q, λq. snd, k, s))` is an R-module isomorphism from `cohomology_module(product_cochain_complex(P, Q), k)` onto `product_module(cohomology_module(P, k), cohomology_module(Q, k))` — card |
