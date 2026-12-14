# singular_sheaf — continuous and smooth singular cochains of a manifold as acyclic resolutions of the constant sheaf

On a manifold the singular cochains modulo the locally zero ones are fine sheaves: a smooth partition of unity, evaluated at the first vertex of each simplex, cuts a cochain into pieces supported in the members of a cover. In a coordinate ball the cochains have no cohomology in positive degrees, by the cone on a convex set for continuous simplices and by a smooth contraction for smooth ones, so the quotients resolve the locally constant real functions. The comparison of an acyclic resolution with Godement cohomology then makes continuous and smooth singular cohomology of every open set the sheaf cohomology of the constant sheaf, by fixed isomorphisms that commute with restriction. Nothing here passes through differential forms.

For the exact statements, proof status and dependencies, run `xugo query family manifold/singular_sheaf`.

## Notation

The chapter's table (family.go) names the terms its statements share, written over the binders they share (M, K and the open sets):

| name | reads |
|---|---|
| «localCochains»(U) | `singular_cochain_complex_of(singular_restricted_set(K, U))`, the cochains of K inside U |
| «localQuotient»(U), «localClass»(U, m) | their quotient by the locally zero cochains `singular_local_zero(M.topology, K, U)`, and its class map in degree m |
| «restrictTo»(V) | `λm. singular_cochain_restriction(singular_restricted_set(K, V), m)`, restriction of cochains to the simplices inside V |
| «quotientRestrict»(q), «quotientTerm»(q, W) | restriction of classes along an inclusion f, and the degree-q module of the local quotient over W |
| «constants», «constantRestrict», «push» | the sheaf of locally constant real functions on the open site, its restriction, and the site's lift |
| «vertex»(x), «vertexAugmentation»(U, s) | the constant 0-simplex at x, and the class of the vertex cochain of s |
| «constantCocycles»(S) | every 0-cocycle of S's cochains takes one value on the 0-simplices of S |
| «pointCochains»(S) | S's cochains are those of a point: «constantCocycles»(S) and `cochain_exact_at(singular_cochain_complex_of(S), j + 1)` for every j |
| «chartBall» | `compatible_chart(M, c) ∧ B ∈ M.topology ∧ B ⊆ fst(c) ∧ convex(image(snd(c), B))`: B an open set inside the domain of a chart with convex image |
| «cone»(b, G), «coneOver»(m, τ) | the cone from b on a map G of the standard simplex, and the cone over a singular simplex τ taken through f into a convex set and carried back by g |
| «support»(f), «weight»(f, W, c), «scaledBy»(m, c) | the support within U of a partition weight, and a cochain weighted by the partition function at the first vertex of each simplex |

## The local quotients as a sheaf

| Member | Status | Statement and purpose |
|---|---|---|
| `LocalQuotientPresheafComplex` | theorem | On a manifold, for K a simplicial subset of the singular set with its faces and degeneracies, the cochains modulo the locally zero ones are cochain complexes over the open sets, each degree is a presheaf of real modules under restriction of classes, and the coboundaries commute with the restrictions |
| `LocalQuotientClass` | theorem | On a manifold, every element of the local quotient over an open set W is the class of a cochain of K inside W |
| `LocalZeroClass` | theorem | On a manifold, over an open set the class of the zero cochain is the zero of the local quotient |
| `LocalClassEq` | theorem | Over an open set W, two cochains of K inside W have the same class modulo the locally zero cochains exactly when every point of W has an open neighbourhood V inside W on whose simplices of K inside V they agree |
| `LocalQuotientSeparated` | theorem | On a manifold, two elements of the local quotient over an open U that restrict to the same class on every member of an open cover of U are equal |
| `LocalQuotientGlue` | theorem | On a manifold, elements of the local quotients over the members of an open cover of U that agree on the overlaps are the restrictions of one element over U, the glued cochain weighting chosen representatives by a partition of unity at the first vertex of each simplex |
| `LocalQuotientSheaf` | theorem | On a manifold, for K a simplicial subset of the singular set with its faces and degeneracies, the cochains modulo the locally zero ones are a sheaf of cochain complexes on the open site |

## Fineness by cut-offs

| Member | Status | Statement and purpose |
|---|---|---|
| `WeightedCochains` | theorem | Multiplying a cochain over W ∩ V by ψ at the first vertex of each simplex and extending by zero to W is linear in each degree, and keeps locally zero cochains locally zero when ψ vanishes on an open O with W ⊆ V ∪ O |
| `ConstantSimplices` | theorem | A simplicial subset of the singular simplices holds, in every degree, the constant simplex at the first vertex of each of its simplices |
| `FirstVertexInImage` | theorem | A singular simplex carries the first vertex e₀ of its standard simplex into its image |
| `SubordinatePartition` | theorem | For a covering family of an open U and a locally finite partition of unity on the open submanifold U indexed by its sources, each member is the inclusion of its open source, and its weight is supported, within U, by a set closed in U inside the source, off which it vanishes |
| `PartitionCochainSum` | theorem | Over an open W ⊆ U and a finite J ⊆ S off which the weights vanish at the points carrying a constant simplex of K, the weighted cochains of c summed over J differ from c by a locally zero cochain |
| `CutOffPartitionOperators` | theorem | Weighting the classes of the local cochain quotients by a locally finite partition of unity at the first vertex of each simplex gives partition operators for the covering family |
| `WeightVanishesAtConstantSimplex` | theorem | If weighting by ψ at the first vertex gives every cochain of K inside W ∩ V the class zero over the open set W, then ψ vanishes at each point of W ∩ V carrying a constant simplex of K |
| `LocalCochainQuotientSheaf` | theorem | On a manifold each degree of the singular cochains modulo the locally zero ones is a sheaf-acyclic sheaf on the open sets |

## The resolution

| Member | Status | Statement and purpose |
|---|---|---|
| `VertexAugmentationMap` | theorem | On a manifold, for K a simplicial subset of the singular set, taking a locally constant function's values at the vertices is a map of sheaves into the 0-cocycles of the local quotients |
| `ConstantVertexInside` | theorem | If K holds the constant 0-simplex at every point, the constant 0-simplex at a point of an open W is a 0-simplex of K inside W with that point as its image and its vertex |
| `LocalCocycleRepresentative` | theorem | A cocycle of the local quotient over an open W is the class of a cochain inside W that, near each point of W, restricts to a cocycle on every open set inside a neighbourhood |
| `LocalQuotientLocallyExact` | theorem | If every point has arbitrarily small open neighbourhoods over which the cochains of K are acyclic in positive degree, the local quotients are `site_locally_exact` on the open site: every cocycle of positive degree of a local quotient is a coboundary on the members of an open cover |
| `VertexAugmentationInjective` | theorem | If K holds every constant 0-simplex, the vertex augmentation is one-to-one over every open set |
| `VertexAugmentationOnto` | theorem | If K holds every constant 0-simplex and every point has arbitrarily small neighbourhoods on whose 0-simplices the 0-cocycles are constant, every 0-cocycle of a local quotient is a vertex class |
| `VertexAugmentationIsomorphism` | theorem | If K holds every constant 0-simplex and every point has arbitrarily small neighbourhoods on whose 0-simplices the 0-cocycles are constant, the vertex augmentation is an isomorphism of sheaves from the locally constant real functions onto the 0-cocycles of the local quotients |
| `LocalQuotientResolution` | theorem | If K is a simplicial subset of the singular set holding every constant 0-simplex, and every point has arbitrarily small neighbourhoods on whose 0-simplices the 0-cocycles are constant and arbitrarily small neighbourhoods over which the cochains are acyclic in positive degree, the local quotients resolve the locally constant real functions through the vertex augmentation |
| `LocalCochainResolution` | theorem | On a manifold, for the continuous and for the smooth singular simplices, taking a function's values at the vertices is an isomorphism of sheaves from the locally constant real functions onto the 0-cocycles of the cochains modulo the locally zero ones, and every cocycle of positive degree is a coboundary on the members of an open cover |

## The cone over a convex chart ball

| Member | Status | Statement and purpose |
|---|---|---|
| `ConeLaterFaces` | theorem | The face of the cone over a simplex opposite vertex i + 1 is the cone over its face opposite i |
| `ConeFirstFace` | theorem | When g undoes f on a set holding the simplex's image, the face of the cone opposite the apex is the simplex itself |
| `ConeLastVertex` | theorem | The last vertex of the cone over a 0-simplex is the constant 0-simplex at g(a) |
| `ConeSimplexIn` | theorem | The cone over a singular simplex inside U, taken in a convex set through maps f into it and g back into U, is a singular simplex inside U |
| `SimplicialConeAcyclic` | theorem | A simplicial set with a cone, each simplex the first face of a simplex over it with the cones of its faces as later faces, has singular cochains acyclic in positive degree |
| `ConvexConeAcyclic` | theorem | If continuous maps f of U into a convex set C of Euclidean space and g of C back into U have g ∘ f the identity on U, the singular cochains inside U are those of a point |

## Balls

| Member | Status | Statement and purpose |
|---|---|---|
| `ConstantCocycleCoboundary` | theorem | For a simplicial set, a cochain taking one value on every simplex of a positive degree is a coboundary once it is a cocycle |
| `SmoothContractibleCochains` | theorem | On a smooth manifold with a smooth homotopy from a constant map to the identity, the smooth singular 0-cocycles are constant on points and in positive degree every cocycle is a coboundary |
| `ChartBallContraction` | theorem | An open set inside the domain of a compatible chart with convex image contracts smoothly, as an open submanifold, onto any of its points |
| `EmptyRestrictedCochains` | theorem | Over an empty set the cochains of a simplicial set of singular simplices are those of a point, no simplex lying inside it |
| `ContinuousBall` | theorem | Over an open set inside the domain of a compatible chart with convex image, the continuous singular cochains of the manifold are those of a point |
| `SmoothBall` | theorem | Over an open set inside the domain of a compatible chart with convex image, the smooth singular cochains of the manifold are those of a point: 0-cocycles take one value on the points, and in positive degree every cocycle is a coboundary |

## The comparison

| Member | Status | Statement and purpose |
|---|---|---|
| `SmallSetTrace` | theorem | A simplex inside U is small for a family of sets exactly when it is small for their traces on U |
| `SmallCochainsOverOpen` | theorem | For the continuous and for the smooth singular simplices of a manifold, the small-simplex theorem holds over every open set U: restricting the cochains inside U to the simplices small for a family of open sets covering U is an isomorphism on cohomology |
| `SingularSheafComparison` | theorem | On a manifold, for the continuous and for the smooth singular simplices and every open U, `singular_sheaf_comparison(M.topology, K, U, k)` is an isomorphism from the singular cohomology of U to the sheaf cohomology over U of the locally constant real functions, and it commutes with restriction to an open V ⊆ U |
