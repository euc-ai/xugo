# smooth_singular — smooth singular simplices, chains and simplex integration

Smooth singular simplices are normalized maps which extend smoothly to a neighbourhood of the standard simplex Δᵏ in ℝᵏ⁺¹. Their faces and degeneracies are the continuous singular ones. Integration uses the ordered simplex vertices and is independent of the extension; the simplex Stokes formula makes it a cochain map. A smooth simplex read through a linear map of standard simplices stays smooth, so the smooth simplices are a simplicial subset of the singular set, closed under reading through affine simplices. The small-chains theorems of singular homology and cohomology therefore apply to them: for a cover of ⋃T by members of T, the smooth chains on the simplices small for the cover compute the smooth singular homology, and the smooth singular cochains restricted to those simplices its cohomology.

A simplex is smooth up to all faces because it extends beyond them. Its stored total map is normalized to junk off the simplex and is not itself required to be globally smooth. The affine coordinates use vertex order 0,1,…,k and the boundary sign (−1)^i.

## Definitions

| Member | Constant |
|---|---|
| `simplexExtensionDef` | `smooth_simplex_extension` |
| `simplicesDef` | `smooth_singular_simplices` |
| `SingularSetDef` | `smooth_singular_set` |
| `ChainComplexDef` | `smooth_singular_complex` |
| `CohomologyModuleDef` | `smooth_singular_cohomology_module` |
| `CohomologyPullbackDef` | `smooth_singular_cohomology_pullback` |
| `affineCoordinatesDef` | `simplex_affine_coordinates` |
| `simplexIntegralDef` | `smooth_simplex_integral` |
| `IntegrationDef` | `de_rham_integration_cochain` |
| `IntegrationClassDef` | `de_rham_integration_class` |

## Abbreviations

The chapter reads simplicial/singular_homology's table, from which its statements take two entries, and adds two of its own:

| Abbreviation | Stands for |
|---|---|
| «affine-closed»(K) | K is closed under reading through affine simplices: `σ ∈ K.simplices(k) ∧ w ∈ affine_simplices(euclidean_simplex(k), m) ⇒ singular_affine_simplex(σ, m, w) ∈ K.simplices(m)` (singular_homology's table) |
| «singular and affine-closed»(T, K) | `(∀k. K.simplices(k) ⊆ singular_simplices(T, k)) ∧ «affine-closed»(K)`: the simplices of K are singular simplices of T, and K is affine-closed (singular_homology's table) |
| «small» | `singular_small_set(smooth_singular_set⟨n⟩(T, 𝒜), 𝒰)`, the smooth singular set cut down to the simplices small for 𝒰 |
| «small chains» | `simplicial_chain_complex(real_ring, «small»)` |

## Members

| Member | Statement |
|---|---|
| `SmoothSimplexSingular` | A smooth singular simplex is a singular simplex |
| `SmoothPrecompose` | A smooth simplex read through a linear map carrying Δᵐ into another standard simplex, normalized off the source simplex Δᵐ, is a smooth m-simplex |
| `SmoothSingularSet` | The smooth singular set is a simplicial subset of the singular set |
| `SmoothSingularSimplicial` | The smooth singular set is a simplicial set |
| `SmoothThroughAffineSimplex` | A smooth k-simplex read through an affine m-simplex of Δᵏ is a smooth m-simplex |
| `OpenSubmanifoldSingularSet` | The smooth singular set of an open submanifold is the smooth singular set restricted to it — card |
| `SmoothSingularMap` | Smooth maps induce maps of smooth singular simplicial sets — card |
| `SmoothSetAffineClosed` | The smooth singular set is singular and affine-closed: its simplices are singular simplices, closed under reading through affine simplices |
| `SmoothSmallChainsQuasiIsomorphism` | The smooth chains on the simplices small for a cover of ⋃T by members of T include into the smooth chains by a quasi-isomorphism |
| `SmoothSmallCochainsQuasiIsomorphism` | Restricting smooth singular cochains to the smooth simplices small for an open cover is an isomorphism in cohomology |
| `SimplexIntegralExtension` | The simplex integral is independent of the chosen smooth extension — card |
| `SimplexStokes` | The simplex integral of an exterior derivative is the alternating face integral — card |
| `IntegrationCochain` | Integration is a cochain map from differential forms to smooth singular cochains — card |
| `IntegrationNaturality` | Integration commutes with smooth pullback — card |
| `IntegrationRestriction` | Integrating the restriction of a form to an open set, on that open submanifold, restricts its integration cochain to the smooth simplices inside the set |
| `NestedIntegrationRestriction` | For open sets U ⊆ V, integrating the restriction to U of a form on the open submanifold V, on the open submanifold U, restricts V's integration cochain to the smooth simplices inside U |
| `OpenSubmanifoldIntegrationCochain` | Integration on an open submanifold W is a cochain map from its de Rham complex into the cochains of the manifold's smooth simplices inside W |
| `WholeOpenSubmanifold` | The open submanifold on the whole space has the manifold's smooth singular set, and the manifold's integration of forms and of de Rham classes |
| `FunctionFormIntegral` | The integration cochain of a function's 0-form takes each smooth 0-simplex to the function's value at its vertex |
| `HomotopyChainHomotopy` | Smooth homotopies induce chain homotopies on smooth singular chains — card |
| `HomotopyInvariance` | Smoothly homotopic maps induce equal smooth singular cohomology maps — card |
