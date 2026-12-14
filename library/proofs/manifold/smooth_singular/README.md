# smooth_singular — smooth singular simplices, chains and simplex integration

Smooth singular simplices are normalized maps which extend smoothly to a neighbourhood of the standard simplex Δᵏ in ℝᵏ⁺¹. Their faces and degeneracies are the continuous singular ones. Integration uses the ordered simplex vertices and is independent of the extension; the simplex Stokes formula makes it a cochain map. A smooth simplex read through a linear map of standard simplices stays smooth, so the smooth simplices are a simplicial subset of the singular set, closed under reading through affine simplices. The small-chains theorems of singular homology and cohomology therefore apply to them: for a cover of ⋃M.topology by members of M.topology, the smooth chains on the simplices small for the cover compute the smooth singular homology, and the smooth singular cochains restricted to those simplices its cohomology. A smooth homotopy H between f and g gives, for each smooth n-simplex σ and j ≤ n, a prism simplex reading σ through the j-th codegeneracy and the time through the partial sum of the first j + 1 coordinates; these form a simplicial homotopy between the induced maps, and so a chain homotopy between the smooth chain maps of f and g.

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
| `simplexIntegralDef` | `smooth_simplex_integral` |
| `IntegrationDef` | `de_rham_integration_cochain` |
| `IntegrationClassDef` | `de_rham_integration_class` |

## A smooth extension, clause by clause

`smooth_simplex_extension(M, k, σ, e)` is a structure on the extension e = (U, ε) (constitution §Structures); a proof holding one reads each clause at it, `ExtensionSmooth.Read(extends)`, and never unfolds the definition to pick a conjunct.

| Member | Statement |
|---|---|
| `ExtensionDomainOpen` | The domain U of a smooth extension of a k-simplex is open in ℝᵏ⁺¹ |
| `ExtensionHoldsSimplex` | The domain U holds the standard simplex Δᵏ |
| `ExtensionSmooth` | The map ε is a smooth map of the open manifold U into M |
| `ExtensionAgrees` | The map ε agrees with σ on Δᵏ |

## Abbreviations

The chapter reads simplicial/singular_homology's table, from which its statements take two entries, and manifold/de_rham's, from which the smooth-homotopy statements take «time point»(t), the point t of ℝ¹, and «cylinder manifold»(M, J), the product M × J; through de_rham it reads vector/vec_form's, whose «edge frame»(k) is the tangent frame e_{j+1} − e₀ (j < k) of Δᵏ in ℝᵏ⁺¹, written for every row. It adds the entries below; most are written over a degree k and a manifold M, the binders of the integration statements that spell them. Abbreviations a single member needs are declared in that member's statement and listed nowhere here. The chapter-wide ones:

| Abbreviation | Stands for |
|---|---|
| «affine-closed»(K) | K is closed under reading through affine simplices: `σ ∈ K.simplices(k) ∧ w ∈ affine_simplices(euclidean_simplex(k), m) ⇒ singular_affine_simplex(σ, m, w) ∈ K.simplices(m)` (singular_homology's table) |
| «singular and affine-closed»(T, K) | `(∀k. K.simplices(k) ⊆ singular_simplices(T, k)) ∧ «affine-closed»(K)`: the simplices of K are singular simplices of T, and K is affine-closed (singular_homology's table) |
| «small» | `singular_small_set(smooth_singular_set(M), 𝒰)`, the smooth singular set cut down to the simplices small for 𝒰 |
| «small chains» | `simplicial_chain_complex(real_ring, «small»)` |
| «prism»(H, n, j, σ) | `normalize_on(euclidean_simplex(n + 1), junk, λu. H((σ(euclidean_codegeneracy(j, u)), «time point»(Σ_{k<j + 1} u(k)))))`: the j-th prism simplex of σ under the homotopy H |
| «pulled back»(e, ψ, x) | `manifold_form_pullback(euclidean_open_manifold(k + 1, fst(e)), M, k, snd(e), ψ, (fst(e), identity_map), x, «edge frame»(k))`: the k-form ψ of M pulled back along the extension e = (U, ε), read in the identity chart of U at x on the tangent frame |
| «frame» | `λi j. COND(i < k + 1 ∧ j < k, «edge frame»(k, i, j), &0)`: the tangent frame cut to its first k + 1 rows |
| «domain»(d, e) | `image(identity_map, {x \| x ∈ fst(e) ∧ snd(e)(x) ∈ fst(d)})`: the points of U that ε carries into the chart d |
| «coordinates»(d, e) | `snd(d) ∘ snd(e) ∘ inverse_on(fst(e), identity_map)`: ε read in the identity chart of U and the chart d |
| «Jacobian»(d, e, x) | `vec_jacobian_matrix⟨k + 1, M.dim⟩(«coordinates»(d, e), x)` |
| «head»(j) | `COND(j < k, j + 1, 0)` |
| «column»(j) | `basis_vector(«head»(j)) - basis_vector(0)`: the j-th tangent column, 0 past the k columns |
| «simplex integral»(h) | `vec_integral⟨k⟩(λx. COND(vec⟨k⟩(x) ∧ simplex_affine_coordinates(k, x) ∈ euclidean_simplex(k), h(x), &0))`: the integral of h over the reduced k-simplex |
| «reduced simplex» | `{x \| vec⟨k⟩(x) ∧ simplex_affine_coordinates(k, x) ∈ euclidean_simplex(k)}` |
| «coordinate integral»(U, ψ) | `«simplex integral»(λx. ψ((U, identity_map), simplex_affine_coordinates(k, x), «edge frame»(k)))`: the integral over Δᵏ of a k-form on U ⊆ ℝᵏ⁺¹, read in its identity chart |
| «chosen» | `εe. smooth_simplex_extension(M, k, σ, e)`: the extension of σ the simplex integral chooses |
| «α+β» | `λc y P. α(c, y, P) + β(c, y, P)`: the sum of two forms |
| «r·ω» | `λc y P. r * ω(c, y, P)`: the multiple of a form by r |

## Members

| Member | Statement |
|---|---|
| `SmoothSimplexSingular` | A smooth singular simplex is a singular simplex |
| `PrecomposeExtension` | A smooth extension (U, ε) of a p-simplex σ, read through a linear map g carrying Δᵐ into Δᵖ, extends σ read through g, normalized off Δᵐ: by ε ∘ g on the preimage of U under g |
| `SmoothPrecompose` | A smooth simplex read through a linear map carrying Δᵐ into another standard simplex, normalized off the source simplex Δᵐ, is a smooth m-simplex |
| `SmoothExtensionSimplex` | A map normalized off Δᵏ that extends smoothly to an open neighbourhood of Δᵏ is a smooth k-simplex |
| `SingularMapSmoothSimplicial` | A map whose singular map carries smooth simplices to smooth simplices induces a simplicial map of smooth singular sets |
| `SmoothSingularSet` | The smooth singular set is a simplicial subset of the singular set |
| `SmoothSingularSimplicial` | The smooth singular set is a simplicial set |
| `SmoothThroughAffineSimplex` | A smooth k-simplex read through an affine m-simplex of Δᵏ is a smooth m-simplex |
| `OpenSubmanifoldSingularSet` | The smooth singular set of an open submanifold is the smooth singular set restricted to it |
| `SmoothExtensionCompose` | A smooth map carries a smooth extension of a simplex to a smooth extension of the map after the simplex |
| `SmoothSingularMap` | Smooth maps induce maps of smooth singular simplicial sets |
| `SmoothVertex` | The constant 0-simplex at a point of a smooth manifold is smooth |
| `SmoothSetAffineClosed` | The smooth singular set is singular and affine-closed: its simplices are singular simplices, closed under reading through affine simplices |
| `SmoothSmallChainsQuasiIsomorphism` | The smooth chains on the simplices small for a cover of ⋃M.topology by members of M.topology include into the smooth chains by a quasi-isomorphism |
| `SmoothSmallCochainsQuasiIsomorphism` | Restricting smooth singular cochains to the smooth simplices small for an open cover is an isomorphism in cohomology |
| `SimplexIntegralExtension` | The simplex integral is independent of the chosen smooth extension |
| `SimplexFaceIntegral` | The integral of a k-form over the i-th face of a smooth (k + 1)-simplex with extension (U, ε) is the integral over the reduced k-simplex of the chart form of ε^*ω pulled back along the coface δⁱ |
| `SimplexStokes` | The simplex integral of an exterior derivative is the alternating face integral: Stokes for smooth singular simplices, reduced to the Euclidean simplex |
| `SimplexIntegralScale` | The simplex integral of r times a form is r times its simplex integral: `smooth_simplex_integral(M, k, «r·ω», σ) = r * smooth_simplex_integral(M, k, ω, σ)` |
| `SimplexIntegralAdd` | The simplex integral of the sum of two k-forms is the sum of their simplex integrals: `smooth_simplex_integral(M, k, «α+β», σ) = smooth_simplex_integral(M, k, α, σ) + smooth_simplex_integral(M, k, β, σ)` |
| `IntegrationCochain` | Integration is a cochain map from differential forms to smooth singular cochains |
| `IntegrationNaturality` | Integration commutes with smooth pullback |
| `IntegrationRestriction` | Integrating the restriction of a form to an open set, on that open submanifold, restricts its integration cochain to the smooth simplices inside the set |
| `NestedIntegrationRestriction` | For open sets U ⊆ V, integrating the restriction to U of a form on the open submanifold V, on the open submanifold U, restricts V's integration cochain to the smooth simplices inside U |
| `OpenSubmanifoldIntegrationCochain` | Integration on an open submanifold W is a cochain map from its de Rham complex into the cochains of the manifold's smooth simplices inside W |
| `WholeOpenSubmanifold` | The open submanifold on the whole space has the manifold's smooth singular set, and the manifold's integration of forms and of de Rham classes |
| `FunctionFormIntegral` | The integration cochain of a function's 0-form takes each smooth 0-simplex to the function's value at its vertex |
| `HomotopyPrismSmooth` | Under a smooth homotopy, the prism simplex of a smooth n-simplex, read through a codegeneracy and a partial-sum time, is a smooth (n + 1)-simplex |
| `PrismSimplicialHomotopy` | The prism simplices of a smooth homotopy are a simplicial homotopy between the induced maps of smooth singular sets |
| `HomotopyChainHomotopy` | Smooth homotopies induce chain homotopies on smooth singular chains |
| `HomotopyInvariance` | Smoothly homotopic maps induce equal smooth singular cohomology maps |
