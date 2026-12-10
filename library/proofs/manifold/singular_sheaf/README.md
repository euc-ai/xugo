# singular_sheaf — continuous and smooth singular cochains of a manifold as acyclic resolutions of the constant sheaf

On a manifold the singular cochains modulo the locally zero ones are fine sheaves: a smooth partition of unity, evaluated at the first vertex of each simplex, cuts a cochain into pieces supported in the members of a cover. In a coordinate ball the cochains have no cohomology in positive degrees, by the cone on a convex set for continuous simplices and by a smooth contraction for smooth ones, so the quotients resolve the locally constant real functions. The comparison of an acyclic resolution with Godement cohomology then makes continuous and smooth singular cohomology of every open set the sheaf cohomology of the constant sheaf, by fixed isomorphisms that commute with restriction. Nothing here passes through differential forms.

For the exact statements, proof status and dependencies, run `xugo query family manifold/singular_sheaf`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `LocalCochainQuotientSheaf` | card | On a manifold, for K a simplicial subset of the singular set with its faces, each degree of the cochains modulo the locally zero ones is a sheaf of real modules on the open site under restriction, the coboundaries are maps of sheaves, the weights of a locally finite partition of unity of an open U subordinate to a covering family, read at the first vertex of each simplex, are partition operators for it, and each degree has no Godement cohomology in positive degrees — card |
| `LocalCochainResolution` | card | On a manifold, for the continuous and for the smooth singular simplices, taking a function's values at the vertices is an isomorphism of sheaves from the locally constant real functions onto the 0-cocycles of the cochains modulo the locally zero ones, and every cocycle of positive degree is a coboundary on the members of an open cover — card |
| `SingularSheafComparison` | card | On a manifold, for the continuous and for the smooth singular simplices and every open U, `singular_sheaf_comparison(T, K, U, k)` is an isomorphism from the singular cohomology of U to the sheaf cohomology over U of the locally constant real functions, and it commutes with restriction to an open V ⊆ U — card |
