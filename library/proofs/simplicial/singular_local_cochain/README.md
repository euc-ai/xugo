# singular_local_cochain — singular cochains modulo the locally zero ones, and the comparison of singular cohomology with sheaf cohomology

Singular cochains on the open sets of a space form a presheaf of complexes but not a sheaf: a cochain on the union of two open sets is not determined by its restrictions, the simplices that meet both being left out. Dividing by the cochains that vanish on all simplices small for some open cover repairs this, and the small-simplex theorem says the division costs no cohomology. This chapter states that for any simplicial set of singular simplices, the continuous ones or the smooth ones of a manifold, and names the map from singular cohomology through the quotient to the Godement cohomology of the locally constant real functions; that the quotients resolve the constant sheaf by acyclic sheaves, which makes the map an isomorphism, is the business of a manifold.

For the exact statements, proof status and dependencies, run `xugo query family simplicial/singular_local_cochain`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `SingularLocalZeroDef` | definition | `singular_local_zero(T, K, U, q)`: the q-cochains over U vanishing on the simplices small for some open cover. |
| `SingularSheafComparisonDef` | definition | `singular_sheaf_comparison(T, K, U, k)`: from singular cohomology over U, through the local quotient, to the Godement cohomology of the constant sheaf. |
| `LocallyZeroSubcomplex` | card | Over an open U, the cochains of K vanishing on the simplices small for some open cover of U are a subcomplex (`cochain_subcomplex`) of the cochains of K inside U, for K a simplicial subset of the singular set with its faces and degeneracies — card |
| `LocalCochainPresheaf` | card | The cochains of K over the open sets form a presheaf of cochain complexes under restriction: a presheaf of modules in each degree, and along each inclusion a cochain map keeping the locally zero cochains — card |
| `LocalCochainsToSubset` | card | Restricting to a simplicial subset K′ of K is a map of these presheaves: over each open set a cochain map keeping the locally zero cochains, commuting with restriction to a smaller open set — card |
| `CochainsToLocalQuotient` | card | Over an open U where K has the small-simplex theorem for every open cover of U, taking classes modulo the locally zero cochains is an isomorphism from the cohomology of the cochains of K over U to that of their quotient — card |
| `LocalQuotientComplex` | theorem | Over an open W the locally zero cochains of K are a subcomplex, their quotient is a cochain complex that taking classes maps onto, and a cochain map keeping the locally zero cochains passes to the quotient class by class; restriction along an inclusion of open sets passes to the classes. |
| `LocalQuotientToSubset` | theorem | Over an open W, restricting the cochains of K to a simplicial subset K′ is a cochain map that passes to the local quotients, taking the class of a cochain to the class of its restriction, and so on cohomology. |
| `LocalQuotientToSubsetResolutionMap` | theorem | Restricting to a simplicial subset K' of K is a map of resolutions from the local quotients of K to those of K', over the identity of the locally constant functions. |
