# de_rham_comparison — natural comparison with real singular cohomology, and the four cohomologies of an open set

Integration I takes de Rham cohomology to smooth singular cohomology, and restriction r takes continuous singular cohomology there as well; the de Rham comparison is r⁻¹ ∘ I, Ω• → C•∞ ← C•. Both I and r are isomorphisms on every smooth manifold, compact or not, so the comparison is one. The proof goes through sheaf cohomology: the de Rham complex and the continuous and smooth singular cochains modulo the locally zero ones are acyclic resolutions of the locally constant real functions on the open sets (`de_rham_sheaf`, `singular_sheaf`), and their comparisons α, β and b_∞ to the sheaf cohomology of those functions are isomorphisms. Integration and restriction are maps of these resolutions over the identity, so b_∞ ∘ I = α and b_∞ ∘ r = β.

On a de Rham acyclic cover Leray's comparison joins the Čech side: the de Rham, Čech and continuous singular cohomology of an open set map isomorphically into its sheaf cohomology by α, Leray's comparison and β; β after the classical comparison is α; and refinement by another de Rham acyclic cover induces an isomorphism on Čech cohomology, so the Čech side does not depend on the cover (`de_rham_sheaf`). Every good cover is one (`de_rham_sheaf`), and every open cover of an open set of a manifold has a countable refinement that is a good cover (`good_cover`).

Evaluation on homology identifies real singular cohomology with the full dual of real singular homology (`singular_cohomology.TopologicalUniversalCoefficient`). On a compact manifold, the de Rham comparison makes this dual finite-dimensional, and `module_dimension.DualFiniteDimensional` transfers finiteness to homology. Then `module_dimension.DualDim` gives equality of the Betti numbers in each degree. Both Euler sums run through the manifold dimension, and vanishing in higher degrees makes this the full Euler characteristic on each side. Cup products and other coefficient rings are outside these statements.

## Definitions

| Member | Constant |
|---|---|
| `ComparisonDef` | `de_rham_comparison` |

## Members

| Member | Statement |
|---|---|
| `RestrictionCochain` | Continuous-to-smooth restriction is a cochain map |
| `ComparisonHomomorphisms` | Integration and continuous-to-smooth restriction are linear on cohomology |
| `IntegrationResolutionMap` | Integration on each open submanifold, followed by the class modulo the locally zero smooth cochains, is a map of resolutions of the locally constant real functions over their identity, from the de Rham sheaf to the smooth local quotient |
| `SheafIntegrationTriangle` | On every open set U, b_∞ ∘ I = α and b_∞ ∘ r = β: integration I takes de Rham cohomology of U to its smooth singular cohomology, restriction r takes continuous singular cohomology of U there, and the comparisons α, β, b_∞ of the three with the sheaf cohomology of the locally constant real functions agree along both maps (IntegrationResolutionMap, LocalQuotientToSubsetResolutionMap) |
| `DeRhamComparisonIsomorphisms` | Integration and continuous-to-smooth restriction are isomorphisms onto smooth singular cohomology on every smooth manifold |
| `DeRhamTheorem` | The de Rham comparison is an isomorphism from de Rham cohomology onto real singular cohomology on every smooth manifold |
| `RestrictionNaturality` | Restriction to smooth simplices commutes with pullback on cohomology |
| `IntegrationClassNaturality` | Integration commutes with smooth pullback on cohomology classes |
| `ComparisonNaturality` | The de Rham comparison is natural for smooth maps |
| `SingularHomologyFinite` | Compact smooth manifolds have finite-dimensional real singular homology |
| `SingularHomologyAboveDimension` | Real singular homology vanishes above the dimension of a smooth manifold |
| `BettiComparison` | de Rham and real singular homology Betti numbers coincide |
| `EulerComparison` | de Rham and topological Euler characteristics coincide |

## The four cohomologies of an open set

| Member | Statement |
|---|---|
| `SheafComparisonAgreement` | On every open set, β after the classical de Rham comparison of the open submanifold is α |
| `FourCohomologyComparisons` | On a de Rham acyclic cover, de Rham, Čech and continuous singular cohomology map isomorphically to sheaf cohomology by α, Leray's comparison and β; β after the classical comparison is α; and refinement by another de Rham acyclic cover induces an isomorphism on Čech cohomology through which Leray's comparisons agree |
