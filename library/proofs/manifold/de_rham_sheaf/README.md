# de_rham_sheaf — the de Rham complex as a resolution of the locally constant real functions, and the de Rham theorem in its sheaf form

On the site of the open sets of a manifold the differential forms of each degree are a sheaf, and the exterior derivative makes them a complex of sheaves. The locally constant real functions are its kernel in degree 0, and the Poincaré lemma in a coordinate ball makes the complex exact on small enough open sets: the de Rham complex resolves the constant sheaf. Each term is acyclic, its sections being cut up by a smooth partition of unity. So the general comparison of an acyclic resolution with Godement cohomology applies, and gives on every open set of every manifold a fixed isomorphism from de Rham cohomology to the sheaf cohomology of the constant real sheaf. The chapter also states the Poincaré lemma in a chart in the form its three users need, and the de Rham acyclic covers, on which Leray's comparison of Čech cohomology with sheaf cohomology is an isomorphism, the acyclicity of their intersections coming from the sheaf theorem itself; every good cover is one.

For the exact statements, proof status and dependencies, run `xugo query family manifold/de_rham_sheaf`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `DeRhamSheafDef` | definition | `de_rham_sheaf⟨n⟩(T, 𝒜, U)`: the de Rham complex of the open submanifold U. |
| `DeRhamSheafComparisonDef` | definition | `de_rham_sheaf_comparison⟨n⟩(T, 𝒜, U, k)`: the map α from de Rham cohomology to the Godement cohomology of the locally constant real functions. |
| `DeRhamAcyclicCoverDef` | definition | `de_rham_acyclic_cover⟨n⟩(T, 𝒜, U, 𝒮)`: an open cover of U whose nonempty finite intersections have no de Rham cohomology in positive degrees. |
| `ChartPoincareLemma` | card | An open set inside the domain of a compatible chart, its image there smoothly contractible, has every closed form of positive degree exact and only the constants as closed 0-forms. — card |
| `DifferentialFormSheafComplex` | card | The forms of each degree are a sheaf of real modules on the open sets, the exterior derivative a map of sheaves, the forms over each open set a cochain complex, and over the whole space the manifold's de Rham complex. — card |
| `PoincareSheafResolution` | card | Reading a locally constant function as a 0-form is an isomorphism of sheaves onto the closed 0-forms, and a closed form of positive degree is exact on each member of some open cover of its open set. — card |
| `DifferentialFormSheafAcyclic` | card | The sheaf of forms of each degree has no sheaf cohomology in positive degrees over any open set. — card |
| `DeRhamSheafTheorem` | card | On every open set of a smooth manifold the comparison is an isomorphism from de Rham cohomology to the sheaf cohomology of the locally constant real functions, commuting with restriction to an open subset. — card |
| `GoodCoverDeRhamAcyclic` | theorem | A good cover (`good_cover.SmoothGoodCoverDef`) is a de Rham acyclic cover: each nonempty finite intersection of its members is open and contractible in one chart, so the chart Poincaré lemma leaves it no de Rham cohomology in positive degrees |
| `DeRhamAcyclicCoverLeray` | card | On a de Rham acyclic cover Leray's comparison is an isomorphism from Čech to sheaf cohomology of the locally constant real functions, the overlaps being acyclic, and a nonempty connected intersection carries only the constants. — card |
| `DeRhamAcyclicCoverRefinement` | theorem | The Čech cohomology of a de Rham acyclic cover does not depend on the cover: refining one such cover by another is an isomorphism on the Čech cohomology of the locally constant real functions, through which Leray's comparisons agree. |
