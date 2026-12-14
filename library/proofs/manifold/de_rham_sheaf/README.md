# de_rham_sheaf — the de Rham complex as a resolution of the locally constant real functions, and the de Rham theorem in its sheaf form

On the site of the open sets of a manifold the differential forms of each degree are a sheaf, and the exterior derivative makes them a complex of sheaves. The locally constant real functions are its kernel in degree 0, and the Poincaré lemma in a coordinate ball makes the complex exact on small enough open sets: the de Rham complex resolves the constant sheaf. Each term is acyclic, its sections being cut up by a smooth partition of unity. So the general comparison of an acyclic resolution with Godement cohomology applies, and gives on every open set of every manifold a fixed isomorphism from de Rham cohomology to the sheaf cohomology of the constant real sheaf. The chapter also states the Poincaré lemma in a chart in the form its users need, the de Rham acyclic covers on which Leray's comparison of Čech cohomology with sheaf cohomology is an isomorphism (every good cover is one), and finite dimensionality of the Čech cochain and cohomology modules on a finite good cover.

For the exact statements, proof status and dependencies, run `xugo query family manifold/de_rham_sheaf`.

## Notation

The chapter reads the open site's table (`«push»`, `«constantRestrict»`, …) and declares its own, shared by its statements:

| Name | Stands for |
|---|---|
| `«realConstants»` | the sheaf of locally constant real functions on the open sets of M |
| `«sheafCohomology»(U, k)` | the sheaf cohomology of those functions over U in degree k |
| `«formRestrict»(q, f)` | the restriction of q-forms along the inclusion f |
| `«functionForm»(U, f)` | the 0-form of f on the open submanifold U |
| `«zero»`, `«zero family»` | the zero Euclidean form, and the zero family of forms (as differential_form's table spells them) |
| `«godement»(W)` | the Godement complex of the locally constant real functions over W |
| `«cycles»(W)` | the module of closed 0-forms on W |
| `«cutOff»(V, W, ω)` | ω on W ∩ V weighted by ψ and extended by zero to W |
| `«operators»(f, W, ω)` | the cut-off of ω by the partition function φ(f.source) of the source of f |

## Definitions

| Member | Status | Statement and purpose |
|---|---|---|
| `DeRhamSheafDef` | definition | `de_rham_sheaf(M, U)`: the de Rham complex of the open submanifold U. |
| `DeRhamSheafComparisonDef` | definition | `de_rham_sheaf_comparison(M, U, k)`: the map α from de Rham cohomology to the Godement cohomology of the locally constant real functions. |
| `DeRhamAcyclicCoverDef` | definition | `de_rham_acyclic_cover(M, U, 𝒮)`: an open cover of U whose nonempty finite intersections have no de Rham cohomology in positive degrees. |

## The sheaf of forms

| Member | Status | Statement and purpose |
|---|---|---|
| `DifferentialFormSheafComplex` | theorem | The forms of each degree are a sheaf of real modules on the open sets, the exterior derivative a map of sheaves, the forms over each open set a cochain complex, and over the whole space the manifold's de Rham complex. |
| `FormRestrictionModules` | theorem | In each degree the forms are a presheaf of real modules on the open site, and the exterior derivative is a map of these presheaves. |
| `FormSheaf` | theorem | The q-forms on the open sets, with restriction, are a sheaf: forms agreeing on a cover are equal, and forms agreeing on overlaps glue, through the compatible charts inside the members of the cover. |
| `FormSiteSheaf` | theorem | On the open site the q-th terms of the de Rham sheaf with «formRestrict» are a sheaf for the open covers. |
| `DeRhamSheafCochainComplex` | theorem | Over an open set the de Rham sheaf is a cochain complex. |
| `WholeDeRhamSheaf` | theorem | Over the whole space the de Rham sheaf is the manifold's de Rham complex. |
| `RestrictionDerivative` | theorem | Restricting a form on an open set to an open subset commutes with the exterior derivative. |
| `RestrictedCocycle` | theorem | The restriction of a closed form on an open set to an open subset is closed. |

## Fineness by cut-offs

| Member | Status | Statement and purpose |
|---|---|---|
| `DifferentialFormSheafAcyclic` | theorem | The sheaf of forms of each degree has no sheaf cohomology in positive degrees over any open set. |
| `FormPartitionOperators` | theorem | For a covering family of an open U and a locally finite partition of unity indexed by its sources, the weighted cut-offs are partition operators for the forms. |
| `CutOffAtChart` | theorem | At a compatible chart with domain in W, the cut-off reads ψ times the form at the chart cut down to V, on the image of the part in V, and zero elsewhere. |
| `CutOffForm` | theorem | Weighting a form on W ∩ V by a smooth ψ on U supported in V and extending it by zero gives a form on W. |
| `CutOffLinear` | theorem | The cut-off carries sums to sums and multiples to multiples. |
| `CutOffVanishes` | theorem | Where the weight vanishes on all of W, the cut-off is zero. |
| `CutOffRestrictionAtChart` | theorem | The cut-off of the restriction of a form on W is ψ times the form, at each compatible chart with domain in W. |
| `CutOffNatural` | theorem | The cut-off commutes with restriction to an open set inside W. |

## The Poincaré lemma on a chart

| Member | Status | Statement and purpose |
|---|---|---|
| `ChartPoincareLemma` | theorem | An open set inside the domain of a compatible chart, with smoothly contractible image, has the de Rham cohomology of a point: closed forms of positive degree are exact, closed 0-forms are the constants. |
| `OneChartForms` | theorem | On a manifold that one chart of its atlas covers, every Euclidean form on the chart's image is the component of exactly one form. |
| `LocalPrimitives` | theorem | The de Rham complexes of the open submanifolds are locally exact in positive degrees: a closed form of positive degree on an open set is exact on the members of a covering family of it, the coordinate balls inside it. |
| `CoordinateBall` | theorem | Every point of an open set lies in an open subset, inside the domain of a compatible chart, whose image in that chart is smoothly contractible. |

## The augmentation and the resolution

| Member | Status | Statement and purpose |
|---|---|---|
| `PoincareSheafResolution` | theorem | The de Rham complexes of the open submanifolds resolve the locally constant real functions: the forms are a sheaf of cochain complexes, reading a locally constant function as a 0-form is an isomorphism onto the closed 0-forms, and a closed form of positive degree is exact on the coordinate balls of its open set. |
| `AugmentationIsomorphism` | theorem | Reading a locally constant function as a 0-form is an isomorphism of sheaves from the locally constant real functions onto the closed 0-forms. |
| `ClosedFunctionForm` | theorem | On an open set the 0-form of a function is closed exactly when the function is locally constant there. |
| `FunctionFormAgree` | theorem | On an open set two functions have the same 0-form exactly when they agree at its points. |
| `FunctionFormAdd` | theorem | The 0-form of a sum of functions read on an open set is the sum of their 0-forms. |
| `FunctionFormScale` | theorem | The 0-form of a multiple of a function read on an open set is the multiple of its 0-form. |
| `FunctionFormRestrict` | theorem | Restricting the 0-form of f on U to an open V ⊆ U gives the 0-form of f on V. |
| `OpenSubmanifoldChartInverse` | theorem | A compatible chart of the open submanifold on U takes each point of its image back into U. |

## The de Rham theorem

| Member | Status | Statement and purpose |
|---|---|---|
| `DeRhamSheafTheorem` | theorem | On every open set of a smooth manifold the comparison is an isomorphism from de Rham cohomology to the sheaf cohomology of the locally constant real functions, commuting with restriction to an open subset. |

## De Rham acyclic covers

On a finite smooth good cover, the Čech cochains form a finite product indexed by overlap tuples. A connected nonempty overlap contributes one copy of ℝ, and an empty overlap contributes the zero module. The cohomology is a subquotient of this finite-dimensional product.

| Member | Status | Statement and purpose |
|---|---|---|
| `GoodCoverDeRhamAcyclic` | theorem | A good cover (`good_cover.SmoothGoodCoverDef`) is a de Rham acyclic cover: each nonempty finite intersection of its members is open and contractible in one chart, so the chart Poincaré lemma leaves it no de Rham cohomology in positive degrees. |
| `DeRhamAcyclicCoverLeray` | theorem | On a de Rham acyclic cover the inclusions of the members cover U with Godement-acyclic overlaps, so Leray's comparison is an isomorphism from Čech to sheaf cohomology of the locally constant real functions; on a nonempty connected finite intersection of members those functions are the constants. |
| `DeRhamAcyclicCoverOpen` | theorem | The set a de Rham acyclic cover covers is open. |
| `DeRhamAcyclicCoverIntersectionOpen` | theorem | The intersection of a finite nonempty family of members of a de Rham acyclic cover is open. |
| `GodementExactWhereDeRhamExact` | theorem | Over an open set whose de Rham complex is exact in a degree, the Godement complex of the locally constant real functions is exact there too. |
| `GoodCoverCechFiniteDimensional` | theorem | For a finite smooth good cover of U, the Čech cochain module and Čech cohomology module of the locally constant real functions are finite-dimensional over ℝ in every degree. |
| `DeRhamAcyclicCoverRefinement` | theorem | The Čech cohomology of a de Rham acyclic cover does not depend on the cover: refining one such cover by another is an isomorphism on the Čech cohomology of the locally constant real functions, through which Leray's comparisons agree. |
