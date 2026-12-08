# pointed_presheaf — presheaves of functions on the points of a copresheaf: gluing, Čech acyclicity, and point-surjective coverages

The presheaf of functions on the sets of a covariant functor P, with values in modules N constant along P: over an object W the product of the N(x) for x in P(W), restricted along an arrow f by precomposing with P(f). Its finitely supported functions form a sub-presheaf when the fibres of P are finite.

The functions on the points of each object form a sheaf: separated, compatible on overlaps, and glued.

The contraction of the Čech complex of a presheaf of functions on the sets of a covariant functor. Prepending to each lift tuple a lift of its common image, chosen once in each fibre, reads a cochain of degree n + 1 as one of degree n; its differential telescopes back to the cocycle, so the complex is exact in positive degrees, and with finitely many components and finite fibres the contraction keeps finite support.

The coverage the points of a covariant functor to sets define: finitely many morphisms into an object cover it when every point over the object lifts along one of them.

For the exact statements, proof status and dependencies, run `xugo query family category/site/cech/pointed_presheaf`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `OverlapFibreDecompositionDef` | definition | `overlap_fibre_decomposition(C, P, a, S, p, N)`: a decomposition that a covariant functor to sets carries to the fibre product of its sets over the members. |
| `CopresheafPullbackDef` | definition | `copresheaf_pullback(C, P, a, N, f, s, x)`: a function on the set over the target of f composed with the push-forward along f. |
| `PointedPresheafCechAcyclic` | theorem | The presheaf of functions on the sets of a covariant functor, with values in modules constant along it, has no Čech cohomology in positive degrees on a family with fibre decompositions; nor has its presheaf of finitely supported functions when the decompositions are finite and the fibres finite. The contraction prepends a lift chosen in each fibre. |
| `PointPreservesOverlapDecomposition` | theorem | A point carries a decomposition of the tuples to a decomposition of the lift tuples: each lift tuple comes from exactly one component and one lift over it. |
| `CopresheafFunctionPresheaf` | theorem | The functions on the sets of a covariant functor, with values in modules constant along it, form a presheaf of modules, restricted by precomposing. |
| `PointedFunctionsSeparated` | theorem | Two functions on points that agree off the points over an object are equal once their pullbacks along a family of morphisms, onto the points over the object, are equal. |
| `PointedFunctionsGlue` | theorem | A compatible family of functions on the points over the members of a family of morphisms into an object glues to one function on the points over the object. |
| `PointSurjectiveCoverage` | theorem | For a covariant functor to sets with finite fibre decompositions of finite families, the finite families onto the points of their target form a decomposable coverage. |
