# open_site — the site of the open sets of a topological space, its points, the representative tuples of its overlaps, the sheaf of locally constant functions, and fine sheaves

A topological space gives a site: its open sets, the inclusions between them, and the open covers as covering families. Each point of the space is a point of the site, and these points detect coverings, so the general sheaf cohomology of `sheaf_cohomology`, computed by the Godement resolution over a conservative family of points, applies to every space. The overlaps of finitely many members of a cover are represented by their intersection, which makes the coverage decomposable, the hypothesis of the general Čech and Leray theorems. The chapter then states the two sheaves the de Rham theorem compares on any space: the locally constant functions with values in a module, and the fine sheaves, whose sections can be cut up by partition operators and which are acyclic.

For the exact statements, proof status and dependencies, run `xugo query family category/site/open_site`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `OpenSiteDef` | definition | `open_site(T)`: the open sets of T with the inclusions. |
| `OpenSiteCoverageDef` | definition | `open_site_coverage(T, U)`: the families of inclusions into U whose sources cover U. |
| `OpenSiteLiftsDef` | definition | `open_site_lifts(x, V)`: one lift of the point x to V when x lies in V. |
| `OpenOverlapTupleDef` | definition | `open_overlap_tuple(p, f)`: the overlap of p + 1 members, with their intersection for source. |
| `OpenSiteParts` | theorem | The open site read as its parts: its objects are T, a morphism's source and target are the ends of its triple, and f is a morphism exactly when both ends are open, the source lies in the target and f is the inclusion. |
| `LocallyConstantSheafDef` | definition | `locally_constant_sheaf(T, N, U)`: the locally constant N-valued functions on U, zero off U. |
| `OpenPartitionOperatorsDef` | definition | `open_partition_operators(R, T, F, res, U, S, e)`: operators that cut a section into pieces supported in the members of S. |
| `OpenSiteCoverage` | card | For a topology T, the open covers are a coverage on `open_site(T)`, and a presheaf of sets on the site is a sheaf exactly when it is a sheaf on T restricting along V ⊆ U by `res(«incl»(V, U))` — card |
| `OpenSiteConservativePoints` | card | The points of the space, each with one lift to every open set holding it, are a conservative family of points; two germs at x agree exactly when their sections agree on an open neighbourhood of x inside both sets — card |
| `OpenCoverOverlapComponents` | card | For a family of inclusions into one open set, the representatives `open_overlap_tuple(p, f)` are an overlap decomposition in every degree, so the coverage is decomposable; they are a fibre decomposition for every P pushed by the identity with P(V ∩ W) = P(V) ∩ P(W); and deleting an entry of a representative pulls back the representative of the other members along the inclusion of the intersections — card |
| `LocallyConstantSheaf` | card | `locally_constant_sheaf(T, N)` with «restrict» is a sheaf of modules on the open site; its sections over ∅ are the zero function, and over a nonempty connected open U the constants give N ≅ `locally_constant_sheaf(T, N, U)` — card |
| `LocallyConstantRealSheaf` | theorem | The locally constant real functions with «constantRestrict» are a sheaf of real modules on the open site of a topology: LocallyConstantSheaf at the real numbers, a module over themselves. |
| `FineSheafAcyclic` | card | A sheaf with partition operators on a covering family has no positive Čech cohomology on it; with them on every covering family of every open set, its positive Godement cohomology at the points of the space vanishes — card |
