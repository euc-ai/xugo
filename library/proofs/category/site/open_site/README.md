# open_site — the site of the open sets of a topological space, its points, the representative tuples of its overlaps, the sheaf of locally constant functions, and fine sheaves

A topological space gives a site: its open sets, the inclusions between them, and the open covers as covering families. Each point of the space is a point of the site, and these points detect coverings, so the general sheaf cohomology of `sheaf_cohomology`, computed by the Godement resolution over a conservative family of points, applies to every space. The overlaps of finitely many members of a cover are represented by their intersection, which makes the coverage decomposable, the hypothesis of the general Čech and Leray theorems. The chapter then states the two sheaves the de Rham theorem compares on any space: the locally constant functions with values in a module, and the fine sheaves, whose sections can be cut up by partition operators and which are acyclic.

The comparison with topological sheaves transports locality along inclusions.
For gluing, two sections agree on the intersection of their source opens
exactly when they agree after every pair of test inclusions through that intersection.

The point and germ arguments use the same description of lifts over open neighborhoods.

The overlap proof constructs representatives from finite intersections, uses them
to factor arbitrary tuples, and reads compatible fibre lifts on those intersections.
Deleting a coordinate uses the corresponding selection of the member list.

The fine sheaf proof glues weighted sums on each overlap from opens with finite support. Prepending one covering member gives a degree-lowering map, whose coface identities give positive Čech exactness and hence Godement acyclicity.

The locally constant sheaf proof first glues functions pointwise, then uses locality to restrict the sheaf to locally constant sections. Its separate connected-open argument identifies those sections by evaluation at a point.

For the exact statements, proof status and dependencies, run `xugo query family category/site/open_site`.

## Members

| Member | Status | Statement and purpose |
|---|---|---|
| `OpenSiteDef` | definition | `open_site(T)`: the open sets of T with the inclusions. |
| `OpenSiteCoverageDef` | definition | `open_site_coverage(T, U)`: the families of inclusions into U whose sources cover U. |
| `OpenInclusionsDef` | definition | `open_inclusions(U, 𝒮)`: the inclusions into U of the members of 𝒮. |
| `OpenSiteLiftsDef` | definition | `open_site_lifts(x, V)`: one lift of the point x to V when x lies in V. |
| `OpenOverlapTupleDef` | definition | `open_overlap_tuple(p, f)`: the overlap of p + 1 members, with their intersection for source. |
| `OpenSiteParts` | theorem | The open site read as its parts: its objects are T, a morphism's source and target are the ends of its triple, and f is a morphism exactly when both ends are open, the source lies in the target and f is the inclusion. |
| `LocallyConstantSheafDef` | definition | `locally_constant_sheaf(T, N, U)`: the locally constant N-valued functions on U, zero off U. |
| `OpenPartitionOperatorsDef` | definition | `open_partition_operators(R, T, F, res, U, S, e)`: operators that cut a section into pieces supported in the members of S. |
| `OpenTopologyCoverage` | theorem | A family of open sets closed under binary intersection has a coverage by open covers. |
| `OpenSiteSheaf` | theorem | A sheaf on the open site of a topology is a sheaf on that topology with restriction along inclusions, and conversely. |
| `OpenSiteCoverage` | theorem | For a topology T, the open covers are a coverage on `open_site(T)`, and a presheaf of sets on the site is a sheaf exactly when it is a sheaf on T restricting along V ⊆ U by `res(«incl»(V, U))` |
| `OpenSiteConservativePoints` | theorem | The topological points, with one lift to each open neighborhood, detect covers of the open site. Two sections have the same germ exactly when they agree on a common open neighborhood. |
| `OpenCoverOverlapComponents` | theorem | The intersection of the sources of `p + 1` inclusions into one open gives the representative in degree `p`. These representatives decompose the coverage and the fibres of any identity-pushed P that preserves binary intersections of opens. Deletion pulls back the representative of the remaining inclusions, with indices past the end deleting the last inclusion. |
| `LocallyConstantSheaf` | theorem | Locally constant N-valued functions, padded by zero off their open, form a sheaf of modules. The empty-open carrier consists of the zero function, and the constant-section map is an isomorphism over every nonempty connected open. |
| `LocallyConstantRealSheaf` | theorem | The locally constant real functions with «constantRestrict» are a sheaf of real modules on the open site of a topology: LocallyConstantSheaf at the real numbers, a module over themselves. |
| `OpenCoverInclusions` | theorem | The inclusions of the members of an open cover of an open set U are a covering family of U: `open_inclusions(U, 𝒮) ∈ open_site_coverage(T, U)`. |
| `InclusionsCovering` | theorem | If every point of an open W has an open neighbourhood inside W with a property P, W has a covering family in the open site whose sources all have P: the inclusions of the open sets inside W with P (OpenCoverInclusions). |
| `OpenSiteResolutionComparison` | theorem | For a resolution of the locally constant real functions on the open site of a topology whose terms have no sheaf cohomology in positive degrees over an open U, the comparison is an isomorphism over U onto the sheaf cohomology and commutes with restriction to an open V ⊆ U. |
| `OpenLocallyFiniteSectionSum` | theorem | A locally finite family of sections compatible with restriction has a unique sum. On an open where the summands outside a fixed finite index set vanish on every subopen, its restriction is the sum over that set. |
| `FineSheafAcyclic` | theorem | Partition operators on a cover contract its Čech cochains in positive degrees. If the operators exist for every cover of every open, the sheaf has no positive Godement cohomology over those opens. |
| `OpenSitePresheaf` | theorem | A presheaf of sets on the open site of a topology is a presheaf on the topology, restricting from U to V along the inclusion «incl»(V, U) |
