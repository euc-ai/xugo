# affine_subdivision — affine simplices given by their vertices, the cone from a point, and barycentric subdivision with its chain homotopy on their chains

An affine k-simplex in a set S of sequences is the list of its vertices,
a sequence `w : num → num → real` whose first k + 1 terms lie in S and
whose terms past k are the zero sequence. Its faces delete a vertex and
its degeneracies repeat one, so the affine simplices of S are a
simplicial set, `affine_set(S)`, with no normalization and no junk: every
simplicial identity is index arithmetic on the vertex list. The cone from
a point b puts b in front of the list. Barycentric subdivision and the
chain homotopy between it and the identity are defined on the chains of
these simplices by recursion on the degree — the subdivision of a simplex
is the cone from its barycentre on the subdivision of its boundary — and
they commute with every linear map applied to the vertices. Each
subdivision shrinks the distance between the vertices of a simplex by the
factor k/(k + 1).

The chapter reads no topology: its points are sequences of reals, with
the vector operations, convexity, the standard simplex Δᵏ and the
Euclidean norm, and a simplex is realized as the map of Δᵐ that weighs its
vertices. The singular chains of a space read it through one map of the
standard simplex, in simplicial/singular_homology, where it proves that
small simplices compute singular homology.

The chapter's table names the terms its statements share: `«lift»` the
linear extension to the chains, `«boundary»` and `«faceSum»` the boundary
and the face sum of `affine_set`, `«chains»(S, n)` the n-chains on S,
`«subdivision»(n)` and `«homotopy»(n)` the subdivision and the homotopy in
degree n, `«cone»(b)` the pushforward along putting b in front, and
`«map»` the map of vertex lists that applies L to every vertex.

## Definitions

| member | statement |
|---|---|
| `AffineSimplicesDef` | the k-simplices in S: lists of k + 1 vertices in S, zero past k |
| `AffineSetDef` | the simplicial set of affine simplices, faces deleting a vertex and degeneracies repeating one |
| `AffineBarycenterDef` | the barycentre of a k-simplex, the average of its k + 1 vertices |
| `AffineMapDef` | the realization of a vertex list, weighing the vertices by barycentric coordinates |
| `StandardVerticesDef` | the vertices of the standard k-simplex, the basis sequences padded by the zero sequence |
| `AffineSubdivisionDef` | barycentric subdivision of a simplex as a chain, by recursion on the degree |
| `AffineSubdivisionHomotopyDef` | the chain homotopy between the identity and the subdivision |
| `AffineSubdivisionSimplicesDef` | the simplices the subdivision of a simplex is made of |
| `AffineSubdivisionIterateSimplicesDef` | the simplices of the m-th iterated subdivision |

## Vertex lists

| member | statement |
|---|---|
| `AffineSetSimplicial` | the affine simplices of any set of sequences form a simplicial set |
| `AffineSubdivisionSimplicesIn` | the simplices of the subdivision of a k-simplex in a convex set are k-simplices there |
| `AffineSubdivisionSimplicesNatural` | a linear map applied to the vertices carries the simplices of the subdivision to those of the subdivision of the image |
| `IterateSimplicesIn` | the simplices of every iterated subdivision of a k-simplex in a convex set are k-simplices there |
| `IterateSimplicesNatural` | a linear map applied to the vertices carries the simplices of every iterated subdivision to those of the iterated subdivision of the image |
| `SubdivisionFaceSimplex` | a simplex of the subdivision of a face is the first face of a simplex of the subdivision |
| `IteratedFaceSimplex` | a simplex of the m-th iterate of a face is a face of a simplex of the m-th iterate |

## Realization and the barycentre

| member | statement |
|---|---|
| `AffineMapLinear` | the realization is linear in the barycentric coordinates |
| `AffineMapIn` | weights nonnegative and totalling one take the realization into every convex set holding the vertices |
| `AffineMapSimplex` | vertices in Δᵏ carry Δᵐ into Δᵏ |
| `AffineMapContinuous` | vertices up to m in ℝᵏ⁺¹ realize as a continuous map from ℝᵐ⁺¹ to ℝᵏ⁺¹ |
| `AffineMapFace` | read through a coface the realization is the realization of the face |
| `AffineMapNatural` | a linear map applied to the vertices commutes with the realization |
| `StandardVerticesRealize` | the standard vertices are a simplex of Δᵏ realizing the identity |
| `AffineMapStandardVertex` | the realization takes the j-th standard vertex, j ≤ k, to the j-th vertex |
| `AffineMapStandardVertices` | the realization of a k-simplex takes the standard vertices to its vertices |
| `CofaceStandardVertices` | the i-th coface carries the standard vertices of Δᵏ to those of Δᵏ⁺¹ with the i-th deleted |
| `AffineBarycenterIn` | the barycentre lies in every convex set holding the vertices |

## Subdivision on the chains

| member | statement |
|---|---|
| `AffineConeBoundary` | the boundary of the cone on a chain is the chain less the cone on its boundary |
| `AffineSubdivisionChains` | on a simplex in a convex set the subdivision and the homotopy are chains there, the subdivision carried by the simplices of the subdivision |
| `AffineSubdivisionHomotopy` | the homotopy is a chain homotopy between the identity and the subdivision |
| `AffineSubdivisionChainMap` | the subdivision commutes with the boundary |
| `AffineSubdivisionNatural` | the subdivision and the homotopy commute with a linear map applied to the vertices |

## Diameter

| member | statement |
|---|---|
| `BarycenterVertexDistance` | a vertex lies within k/(k + 1) of the diameter from the barycentre |
| `SubdivisionVertexIn` | the vertices of a simplex of the subdivision lie in every convex set holding the vertices subdivided |
| `SubdivisionRealizationIn` | the realization of a simplex of the subdivision of v lies in the realization of v |
| `SubdivisionVertexDistance` | one subdivision shrinks the diameter by the factor k/(k + 1) |
| `IteratedSubdivisionDistance` | m subdivisions shrink it by (k/(k + 1))ᵐ |
| `IteratedSubdivisionSmall` | on Δᵏ the realization of a simplex of the m-th subdivision lies within 2·(k/(k + 1))ᵐ of its first vertex |
| `IteratedSubdivisionFine` | for every δ > 0 some iterate realizes each simplex within δ of its first vertex |

Framework mechanics (family manifest, shared CNF cache, replay) are
family.go's header and the constitution's.
