# metric_ultralimit — real ultralimits, pointed ultralimits and tangent triangles

A family of reals has a limit along an ultrafilter as a family of points of
any compact Hausdorff space does (`topology/ultrafilter`): a family in a
closed interval has one there, the interval's subspace topology being
compact and Hausdorff and the continuous inclusion carrying the limit into
the line (`RealUltralimitInInterval`). The limit is approached within every
e > 0 on a set of the ultrafilter (`UltralimitNeighborhood`), it is the only
value so approached (`RealUltralimitUnique`), and limits keep a proportion
that holds up to every e > 0 on sets of the ultrafilter
(`UltralimitProportion`). These are the distances of the pointed
ultralimits below; the tables and tangent cones of `vector/wire_geometry`
read them.

Prove the CAT(0) flat triangle lemma and apply equality at each pair of fixed radii. Treat angles zero and π as segments.

## Definitions

| Member | Statement |
|---|---|
| `BoundedSectionDef` | `bounded_section`: (num → set(num → real)) → (num → (num → real) → (num → real) → real) → (num → num → real) → (num → real) → (num → num → real) → bool |
| `PointedLimitDef` | `pointed_limit`: set(set(num)) → (num → set(num → real)) → (num → (num → real) → (num → real) → real) → (num → num → real) → (num → real) → set(num → real) → ((num → real) → (num → real) → real) → ((num → num → real) → num → real) → bool |

## Real ultralimits ([real_ultralimits.go](real_ultralimits.go))

| Member | Statement |
|---|---|
| `UltralimitNeighborhood` | A real ultralimit is approached within every e > 0 on a set of the ultrafilter. |
| `RealUltralimitInInterval` | A family of reals in a closed interval has an ultralimit in that interval. |
| `RealUltralimitUnique` | A real ultralimit is the only value approached along the ultrafilter. |
| `UltralimitProportion` | If f is t·g up to every e > 0 on sets of the ultrafilter, their ultralimits satisfy a = t·b. |

## Pointed ultralimits and tangent triangles (cards)

| Member | Statement |
|---|---|
| `PointedUltralimit` | A countably indexed family of pointed metric spaces encoded by real sequences has a pointed ultralimit on the same carrier. Rescaling preserves geodesics, CAT(0) comparison and locally bounded equicontinuous data. — card |
| `FlatTangent` | In the tangent limit at a vertex the two rays satisfy the cosine law with the limiting angle. The resulting flat triangles are isometric to their Euclidean comparison triangles. — card |
