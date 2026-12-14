# metric_ultralimit — pointed ultralimits and tangent triangles

Prove the CAT(0) flat triangle lemma and apply equality at each pair of fixed radii. Treat angles zero and π as segments.

Follow the [proof route for P07](../../../erh_card_graph.md#p07) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `BoundedSectionDef` | `bounded_section`: (num → set(num → real)) → (num → (num → real) → (num → real) → real) → (num → num → real) → (num → real) → (num → num → real) → bool |
| `PointedLimitDef` | `pointed_limit`: set(set(num)) → (num → set(num → real)) → (num → (num → real) → (num → real) → real) → (num → num → real) → (num → real) → set(num → real) → ((num → real) → (num → real) → real) → ((num → num → real) → num → real) → bool |

## Members

| Member | Statement |
|---|---|
| `PointedUltralimit` | [P03](../../../erh_card_graph.md#p03) A countably indexed family of pointed metric spaces encoded by real sequences has a pointed ultralimit on the same carrier. Rescaling preserves geodesics, CAT(0) comparison and locally bounded equicontinuous data. — card |
| `FlatTangent` | [P07](../../../erh_card_graph.md#p07) In the tangent limit at a vertex the two rays satisfy the cosine law with the limiting angle. The resulting flat triangles are isometric to their Euclidean comparison triangles. — card |
