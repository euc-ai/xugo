# separable_trace_norm — embeddings, traces and norms in towers

Use the image subfield to transport bases and multiplication matrices. Pull trace and determinant back along the inverse on the image and transport actions by conjugation. Embed both lower fields in the top field and apply the tower laws.

Follow the [proof route for Z19](../../../../erh_card_graph.md#z19) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `SeparableEmbeddingsDef` | `separable_embeddings`: field_ops(A) → field_ops(B) → set(A) → (A → B) → set(A → B) |
| `TraceBaseMapDef` | `trace_base_map`: field_ops(A) → field_ops(B) → (A → B) → bool |
| `RelativeTraceDef` | `relative_trace`: field_ops(A) → field_ops(B) → (A → B) → B → A |
| `RelativeNormDef` | `relative_norm`: field_ops(A) → field_ops(B) → (A → B) → B → A |

## Members

| Member | Statement |
|---|---|
| `EmbeddingFibres` | [Z16](../../../../erh_card_graph.md#z16) A specified embedding of the base field into an algebraically closed field has [E:F] extensions in characteristic zero. Restriction through an intermediate field has fibers of the corresponding relative degree. — card |
| `TraceNormEmbeddings` | [Z17](../../../../erh_card_graph.md#z17) Under a fixed base embedding, the trace of x becomes the sum and the norm the product of all extended images of x, including x = 0. — card |
| `TraceNormTower` | [Z18](../../../../erh_card_graph.md#z18) Trace and norm compose in finite towers of characteristic zero. On an intermediate element the upper trace multiplies by the relative degree and the upper norm raises to that power. — card |
| `TraceNormTransport` | [Z19](../../../../erh_card_graph.md#z19) For finite extensions represented by embeddings, degree, trace and norm transport through commuting isomorphisms. Pulled-back traces and norms compose along towers. — card |
