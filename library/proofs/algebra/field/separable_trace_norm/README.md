# separable_trace_norm — embeddings, traces and norms in towers

The embedding count (`EmbeddingFibres`) evaluates every extension at a primitive generator. Evaluation gives a bijection with the distinct roots of its transported minimal polynomial. Applying the count over each intermediate embedding gives the corresponding fibre size.

The embedding formulas (`TraceNormEmbeddings`) are read on a basis e of L over T and an enumeration σ of the embeddings extending u. An embedding is determined by its values on the basis (`EmbeddingBasisExpansion`), and two distinct embeddings differ at an element of L (`EmbeddingsSeparated`). The evaluation matrix V, basis vectors by rows and embeddings by columns, is therefore nonsingular (`EmbeddingEvaluationNonsingular`): a vector it kills weights the embeddings to a map vanishing on L, which the independence of distinct characters forbids. With M the matrix of multiplication by x, u(M)ᵀ V = V D for the diagonal D of the values σ(j, x) (`MultiplicationIntertwinesDiagonal`). So u(M)ᵀ, which carries the trace and the norm of x, has the trace and the determinant of D (`determinant.SimilarTraceDeterminant`): the sum and the product of the values (`determinant.DiagonalTraceDeterminant`).

Restrict the embeddings to the intermediate field and group the sum or product over those fibres. The embedding formulas identify each fibre contribution with the image of the corresponding trace or norm. Injectivity of the base embedding gives the tower formulas. [Tower proof](tower.go)

`TraceNormComposite` reads the relative trace and norm in the image subfields, where the tower formulas compose them along the two embeddings. A field isomorphism preserves trace and norm (`TraceNormIsomorphism`): in an algebraic closure, pulling the embedding set of the image extension back along the isomorphism matches it one for one with the original set, so the sums and products agree. Across a commuting square of isomorphisms (`TraceNormTransport`) the relative trace and norm follow, and conjugation carries the automorphisms across. A relation between two fields that holds (1, 1), is closed under the field operations, projects onto both fields and relates zero only to zero is the graph of an isomorphism (`RelationGraphIsomorphism`), and an isomorphism of the upper fields compatible with the two embeddings of the base field preserves the relative norm and trace (`RelativeNormTraceIsomorphism`).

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
| `EmbeddingFibres` | A specified embedding of the base field into an algebraically closed field has [E:F] extensions in characteristic zero. Restriction through an intermediate field has fibers of the corresponding relative degree. |
| `EmbeddingsSeparated` | Two distinct embeddings of L extending u differ at an element of L. |
| `EmbeddingBasisExpansion` | An embedding of L extending u is determined by its values on a basis of L over T: the coordinates of y lie in T, and the image of y is the sum of u of the coordinates times the images of the basis vectors. |
| `EmbeddingEvaluationNonsingular` | The values of n distinct embeddings of L extending u at a basis of n vectors form a nonsingular matrix over the target field. |
| `MultiplicationIntertwinesDiagonal` | The evaluation matrix V intertwines the transported transpose of the matrix of multiplication by x with the diagonal of the images of x: u(M)ᵀ V = V D. |
| `TraceNormEmbeddings` | Under a fixed base embedding, the trace of x becomes the sum and the norm the product of all extended images of x, including x = 0. |
| `TraceNormTower` | Trace and norm compose in finite towers of characteristic zero. On an intermediate element the upper trace multiplies by the relative degree and the upper norm raises to that power. |
| `CharacteristicZeroAlongEmbedding` | A field that receives a ring homomorphism from a field of characteristic zero has characteristic zero. |
| `TraceNormInBase` | The trace and the norm of an element of a finite extension lie in the base field. |
| `RelativeTraceNormValues` | The relative trace and norm of an element of E lie in F, and u carries them to the trace and the norm over the image of F. |
| `TraceNormIsomorphism` | A field isomorphism j carries the trace and the norm over S to the trace and the norm over j(S). |
| `TraceNormComposite` | For finite extensions represented by embeddings, the composite is a finite extension, the degrees multiply, and relative traces and norms compose along the tower. |
| `TraceNormTransport` | Through field isomorphisms commuting with the two embeddings, the degree, the relative trace and norm, and the automorphisms carry across. |
| `RelationGraphIsomorphism` | [Proof](field_isomorphisms.go) A relation between two fields that holds (1, 1), is closed under the field operations, projects onto both fields and relates zero only to zero is the graph of a field isomorphism. |
| `RelativeNormTraceIsomorphism` | An isomorphism of the upper fields compatible with the two embeddings of the base field preserves relative norm and trace. |
