# compact_chern — relative connections and the compact Chern character

Over a smooth manifold `M : manifold_ops(A)`, a smooth relative triple `t : relative_triple(A)` carries connections on `t.source` and `t.target` which intertwine through `t.map` outside one compact set. The difference of their Chern character forms is therefore compactly supported. The chosen cohomology class `compact_chern_character(M, a, k)` is characterized by these geometric witnesses, and its independence is proved separately. Continuous triples and their defining relations must first be replaced by smooth data with controlled compact support.

The compact character is componentwise, landing in the actual compact de Rham quotient `compact_de_rham_module(M, 2 * k)`. It is not defined through an index or a numerical integral.

## Members

| Member | Statement or role |
|---|---|
| `smoothTripleDef` | Definition of `smooth_kc_triple` |
| `covariantMapDerivativeDef` | Definition of `relative_map_derivative` |
| `adaptedConnectionsDef` | Definition of `relative_chern_connections` |
| `CharacterDef` | Definition of `compact_chern_character` |
| `SmoothRepresentative` | Every compact-support K class has a smooth relative representative — card |
| `AdaptedConnectionsExist` | Every smooth relative triple admits connections intertwined outside a compact set — card |
| `CompactCharacterForm` | The difference of adapted Chern character forms is compactly supported and closed — card |
| `ConnectionsIndependent` | The compact Chern difference is independent of adapted connections — card |
| `RelativeRelations` | The compact Chern difference respects the actual relative generating relation — card |
| `CharacterOnTriple` | The compact character is represented by any adapted Chern difference — card |
| `CharacterCarrier` | The compact character lies in the specified compact cohomology carrier — card |
| `CharacterAdditive` | The compact character is additive — card |
