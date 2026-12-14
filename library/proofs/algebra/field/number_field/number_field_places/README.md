# number_field_places — number fields inside the complex numbers, embeddings and prime ideals

Count embeddings by orbit and stabilizer. For g = h⁻¹ the arithmetic Frobenius congruence gives h(x)ᵖ ≡ x modulo the chosen place for integral x.

Follow the [proof route for N03](../../../../../erh_card_graph.md#n03) for prerequisites and sources.

## Definitions

| Member | Statement |
|---|---|
| `NfHostDef` | `nf_host`: field_ops(complex) → bool |
| `NfDegreeDef` | `nf_degree`: field_ops(A) → num |
| `NfIntegersDef` | `nf_integers`: field_ops(A) → ring_ops(A) |
| `NfIdealsDef` | `nf_ideals`: field_ops(A) → num → set(set(A)) |
| `NfEmbeddingsDef` | `nf_embeddings`: field_ops(A) → set(A → complex) |
| `NfGaloisDef` | `nf_galois`: field_ops(complex) → bool |
| `NfGroupDef` | `nf_group`: field_ops(complex) → group_ops(permutation(complex)) |
| `NfExtensionDef` | `nf_extension`: field_ops(complex) → field_ops(complex) → bool |
| `NfRelativeGroupDef` | `nf_relative_group`: field_ops(complex) → field_ops(complex) → group_ops(permutation(complex)) |
| `NfCyclicDef` | `nf_cyclic`: field_ops(complex) → field_ops(complex) → bool |
| `NfPrimeDef` | `nf_prime`: field_ops(complex) → set(complex) → bool |
| `NfAboveDef` | `nf_above`: field_ops(complex) → num → set(set(complex)) |
| `NfBelowDef` | `nf_below`: field_ops(complex) → set(complex) → num |
| `NfOrderDef` | `nf_order`: field_ops(complex) → set(complex) → complex → int |
| `NfEDef` | `nf_e`: field_ops(complex) → set(complex) → num |
| `NfFDef` | `nf_f`: field_ops(complex) → set(complex) → num |
| `NfWeightDef` | `nf_weight`: field_ops(complex) → set(complex) → real |
| `NfLogAbsDef` | `nf_log_abs`: field_ops(complex) → set(complex) → complex → real |
| `NfUnramifiedDef` | `nf_unramified`: field_ops(complex) → num → bool |
| `NfSplitDef` | `nf_split`: field_ops(complex) → num → bool |
| `NfFibreDef` | `nf_fibre`: field_ops(complex) → field_ops(complex) → set(complex) → set(set(complex)) |
| `NfRelEDef` | `nf_rel_e`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → num |
| `NfRelFDef` | `nf_rel_f`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → num |
| `NfStabilizerDef` | `nf_stabilizer`: field_ops(complex) → field_ops(complex) → set(complex) → set(permutation(complex)) |
| `NfInertiaDef` | `nf_inertia`: field_ops(complex) → field_ops(complex) → set(complex) → set(permutation(complex)) |
| `NfFrobeniusDef` | `nf_frobenius`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) → permutation(complex) → bool |
| `NfFrobWeightDef` | `nf_frob_weight`: field_ops(complex) → permutation(complex) → num → real |
| `NfBoxDef` | `nf_box`: field_ops(complex) → real → set(complex) |
| `NfCoordinatesDef` | `nf_coordinates`: field_ops(complex) → (num → complex) → complex → (num → int) |
| `NfLocalizedDef` | `nf_localized`: field_ops(complex) → field_ops(complex) → set(complex) → set(complex) |
| `NfConjugatesDef` | `nf_conjugates`: field_ops(complex) → permutation(complex) → set(permutation(complex)) |

## Members

| Member | Statement |
|---|---|
| `FieldHost` | [Z01](../../../../../erh_card_graph.md#z01) Any number field embeds in ℂ inside a finite normal closure. The isomorphism onto its image transports integers, embeddings, ideal norms and counts at each norm. — card |
| `Places` | [N01](../../../../../erh_card_graph.md#n01) A degree-d number field has d embeddings and Σ ef = d above each prime. Finite places have norm p^f and discrete order. An integral basis gives two-sided coordinate bounds and at most (2n+1)^d elements in the embedding box when Cr < n+1. — card |
| `IntegralLabelCode` | [N20](../../../../../erh_card_graph.md#n20) A fixed integral basis gives an injection of 𝒪_K into natural-number sequences preserving finite alphabet sizes. The same labels work in characteristic zero and after coefficient reduction. — card |
| `LocalizedIntegerModule` | [N21](../../../../../erh_card_graph.md#n21) At a nonzero finite prime v, the localized base ring is a discrete valuation ring. The localized upper integers form a free module of rank [E:F] over it. Localization preserves the residue rings at all powers. — card |
| `RelativePrimeSplitting` | [N22](../../../../../erh_card_graph.md#n22) For a finite extension, Σ_{w∣v} e(w/v)f(w/v) = [E:F]. Ramification indices and residue degrees multiply along towers and orders restrict with factor e. — card |
| `ProductFormula` | [N02](../../../../../erh_card_graph.md#n02) The weighted sum of logarithmic absolute values of a nonzero scalar is zero. Normalized local weights sum compatibly under extension. — card |
| `GaloisPrimeAction` | [N23](../../../../../erh_card_graph.md#n23) Primes above v in a finite Galois extension form one orbit. The decomposition group has order ef and maps onto the residue Galois group with inertia kernel of order e. Unramified arithmetic Frobenius is unique. — card |
| `FrobeniusWeight` | [N03](../../../../../erh_card_graph.md#n03) At an unramified prime the local weight assigned to g is the indicator of its Frobenius conjugacy class divided by the class size. — card |
