# norm_index_bounds — bounds for indices of norm subgroups

The finite Galois levels of the absolute Galois group of a number field in ℂ, and the bounds for the indices of norm subgroups stated over them. A host number field is algebraic, of finite degree over the rationals of ℂ, and lies in a finite Galois extension of ℚ inside ℂ, so finitely many fields lie in one Galois host field. Restriction maps the absolute Galois group of F onto the Galois group of each finite Galois level, a larger field having a smaller absolute group, and a character of finite order trivial on the absolute group of a level factors through restriction to it — together FiniteGaloisLevels.

The open cards: NormLower, the idèle-class norm subgroup of a cyclic extension open of index at least the degree, is to be proved by comparing local norm quotients with S-units in an exact sequence; NormUpper, the quotient of order at most the degree, by the residue at one of the L-function of a ray quotient and the completely split places; MatchUniqueness, either member of a matching pair determining the other with the two of one order, by the open-kernel criterion and almost all uniformizers in the norm image; MatchBaseChange, matching kept under powers, products, quotients and base change, by Frobenius powers against norms of uniformizers; NormAnnihilator, the norm annihilator of a character of its order, by passing to the compositum of the kernel field with the new base and comparing orders through both index bounds.

## Definitions

| Member | Statement |
|---|---|
| `NfAbsoluteDef` | `nf_absolute`: field_ops(complex) → group_ops(permutation(complex)) |
| `NfCharacterDef` | `nf_character`: field_ops(complex) → (permutation(complex) → complex) → bool |
| `NfKernelFieldDef` | `nf_kernel_field`: field_ops(complex) → (permutation(complex) → complex) → field_ops(complex) |
| `NfGoodCharacterDef` | `nf_good_character`: field_ops(complex) → (permutation(complex) → complex) → set(complex) → bool |
| `NfCharacterValueDef` | `nf_character_value`: field_ops(complex) → (permutation(complex) → complex) → set(complex) → complex |
| `NfMatchDef` | `nf_match`: field_ops(complex) → (permutation(complex) → complex) → (prod(set(complex) → complex, (complex → complex) → complex) → complex) → bool |
| `NfMatchableDef` | `nf_matchable`: field_ops(complex) → (permutation(complex) → complex) → bool |
| `NfRestrictCharDef` | `nf_restrict_char`: field_ops(complex) → (permutation(complex) → complex) → (permutation(complex) → complex) |
| `NfHeckePullDef` | `nf_hecke_pull`: field_ops(complex) → field_ops(complex) → (prod(set(complex) → complex, (complex → complex) → complex) → complex) → (prod(set(complex) → complex, (complex → complex) → complex) → complex) |
| `NfCharPowerDef` | `nf_char_power`: field_ops(complex) → (permutation(complex) → complex) → num → (permutation(complex) → complex) |
| `NfAnnDef` | `nf_ann`: field_ops(complex) → (permutation(complex) → complex) → set(prod(set(complex) → complex, (complex → complex) → complex) → complex) |

## Members

| Member | Statement |
|---|---|
| `HostAlgebraic` | A host number field has the rationals of ℂ and is a subfield of ℂ of finite degree over ℚ, inside the algebraic numbers. |
| `HostGaloisClosure` | Every host number field lies in a finite Galois extension of ℚ inside ℂ. |
| `GaloisLevelHost` | A finite Galois extension of ℚ inside ℂ, read with the operations of ℂ, is a Galois host number field. |
| `CommonGaloisLevel` | A host number field and finitely many others lie in one Galois host number field. |
| `AbsoluteGroupAntitone` | A larger field has a smaller absolute Galois group. |
| `AbsoluteRestriction` | Restriction maps the absolute Galois group of F homomorphically onto the Galois group of a finite Galois extension E of F, agreeing with each element on E. |
| `CharacterThroughLevel` | A character of the absolute Galois group of F that is trivial on the absolute group of a Galois host M over F factors through restriction to M. |
| `FiniteGaloisLevels` | Absolute Galois restriction surjects onto every finite Galois level. Finitely many fields and finite characters admit a common finite normal level in the fixed host. |
| `NormLower` | For every finite cyclic extension, including the trivial extension, the idèle class norm subgroup is open and its index is at least the extension degree. — card |
| `MatchBaseChange` | Matching at almost all unramified places is preserved by powers, products, quotients and finite base change. — card |
| `MatchUniqueness` | Either member of a matching pair uniquely determines the other, and the two character images have the same order. — card |
| `NormUpper` | For a finite cyclic extension the idèle class norm quotient is finite of order at most the extension degree. — card |
| `NormAnnihilator` | The norm annihilator of χ has order ord χ. Norm pullback preserves annihilation under base change, and where the restricted character has a match, the match generates its annihilator. — card |
