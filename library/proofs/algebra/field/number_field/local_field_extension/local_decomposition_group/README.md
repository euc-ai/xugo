# local_decomposition_group — the decomposition group as the local Galois group

The decomposition group of a prime W above P in a finite Galois extension E of F, read as the Galois group of the completion at W over the completion at P. A global automorphism stabilizing W preserves its valuation (`StabilizerPreservesOrder`). Paired limits of an approximating sequence from the global field and its images give an automorphism of the completion at W, and the extension fixes the lifted base (`AdicStabilizerExtension`). An element of the local Galois group is linear over the lifted base, and the images of a global basis span the completion, so two that agree on E are equal (`AdicExtensionUnique`). The stabilizer has order e·f, the local degree, and the local automorphism group has at most that many elements. `DecompositionAction` identifies the two groups; inertia and Frobenius are compared through one congruence comparison in the valuation ring, read at the exponents 1 and N(P). It reads the lift, the residue field and the local degree from local_field_extension, and the spanning global basis and the units and ideals of the completion from completion_product.

## Members

| Member | Statement |
|---|---|
| `StabilizerPreservesOrder` | [Proof](decomposition_extension.go) An automorphism of E over F that maps W onto itself keeps the order at W of every nonzero element of E. |
| `AdicStabilizerExtension` | Every stabilizing global automorphism extends to an automorphism of the completion fixing the lifted base. |
| `AdicReductionDifference` | [Proof](decomposition_action.go) Two global integers are congruent modulo W exactly when their images in the completion are congruent modulo its maximal ideal. |
| `AdicHomomorphismPreservesIdeals` | A ring endomorphism of the completion at W that fixes the image of the completion at P keeps every element in exactly the adic ideals it was in. |
| `AdicGroupRingAutomorphism` | An element of the local Galois group at W acts on the completion at W by a ring automorphism fixing the lift of every point of the completion at P. |
| `AdicInertiaComparison` | A stabilizing global automorphism lies in inertia exactly when its compatible local automorphism acts trivially on the residue field. |
| `AdicFrobeniusComparison` | A stabilizing global automorphism satisfies the Frobenius congruence exactly when its compatible local automorphism raises residues to the norm of P. |
| `AdicExtensionUnique` | Two elements of the local Galois group at W that agree on the image of E are equal. |
| `DecompositionAction` | The decomposition group of a finite Galois extension identifies with the local Galois group, compatibly with the embedding of E, and carries inertia and Frobenius to their actions on the residue field. |
