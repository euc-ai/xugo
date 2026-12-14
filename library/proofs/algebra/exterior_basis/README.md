# exterior_basis — the binary subset basis of a finite exterior algebra, its wedge-plus-contraction matrix and the exterior power of a matrix

The basis vector numbered a of the exterior algebra on r generators is the wedge of the generators at the binary digits of a below r. `exterior_mask` is that set of digits, `exterior_slot` its k-th element in increasing order and `exterior_below(r, a, i)` the number of a's digits below i, whose parity is the sign the wedge and the contraction carry; a vector of the exterior algebra is a function on the numbers below 2^r. `koszul_ambient_matrix(r, v)` is the matrix of wedge with v plus contraction with v in this basis, with the sign of the generators passed over. It is Hermitian and squares to the norm of v times the identity. `exterior_power(R, r, P)` is the matrix of the exterior power of an r × r matrix P over a ring, each entry the minor of P on the slots of the row's and the column's masks.

The digits behave as a set should: adding 2ⁱ to a number without the digit i inserts i, subtracting it removes i, only 0 has no digit below r, and the masks of the numbers below 2ʳ are the subsets of {0, …, r − 1}, each once. Inserting i adds one to the count of digits below j exactly when i < j, which is the sign rule: wedges with distinct generators anticommute. The k-th slot is the digit with k digits below it. The wedge with the generator i and the contraction with the dual of the generator j, `exterior_create` and `exterior_contract`, satisfy D_j L_i + L_i D_j = δ_ij I over any commutative ring, characteristic two included. Over a commutative ring the exterior power is multiplicative, the Cauchy–Binet formula, and it sends the identity to the identity and the transpose to the transpose.

Exterior powers of projection bundles and the Koszul Thom class, the Clifford product and the spin representation, and the exterior factor of the Hermite sequence model and its orthogonal frame changes are written in this basis in their own chapters.

## Members

| Member | Statement or role |
|---|---|
| `MaskDef` | Definition of `exterior_mask` |
| `ExteriorBelowDef` | Definition of `exterior_below`, the number of digits of a's mask below i |
| `SlotDef` | Definition of `exterior_slot` |
| `CliffordMatrixDef` | Definition of `koszul_ambient_matrix` |
| `PowerDef` | Definition of `exterior_power` |
| `CreateDef` | Definition of `exterior_create`, the matrix of the wedge with a generator |
| `ContractDef` | Definition of `exterior_contract`, the matrix of the contraction with a dual generator |

## The digits (masks.go)

| Member | Statement |
|---|---|
| `MaskWordBits` | The mask of a below r is the set of a's binary places below r |
| `MaskInsert` | i < r and i ∉ mask(r, a) ⇒ mask(r, a + 2ⁱ) = insert(i, mask(r, a)), and a + 2ⁱ < 2ʳ when a < 2ʳ |
| `MaskDelete` | i ∈ mask(r, a) ⇒ 2ⁱ ≤ a and mask(r, a − 2ⁱ) = delete(mask(r, a), i) |
| `MaskEmpty` | a < 2ʳ ⇒ (mask(r, a) = ∅ ⇔ a = 0) — card |
| `MaskFinite` | a mask is a finite set |
| `MaskInjective` | two numbers below 2ʳ with one mask are equal |
| `MaskSurjective` | every subset of {0, …, r − 1} is the mask of a number below 2ʳ |
| `SignToggle` | i < r and i ∉ mask(r, a) ⇒ exterior_below(r, a + 2ⁱ, j) = exterior_below(r, a, j) + [i < j] |
| `SlotSpec` | k < card(mask(r, a)) ⇒ slot(r, a, k) is a digit with exactly k digits below it — card |
| `MaskLevelCard` | the numbers below 2ʳ with l digits, the basis vectors of degree l, are binomial(r, l) in number |

## The exterior power of a matrix (exterior_power.go)

| Member | Statement |
|---|---|
| `ExteriorPowerProduct` | over a commutative ring, Λ(PQ) = Λ(P)Λ(Q), the Cauchy–Binet formula — card |
| `ExteriorPowerIdentity` | Λ(I_r) is the identity below 2ʳ — card |
| `ExteriorPowerTranspose` | Λ(Pᵀ) = Λ(P)ᵀ — card |
| `ExteriorOrthogonal` | the exterior power of an orthogonal matrix is orthogonal on the 2ⁿ masks — card |

## The wedge and the contraction (anticommutator.go)

| Member | Statement |
|---|---|
| `CreateContractIn` | the entries of the wedge and contraction matrices lie in the ring |
| `CreateRaisesDegree` | a nonzero entry of the wedge with i at (a, b) puts one digit more in a than in b |
| `createColumn` | a row vector times column b of the wedge with i picks the one row b + 2ⁱ, signed, and nothing when b has the digit i |
| `contractColumn` | a row vector times column b of the contraction with j picks the one row b − 2ʲ, signed, and nothing when j is no digit of b |
| `ExteriorAnticommutator` | for i, j < r and a, b < 2ʳ, Σ_c (D_j)_{ac}(L_i)_{cb} + (L_i)_{ac}(D_j)_{cb} is one when i = j and a = b, zero otherwise |
