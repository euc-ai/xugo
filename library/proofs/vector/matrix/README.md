# matrix — a linear map written down, and read back

A matrix is a sequence of ROW VECTORS. The carrier `num → num → A` is
`num → (num → A)` read that way, so `P(i)` is the i-th row and `P(i, j)`
the entry at row i, column j — and the two operations that CONTRACT are
`vector/dot`'s form `⟪·, ·⟫_k` applied to rows and columns. The chapter
mints no fold: `matrix_act⟨m⟩(P, x)` is the form of each row against x,
and `matrix_mul(k, P, Q)` the form of a row of P against a column of Q.
What makes a column available as a vector is `transpose`, whose partial
application `transpose(Q, j)` IS the j-th column and which contracts
nothing; `matrix_of` contracts nothing either. These are the operations
of a matrix over a ring on its whole type; the square matrices over a
ring on a set, in the last part of the chapter, fold their sums with the
module chapter's finite sum instead.

Reading the carrier as rows is what lets the dimension live where it
lives for vectors: in a predicate, not a type. `matrix⟨n, m⟩(P)` is
`vec⟨n⟩(u)` said twice, once per index — the rows run out at n, and each
row is an m-vector — so an n×m matrix is padded with the ring's own zero
on both sides, and the product and the action need no truncation step
and no membership hypothesis in any identity that does not read the
active range.

## The one design decision

`matrix_of(m, f)` — the matrix of a map on m-vectors — is the only
operation on matrices over the whole type that carries a guard, and it
guards ONE index:

```
matrix_of(m, f, i, j) = COND(j < m, f(basis_vector(j), i), zero)
```

The COLUMN index is cut at m because column j is the image of the j-th
basis vector, and past m there is no basis vector in the domain to take
the image of: an arbitrary `f` would be consulted at a junk argument.
That is the rule `vector/dot` already follows for the adjoint. The ROW
index is NOT cut, because nothing is enumerated over it — it reads a
coordinate of f's own output, and that output is a sequence which
already pads itself.

Guarding one index rather than two is what makes the construction both
a matrix of declared shape and FAITHFUL to the map it is built from.
`MatrixWorks` — the matrix acts as the map — is then true as stated,
with no hypothesis about where f lands; guard the row index too and it
becomes true only of the map's truncation, which is a different theorem
wearing this one's name. The price is paid once, in `MatrixOfMatrix`,
whose hypothesis says where f's values live; and that hypothesis is the
pointwise remnant of the type `real^M -> real^N`, which is where a
type-indexed presentation keeps the same fact.

## The definitional layer

Every operation is defined POINTWISE, at the index, the way the module
chapter defines its own — so a shorter spelling is the same equation
with trailing arguments left off: `matrix_act⟨m⟩(P)` is the map on
vectors that `vec_linear` asks about, `transpose(Q, j)` the j-th column.

| member | constant | reading |
|---|---|---|
| `TransposeDef` | `transpose(P, i, j)` | `P(j, i)` — the reflection that turns a column into a row. No component, no dimension: exchanging two indices is not an algebraic act |
| `MatrixActDef` | `matrix_act⟨k⟩(P, x, i)` | `⟪P(i), x⟫_k` — coordinate i of the action is the i-th row paired with x, contracted over k |
| `MatrixMulDef` | `matrix_mul(k, P, Q, i, j)` | `⟪P(i), transpose(Q, j)⟫_k` — the i-th row of P against the j-th column of Q |
| `MatrixOfDef` | `matrix_of(m, f, i, j)` | column j is the image of the j-th basis vector, cut at m (above) |
| `MatrixDef` | `matrix⟨n, m⟩(P)` | the rows run out at n and each row is an m-vector — `vec` read at both indices |

## The action

What a matrix does to a vector. Each of these is a law of the form read
one coordinate at a time, and none of them inducts.

| member | statement |
|---|---|
| `MatrixActVec` | `matrix⟨n, m⟩(P) ⇒ vec⟨n⟩(matrix_act⟨m⟩(P, x))` — nothing is asked of the vector. The row range is what bounds the value, and a row that has run out is the zero VECTOR, so the coordinate is the form against it |
| `MatrixActLinear` | `vec_linear(matrix_act⟨k⟩(P))` — a coordinate is the form at a FIXED first argument, so linearity of the action is the form's additivity and homogeneity in its SECOND. Nothing about the rows is spent, and no dimension appears |
| `MatrixMulMatrix` | `matrix⟨n, k⟩(P) ⇒ matrix⟨k, m⟩(Q) ⇒ matrix⟨n, m⟩(matrix_mul(k, P, Q))` — the two conditions vanish on OPPOSITE sides of the form: past n the left factor has no row, past m the right factor's column is the zero vector — which is where the rows of its transpose, an m×k matrix, run out |
| `MatrixActAssoc` | `matrix_act⟨k⟩(P, matrix_act⟨n⟩(Q, x)) = matrix_act⟨n⟩(matrix_mul(k, P, Q), x)` — acting twice is acting once, by the product; unconditional, and the two bounds stay independent. The interchange of the two sums is never performed in the open: it sits inside `dot.IterateLeft`, which is the fold mechanism's homomorphism law |
| `MatrixMulAssociative` | `matrix_mul(k, P, matrix_mul(n, Q, T)) = matrix_mul(n, matrix_mul(k, P, Q), T)` — the product of matrices is associative across two inner dimensions, unconditional, k and n independent: column j of Q·T is Q acting on column j of T, so each entry is `MatrixActAssoc` read at a column |
| `MatrixActIdentity` | `vec⟨n⟩(u) ⇒ matrix_act⟨n⟩(matrix_identity(R, n), u) = u` — the identity matrix fixes every vector of its dimension: below n its i-th row is the basis vector there, which reads u's i-th coordinate, and past n both sides are zero |

## The matrix of a map

The chapter's subject: a linear map written down, and read back.

| member | statement |
|---|---|
| `MatrixOfColumn` | `transpose(matrix_of(zero, one, m, f), j) = COND(j < m, f(basis_vector(zero, one, j)), vec_zero(zero))` — what a COLUMN of a map's matrix IS: below m the image of the j-th basis vector, past m the zero vector. The chapter's central sentence, and the one two other members were each proving inline before it was promoted. Asks for no ring |
| `MatrixOfMatrix` | `(∀u. vec⟨m⟩(zero, u) ⇒ vec⟨n⟩(zero, f(u))) ⇒ matrix⟨n, m⟩(zero, matrix_of(zero, one, m, f))` — the column condition is free, the row condition is what the hypothesis buys. Stated for ANY two values rather than under the ring, and spelling them: `zero` and `one` enter only as what the definitions write and read, and the explicit components are the visible sign that no ring law is spent |
| `MatrixOfAct` | `(∀i. vec⟨m⟩(P(i))) ⇒ matrix_of(m, matrix_act⟨m⟩(P)) = P` — the round trip. It asks only how WIDE the rows are, never where they stop: `matrix_of` cannot see past column m, so that is the only thing it can be blind to, and without the hypothesis the statement is false |
| `MatrixWorks` | `vec_linear(f) ⇒ vec⟨m⟩(x) ⇒ matrix_act⟨m⟩(matrix_of(m, f), x) = f(x)` — the matrix ACTS as the map. `vec⟨m⟩(x)` is spent exactly once, in the basis expansion; everything else is linearity crossing the fold |
| `MatrixCompose` | `vec_linear(g) ⇒ (∀u. vec⟨m⟩(u) ⇒ vec⟨n⟩(f(u))) ⇒ matrix_of(m, g ∘ f) = matrix_mul(n, matrix_of(n, g), matrix_of(m, f))` — the matrix of a composite is the product of the matrices. Entrywise, and short: below m it is `MatrixWorks` at the vector `f(basis_vector(j))`, above m both sides are the padding value. Note what is NOT assumed: `f` need not be linear. It is read only at basis vectors, on both sides, and only where its values land matters — a proof that goes through matrix equality on the composite needs its linearity, and this one does not |
| `SurjectiveMatrixRightInverse` | `matrix⟨m, n⟩(P) ∧ (∀y. vec⟨m⟩(y) ⇒ ∃x. vec⟨n⟩(x) ∧ matrix_act⟨n⟩(P, x) = y) ⇒ ∃Q. matrix⟨n, m⟩(Q) ∧ matrix_mul(n, P, Q) = matrix_identity(R, m)` — a matrix whose action is onto has a right inverse: the matrix of a choice of preimages of the basis vectors, which P's action carries back to the basis vectors |

## The transpose

The reflection on its own, under the product, and as the bridge back to
the form it was built from.

| member | statement |
|---|---|
| `TransposeTranspose` | `transpose(transpose(P)) = P` — the second reflection puts every entry back. No structure carries it |
| `TransposeMatrix` | `matrix⟨n, m⟩(zero, P) ⇒ matrix⟨m, n⟩(zero, transpose(P))` — an n×m matrix transposed is an m×n one. `matrix` is two conditions, one per index, and the reflection EXCHANGES them: the transpose's rows run out at m because P's rows are m-vectors, and each of its rows is an n-vector because P's rows run out at n. Each half spends exactly one of the hypothesis's conditions, crosswise. Asks for no ring, and spells its component to say so |
| `TransposeMatrixMul` | `transpose(matrix_mul(k, P, Q)) = matrix_mul(k, transpose(Q), transpose(P))` — the transpose reverses a product. No commutativity of the ring is spent here either: both sides are the same form at the same pair of vectors, read in the two orders, which is `dot.Sym` |
| `AdjointIsTranspose` | `adjoint(m, n, f, y) = matrix_act⟨n⟩(transpose(matrix_of(m, f)), y)` — the adjoint `vector/dot` BUILDS out of its form is the transposed matrix acting, with nothing asked of f. The two dimensions mean on the right what they mean on the left: m bounds the coordinates the value has, n is the dimension the form is read at. The reflection carries the adjoint's coordinate index into the column index, which is the index `matrix_of` cuts at m — so one condition settles both sides, and the adjoint and the transpose are one idea |

## Where this chapter sits

Above `vector/dot`, whose form every operation of the sections above is
built from, and over an arbitrary commutative ring like `vec_space` and
`dot` — so a carrier applies these laws by citing its own ring instance,
and ℝ is one instance among ℂ, ℤ and ℚ. `MatrixOfColumn`,
`MatrixOfMatrix` and `TransposeMatrix` ask for no ring at all and spell
their components to say so; `TransposeTranspose` has none to spell.

## Matrices over a ring on a set

The laws above read a matrix over a commutative ring on its whole type.
A chapter that works over a ring on a set — the determinant, the
characteristic polynomial, integer matrices modulo an integer — reads
square matrices through the ring's record R instead: `matrix_over(R, n, P)`
is an n×n matrix, `matrix⟨n, n⟩`, whose entries in the n × n block lie in
`R.carrier`, and over a commutative ring that is exactly an array whose
entries all lie in the carrier and vanish outside the block
(`MatrixOverEntries`). The identity, the replacement of one column by a
vector, the product, whose row-column sums start at the ring's zero, the
entrywise difference `matrix_sub` and the trace `matrix_trace`, the sum
of the diagonal entries below n, are the carrier's operations on them.
Where the carrier is the whole type the product is the one read off the
form (`MatrixProductAgrees`).

The square matrices over R carry the algebra of a ring, stated law by
law. The identity is a unit for the product on either side, and the
product is associative. The zero matrix annihilates either factor, and
the product distributes over a linear combination P + c·Q in either
factor, the combination being a matrix over R again
(`MatrixProductDistributes`); a product with a weighted finite sum of
matrices is the weighted sum of the products (`MatrixProductWeightedSum`).
The trace of a product does not depend on the order of its two factors
(`MatrixTraceProductCommute`): both traces are the double sum of the
products P(i, j)·Q(j, i), summed in the two orders.
The powers `matrix_pow(R, n, P, m)` are those of the product's monoid,
the identity at m = 0, and they add and multiply their exponents.
Congruence modulo a member c of the ring, entry by entry, is respected by
the product in both factors and so by powers: P ≡ P′ and Q ≡ Q′ give
P·Q ≡ P′·Q′ (`MatrixProductCongruent`), and P ≡ Q gives Pᵐ ≡ Qᵐ
(`MatrixPowerCongruent`).

The column map of P sends a coordinate vector u to the vector whose
entry at r is the sum over k < n of P(r, k)·u(k): a linear map of the
free module on the points below n to itself (`MatrixColumnMapLinear`)
that sends the indicator of j to column j (`MatrixColumnMapOnDelta`). A
vector killed by every row of an array is killed by every combination of
the rows (`RowCombinationKills`), over any ring and any finite index set. An
alternating matrix is square and zero-padded, has its active entries in
the ring, and satisfies P(j, i) = −P(i, j) with zero diagonal; the
diagonal condition is explicit so the definition works in characteristic
two as well.

The statements share the chapter's table of abbreviations: «column map»,
the column map of P; «linear combination»(c, P, Q), the matrix P + c·Q;
«scalar multiple»(c, P), the matrix c·P; and «zero matrix». The table is
exported, and [determinant](../determinant/README.md) states its laws
under it, spelling the same names.

| member | statement |
|---|---|
| `MatrixOverDef` | `matrix_over`: ring_ops(A) → num → (num → num → A) → bool |
| `MatrixIdentityDef` | `matrix_identity`: ring_ops(A) → num → num → num → A |
| `ColumnReplaceDef` | `matrix_replace_column`: ring_ops(A) → num → (num → num → A) → num → (num → A) → num → num → A |
| `MatrixProductDef` | `matrix_product`: ring_ops(A) → num → (num → num → A) → (num → num → A) → num → num → A |
| `MatrixSubDef` | `matrix_sub`: ring_ops(A) → (num → num → A) → (num → num → A) → num → num → A |
| `MatrixTraceDef` | `matrix_trace`: ring_ops(A) → num → (num → num → A) → A |
| `MatrixPowDef` | `matrix_pow`: ring_ops(A) → num → (num → num → A) → num → num → num → A |
| `AlternatingMatrixDef` | `matrix_alternating`: ring_ops(A) → num → (num → num → A) → bool |
| `OrthogonalMatrixDef` | `orthogonal_matrix`: ring_ops(A) → num → (num → num → A) → bool — matrix over R satisfying `OᵀO = I` via `matrix_product` |

### The carrier and its operations

| member | statement |
|---|---|
| `MatrixOverEntries` | over a commutative ring, a matrix over R is an array whose entries all lie in `R.carrier` and vanish outside the n × n block |
| `MatrixIdentityOver` | the identity matrix is a matrix over R |
| `MatrixIdentityColumn` | column m of the identity matrix, for m below n, is the indicator `delta_at(m)` |
| `IndexMapMatrixOver` | for a map f fixing every point from n on, the matrix whose column s is the basis vector at f(s) is a matrix over R |
| `ReplaceColumnMatrixOver` | replacing a column of a matrix over R by a vector of the free module on the points below n leaves a matrix over R |
| `MatrixProductOver` | a product of two matrices over R is a matrix over R |
| `MatrixProductAgrees` | on a commutative ring whose carrier is the whole type, the carrier-ring product is the form-based product: `c.carrier = 𝕌 ⇒ matrix_product(c, n, P, Q) = matrix_mul(n, P, Q)` |

### The algebra of the product

| member | statement |
|---|---|
| `MatrixProductLeftIdentity` | the identity is a unit on the left: `matrix_product(R, n, matrix_identity(R, n), P) = P` for P over R |
| `MatrixProductRightIdentity` | and on the right: `matrix_product(R, n, P, matrix_identity(R, n)) = P` for P over R |
| `MatrixProductAssociative` | the product of matrices over R is associative |
| `MatrixProductZero` | the zero matrix is a matrix over R, and it annihilates either factor of a product with a matrix over R |
| `MatrixProductDistributes` | for c in R and P, Q, Z over R, the combination P + c·Q is a matrix over R, and the product with Z on either side distributes over it |
| `MatrixProductWeightedSum` | the product of P with a weighted finite sum of matrices, the weights and every entry in R, is the weighted sum of the products, entry by entry |
| `MatrixTraceProductCommute` | over a commutative ring, the trace of a product of two matrices over R does not depend on the order of the factors |

### Powers

| member | statement |
|---|---|
| `MatrixPowerEquations` | the zeroth power is the identity, `matrix_pow(R, n, P, 0) = matrix_identity(R, n)`, and each further power multiplies by P on the left |
| `MatrixPowerOver` | every power of a matrix over R is a matrix over R |
| `MatrixPowerAdd` | the (r + m)-th power is the product of the r-th and the m-th powers |
| `MatrixPowerMultiply` | the m-th power of the r-th power is the (r·m)-th power |

### Congruence modulo a member of the ring

| member | statement |
|---|---|
| `MatrixProductCongruent` | for c in R and matrices with every entry in R, P ≡ P′ and Q ≡ Q′ modulo c entry by entry give P·Q ≡ P′·Q′ modulo c at every entry |
| `MatrixPowerCongruent` | for c in R and matrices P, Q over R, P ≡ Q modulo c entry by entry gives Pᵐ ≡ Qᵐ modulo c at every entry |

### The column map

| member | statement |
|---|---|
| `CoordinateVectorMember` | a vector lies in the free module on the points below n exactly when its entries lie in the carrier and vanish from n onward |
| `MatrixColumnMapLinear` | the column map of a matrix over R is a linear map of that free module to itself: it keeps the module and preserves its sums and scalar multiples |
| `MatrixColumnMapOnDelta` | the column map sends the indicator of an index j below n to column j of the matrix |
| `RowCombinationKills` | over a ring and a finite index set, if every row of an array kills a vector, so does every combination of its rows |

### Integer matrices on a finite set

A matrix indexed by a finite set S, with integer entries and the product
summed over S (`set_indexed_inverse.go`), is unitriangular for a weight f
when it is 1 on the diagonal and its other nonzero entries reach only
towards indices of smaller weight. Such a matrix has an integer left
inverse, built by induction on the size of S: the row at a lightest
index is the unit row, and an inverse on the rest extends by correcting
each row at that index. A product LU of two matrices with integer left
inverses V and W has one, WV.

| Member | Statement |
|---|---|
| `UnitriangularInverse` | A unitriangular integer matrix on a finite set has an integer left inverse |
| `ProductLeftInverse` | On a finite set, a product of two integer matrices that have integer left inverses has one |
