# vec_form — smooth differential forms on Euclidean open sets

A form reads a point x and a matrix P whose columns are its vector
arguments. All dimensions and degrees share the host type
`(num → real) → (num → num → real) → real`, which the chapters write
`vec_form`, the chapter's type alias for it. The predicate
`vec_form_on⟨n⟩(U, k, ω)` fixes the ambient dimension n, open domain U
and degree k. It requires zero values off U, ignores matrix entries
outside the n×k block, and gives literal function equality for form laws.
Normalization does not assert smoothness across the boundary of U.

`FormLocal` tests this predicate on neighbourhoods of each point.
Each local test normalizes to that neighbourhood, and its conclusion
normalizes to U. The original function may have arbitrary values off U;
local smoothness imposes no condition there. This criterion lets
compatible chart data construct forms on whole coordinate images.

The definition uses the increasing-coordinate expansion

$$
\omega(x, P) = \sum_a \omega(x, E_a) \det(P[a, :]) \quad (x \in U).
$$

Here a lists k distinct increasing indices below n and has zero tail,
so the indexing set is finite. E_a has coordinate vector $e_{a(j)}$ in
column j, and P[a, :] is the k×k minor with those rows. The coefficient
functions x ↦ ω(x, E_a) are smooth on U. The determinant expansion
encodes alternation and multilinearity while retaining an evaluation
on arbitrary, possibly unpadded, matrix arguments. In degree zero
there is one empty frame and its minor determinant is one: forms are
smooth functions on U, normalized to zero outside it. For k > n the
indexing set is empty, so the only form is zero. In top degree the
coefficient at the identity matrix multiplies det(P).

`vec_form_module⟨n⟩(U, k)` restricts an iterated real function module
to this carrier. Addition and scalar multiplication are pointwise and
are the same operations in every degree. The wedge product is the
signed shuffle sum, counting each split into two ordered blocks once.
Its unit is one on U and zero outside U; associativity and the sign
$(-1)^{pq}$ give the graded algebra laws, stated as cards.

`vec_exterior_derivative⟨n⟩(U, k, ω)` has degree k+1. Its formula
differentiates the coefficient obtained by fixing all input columns
except one, takes the directional derivative along that column, and
sums with the sign of the omitted position. Mixed partial symmetry
gives d² = 0 and the product rule gives the graded Leibniz law. The
input degree is explicit, with no subtraction at degree zero.

`vec_form_pullback⟨n, m⟩(U, k, f, ω)` evaluates ω at f(x) on the
columns obtained by applying the m×n Jacobian of f. Pulling back gives
a form, and is linear, when f is smooth on an open source and maps it
into the form's open domain; the composition and exterior-derivative
laws ask the same of each map, and nothing of where the outer map
sends its source. Pullback commutes with the wedge product as soon as
f maps U into V, and the identity pulls every form back to itself.

Matrices of forms carry connection and curvature identities. The ring of even
forms connects the algebraic Pfaffian to smooth two-form matrices, with
pullback, frame-change and closedness laws for curvature Pfaffians.

The homotopy operator on these forms, integration along the time
coordinate with dK + Kd = j₁* − j₀*, is the chapter
[form_homotopy](../form_homotopy/README.md). The angular transgression
of the curvature Pfaffian and the normalized angular volume form, with
smooth radial cutoffs, are the chapter [angular_form](../angular_form/README.md).

The chapter's table, read by the chapters under it, names among others the
edge frame of the reduced m-simplex, «edge frame»(m), its columns
e₁ − e₀, …, e_m − e₀, and the frame X with c times column s added to each
column before m, «shear»(X, c, s, m).

## Members

| Member | Statement |
|---|---|
| `FormIndicesDef` | `vec_form_indices(n, k)`: increasing coordinate lists with zero tail |
| `formBasisDef` | `vec_form_basis⟨n, k⟩(a)`: the coordinate frame indexed by a |
| `FormOnDef` | `vec_form_on⟨n⟩(U, k, ω)`: a normalized smooth k-form on U |
| `FormModuleDef` | `vec_form_module⟨n⟩(U, k)`: the form carrier with pointwise real module operations |
| `WedgeDef` | `vec_form_wedge⟨n⟩(U, p, q, α, β)`: the signed shuffle product |
| `ExteriorDerivativeDef` | `vec_exterior_derivative⟨n⟩(U, k, ω)`: the degree-raising alternating derivative |
| `PullbackDef` | `vec_form_pullback⟨n, m⟩(U, k, f, ω)`: Jacobian pullback, normalized on U |
| `FormLocal` | A function that is a normalized form near each point of an open U is a form on U once normalized to zero off U |
| `FormModuleOperations` | The module of k-forms on U has the k-forms for vectors and pointwise zero, addition, negation and scaling |
| `FormCombination` | A linear combination c·α + β of two k-forms on U is a k-form on U |
| `FormModule` | On an open U the k-forms are a module over ℝ under the pointwise operations |
| `FormZeroDegree` | Zero-forms are matrix-independent smooth scalar coefficients, normalized off U |
| `FormExpansion` | At a point of its domain a form is the real sum of its coordinate coefficients times the minors' determinants |
| `FormValueSmooth` | At any fixed frame a form's value is smooth in the point on its open domain |
| `FormAlongSmoothMap` | A form read along a smooth map, on a frame whose entries are smooth, is smooth on the source |
| `FormPartialDerivative` | A form along a smooth map on a moving frame differentiates by the product rule: the frame held still, plus one column differentiated at a time |
| `FormAlternating` | At each point a form reads only the n×k block, is linear in each column and vanishes on two equal columns |
| `FormFromAlternating` | Zero off an open U, alternating multilinear on U, with smooth coordinate coefficients, is a k-form |
| `AdjacentSwap` | A function of a frame linear in each column and zero on two equal adjacent columns changes sign when two adjacent columns are exchanged |
| `FormDeleteEqualColumns` | Deleting either of two equal columns a < b gives the same value up to the sign $(-1)^{b-1-a}$ |
| `FormColumnShear` | Adding c times column s to each column before m ≤ s, s < k, leaves a k-form's value |
| `EdgeFrameExpansion` | A k-form on ℝ^(k+1) at the edge frame e₁ − e₀, …, e_k − e₀ is the alternating sum of its values at the coordinate frames with one axis left out |
| `FormColumnSum` | A function of a frame linear in each column is linear in each column over finite sums |
| `SortingVanishing` | A function of index sequences that changes sign under adjacent exchanges and vanishes at adjacent repeats and at increasing sequences below n vanishes at every sequence below n |
| `CoordinateFrameSpanning` | A function of a frame that reads only the n×k block and is linear in each column, zero at every coordinate frame, is zero |
| `AlternatingVanishing` | A block-reading, column-linear, adjacent-alternating function of a frame that vanishes at the increasing coordinate frames vanishes everywhere |
| `FormIndicesFinite` | There are finitely many increasing lists of k indices below n |
| `MinorBasisDelta` | The minor of an increasing coordinate frame at increasing rows has determinant 1 at its own indices and 0 otherwise |
| `MinorDeterminantAlternating` | At rows below n, the determinant of a frame's k×k minor reads only the block, is linear in each column and vanishes when two of the first k columns agree on the rows below n |
| `MinorCombinationAlternating` | A combination of the minor determinants at the increasing index lists, with any weights, reads only the block, is linear in each column and vanishes when two of the first k columns agree on the rows below n |
| `AlternatingExpansion` | A block-reading, column-linear, adjacent-alternating function of a frame is the sum over increasing index lists of its values at the coordinate frames times the minors' determinants |
| `FormAboveDimension` | A form of degree greater than the ambient dimension is zero |
| `TopDegreeDeterminant` | A top-degree form is its identity-frame coefficient times the determinant — card |
| `FormRestrict` | A form on U, normalized to zero off an open V ⊆ U, is a form on V |
| `WedgeForm` | Wedge takes degrees p and q to degree p+q |
| `WedgeRestrict` | For V ⊆ U, normalizing a wedge over U to V is the wedge over V of the factors normalized to V |
| `WedgeZeroFormLeft` | At a point of U, the wedge of any α taken in degree 0 with a k-form β is α's value at the empty frame times β: the identity is the only (0, k)-shuffle |
| `ShuffleAdjacentTransposition` | Exchanging two adjacent values that a shuffle holds in different blocks gives a shuffle |
| `WedgeBilinear` | Wedge is a bilinear map of the degree modules — card |
| `WedgeAssociative` | Wedge is associative — card |
| `WedgeGradedCommutative` | Interchanging degrees p and q contributes $(-1)^{pq}$ — card |
| `WedgeUnit` | The normalized constant one is a zero-form and a two-sided wedge unit — card |
| `ExteriorDerivativeForm` | d raises a k-form to a (k + 1)-form |
| `ExteriorDerivativeLinear` | On an open U, d is a real-linear map from the k-forms to the (k + 1)-forms |
| `AlternatingDoubleSum` | Σ_{j≤N} Σ_{i<N} (−1)^{j+i} A(j, i) = 0 when A(b, a) = A(a, b − 1) for a < b ≤ N |
| `ColumnDeletionsCommute` | Deleting column j and then i < j leaves the frame that deleting i and then j − 1 leaves |
| `ExteriorDerivativePartial` | At a point of U, a coordinate partial of dω at a fixed frame is the alternating sum of the frame's entries times mixed second partials of ω |
| `ExteriorDerivativeSquareZero` | d² = 0 as equality of normalized forms |
| `ExteriorDerivativeLeibniz` | d(α∧β) = dα∧β + (-1)^p α∧dβ — card |
| `ExteriorDerivativeRestrict` | On an open V ⊆ U, differentiating ω normalized to V is differentiating ω over U and normalizing to V |
| `PullbackForm` | Smooth pullback preserves the degree carrier |
| `PullbackLinear` | Pullback along a smooth map of U into V is a homomorphism of the modules of k-forms |
| `PullbackIdentity` | Identity pullback fixes each form |
| `PullbackCompose` | f* g* = (g ∘ f)* |
| `PullbackWedge` | Pullback along a map of U into V commutes with the wedge product |
| `PullbackExteriorDerivative` | Pullback commutes with exterior derivative |
| `PullbackRestrict` | On an open V ⊆ U, the pullback over U along f normalized to V is the pullback over V along any g agreeing with f on V |
| `PullbackLocalFactor` | If f maps an open W ⊆ U into V and g ∘ f agrees with h on W, pulling back along g and then f over U, normalized to W, is pulling back along h over W |
| `PullbackNormalizeTarget` | Pulling back along a map into V reads a form only on V, so normalizing it off V first changes nothing |

## Matrices of forms (matrix_definitions.go, matrix.go, curvature.go)

A matrix entry is a scalar form on the same open set. Ambient dimension,
form degree, row count and column count are separate parameters.
`vec_form_matrix_on⟨n⟩(U, k, r, s, A)` requires openness even for an empty
matrix shape, and requires every inactive entry to be the whole zero form.
The product contracts matrix indices and wedges entries; it is generally
not commutative. Exterior derivative and pullback act entrywise.

Transposition and cyclic exchange under the trace both contribute the
degree sign $(-1)^{pq}$. For a skew matrix A of one-forms, this makes A∧A
skew as well. Curvature is F = dA+A∧A, a matrix of two-forms. It is skew
when A is skew, while the Bianchi identity

$$
dF + A \wedge F - F \wedge A = 0
$$

holds without the skew assumption. Its proof keeps the matrix factors in
order and cancels by the graded Leibniz rule and associativity.

| Member | Statement |
|---|---|
| `FormMatrixOnDef` | `vec_form_matrix_on⟨n⟩(U, k, r, s, A)`: a rectangular matrix of homogeneous forms |
| `FormMatrixProductDef` | `vec_form_matrix_product⟨n⟩(U, p, q, r, s, t, A, B)`: matrix contraction using wedge |
| `FormMatrixDerivativeDef` | `vec_form_matrix_derivative⟨n⟩(U, k, r, s, A)`: entrywise exterior derivative |
| `FormMatrixPullbackDef` | `vec_form_matrix_pullback⟨n, m⟩(U, k, r, s, f, A)`: entrywise pullback |
| `formMatrixTraceDef` | `vec_form_matrix_trace(r, A)`: sum of the diagonal form entries |
| `FormSkewMatrixOnDef` | `vec_form_skew_matrix_on⟨n⟩(U, k, r, A)`: square homogeneous form matrix with Aᵀ = −A |
| `FormCurvatureDef` | `vec_form_curvature⟨n⟩(U, r, A)`: dA+A∧A for one-form entries |
| `MatrixProductForm` | Matrix wedge multiplication adds entry degrees and preserves the output shape — card |
| `MatrixProductAssociative` | Matrix wedge multiplication is associative — card |
| `MatrixDerivativeForm` | Entrywise exterior derivative raises the entry degree by one — card |
| `MatrixDerivativeSquareZero` | The entrywise exterior derivative squares to zero — card |
| `MatrixDerivativeLeibniz` | d(AB) = (dA)B + (-1)^p A(dB) for degree-p entries of A — card |
| `MatrixPullbackForm` | Entrywise pullback preserves degree and shape — card |
| `MatrixPullbackProduct` | Pullback preserves matrix wedge multiplication — card |
| `MatrixPullbackDerivative` | Pullback commutes with entrywise exterior derivative — card |
| `MatrixTraceForm` | The trace is a scalar form of the entry degree — card |
| `MatrixTraceCyclic` | $\operatorname{tr}(AB) = (-1)^{pq} \operatorname{tr}(BA)$, including rectangular factors — card |
| `MatrixTraceDerivative` | d tr(A) = tr(dA) — card |
| `MatrixTransposeProduct` | $(AB)^T = (-1)^{pq} B^T A^T$ — card |
| `CurvatureForm` | A one-form matrix has curvature of degree two — card |
| `CurvatureSkew` | A skew one-form matrix has skew curvature — card |
| `CurvatureBianchi` | dF + A∧F − F∧A = 0 for every one-form matrix — card |
| `CurvaturePullback` | Curvature commutes with smooth pullback — card |

## Even forms and Pfaffians

An inhomogeneous even form is a sequence indexed by its actual degree.
`vec_even_form_on⟨n⟩(U, α)` requires each component to be a normalized
smooth form, and each odd component to vanish. Components above n
vanish by the homogeneous form predicate, so no separate finite-support
choice is needed. `vec_even_form_ring⟨n⟩(U)` uses componentwise addition
and finite convolution by wedge. It is a commutative ring on this
carrier; its unit has the normalized constant one in degree zero.
On the empty open set this is the zero ring.

`vec_form_degree_term(k, ω)` inserts a homogeneous form in degree k.
For even degrees this respects wedge and places form matrices in the
existing algebraic matrix carrier. Real skew symmetry forces the
original diagonal to vanish, so lifting a skew matrix gives an
alternating matrix over the even-form ring despite its zero divisors.

For an r by r matrix B of two-forms, `vec_form_pfaffian⟨n⟩(U, r, B)`
takes the degree-r component of the existing algebraic Pfaffian after
inserting each entry into degree two. Each matching product has r/2
factors, so all other components vanish. Order zero gives the
normalized unit and odd orders give zero.
No skew symmetry is required for the form-degree, pullback or scaling
laws. In order 2m, constant scaling by t multiplies the Pfaffian by
$t^m$; this supplies the normalization by $2\pi$ for Euler forms.

Congruence by a smooth zero-form matrix H multiplies the Pfaffian of
a skew two-form matrix by the pointwise real determinant of H. The
identity does not require invertibility. Determinant one gives
invariance; positive determinant alone still rescales it. A unit
zero-form vector in the kernel forces the Pfaffian to vanish by the
algebraic unimodular-kernel theorem. The unit-length hypothesis
provides the dual pairing one, which a merely nonzero vector would
not provide over this ring.

| Member | Statement |
|---|---|
| `evenFormOnDef` | `vec_even_form_on⟨n⟩(U, α)`: normalized forms in each actual degree, zero in odd degrees |
| `formDegreeTermDef` | `vec_form_degree_term(k, ω)`: insertion in degree k |
| `evenFormRingDef` | `vec_even_form_ring⟨n⟩(U)`: pointwise addition and wedge convolution on the even carrier |
| `FormPfaffianDef` | `vec_form_pfaffian⟨n⟩(U, r, B)`: degree-r component of the algebraic Pfaffian of lifted two-form entries |
| `EvenFormRing` | The even-form carrier on an open set is a commutative ring — card |
| `EvenFormTerm` | An even-degree form inserts into the ring carrier — card |
| `EvenFormTermProduct` | Multiplication of insertions is insertion of their wedge — card |
| `EvenFormMatrixLift` | An even-degree square form matrix lifts to an algebraic matrix over the ring — card |
| `EvenFormSkewMatrixLift` | A skew even-degree form matrix lifts to an alternating algebraic matrix — card |
| `PfaffianHomogeneous` | The lifted Pfaffian is concentrated in degree r — card |
| `PfaffianForm` | The Pfaffian of an r by r matrix of two-forms is an r-form — card |
| `PfaffianEmpty` | The order-zero Pfaffian is the normalized unit zero-form — card |
| `PfaffianOdd` | Every odd-order Pfaffian is zero — card |
| `PfaffianPullback` | Pfaffian commutes with smooth pullback — card |
| `PfaffianScale` | Scaling all entries by t scales the order-2m Pfaffian by $t^m$ — card |
| `PfaffianCongruence` | Congruence by H contributes its pointwise determinant — card |
| `PfaffianOrientedFrame` | Determinant-one frame changes preserve the Pfaffian — card |
| `PfaffianUnitKernel` | A smooth unit zero-form vector in the kernel forces the Pfaffian to vanish — card |

## Gauge changes and closed curvature Pfaffians

`vec_form_matrix_conjugate⟨n⟩(U, k, r, H, B)` is the congruence by H,
with H in degree zero and B in degree k. Orthogonality is expressed by
`vec_form_orthogonal_on⟨n⟩(U, r, H)`: the entries are normalized smooth
zero-forms, and their real matrix at every point of U is orthogonal.
The matrix rank r is independent of the base dimension n.

The connection convention is

$$
A^H = H^{\mathrm{T}} A H + H^{\mathrm{T}} dH.
$$

`vec_form_gauge_connection⟨n⟩(U, r, H, A)` defines this expression.
Orthogonal H preserves skew one-form connections, and the curvature
transforms by congruence. Adding determinant one therefore preserves
the curvature Pfaffian. All equalities hold as normalized functions,
including outside U; no smoothness across its boundary is required.

`PfaffianCurvatureClosed` asserts closedness for every smooth skew
one-form matrix on an open Euclidean domain. Differentiating the
matching polynomial and substituting Bianchi gives cancellation by
the infinitesimal skew-congruence identity. The calculation is in the
full graded algebra: connection entries have degree one and the
curvature derivative has degree three. The commutative ring of even
forms supplies the algebraic Pfaffian identities but does not contain
the exterior derivative of every even form. Odd rank, zero rank and
rank exceeding the base dimension are included in the statement.

| Member | Statement |
|---|---|
| `FormMatrixConjugateDef` | `vec_form_matrix_conjugate⟨n⟩(U, k, r, H, B)`: congruence by a zero-form matrix |
| `FormOrthogonalOnDef` | `vec_form_orthogonal_on⟨n⟩(U, r, H)`: a normalized smooth orthogonal zero-form matrix |
| `FormGaugeConnectionDef` | `vec_form_gauge_connection⟨n⟩(U, r, H, A)`: the connection after an orthogonal frame change |
| `GaugeConnectionSkew` | Orthogonal gauge change preserves skew one-form connections — card |
| `CurvatureGauge` | Curvature transforms by orthogonal congruence — card |
| `PfaffianCurvatureGauge` | Determinant-one orthogonal gauge changes preserve the curvature Pfaffian — card |
| `PfaffianCurvatureClosed` | The Pfaffian of the curvature of any smooth skew connection is closed — card |

The `manifold/riemannian` chapter constructs the skew torsion-free connection
in a positive orthonormal frame and applies this gauge calculus to compare
connections, curvatures and Pfaffians under frame and coordinate changes.
Its normalized Pfaffians on positive charts define the global Euler form.
