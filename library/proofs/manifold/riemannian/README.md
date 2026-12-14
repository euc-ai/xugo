# riemannian — Riemannian metrics, orthonormal frames and their connection matrices

A Riemannian metric on a smooth manifold `M` is a compatible family of smooth
positive definite coordinate matrices. It gives a positive symmetric pairing on
tangent fibers. Local orthonormal frames and their dual coframes on Euclidean
open sets express the Levi-Civita connection directly through the first
structure equation. The chapter constructs that connection explicitly, proves
its uniqueness, and unifies frame changes, open-subset restrictions, and
coordinate transitions into a single Euclidean local-isometry gauge law.
Normalized curvature Pfaffians on positive charts determine the closed global
Euler form, independently of every local frame choice.

## Metrics and tangent pairings

For the chart type `C = prod(set(A), A → num → real)`, a metric has host type
`C → (num → real) → num → num → real`. The predicate `riemannian_metric_on(M, g)`
includes `smooth_manifold_on(M)`. Each compatible chart `c` carries a symmetric
positive definite `M.dim` by `M.dim` matrix `g(c, y)`, with smooth entries on
its coordinate image. Matrices are padded by zero; incompatible charts and
points outside the image carry the zero matrix. Smoothness is local on the
image, and imposes no smooth extension across its boundary.

For the transition from `c` to `d`, with coordinate function $\tau$ and
Jacobian $J$, the compatibility law is

$$
G_c(y) = J(y)^{\mathrm{T}} G_d(\tau(y)) J(y).
$$

`riemannian_pairing(M, g, x, v, w)` contracts the two tangent components against
the metric in a chosen active chart. `PairingChart` makes the value independent
of that choice. The function is zero on invalid inputs, while bilinearity,
symmetry and positive definiteness are asserted on actual tangent fibers. At
dimension zero the only tangent vector is zero; an empty manifold has the zero
metric family.

A Euclidean immersion `f` into `euclidean_manifold(N)` supplies a metric
`riemannian_induced_metric(M, N, f)` by taking the Gram matrix of its
differential. Every smooth manifold admits a metric, compact or not: the
coordinate Euclidean metrics weighted by a locally finite partition of unity
subordinate to the atlas. The general metric definition, and all frame and
connection laws, apply to arbitrary Riemannian metrics. Constant convex
combinations of two metrics remain metrics, including both endpoint parameters.

| Member | Statement |
|---|---|
| `MetricDef` | `riemannian_metric_on(M, g)`: normalized smooth positive definite matrices with Jacobian compatibility |
| `PairingDef` | `riemannian_pairing(M, g, x, v, w)`: metric contraction in an active chart, zero on invalid inputs |
| `InducedMetricDef` | `riemannian_induced_metric(M, N, f)`: the normalized Gram matrices of coordinate differentials |
| `PairingChart` | Any active chart computes the tangent pairing — card |
| `PairingBilinearSymmetric` | The pairing is bilinear and symmetric on each tangent fiber — card |
| `PairingPositive` | The quadratic value is nonnegative and vanishes exactly on the zero tangent vector — card |
| `MetricConvexCombination` | A constant convex combination of two Riemannian metrics is a metric — card |
| `ImmersionMetric` | A smooth Euclidean immersion induces a Riemannian metric — card |
| `RiemannianMetricExists` | Every smooth manifold admits a Riemannian metric — card |
| `MetricAtlasInvariant` | Two smooth atlases with the same compatible charts define the same metric predicate — card |

## Local metrics, orthonormal frames and coframes

The local calculus operates on an open set `U ∈ euclidean_topology(n)` with a
smooth symmetric positive definite matrix field `G` (`riemannian_local_metric⟨n⟩(U, G)`)
and a smooth `G`-orthonormal matrix field `E` (`riemannian_local_frame⟨n⟩(U, G, E)`).
Neither local predicate imposes an exterior-zero guard or a determinant-sign
constraint, so both restrict directly to any open subset `V ⊆ U` without
re-normalization.

At the manifold level, `riemannian_positive_frame(M, g, c, E)` describes a
smooth matrix field on the coordinate image of `c`, zero outside it, whose
columns are orthonormal for `g(c)` and whose determinant is positive relative to
the ordered coordinates of `c`. Gram-Schmidt applied to the coordinate basis
gives such a frame on the whole coordinate image (`PositiveFrameExists`).

The coefficient matrix of the dual coframe is

$$
C = E^{\mathrm{T}} G, \qquad CE = EC = I.
$$

`riemannian_coframe⟨n⟩(U, G, E)` packages these one-forms as an `n` by `1`
matrix normalized on `U`. Evaluation on the frame gives the Kronecker delta and
recovers every padded tangent coordinate vector. A two-form expands in these
coframes with one half of the sum over all ordered pairs; this factor agrees
with the signed-shuffle convention for wedge.

| Member | Statement |
|---|---|
| `LocalMetricDef` | `riemannian_local_metric⟨n⟩(U, G)`: smooth symmetric positive definite matrix field on an open Euclidean set `U` |
| `LocalFrameDef` | `riemannian_local_frame⟨n⟩(U, G, E)`: smooth `G`-orthonormal frame on `U` |
| `PositiveFrameDef` | `riemannian_positive_frame(M, g, c, E)`: a normalized positive orthonormal frame in chart `c` |
| `coframeDef` | `riemannian_coframe⟨n⟩(U, G, E)`: the column of one-forms on `U` with coefficient matrix $E^{\mathrm{T}}G$ |
| `PositiveFrameExists` | A metric admits a positive orthonormal frame on every compatible chart image — card |
| `LocalFrameInverse` | The metric dual coefficient matrix is the two-sided inverse of a local orthonormal frame — card |
| `CoframeForm` | The coframe is an `n` by `1` matrix of normalized smooth one-forms — card |
| `CoframeDual` | Evaluating the coframe on its frame gives the Kronecker delta — card |
| `CoframeExpansion` | Frame vectors reconstruct every padded coordinate vector from its coframe coefficients — card |
| `CoframeTwoFormExpansion` | A two-form is one half of its ordered frame-component wedge expansion — card |

## The connection from the structure equation

The structure coefficients `riemannian_structure_coefficients⟨n⟩(U, G, E)` are
the values of the exterior derivatives of the coframe on pairs of frame vectors.
They are smooth and antisymmetric in their last two indices:

$$
d\theta^a = \frac{1}{2}\sum_{b,d} c^a_{bd} \theta^b \wedge \theta^d.
$$

The explicit connection `riemannian_connection⟨n⟩(U, G, E)` is

$$
A_{ab} = \frac{1}{2}\sum_d (c^a_{bd} + c^b_{da} - c^d_{ab}) \theta^d.
$$

It is a skew square matrix of smooth one-forms on `U` satisfying the torsion
equation $d\theta + A \wedge \theta = 0$, and these two conditions determine it
uniquely (`ConnectionUnique`).

| Member | Statement |
|---|---|
| `structureCoefficientsDef` | `riemannian_structure_coefficients⟨n⟩(U, G, E)`: ordered frame evaluations of the coframe derivatives |
| `ConnectionDef` | `riemannian_connection⟨n⟩(U, G, E)`: the explicit cyclic structure-coefficient formula |
| `StructureCoefficientsSmooth` | The coefficients are smooth and antisymmetric in their last two indices — card |
| `CoframeStructureEquation` | The coframe derivative has its structure-coefficient wedge expansion — card |
| `ConnectionSkew` | The connection is a skew matrix of smooth one-forms — card |
| `ConnectionTorsionFree` | The connection satisfies the first structure equation — card |
| `ConnectionUnique` | A skew connection satisfying that equation equals the explicit connection — card |

## Local isometries and gauge transformations

For open sets `U₁, U₂ ∈ euclidean_topology(n)`, local orthonormal
frames $(G_1, E_1)$ on $U_1$ and $(G_2, E_2)$ on $U_2$, and a smooth local
isometry $\tau : U_1 \to U_2$ with Jacobian $J$ satisfying
$J^{\mathrm{T}} G_2(\tau) J = G_1$, define the normalized zero-form matrix
`riemannian_isometry_frame_change⟨n⟩(U₁, τ, G₂, E₁, E₂)` by

$$
H = (J E_1)^{\mathrm{T}} G_2(\tau) E_2(\tau), \qquad E_2(\tau) = J E_1 H.
$$

Then $H$ is smooth and orthogonal on $U_1$ with pointwise determinant matching
the sign of $\det(J)\det(E_1)\det(E_2(\tau))$, and pullback along $\tau$
satisfies:

$$
\tau^\ast \theta_2 = H^{\mathrm{T}} \theta_1, \qquad
\tau^\ast A_2 = H^{\mathrm{T}} A_1 H + H^{\mathrm{T}} dH, \qquad
\tau^\ast \Omega_2 = H^{\mathrm{T}} \Omega_1 H, \qquad
\tau^\ast \mathrm{Pf}\left(\frac{\Omega_2}{2\pi}\right) = \det(H) \mathrm{Pf}\left(\frac{\Omega_1}{2\pi}\right).
$$

Taking $\tau = \mathrm{id}$ on a fixed chart image yields same-chart frame
changes; taking $\tau = \mathrm{id}$ on an open subset yields restriction; and
taking $\tau = \text{chart transition}$ yields cross-chart overlap laws.

| Member | Statement |
|---|---|
| `localIsometryFrameChangeDef` | `riemannian_isometry_frame_change⟨n⟩(U₁, τ, G₂, E₁, E₂)`: the normalized zero-form matrix $(J E_1)^{\mathrm{T}} G_2(\tau) E_2(\tau)$ |
| `LocalIsometryFrameChange` | `H` is smooth and orthogonal on `U₁`, with determinant sign matching $\det(J)\det(E_1)\det(E_2(\tau))$ — card |
| `LocalIsometryCoframe` | Pullback of the target coframe equals $H^{\mathrm{T}}$ times the source coframe — card |
| `LocalIsometryConnection` | Pullback of the target connection obeys the orthogonal gauge formula — card |
| `LocalIsometryCurvaturePfaffian` | Pullback of curvature obeys congruence and the Euler Pfaffian picks up $\det(H)$ — card |

## The global Euler form

`riemannian_local_euler_form⟨n⟩(U, G, E)` is the Pfaffian of the connection
curvature after multiplying each matrix entry by $1/(2\pi)$. In order $2m$ this
is $(2\pi)^{-m}$ times the unscaled Pfaffian; odd orders give zero and order
zero gives the normalized unit. Applying the local-isometry theorem with
$\tau = \mathrm{id}$ gives frame independence (`LocalEulerFrameIndependent`),
and applying it to chart transitions and overlap inclusions gives positive
overlap agreement (`LocalEulerOverlap`).

`riemannian_euler_representative(M, g, ω)` asks for a normalized manifold
`M.dim`-form on all compatible charts whose value on every positive chart equals
the local Euler form for every positive frame. The global
`riemannian_euler_form(M, g)` selects this unique representative. It is closed
by a dimension count, vanishes in odd dimension, equals `manifold_form_unit(M)`
in dimension zero, and is invariant under equivalent oriented atlases.

| Member | Statement |
|---|---|
| `localEulerDef` | `riemannian_local_euler_form⟨n⟩(U, G, E)`: the Pfaffian of curvature divided entrywise by $2\pi$ |
| `eulerRepresentativeDef` | `riemannian_euler_representative(M, g, ω)`: a normalized manifold form with the positive-chart Euler expressions |
| `EulerFormDef` | `riemannian_euler_form(M, g)`: the unique representative on valid input, zero otherwise |
| `LocalEulerForm` | The local Euler expression is a normalized smooth `n`-form — card |
| `LocalEulerScale` | In order $2m$ the normalization factor is $(2\pi)^{-m}$ — card |
| `LocalEulerFrameIndependent` | The local Euler form is independent of its positive frame — card |
| `LocalEulerOverlap` | Local Euler forms agree by pullback on positive-chart overlaps — card |
| `EulerRepresentativeExistsUnique` | An oriented Riemannian manifold has exactly one Euler representative — card |
| `EulerForm` | The chosen Euler form is a normalized manifold `M.dim`-form — card |
| `EulerPositiveChart` | Every positive chart and positive frame compute its component — card |
| `EulerClosed` | The global Euler form is closed — card |
| `EulerOdd` | The Euler form vanishes in odd dimension — card |
| `EulerZeroDimension` | The zero-dimensional Euler form is the canonical normalized unit — card |
| `EulerAtlasInvariant` | Replacing the atlas by an oriented atlas of positive charts preserves the metric and Euler form — card |
