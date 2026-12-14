# manifold_diagonal — a tangent-disk neighbourhood of the diagonal: its projection homotopy, coordinate fibers, orientation and cohomology

The chapter models a neighbourhood of the diagonal of `product_manifold(M, M)`
by a disk bundle inside `tangent_manifold(M)`. Its data are a smooth embedding
`i` of `M` in `euclidean_manifold(N)` and a smooth retraction `r` of an open
neighbourhood `U` of `i(M)` onto `M`. They are hypotheses throughout; their
existence for a compact manifold is
[manifold_embedding](../manifold_embedding/README.md)'s
`CompactTubularRetraction`. The sections follow the construction: the embedded
tangent disks; the map $\Phi$, a diffeomorphism from a uniform disk $D_\delta$
onto an open neighbourhood $W$ of the diagonal, with fiber-scaling homotopy
inside $D_\delta$; the fibers of $W$ in a chart; the orientation of the fiber
maps and the integrals of top forms through them
([form_integral](../form_integral/README.md)); and the equality of the two
projections on cohomology ([de_rham](../de_rham/README.md)). Tangent vectors,
the tangent bundle and the Euclidean differential $di$ are
[tangent](../tangent/README.md)'s.

## Embedded tangent disks

The open embedded tangent disk of radius $\delta$ is
`Dδ = {(x, v) ∈ tangent_bundle(M) | ‖di_x(v)‖_N < δ}`. Its definition includes
tangent carrier membership. It is open even without immersion; a nonpositive
radius gives the empty set, and a positive radius contains the zero section. For
a compact base and an immersion, the closed norm sublevel set is compact. The
closed unit disk outside any given open zero-section neighbourhood is compact
and contains no zero of the embedded norm, yielding a uniform positive $D_\delta$
inside the neighbourhood.

| Member | Statement |
|---|---|
| `EmbeddedTangentDiskDef` | `embedded_tangent_disk(M, N, i, δ)`: the strict norm sublevel set inside the tangent bundle |
| `EmbeddedTangentDiskOpen` | embedded tangent disks are open — card |
| `EmbeddedTangentDiskZeroSection` | every positive disk contains the zero section — card |
| `CompactEmbeddedTangentDisk` | a closed norm sublevel set over a compact base is compact for an immersion — card |
| `CompactZeroSectionDisk` | every open zero-section neighbourhood over a compact base contains a uniform positive disk — card |

## A neighbourhood of the diagonal

Suppose `i` is a smooth Euclidean embedding and `r : euclidean_open_manifold(N, U) → M`
is a supplied smooth retraction on an open `U` containing `i(M)`. Define

$$
\Phi(x, v) = \bigl(x, r(i(x) + di_x(v))\bigr).
$$

Its first projection is literally the tangent base point, and the zero section
maps to the diagonal. In a lifted chart and the paired product chart, its
differential at a zero tangent is the invertible block map $(a, b) \mapsto (a, a + b)$,
so $\Phi$ is locally a diffeomorphism near every zero tangent without
compactness.

For compact `M`, `CompactLocallyInjectiveNeighbourhood` and
`CompactZeroSectionDisk` supply a uniform positive disk $D_\delta$ on which
$\Phi$ is a diffeomorphism from `open_submanifold(tangent_manifold(M), D_δ)`
onto an open neighbourhood $W$ of the diagonal in `product_manifold(M, M)`.

No ambient time-strip containment is needed. `diagonal_disk_homotopy(θ)` scales
tangent fibers inside $D_\delta$ by a smooth step function $\theta : \mathbb{R} \to [0, 1]$
(`vec_smooth.SmoothStep`):

$$
H\bigl((x, v), t\bigr) = \bigl(x, \theta(t_0) v\bigr).
$$

Because $0 \le \theta(t_0) \le 1$, every point of $D_\delta$ stays inside
$D_\delta$ for all $t \in \mathbb{R}$, with $t = 0$ giving the zero section
(which $\Phi$ maps to $(x, x)$) and $t = 1$ giving the identity on $D_\delta$.

| Member | Statement |
|---|---|
| `diagonalMapDef` | `diagonal_neighbourhood_map(M, N, i, r)`: $\Phi$ takes a tangent point to its base and retracted ambient tangent step |
| `diagonalHomotopyDef` | `diagonal_disk_homotopy(θ)`: scale the tangent fiber by $\theta(t_0)$ at fixed base point |
| `DiagonalMapZeroSection` | $\Phi$ maps the zero section to the diagonal — card |
| `DiagonalMapLocalDiffeomorphism` | $\Phi$ is a local diffeomorphism at every zero tangent — card |
| `DiagonalNeighbourhood` | over a compact base, one positive disk gives an open diagonal-neighbourhood diffeomorphism — card |
| `DiagonalHomotopy` | smooth step fiber scaling stays inside $D_\delta$ on $D_\delta \times \mathbb{R}$ and connects the zero section to the identity — card |

## Coordinate fibers of the diagonal neighbourhood

Fix a compatible chart `c` through `x`. Reconstructing a tangent vector from its
`c` component `u` identifies the embedded fiber disk with

$$
E(c, x, \delta) = \lbrace u \in \mathbb{R}^{\dim M} : \lVert di_x(v_c(u)) \rVert_N < \delta \rbrace, \qquad v_c(u) = \text{tangent from chart}(M, c, x, u).
$$

`embedded_tangent_fiber_disk(M, N, i, c, x, δ)` retains both the normalized
vector guard and membership in the actual tangent disk. For positive radius it
is open, convex, contains zero, and is connected. `diagonal_fiber_map(M, N, i, r, c, x)`
takes the second component of $\Phi$ on this fiber. Given the disk
diffeomorphism $\Phi : D_\delta \to W$, it restricts to a diffeomorphism from
`euclidean_open_manifold(M.dim, E(c, x, δ))` onto `open_submanifold(M, W_x)`
where $W_x = \lbrace y \in M \mid (x, y) \in W \rbrace$, sending zero to `x` with identity
Jacobian at zero in chart `c`.

| Member | Statement |
|---|---|
| `embeddedTangentFiberDiskDef` | `embedded_tangent_fiber_disk(M, N, i, c, x, δ)`: coordinate preimage of an embedded tangent-disk fiber |
| `diagonalFiberMapDef` | `diagonal_fiber_map(M, N, i, r, c, x)`: second diagonal-map component after chart reconstruction |
| `EmbeddedTangentFiberDiskCoordinate` | the fiber disk is the strict norm sublevel set of a fixed coordinate Jacobian — card |
| `EmbeddedTangentFiberDiskGeometry` | a positive coordinate fiber disk is open, convex, contains zero and is connected — card |
| `TangentFiberInclusionSmooth` | fixing the base and reconstructing from chart coordinates gives a smooth map into `tangent_manifold(M)` — card |
| `DiagonalFiberMapZero` | the fiber map sends zero to its base point — card |
| `DiagonalFiberMapZeroJacobian` | in the same base chart the fiber-map Jacobian at zero is the identity, with determinant one — card |
| `DiagonalFiberDiffeomorphism` | the supplied diagonal diffeomorphism restricts to a diffeomorphism onto the actual slice $W_x$ — card |

## Orientation of diagonal fiber maps

On a connected oriented source, a diffeomorphism whose Jacobian has positive
determinant at one point preserves orientation
([form_integral](../form_integral/README.md)). For a positive chart `c`, the
fiber map is an `oriented_diffeomorphism` from
`euclidean_open_manifold(M.dim, E(c, x, δ))` onto
`oriented_open_submanifold(M, W_x)`. For a compactly supported top form $\omega$
on `M` supported inside $W_x$, its pullback has compact support in the
coordinate fiber disk and the same integral as $\omega$ over `M`.

| Member | Statement |
|---|---|
| `DiagonalFiberOrientedDiffeomorphism` | a positive base chart makes the diagonal fiber map orientation preserving on the supplied disk — card |
| `DiagonalFiberIntegral` | a compact top form supported inside $W_x$ pulls back with compact support and the same integral — card |

## Projections of a diagonal neighbourhood

Composing `snd ∘ Φ` with the fiber-scaling homotopy `DiagonalHomotopy` on
$D_\delta \times \mathbb{R}$ connects `fst ∘ Φ` at $t = 0$ to `snd ∘ Φ` at
$t = 1$. `de_rham.HomotopyInvariance` gives $(\mathrm{fst} \circ \Phi)^\ast = (\mathrm{snd} \circ \Phi)^\ast$
on every degree-$k$ cohomology class, and cancelling the diffeomorphism pullback
$\Phi^\ast$ via `cochain_complex` functoriality yields $\mathrm{fst}^\ast = \mathrm{snd}^\ast$
on `open_submanifold(product_manifold(M, M), W)`.

| Member | Statement |
|---|---|
| `DiagonalNeighbourhoodCohomology` | the two projections of a tangent-disk diagonal neighbourhood induce equal pullbacks on every cohomology carrier — card |
