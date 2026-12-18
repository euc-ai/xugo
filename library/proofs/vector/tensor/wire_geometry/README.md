# wire_geometry — wires, the metric their bit rates define, and the fermion state counts behind it

For fermions on the levels i + 1/2, the number D(H) = `occupation_count(H)`
of states of energy at most H crosses through two channels at the energies
H + K ± σ. The ratio log D(H)/√H tends to 2√A, where A is the integral of
log(1 + exp(−x)) over the half-line. At the cutoff H = x·(log 2/(2√A))²·i², the ratio log D(H)/(i·log 2)
tends to √x. Use x = t² and u² for the inputs and x = t² + u² ± δ
for the channels. The padding factor (2Mi² + 1)³ in each channel count is
polynomial in i, so it contributes zero to this bit-rate limit.

The squared CAT(0) comparison and the tripod law describe wire-distance
tables admitting segment insertions. The tripod law in `TightSector` implies
that a family missing a planar table obeys the four-point condition. A strict
violation therefore forces the family to realize every finite planar table.

The Fock weights, mode coefficients, Wick identity and Pascal inverse
are developed in `vector/fock_space`.

- **Crossings** (`crossing.go`, `fermion_crossing.go`): a set-indexed
  factorization of the identity through two channels is a crossing of the
  counts (`CrossingFromFamilies`). The channel factorization
  `fock_space.FermionChannels` makes the counts D(H), D(K) cross through
  channels of (2M + 1)³·D(H + K ± σ) indices (`PaddedCrossing`), and the
  growth of the count absorbs the padding once the energies are scaled by
  n (`ScaledCrossing`); `FermionFactors` collects that crossing with the
  mode coefficients and minors it rests on. `ShiftedCrossing` in
  `shifted_crossing.go` takes the padded channels at the quadratic cutoffs
  instead, where the padding is absorbed because log of the padding over i
  tends to zero.
- **Growth** (`growth.go`): the count is monotone in the energy, and
  raising the energy by en multiplies it by any polynomial in n.
- **The partition function** (`energy_rates.go`): Z(n, b) factors over
  the levels, bounds the count by Rankin's bound and an exponential tilt,
  and its logarithm lies within log 2 of the integral of the level weight.
- **Rates** (`energy_rates_limit.go`): the limit A of the integrals of
  the level weight and the two rates that make `EnergyRates`.

## Definitions

| Member | Statement |
|---|---|
| `OccupationCountDef` | `occupation_count`: real → num |
| `CrossingMatricesDef` | `crossing_matrices`: num → num → num → num → bool |
| `WireCrossingDef` | `wire_crossing`: num → (num → num → real) → bool |
| `WireFamilyDef` | `wire_family`: (num → (num → num → real) → bool) → bool |
| `WireFlatDef` | `wire_flat`: (num → (num → num → real) → bool) → bool |
| `MarkedWiresDef` | `marked_wires`: (num → (num → num → real) → bool) → (num → (num → num → real) → (A → num) → bool) → bool |

## Crossings

| Member | Statement |
|---|---|
| `CrossingMonotone` | A factorization of the identity through two channels persists when the channels are enlarged. |
| `CrossingFromFamilies` | A set-indexed two-channel factorization of the identity is a crossing of the counts. |
| `PaddedCrossing` | For energies H, K ≤ M the state counts D(H), D(K) cross through channels of (2M + 1)³·D(H + K ± σ) indices. |
| `ScaledCrossing` | For every slack e > 0, the state counts at energies h·n and k·n cross through the counts at (h + k ± s + e)·n once n is large. |
| `FermionFactors` | On finite occupation states the binomially weighted supercommutator of the Fock mode coefficients, with its first factor read through fock_eval or not, recovers the signed binomial minor coefficient by coefficient. The two shifted channels factor the identity over the integers. |
| `ShiftedCrossing` | Two wires with positive input bit rates t and u admit integral decompositions with intermediate bit rates tending to √(t²+u²+δ) and √(t²+u²−δ) whenever ∣δ∣<t²+u². |

## Growth of the state count

| Member | Statement |
|---|---|
| `OccupationMonotone` | The state count occupation_count is monotone in the energy. |
| `LogSqrtSlack` | For every rate e > 0, past some n there are m and k with (an + 1)^d ≤ 2^m, 2cn ≤ k² and m(m + k) ≤ en. |
| `OccupationShift` | If every state of energy at most H has at most k levels, raising the energy by m(m + k) multiplies the state count by at least 2^m. |
| `OccupationGrowth` | Raising the energy by en multiplies the state count by any polynomial (an + 1)^d for all H ≤ cn, once n is large. |

## The partition function

| Member | Statement |
|---|---|
| `OccupationPartitionFunction` | The partition function of the states below n factors over the levels: Σ_S exp(−b·E(S)) = Π_{i<n}(1 + exp(−b(i + 1/2))). |
| `LevelFactorPositive` | Every factor 1 + exp(−b(i + 1/2)) of the partition function is positive. |
| `OccupationPartitionPositive` | The partition function Z(n, b) of the states below n is positive at every b. |
| `OccupationRankin` | Rankin's bound: for b ≥ 0 and n ≥ h, the number of states of energy at most h is at most exp(b·h)·Z(n, b). |
| `OccupationTilt` | Under a tilt b₁ ≤ b ≤ b₂ the partition function is at most exp(−b·l)·D(h) plus the two tilted tails exp((b₂ − b)l)·Z(n, b₂) and exp((b₁ − b)h)·Z(n, b₁). |
| `DecreasingIntegralTest` | For f continuous and decreasing on [0, ∞) and step w > 0, the integral from 0 to n·w lies between w times the right-end sum and that sum plus w(f(0) − f(n·w)). |
| `LevelWeight` | log(1 + exp(−x)) is continuous, decreasing, and lies in (0, exp(−x)]. |
| `LogPartitionBounds` | For b > 0, b·log Z(n, b) lies within b·log 2 of the integral of log(1 + exp(−x)) from 0 to n·b. |

## The rates

| Member | Statement |
|---|---|
| `LevelIntegralMonotone` | The integral of log(1 + exp(−t)) from 0 grows with its upper end. |
| `LevelIntegralLimit` | The integrals of log(1 + exp(−x)) from 0 to n tend to A, its Lebesgue integral over the half-line, and each integral from 0 to x ≥ 0 is at most A. |
| `LevelIntegralPositive` | The integral A of log(1 + exp(−x)) over the positive half-line is positive. |
| `OccupationUpperRate` | For h > 0, log D(h) ≤ 2√A·√h + log 2. |
| `OccupationLowerRate` | For 0 < ε ≤ 1/8, log D(h) ≥ (2 − 6ε)·√A·√h once h is large. |
| `EnergyRates` | For singly occupied levels i+1/2 the cumulative state count D(H) satisfies log D(H)/√H → 2√A, where A is the integral of log(1+exp(−x)) over the positive half-line. |

## Wire-distance tables

`TightSector` proves the squared CAT(0) comparison and the tripod law for a wire-distance family. A finite table of the family is realized inside an admissible geodesic pseudometric, the ultralimit of nested interpolations along a cofinite ultrafilter (`GeodesicRealization`). At a point of a segment its tangent cone, the pointed ultralimit of the dilations, carries two tangent sectors with unit axes (`TangentConeUltralimit`, `SegmentTangentSectors`). A sector distance that scales along rays and contracts under dilations is a seminorm (`SectorSeminorm`); in the coordinates of a maximal inscribed ellipse a norm whose tables are admissible is Euclidean, since the family's crossing law (`wire_crossing`) gives the cosine law (`WireNormEuclidean`, `WireNormFlat`), and a rank-one seminorm gives the tripod. The two sector comparisons yield the squared bound. [Tight sectors](tight_sector.go)

`NonTreeFlat` inserts the point of the segment xz that balances y's two tripod routes, and routes y to a fourth point through it: a strict violation of the four-point condition forces every finite planar table. [Non-tree flatness](non_tree_flat.go)

`PriceDistanceCrossing` builds two channels from the shifted crossing matrices. Restriction and movement of placed legs bound each channel price. The shared-bit price stays fixed across the samples and vanishes after division by the index. The bit-rate limits give the shifted crossing inequality. [Price distance crossing](price_distance_crossing.go)

| Member | Statement |
|---|---|
| `PriceDistanceCrossing` | Spectral wire prices obey the shifted crossing inequality. |
| `TightSector` | A wire-distance family obeys the squared CAT(0) comparison at any point dividing a segment, the fraction unconstrained. If some finite planar table is absent, distances from a segment point to a third point satisfy the tripod equality. |
| `NonTreeFlat` | A wire-distance family with a strict violation of the tree four-point condition realizes every finite Euclidean plane distance table. |

### Admissible tables and their ultralimits ([wire_tables.go](wire_tables.go), [ultralimits.go](ultralimits.go), [geodesic_realization.go](geodesic_realization.go))

| Member | Statement |
|---|---|
| `AdmissibleTableAgreement` | A table agreeing below its size with an admissible table of a wire family is admissible. |
| `AdmissibleUltralimit` | A bounded family of distance functions whose finite tables are admissible on sets of an ultrafilter has an admissible ultralimit. |
| `AdmissibleBusemannPseudometric` | A distance whose finite tables all belong to a wire family is a pseudometric on the whole type, convex in Busemann's sense (`pseudometric`, `busemann_convex`). |
| `GeodesicUltralimit` | The admissible ultralimit of distances with approximate interpolants on sets of the ultrafilter is geodesic. |
| `AdmissiblePointedUltralimit` | Admissible distances whose approximate interpolants stay within the radius about base points have a geodesic admissible pointed ultralimit. |
| `UltralimitNeighborhood` | A real ultralimit is approached within every e > 0 on a set of the ultrafilter. |
| `RealUltralimitInInterval` | A family of reals in a closed interval has an ultralimit in that interval. |
| `RealUltralimitUnique` | A real ultralimit is the only value approached along the ultrafilter. |
| `UltralimitProportion` | If f is t·g up to every e > 0 on sets of the ultrafilter, their ultralimits satisfy a = t·b. |
| `GeodesicRealization` | A table of a wire family is realized inside an admissible geodesic pseudometric. |
| `TangentConeUltralimit` | An admissible geodesic pseudometric has an admissible geodesic tangent cone at every point: the pointed ultralimit of its dilations. |

### Tangent sectors and seminorms ([tangent_sectors.go](tangent_sectors.go), [sector_seminorm.go](sector_seminorm.go), [plane_seminorms.go](plane_seminorms.go))

| Member | Statement |
|---|---|
| `AdmissibleQuadrantSector` | Two unit-speed rays whose chords grow linearly span an admissible sector on the quadrant: a pseudometric that scales along rays and contracts under dilations, with the two rays as its axes. |
| `TangentConeRays` | At a point of a segment, the tangent cone carries unit rays toward both ends and toward a third point: the first two are opposite, each makes a homogeneous chord with the third, and at the original lengths they are no farther apart than the original points. |
| `SegmentTangentSectors` | At a point of a segment, an admissible geodesic pseudometric has two tangent sectors with unit axes whose first axes reach at least 2 together and which, at the original lengths, are at most the original sides. |
| `SectorSeminorm` | A sector distance that is a symmetric pseudometric, scales along rays, contracts under dilations and has admissible finite tables is a seminorm of the difference, whose difference tables are admissible. |
| `SeminormAbsoluteHomogeneity` | An even function on the plane that scales with every factor in [0, 1] scales with every real factor by its absolute value. |
| `ContactSupport` | A seminorm on the plane below the Euclidean norm that touches it at a unit vector is bounded below by the linear form of that vector. |
| `RankOneKernel` | A seminorm on the plane, 1 at both coordinate vectors, that vanishes at a nonzero vector vanishes at (1, −c) with c = ±1. |
| `RankOneSeminormSquare` | A seminorm on the plane, 1 at (1, 0) and vanishing at (1, −c) with c = ±1, has N(x, −y)² = x² + y² − 2xyc. |
| `SeminormLipschitz` | A seminorm on the plane, 1 at both coordinate vectors, moves by at most the sum of the coordinate distances. |
| `SeminormContinuous` | A seminorm on the plane, 1 at both coordinate vectors, is continuous on ℝ × ℝ. |
| `NormLowerBound` | A norm on the plane, 1 at both coordinate vectors, is at least a positive multiple of the Euclidean length. |

### Norms of the plane ([maximal_ellipse.go](maximal_ellipse.go), [wire_norm.go](wire_norm.go), [plane_topology.go](plane_topology.go), [plane_geometry.go](plane_geometry.go), [real_bounds.go](real_bounds.go))

| Member | Statement |
|---|---|
| `MaximalInscribedEllipse` | Among the linear images of the unit disk inside the unit ball of a norm on the plane, one has the largest determinant, and it is positive. |
| `MaximalEllipseCoordinates` | In the coordinates of a maximal inscribed ellipse the norm is at most the Euclidean length and every ellipse inside its unit ball has determinant at most 1. |
| `TwoIndependentContacts` | A unit disk that is a maximal ellipse inside the unit ball of a norm below the Euclidean length touches the unit sphere in two independent directions. |
| `WireNormEuclidean` | A norm on the plane whose distance tables are admissible to a wire family is Euclidean in the coordinates of a maximal inscribed ellipse. |
| `WireNormFlat` | A definite norm on the plane whose difference tables are admissible makes the family flat, and N(x, −y)² is a quadratic form x² + y² − 2xy·c. |
| `UnitDiskCompact` | The closed unit disk and the unit circle are compact in the plane. |
| `ConstrainedMaximum` | A continuous real function attains its maximum on an inhabited set cut out by continuous constraints F(j) ≤ 1 inside a compact set. |
| `LinearChangeContinuous` | A continuous function on the plane stays continuous after a linear change of coordinates. |
| `CramerSolution` | A 2 × 2 linear system with nonzero determinant has a solution. |
| `PlaneDistanceCoordinates` | The Euclidean distance of two points of the plane, in their coordinates. |
| `FarPointDistance` | Seen from far along the ray of a unit vector (u, v), a point (p, q) is at distance at most R − (u·p + v·q) + e. |
| `SqrtUpperBound` | The square root of a nonnegative number is at most any nonnegative number whose square bounds it. |
| `MonotoneRightLimit` | A nonnegative function increasing on (0, R] tends at 0 from the right to the infimum of its values. |
| `RightLimitUnique` | A function has at most one limit at 0 from the right. |
| `RightDerivativeDilation` | If q(0) = 0 and q(h)/h tends to l at 0 from the right, then q(k·h)/h tends to k·l for every k ≥ 0. |
| `DenseSequenceInUnitInterval` | Some sequence of points of [0, 1] is dense in [0, 1]. |

## Cards

| Member | Statement |
|---|---|
| `ConstrainedKirszbraun` | A marked wire table dominated by a scaled planar distance extends along any finite injection with the same bound and all marked entries preserved. — card |
