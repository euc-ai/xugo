# plane_norm — norms on the plane, their seminorm laws and the maximal inscribed ellipse

The chapter is about a function N of two real variables read as a norm or a
seminorm on the plane ℝ × ℝ. Normalized to 1 at both coordinate vectors, a
seminorm moves by at most the coordinate distances and is continuous, and a
norm is at least a positive multiple of the Euclidean length. Among the linear
images of the unit disk inside the unit ball of a norm, one has the largest
determinant (`MaximalInscribedEllipse`: N being at least a positive multiple of
the Euclidean length, the admissible matrices lie in a compact box of matrices,
where the continuous determinant attains a constrained maximum). In its
coordinates the norm is at most the Euclidean length, and the disk touches the
unit sphere in two independent directions. The table names the unit disk and
circle (`«disk»`, `«circle»`), the continuity of N (`«continuousN»`), and the
admissible and maximal matrices (`«admissible»`, `«maximal»`).

It reads the product topology, compactness and continuity of `topology/`, the
constrained maximum of `topology/real_valued`, the plane as a product of two
lines (`real/real_topology`), the real analysis of `real/`, the Euclidean plane
of `vector/euclidean` and the planar coordinates of `analysis/finite_polyhedra`. `vector/wire_geometry` reads it, its table
included: there a norm whose tables are admissible to a wire family is shown
Euclidean in the coordinates of a maximal inscribed ellipse.

- **The plane** (`plane_geometry.go`, `plane_topology.go`): Cramer's rule, the
  distance in coordinates, a far point's distance along a ray, the compact disk
  and circle, and a linear change of coordinates.
- **Seminorms** (`plane_seminorms.go`): absolute homogeneity, the support at a
  contact, the rank-one kernel and square, the Lipschitz bound, continuity and
  the lower bound of a norm.
- **The maximal ellipse** (`maximal_ellipse.go`): its existence, its coordinates
  and its two independent contacts.

## Seminorms of the plane ([plane_seminorms.go](plane_seminorms.go))

| Member | Statement |
|---|---|
| `SeminormAbsoluteHomogeneity` | An even function on the plane that scales with every factor in [0, 1] scales with every real factor by its absolute value. |
| `ContactSupport` | A seminorm on the plane below the Euclidean norm that touches it at a unit vector is bounded below by the linear form of that vector. |
| `RankOneKernel` | A seminorm on the plane, 1 at both coordinate vectors, that vanishes at a nonzero vector vanishes at (1, −c) with c = ±1. |
| `RankOneSeminormSquare` | A seminorm on the plane, 1 at (1, 0) and vanishing at (1, −c) with c = ±1, has N(x, −y)² = x² + y² − 2xyc. |
| `SeminormLipschitz` | A seminorm on the plane, 1 at both coordinate vectors, moves by at most the sum of the coordinate distances. |
| `SeminormContinuous` | A seminorm on the plane, 1 at both coordinate vectors, is continuous on ℝ × ℝ. |
| `NormLowerBound` | A norm on the plane, 1 at both coordinate vectors, is at least a positive multiple of the Euclidean length. |

## The maximal ellipse ([maximal_ellipse.go](maximal_ellipse.go))

| Member | Statement |
|---|---|
| `MaximalInscribedEllipse` | Among the linear images of the unit disk inside the unit ball of a norm on the plane, one has the largest determinant, and it is positive. |
| `MaximalEllipseCoordinates` | In the coordinates of a maximal inscribed ellipse the norm is at most the Euclidean length and every ellipse inside its unit ball has determinant at most 1. |
| `TwoIndependentContacts` | A unit disk that is a maximal ellipse inside the unit ball of a norm below the Euclidean length touches the unit sphere in two independent directions. |

## The plane ([plane_topology.go](plane_topology.go), [plane_geometry.go](plane_geometry.go))

| Member | Statement |
|---|---|
| `UnitDiskCompact` | The closed unit disk and the unit circle are compact in the plane. |
| `LinearChangeContinuous` | A continuous function on the plane stays continuous after a linear change of coordinates. |
| `CramerSolution` | A 2 × 2 linear system with nonzero determinant has a solution. |
| `PlaneDistanceCoordinates` | The Euclidean distance of two points of the plane, in their coordinates. |
| `FarPointDistance` | Seen from far along the ray of a unit vector (u, v), a point (p, q) is at distance at most R − (u·p + v·q) + e. |

