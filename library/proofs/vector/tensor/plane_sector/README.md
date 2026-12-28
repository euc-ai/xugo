# plane_sector — sectors of slopes in the plane: the point at a depth, the width of a set in a sector, the rear cone, rear sides and rear points

A sector is a closed interval of slopes of positive length, written as the pair of its ends: the slope s stands for the direction (s, 1), a unit direction of positive height scaled to height one, and the temperature of a point z at s is s · z(0) + z(1). `sector_width(I, S)` is the part of the mean width of a finite set S that the directions of I contribute, and `sector_rear_points(I, r)` are the far points, on the square of radius r, at which copies of a label make the width of a set count in the sector I alone. The chapter works at the real ring: the dot product of two points of the plane is written `⟪u, v⟫_2`, for `dot⟨2⟩(real_add, real_mul, u, v)`.

## Definitions ([definitions.go](definitions.go))

| Member | Statement |
|---|---|
| `SlopeDirectionDef` | `slope_direction`: real → num → real |
| `DepthSiteDef` | `depth_site`: real → num → real |
| `SectorWithinDef` | `sector_within`: prod(real, real) → prod(real, real) → bool |
| `SectorWidthDef` | `sector_width`: prod(real, real) → set(num → real) → real |
| `SectorRearConeDef` | `sector_rear_cone`: prod(real, real) → set(num → real) |
| `SectorRearSideDef` | `sector_rear_side`: prod(real, real) → real → num → real → set(num → real) |
| `SectorRearPointsDef` | `sector_rear_points`: prod(real, real) → real → set(num → real) |

## Members

### The rear points ([rear_points.go](rear_points.go))

| Member | Statement |
|---|---|
| `SectorRearPointsFinite` | A sector has finitely many rear points at every radius. |
| `SectorRearPointsInPlane` | The rear points of a sector are points of the plane at every radius. |
| `SectorRearPointsScaleIn` | s times a rear point of a sector at the radius ρ is a rear point at the radius s·ρ, for s > 0. |
| `SectorRearPointsScaleUp` | r times a rear point of a sector at the radius one is a rear point at the radius r, for r > 0. |
| `SectorRearPointsScaleDown` | A rear point of a sector at a radius r > 0, divided by r, is a rear point at the radius one. |
| `SectorRearPointsScale` | The rear points of a sector at a positive radius r are r times its rear points at the radius one. |
| `RearWidthScale` | The width of the origin together with the rear points of a sector at a radius r > 0 is r times that width at the radius one. |
| `SectorRearPointsOffOrigin` | At a positive radius the origin is no rear point of a sector. |
| `SectorRearPointsNonempty` | A sector has a rear point at the radius one. |
| `SectorRearSupportPositive` | A nonzero point v of the rear cone of a sector with v·u > 0 makes the support of the rear points at the radius one positive in the direction u. |
| `SectorRearConeEdges` | The points (−1, fst(I)) and (1, −snd(I)) lie in the rear cone of a sector I, and neither is the origin. |
| `SectorRearSupportOutside` | In a direction u off the slopes of a sector with the ends s₁ and s₂, u(0) < s₁·u(1) or s₂·u(1) < u(0), the support of the rear points at the radius one is positive. |
| `SectorRearPointInCone` | A rear point of a sector at the radius r lies in the rear cone, and one of its two coordinates is r or −r. |
| `SectorRearSupportInside` | In a direction u strictly inside the slopes of a sector with the ends s₁ < s₂, s₁·u(1) < u(0) < s₂·u(1), the support of the rear points at the radius one is negative. |

### The rear cone and the vertical axis ([rear_cone.go](rear_cone.go), [vertical_axis.go](vertical_axis.go))

The rear cone of a sector, `sector_rear_cone(I)`, holds the points whose temperature is at most zero at every slope of the sector; the rear points at the radius r are the end points of the segments it cuts from the sides of the square of radius r. `depth_site(a)` is the point (0, a) of the vertical axis, whose temperature is a at every slope.

| Member | Statement |
|---|---|
| `SectorRearSideSpan` | A point of a side of the square of radius r that lies in the rear cone of a sector lies on the segment between two rear points of the sector at the radius r. |
| `SectorRearPointsWithin` | A rear point of a sector at a radius lies on the segment between two rear points, at the same radius, of any sector within it. |
| `SectorRearDrop` | A site z of a finite set Z of the plane, moved by (0, t − h), lies in the rear cone of a sector once t plus the greatest temperature of Z at the two ends of the sector is at most h. |
| `SectorRearConeSelf` | A point moved to itself lies in the rear cone of every sector: the difference of a point with itself is the origin, whose temperature is zero at every slope. |
| `DepthSiteInPlane` | The point (0, t) of the vertical axis lies in the plane. |
| `DepthSiteBelowPoint` | For a point z of the plane and a sector, the difference (0, c) − z lies in the rear cone of the sector for every c below some height. |
| `DepthSiteBelowPoints` | For finitely many points of the plane and a sector, one height serves them all: below it, (0, c) less each of the points lies in the rear cone of the sector. |
| `SectorsWithinOne` | Finitely many sectors lie within one sector of positive length. |
| `PlaneFootWidth` | For r ≥ 0 the width of the origin with the point (0, −r) is r. |
| `SectorRearFootWidth` | For 0 < s ≤ r, the origin with the rear points of a sector at the radius r keeps its width when the point (0, −r) and the rear points at the radius s join it. |

### The width in a sector ([sector_width.go](sector_width.go))

| Member | Statement |
|---|---|
| `ArcSectorWidth` | The integral of the support of a finite nonempty set over the arc of angles from π/2 − arctan(s₂) to π/2 − arctan(s₁), the directions of the slopes of a sector with the ends s₁ < s₂, is twice the width of the set in the sector. |
| `SectorWidthPointScale` | The width of a single point in a sector scales with the point: the width of {t·v} is t times the width of {v}. |

### The width integrand ([width_integrand.go](width_integrand.go))

| Member | Statement |
|---|---|
| `SectorWidthIntegrandContinuous` | The integrand of the width of a finite nonempty set, its support at the slope direction over the denominator of the angular mass, is continuous in the slope. |
| `SectorWidthCongruence` | Two sets with one support at every slope of a sector have one width in it. |

### Limits of the width ([width_limit.go](width_limit.go))

| Member | Statement |
|---|---|
| `SectorWidthLimit` | The width of a finite nonempty set S together with the rear points of a sector at the radius r, less the width of the origin together with them, tends to the width of S in the sector as r → +∞. |
| `RearWidthIncreaseLimit` | Adding a point b to a finite nonempty set Z of sites raises the width of Z with the rear points of a sector I at the radius r by an amount that tends, as r grows, to the increase of the width of Z in I. |
