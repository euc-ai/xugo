// definitions.go — the definitional layer of sectors: the direction of a slope, the point at a
// depth on the vertical axis, one sector within another, the width of a finite set in a sector, the
// rear cone of a sector, its rear sides and its rear points at a radius.

package plane_sector

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/registry"
)

// SlopeDirectionDef — the direction of slope s: the vector (s, 1). The
// temperature of a point z at the slope s is its inner product with it,
// s · z(0) + z(1).
var SlopeDirectionDef = slopeDirectionDefThm{family.Define(registry.DefEntry{
	Name:  "SlopeDirectionDef",
	Key:   "prop_693a0d5b418c3365",
	Const: "slope_direction",
	Type:  "real → num → real",
	Equations: []string{
		"∀s:real. slope_direction(s) = λi:num. COND(i = 0, s, COND(i = 1, &1, &0))",
	},
})}

// DepthSiteDef — the point of the vertical axis at the height a, the site
// (0, a): its temperature is a at every slope.
var DepthSiteDef = depthSiteDefThm{family.Define(registry.DefEntry{
	Name:  "DepthSiteDef",
	Key:   "prop_b2d4e6fe117eb105",
	Const: "depth_site",
	Type:  "real → num → real",
	Equations: []string{
		"∀a:real. depth_site(a) = λi:num. COND(i = 1, a, &0)",
	},
})}

// SectorWithinDef — the sector J, a pair of slopes, lies within the sector
// I: its interval of slopes is contained in I's.
var SectorWithinDef = sectorWithinDefThm{family.Define(registry.DefEntry{
	Name:  "SectorWithinDef",
	Key:   "prop_14f17cbdbe6ef461",
	Const: "sector_within",
	Type:  "prod(real, real) → prod(real, real) → bool",
	Equations: []string{
		"∀J I:prod(real, real). sector_within(J, I) ⇔ fst(I) ≤ fst(J) ∧ snd(J) ≤ snd(I)",
	},
})}

// SectorWidthDef — the width of the set S of sites in the sector I: the
// integral over the slopes s of I of the greatest temperature of S at s,
// against the angular mass ds / (2 (1 + s²)^(3/2)). It is the part of the
// mean width of S that the unit directions of positive height and slope in
// I contribute.
var SectorWidthDef = sectorWidthDefThm{family.Define(registry.DefEntry{
	Name:  "SectorWidthDef",
	Key:   "prop_f06717fd15aa3175",
	Const: "sector_width",
	Type:  "prod(real, real) → set(num → real) → real",
	Equations: []string{
		"∀I:prod(real, real). ∀S:set(num → real). " +
			"    sector_width(I, S) = " +
			"    real_integral(λs:real. " +
			"            plane_support(S, slope_direction(s)) / (&2 * (&1 + s ^ 2) * real_sqrt(&1 + s ^ 2)), " +
			"        fst(I), " +
			"        snd(I))",
	},
	Deps: []registry.EntryLike{SlopeDirectionDef},
	Reading: "The unit direction at the angle θ of the open upper half circle has slope " +
		"s = cot θ and is slope_direction(s) / √(1 + s²), so the integrand is the support " +
		"function of S at the unit direction times dθ / 2. The width of {depth_site(&1)} is " +
		"the angular mass of the sector. S is finite and nonempty wherever the width is read.",
})}

// SectorRearConeDef — the rear cone of a sector: the points of the plane
// whose temperature is at most zero at every slope of the sector.
var SectorRearConeDef = sectorRearConeDefThm{family.Define(registry.DefEntry{
	Name:  "SectorRearConeDef",
	Key:   "prop_f062b22e9ad6892",
	Const: "sector_rear_cone",
	Type:  "prod(real, real) → set(num → real)",
	Equations: []string{
		"∀I:prod(real, real). " +
			"    sector_rear_cone(I) = " +
			"    {v:num → real | " +
			"        v ∈ vec_plane ∧ (∀s:real. fst(I) ≤ s ∧ s ≤ snd(I) ⇒ ⟪v, slope_direction(s)⟫_2 ≤ &0)}",
	},
	Deps: []registry.EntryLike{SlopeDirectionDef},
})}

// SectorRearSideDef — the part of one side of the square [-r, r]² in the
// rear cone of a sector: the side is the points whose coordinate i is c,
// with c one of r and -r.
var SectorRearSideDef = sectorRearSideDefThm{family.Define(registry.DefEntry{
	Name:  "SectorRearSideDef",
	Key:   "prop_70c8a11785c0b793",
	Const: "sector_rear_side",
	Type:  "prod(real, real) → real → num → real → set(num → real)",
	Equations: []string{
		"∀I:prod(real, real). ∀r:real. ∀i:num. ∀c:real. " +
			"    sector_rear_side(I, r, i, c) = " +
			"    {v:num → real | v ∈ sector_rear_cone(I) ∧ v(i) = c ∧ |v(1 - i)| ≤ r}",
	},
	Deps: []registry.EntryLike{SectorRearConeDef},
})}

// SectorRearPointsDef — the rear points of a sector at the radius r: on
// each of the four sides of the square [-r, r]², the end points of the
// segment in which the side meets the rear cone.
var SectorRearPointsDef = sectorRearPointsDefThm{family.Define(registry.DefEntry{
	Name:  "SectorRearPointsDef",
	Key:   "prop_467b84ccde19692c",
	Const: "sector_rear_points",
	Type:  "prod(real, real) → real → set(num → real)",
	Equations: []string{
		"∀I:prod(real, real). ∀r:real. " +
			"    sector_rear_points(I, r) = " +
			"    {v:num → real | " +
			"        ∃i:num. ∃c:real. " +
			"            i < 2 ∧ " +
			"            (c = r ∨ c = -r) ∧ " +
			"            v ∈ sector_rear_side(I, r, i, c) ∧ " +
			"            (∀u w:(num → real). ∀t:real. " +
			"                u ∈ sector_rear_side(I, r, i, c) ∧ " +
			"                w ∈ sector_rear_side(I, r, i, c) ∧ " +
			"                &0 < t ∧ " +
			"                t < &1 ∧ " +
			"                (∀k:num. v(k) = (&1 - t) * u(k) + t * w(k)) ⇒ " +
			"                u = w)}",
	},
	Deps: []registry.EntryLike{SectorRearSideDef},
	Reading: "A point of the segment is an end point when it lies strictly between no two distinct " +
		"points of the segment. At a positive radius the set is finite, has at most eight points and is " +
		"the radius times the set at radius one; the foot (0, -r) of the vertical lies in its convex hull.",
})}
