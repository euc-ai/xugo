// vertical_axis.go — the points of the vertical axis lie in the plane.
//
// Far enough down the vertical axis a point lies in the rear cone of a sector from each of finitely
// many points of the plane, and finitely many sectors lie within one.
//
// The width of the origin with the foot of the vertical at a radius.
//
// The foot of the vertical and the rear points at a smaller radius add no width to the origin with
// the rear points of a sector.

package plane_sector

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// DepthSiteInPlane — the point (0, t) of the vertical axis lies in the plane: its coordinates
// vanish from the index 2 on.
var DepthSiteInPlane = depthSiteInPlaneThm{family.Add(registry.ProofEntry{
	Name: "DepthSiteInPlane",
	Key:  "prop_f522c70812502b1b",
	Build: family.Theorem("∀t:real. depth_site(t) ∈ vec_plane",
		func(a *Argument, t *Expr[Real]) {
			a.Show(
				"(0, t) vanishes from the index 2 on",
				Unfold(DepthSiteDef),
				ByArith(vec_space.VecDef))
		}),
})}

// DepthSiteBelowPoint — far enough down the vertical axis, the point (0, c) lies in the rear cone
// of a sector I from a point z of the plane: its temperature less z's at the slope s is
// c − z(1) − z(0)·s, at most zero at both ends of I once c is below z(1) + z(0)·s there, and so
// across I, the product z(0)·s lying between its values at the ends.
var DepthSiteBelowPoint = depthSiteBelowPointThm{family.Add(registry.ProofEntry{
	Name: "DepthSiteBelowPoint",
	Key:  "prop_8684683ce0ec6fb",
	Build: family.Theorem(Statement{
		Binders:    "∀I:prod(real, real). ∀z:(num → real).",
		Hypotheses: []string{"z ∈ vec_plane"},
		Conclusion: "∃b:real. ∀c:real. c ≤ b ⇒ (λk:num. depth_site(c, k) - z(k)) ∈ sector_rear_cone(I)",
	}, func(a *Argument, I *Expr[Prod[Real, Real]], z *Arrow[Nat, Real], inPlane Fact) {
		a.Take(a.TermAs[Real]("min(z(1) + z(0) * fst(I), z(1) + z(0) * snd(I))"))
		a.FixAs[Real]("c")
		low := a.Assume()
		vanish := a.Have(
			"past the second coordinate both (0, c) and z vanish",
			"∀i:num. 2 ≤ i ⇒ depth_site(c, i) - z(i) = &0",
			Unfold(DepthSiteDef),
			ByArith(inPlane, At(vec_space.VecDef.Inst[Real](), a.TermAs[Real]("&0"), a.TermAs[Nat]("2"), z)))
		plane := a.Have(
			"so (0, c) − z lies in the plane",
			"(λk:num. depth_site(c, k) - z(k)) ∈ vec_plane",
			By(vanish, vec_space.VecDef))
		cool := a.Have(
			"across I its temperature is at most zero",
			"∀s:real. fst(I) ≤ s ∧ s ≤ snd(I) ⇒ ⟪λk:num. depth_site(c, k) - z(k), slope_direction(s)⟫_2 ≤ &0",
			Derive(func(b *Argument) {
				s := b.FixAs[Real]("s")
				ends := b.Conjuncts(
					b.Assume(),
					"s is past the left end of I",
					"and before its right end")
				b.Show(
					"the temperature is c − z(1) − z(0)·s, and z(0)·s lies between its values at the ends of I",
					Unfold(DepthSiteDef),
					Unfold(SlopeDirectionDef),
					ByArith(
						low,
						ends[0],
						ends[1],
						finite_polyhedra.PlaneDotCoordinates.At(
							b.TermAs[Fun[Nat, Real]]("λk:num. COND(k = 1, c, &0) - z(k)"),
							b.TermAs[Fun[Nat, Real]]("λi:num. COND(i = 0, s, COND(i = 1, &1, &0))")),
						real_order_ring.LessEqMulLeft.At(b.TermAs[Real]("z(0)"), b.TermAs[Real]("fst(I)"), s),
						real_order_ring.LessEqMulLeft.At(b.TermAs[Real]("-z(0)"), s, b.TermAs[Real]("snd(I)"))))
			}))
		a.Show(
			"so it lies in the rear cone of I",
			Unfold(SectorRearConeDef),
			BySets(cool, plane))
	}),
})}

// DepthSiteBelowPoints — far enough down the vertical axis, the point (0, c) lies in the rear cone
// of a sector I from each of the points z(j), j < m, of the plane: by induction on m, the height
// for the first m points and the height below z(m) (DepthSiteBelowPoint) give their minimum.
var DepthSiteBelowPoints = depthSiteBelowPointsThm{family.Add(registry.ProofEntry{
	Name: "DepthSiteBelowPoints",
	Key:  "prop_42095bc42de60ef4",
	Build: family.Theorem(Statement{
		Binders:    "∀I:prod(real, real). ∀m:num. ∀z:(num → num → real).",
		Hypotheses: []string{"∀j:num. j < m ⇒ z(j) ∈ vec_plane"},
		Conclusion: "∃a:real. ∀c:real. ∀j:num. " +
			"    c ≤ a ∧ j < m ⇒ (λk:num. depth_site(c, k) - z(j, k)) ∈ sector_rear_cone(I)",
	}, func(arg *Argument, I *Expr[Prod[Real, Real]], m *Expr[Nat], z *Arrow2[Nat, Nat, Real]) {
		arg.Induct(m)
		arg.Base(
			"with no point every height will do",
			func(b *Argument) {
				b.Assume()
				b.Take(b.TermAs[Real]("&0"))
				b.Show(
					"no number is below zero",
					ByArith())
			})
		arg.Step(
			"one more point lowers the height to the one below it",
			func(b *Argument, fewer Fact) {
				inPlane := b.Assume()
				_, first := b.UnpackAs[Real](
					b.Have(
						"the first m points have a height",
						"∃a:real. ∀c:real. ∀j:num. "+
							"    c ≤ a ∧ j < m ⇒ (λk:num. depth_site(c, k) - z(j, k)) ∈ sector_rear_cone(I)",
						ByArith(inPlane, fewer)),
					"a")
				_, last := b.UnpackAs[Real](
					b.Have(
						"and so has the point z(m)",
						"∃b:real. ∀c:real. c ≤ b ⇒ (λk:num. depth_site(c, k) - z(m, k)) ∈ sector_rear_cone(I)",
						ByArith(inPlane.At(m), At(DepthSiteBelowPoint, I, b.TermAs[Fun[Nat, Real]]("z(m)")))),
					"b")
				b.Take(b.TermAs[Real]("min(a, b)"))
				c := b.FixAs[Real]("c")
				j := b.FixAs[Nat]("j")
				below := b.Assume()
				b.Show(
					"a point before z(m) is below the first height, and z(m) itself below the second",
					ByArith(first.At(c, j), last.At(c), below))
			})
	}),
})}

// SectorsWithinOne — finitely many sectors lie within one sector of positive length: by induction,
// the sector holding the first n is widened to hold the next, its left end lowered to the next
// sector's and its right end raised to it where they lie beyond.
var SectorsWithinOne = sectorsWithinOneThm{family.Add(registry.ProofEntry{
	Name: "SectorsWithinOne",
	Key:  "prop_c91e26c93989abf2",
	Build: family.Theorem(
		"∀n:num. ∀s:(num → prod(real, real)). ∃I:prod(real, real). "+
			"    fst(I) < snd(I) ∧ (∀i:num. i < n ⇒ sector_within(s(i), I))",
		func(arg *Argument, n *Expr[Nat], s *Arrow[Nat, Prod[Real, Real]]) {
			arg.Induct(n)
			arg.Base(
				"with no sector, the sector from zero to one",
				func(b *Argument) {
					b.Take(b.TermAs[Prod[Real, Real]]("(&0, &1)"))
					b.Show(
						"it runs from zero to one",
						ByArith(pairs.Fst, pairs.Snd))
				})
			arg.Step(
				"the sector holding the first n, widened to hold s(n)",
				func(b *Argument, fewer Fact) {
					I, holding := b.UnpackAs[Prod[Real, Real]](fewer, "I")
					parts := b.Conjuncts(
						holding,
						"I has positive length",
						"and holds the first n sectors")
					wider := b.TermAs[Prod[Real, Real]]("(min(fst(I), fst(s(n))), max(snd(I), snd(s(n))))")
					b.Take(wider)
					length := b.Have(
						"the widened sector has positive length",
						"fst((min(fst(I), fst(s(n))), max(snd(I), snd(s(n))))) < "+
							"snd((min(fst(I), fst(s(n))), max(snd(I), snd(s(n)))))",
						ByArith(parts[0], pairs.Fst, pairs.Snd))
					holds := b.Have(
						"and holds the first n + 1 sectors",
						"∀i:num. i < suc(n) ⇒ sector_within(s(i), (min(fst(I), fst(s(n))), max(snd(I), snd(s(n)))))",
						Derive(func(c *Argument) {
							i := c.FixAs[Nat]("i")
							counted := c.Assume()
							c.Cases(c.TermAs[Bool]("i < n"))
							c.When(
								"one of the first n lies within I, which lies within the widened sector",
								func(d *Argument, before Fact) {
									d.Show(
										"its ends lie between those of the widened sector",
										ByArith(
											parts[1].At(i),
											before,
											pairs.Fst,
											pairs.Snd,
											SectorWithinDef.At(d.TermAs[Prod[Real, Real]]("s(i)"), I),
											SectorWithinDef.At(d.TermAs[Prod[Real, Real]]("s(i)"), wider)))
								})
							c.Otherwise(
								"the new sector s(n) lies within it by its construction",
								func(d *Argument, notBefore Fact) {
									last := d.Have(
										"i is n",
										"i = n",
										ByArith(notBefore, counted))
									d.Show(
										"the widened sector reaches the ends of s(n)",
										ByArith(last, pairs.Fst, pairs.Snd, SectorWithinDef.At(d.TermAs[Prod[Real, Real]]("s(n)"), wider)))
								})
						}))
					b.Show(
						"the widened sector has positive length and holds the first n + 1 sectors",
						By(length, holds))
				})
		}),
})}

// PlaneFootWidth — for r ≥ 0 the width of the origin with the point (0, -r) of the vertical axis is
// r: the width of two points is their distance, and the distance of the origin and (0, -r) is the
// square root of r², which is r.
var PlaneFootWidth = planeFootWidthThm{family.Add(registry.ProofEntry{
	Name: "PlaneFootWidth",
	Key:  "prop_d2fd7ca752386573",
	Build: family.Theorem(Statement{
		Binders:    "∀r:real.",
		Hypotheses: []string{"&0 ≤ r"},
		Conclusion: "plane_width({λk:num. &0, depth_site(-r)}) = r",
	}, func(a *Argument, r *Expr[Real], nonneg Fact) {
		distance := a.Have(
			"the origin and (0, -r) differ by -r in the second coordinate alone",
			"dist⟨2⟩(λk:num. &0, depth_site(-r)) = real_sqrt(r ^ 2)",
			Simp(
				Fwd(euclidean.VecDistDef),
				Fwd(euclidean.VecNormDef),
				Fwd(finite_polyhedra.PlaneDotCoordinates),
				Fwd(DepthSiteDef),
				Fwd(vec_space.VecSubDef)),
			ByArith())
		a.Show(
			"the width of the two points is their distance, the nonnegative root r of r²",
			By(
				distance,
				nonneg,
				tensor_mean_width.PlanePairWidth.At(
					a.TermAs[Fun[Nat, Real]]("λk:num. &0"), a.TermAs[Fun[Nat, Real]]("depth_site(-r)")),
				real_sqrt.SqrtUnique.At(a.TermAs[Real]("r ^ 2"), r)))
	}),
})}

// SectorRearFootWidth — the origin with the rear points of a sector at the radius r keeps its
// width when the foot (0, -r) and the rear points at a radius s ≤ r join it. The foot has the
// temperature -r at every slope, so it lies on the bottom side of the square within the rear
// cone, between two rear points at r (SectorRearSideSpan); a rear point at s is s times a rear
// point at the radius one (SectorRearPointsScale), so the share s / r of the way from the origin
// to a rear point at r; and points on segments between points of a finite set add no width
// (tensor_mean_width.PlaneWidthSegmentPoints).
var SectorRearFootWidth = sectorRearFootWidthThm{family.Add(registry.ProofEntry{
	Name: "SectorRearFootWidth",
	Key:  "prop_5649989ca3c3a465",
	Build: family.Theorem(Statement{
		Binders: "∀I:prod(real, real). ∀r s:real.",
		Hypotheses: []string{
			"&0 < s",
			"s ≤ r",
		},
		Conclusion: "plane_width( " +
			"    {λk:num. &0, depth_site(-r)} ∪ sector_rear_points(I, s) ∪ sector_rear_points(I, r)) = " +
			"plane_width(«base»)",
		Abbrev: Abbrev{
			{Name: "base", Text: "{λk:num. &0} ∪ sector_rear_points(I, r)"},
			{Name: "inner", Text: "{depth_site(-r)} ∪ sector_rear_points(I, s)"},
		},
	}, func(a *Argument, I *Expr[Prod[Real, Real]], r, s *Expr[Real], positive, below Fact) {
		origin := a.TermAs[Fun[Nat, Real]]("λk:num. &0")
		foot := a.TermAs[Fun[Nat, Real]]("depth_site(-r)")
		depth := a.TermAs[Real]("-r")
		rearR := a.TermAs[Set[Fun[Nat, Real]]]("sector_rear_points(I, r)")
		rearS := a.TermAs[Set[Fun[Nat, Real]]]("sector_rear_points(I, s)")
		radius := a.Have(
			"the radius r is positive",
			"&0 < r",
			ByArith(positive, below))
		coordinates := a.Have(
			"the foot is the point (0, -r)",
			"depth_site(-r)(1) = -r ∧ depth_site(-r)(0) = &0",
			Simp(Fwd(DepthSiteDef)),
			ByArith())
		slopes := a.Have(
			"the direction of the slope t is (t, 1)",
			"∀t:real. slope_direction(t)(0) = t ∧ slope_direction(t)(1) = &1",
			Simp(Fwd(SlopeDirectionDef)),
			ByArith())
		cold := a.Have(
			"the temperature of the foot is -r at every slope",
			"∀t:real. ⟪depth_site(-r), slope_direction(t)⟫_2 ≤ &0",
			Derive(func(b *Argument) {
				t := b.FixAs[Real]("t")
				b.Show(
					"the foot has no first coordinate, and the direction's second is one",
					ByArith(
						slopes.At(t),
						below,
						positive,
						coordinates,
						finite_polyhedra.PlaneDotCoordinates.At(foot, b.TermAs[Fun[Nat, Real]]("slope_direction(t)"))))
			}))
		inCone := a.Have(
			"so the foot lies in the rear cone",
			"depth_site(-r) ∈ sector_rear_cone(I)",
			Simp(Fwd(SectorRearConeDef)),
			BySets(cold, At(DepthSiteInPlane, depth)))
		onSide := a.Have(
			"on the bottom side of the square",
			"depth_site(-r) ∈ sector_rear_side(I, r, 1, -r)",
			Simp(Fwd(SectorRearSideDef)),
			ByArith(inCone, coordinates, below, positive))
		between := a.Have(
			"the foot and every rear point at s lie on a segment between two points of the base",
			Statement{
				Binders:    "∀v:(num → real).",
				Hypotheses: []string{"v ∈ «inner»"},
				Conclusion: "∃u w:(num → real). ∃t:real. " +
					"    u ∈ «base» ∧ w ∈ «base» ∧ &0 ≤ t ∧ t ≤ &1 ∧ (∀k:num. v(k) = (&1 - t) * u(k) + t * w(k))",
			},
			Derive(func(b *Argument) {
				b.FixAs[Fun[Nat, Real]]("v")
				inInner := b.Assume()
				b.Cases(b.Term("v = depth_site(-r)"))
				b.When(
					"the foot lies between two rear points at r",
					func(c *Argument, isFoot Fact) {
						span := c.Have(
							"a point of a side of the square within the rear cone lies between two rear points",
							"∃u w:(num → real). ∃t:real. "+
								"    u ∈ sector_rear_points(I, r) ∧ "+
								"    w ∈ sector_rear_points(I, r) ∧ "+
								"    &0 ≤ t ∧ "+
								"    t ≤ &1 ∧ "+
								"    (∀k:num. depth_site(-r)(k) = (&1 - t) * u(k) + t * w(k))",
							ByArith(onSide, At(SectorRearSideSpan, I, r, depth, c.TermAs[Nat]("1"), foot)))
						c.Show(
							"and the rear points at r are points of the base",
							BySets(span, isFoot))
					})
				b.Otherwise(
					"a rear point at s lies between the origin and a rear point at r",
					func(c *Argument, notFoot Fact) {
						atS := c.Have(
							"a point of the inner set other than the foot is a rear point at s",
							"v ∈ sector_rear_points(I, s)",
							BySets(notFoot, inInner))
						_, scaled := c.ObtainAs[Fun[Nat, Real]](
							"it is s times a rear point q at the radius one",
							"∃q:(num → real). q ∈ sector_rear_points(I, &1) ∧ v = (λk:num. s * q(k))",
							BySets(atS, positive, SectorRearPointsScale.At(I, s)))
						unit := c.Conjuncts(
							scaled,
							"q is a rear point at the radius one",
							"v is s times q")
						atR := c.Have(
							"r times q is a rear point at r",
							"(λk:num. r * q(k)) ∈ sector_rear_points(I, r)",
							BySets(unit[0], radius, SectorRearPointsScale.At(I, r)))
						c.Take(origin)
						c.Take(c.TermAs[Fun[Nat, Real]]("λk:num. r * q(k)"))
						c.Take(c.TermAs[Real]("s / r"))
						ends := c.Have(
							"the origin and r times q are points of the base",
							"(λk:num. &0) ∈ «base» ∧ (λk:num. r * q(k)) ∈ «base»",
							BySets(atR))
						share := c.Have(
							"the share s / r lies between zero and one",
							"&0 ≤ s / r ∧ s / r ≤ &1",
							ByArith(below, radius, positive))
						pointwise := c.Have(
							"coordinate by coordinate v is s times q",
							"∀k:num. v(k) = s * q(k)",
							unit[1].Rw(),
							Basic())
						mixed := c.Have(
							"which is the share s / r of r times q",
							"∀k:num. v(k) = (&1 - s / r) * &0 + s / r * (r * q(k))",
							Derive(func(d *Argument) {
								k := d.FixAs[Nat]("k")
								d.Show(
									"s / r times r is s",
									ByArith(pointwise.At(k), radius))
							}))
						c.Show(
							"so v lies on the segment from the origin to r times q",
							By(ends, share, mixed))
					})
			}))
		finite := a.Have(
			"the base and the inner set are finite, a sector having finitely many rear points",
			"finite(«base») ∧ finite(«inner»)",
			By(
				SectorRearPointsFinite.At(I, r),
				SectorRearPointsFinite.At(I, s),
				finite_set.FiniteSing.At(origin),
				finite_set.FiniteSing.At(foot),
				finite_set.FiniteUnion.At(a.TermAs[Set[Fun[Nat, Real]]]("{λk:num. &0}"), rearR),
				finite_set.FiniteUnion.At(a.TermAs[Set[Fun[Nat, Real]]]("{depth_site(-r)}"), rearS)))
		nonempty := a.Have(
			"the base holds the origin",
			"«base» ≠ ∅",
			BySets())
		regroup := a.Have(
			"the set on the left is the base with the inner set",
			"{λk:num. &0, depth_site(-r)} ∪ sector_rear_points(I, s) ∪ sector_rear_points(I, r) = "+
				"«base» ∪ «inner»",
			BySets())
		a.Show(
			"points on segments between points of the base add no width to it",
			By(
				regroup,
				finite,
				nonempty,
				between,
				At(
					tensor_mean_width.PlaneWidthSegmentPoints,
					a.TermAs[Set[Fun[Nat, Real]]]("«base»"),
					a.TermAs[Set[Fun[Nat, Real]]]("«inner»"))))
	}),
})}
