// rear_points.go — the rear points of a sector at a radius: finitely many points of the plane, off
// the origin at a positive radius, scaling with the radius as does the width of the origin with
// them; at the radius one there is one, and each lies in the rear cone, whose two edges are given,
// with a coordinate r or −r; and the support of the rear points at the radius one is positive in a
// direction off the slopes of the sector and negative strictly inside them.

package plane_sector

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// SectorRearPointsFinite — a sector has finitely many rear points at every
// radius. On a side of the square the points of the plane are told apart by
// their other coordinate. An end point of the part of a side in the rear cone
// has no point of that part beyond it on one of the two sides: with a point
// below it and a point above it, it would lie strictly between two distinct
// points of the part. So the end points of a side are its highest or its
// lowest points, at most one of each, and there are four sides.
var SectorRearPointsFinite = sectorRearPointsFiniteThm{family.Add(registry.ProofEntry{
	Name: "SectorRearPointsFinite",
	Key:  "prop_5f1db5181680ad5c",
	Reading: "The rear points of a sector at a radius are " +
		"finitely many: at most two on each side of the square.",
	Build: family.Sections(Statement{
		Binders:    "∀I:prod(real, real). ∀r:real.",
		Conclusion: "finite(sector_rear_points(I, r))",
		Abbrev: Abbrev{
			{Name: "ends", Text: "λi:num. λc:real. " +
				"    {v:num → real | " +
				"        v ∈ sector_rear_side(I, r, i, c) ∧ " +
				"        (∀u w:(num → real). ∀t:real. " +
				"            u ∈ sector_rear_side(I, r, i, c) ∧ " +
				"            w ∈ sector_rear_side(I, r, i, c) ∧ " +
				"            &0 < t ∧ " +
				"            t < &1 ∧ " +
				"            (∀k:num. v(k) = (&1 - t) * u(k) + t * w(k)) ⇒ " +
				"            u = w)}"},
			{Name: "highest", Text: "λi:num. λc:real. " +
				"    {v:num → real | " +
				"        v ∈ sector_rear_side(I, r, i, c) ∧ " +
				"        (∀u:(num → real). u ∈ sector_rear_side(I, r, i, c) ⇒ u(1 - i) ≤ v(1 - i))}"},
			{Name: "lowest", Text: "λi:num. λc:real. " +
				"    {v:num → real | " +
				"        v ∈ sector_rear_side(I, r, i, c) ∧ " +
				"        (∀u:(num → real). u ∈ sector_rear_side(I, r, i, c) ⇒ v(1 - i) ≤ u(1 - i))}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		between := ctx.Lemma(Statement{
			Binders: "∀i:num. ∀c:real. ∀u v w:(num → real).",
			Hypotheses: []string{
				"i < 2",
				"u ∈ vec_plane",
				"v ∈ vec_plane",
				"w ∈ vec_plane",
				"u(i) = c",
				"v(i) = c",
				"w(i) = c",
				"u(1 - i) < v(1 - i)",
				"v(1 - i) < w(1 - i)",
			},
			Conclusion: "∃t:real. &0 < t ∧ t < &1 ∧ ∀k:num. v(k) = (&1 - t) * u(k) + t * w(k)",
		}, func(
			a *Argument,
			i *Expr[Nat],
			c *Expr[Real],
			u, v, w *Arrow[Nat, Real],
			index, uPlane, vPlane, wPlane, uLine, vLine, wLine, below, above Fact,
		) {
			t, share := a.LetAs[Real]("t", "(v(1 - i) - u(1 - i)) / (w(1 - i) - u(1 - i))")
			a.Take(t)
			bounds := a.Have(
				"v lies strictly between u and w, so t lies strictly between 0 and 1",
				"&0 < t ∧ t < &1",
				ByArith(share, below, above))
			pointwise := a.Have(
				"v is the point at t of the segment from u to w, coordinate by coordinate",
				"∀k:num. v(k) = (&1 - t) * u(k) + t * w(k)",
				Derive(func(b *Argument) {
					k := b.FixAs[Nat]()
					b.Cases(Equal(k, i))
					b.When(
						"at the coordinate i the three points read c",
						func(d *Argument, atI Fact) {
							d.Show(
								"and so does the point at t",
								atI.Rw(),
								ByArith(uLine, vLine, wLine))
						})
					b.Otherwise(
						"at another coordinate",
						func(d *Argument, offI Fact) {
							d.Cases(d.Term("k = 1 - i"))
							d.When(
								"at the coordinate 1 - i, t is the share of the way from u to w",
								func(e *Argument, other Fact) {
									e.Show(
										"which places v",
										other.Rw(),
										ByArith(share, below, above))
								})
							d.Otherwise(
								"past the two coordinates of the plane",
								func(e *Argument, past Fact) {
									zero := e.Have(
										"the three points vanish",
										"u(k) = &0 ∧ v(k) = &0 ∧ w(k) = &0",
										ByArith(offI, past, index, uPlane, vPlane, wPlane, vec_space.VecDef))
									e.Show(
										"and so does the point at t",
										ByArith(zero))
								})
						})
				}))
			a.Show(
				"both",
				By(bounds, pointwise))
		})
		sameCoordinate := ctx.Lemma(Statement{
			Binders: "∀i:num. ∀c:real. ∀u v:(num → real).",
			Hypotheses: []string{
				"i < 2",
				"u ∈ vec_plane",
				"v ∈ vec_plane",
				"u(i) = c",
				"v(i) = c",
				"u(1 - i) = v(1 - i)",
			},
			Conclusion: "u = v",
		}, func(
			a *Argument,
			i *Expr[Nat],
			c *Expr[Real],
			u, v *Arrow[Nat, Real],
			index, uPlane, vPlane, uLine, vLine, other Fact,
		) {
			agree := a.Have(
				"u and v agree at both coordinates, one of which is i and the other 1 - i",
				"u(0) = v(0) ∧ u(1) = v(1)",
				Derive(func(b *Argument) {
					b.Cases(b.Term("i = 0"))
					b.When(
						"i is the first coordinate, where both read c, and 1 - i the second",
						func(d *Argument, atZero Fact) {
							d.Show(
								"so they agree at both",
								ByArith(atZero, uLine, vLine, other))
						})
					b.Otherwise(
						"i is the second coordinate, where both read c, and 1 - i the first",
						func(d *Argument, later Fact) {
							atOne := d.Have(
								"i is one",
								"i = 1",
								ByArith(later, index))
							d.Show(
								"so they agree at both",
								ByArith(atOne, uLine, vLine, other))
						})
				}))
			a.Show(
				"two points of the plane with the same two coordinates are equal",
				By(uPlane, vPlane, agree, euclidean.PlaneExtensionality))
		})
		return ctx.Theorem(headline, func(a *Argument, I *Expr[Prod[Real, Real]], r *Expr[Real]) {
			sidePoints := a.Have(
				"a point of a side lies in the plane and has the side's coordinate",
				"∀i:num. ∀c:real. ∀v:(num → real). v ∈ sector_rear_side(I, r, i, c) ⇒ v ∈ vec_plane ∧ v(i) = c",
				Simp(Fwd(SectorRearSideDef), Fwd(SectorRearConeDef)),
				BySets())
			extreme := a.Have(
				"an end point of a side is a highest or a lowest point of it",
				Statement{
					Binders:    "∀i:num. ∀c:real. ∀v:(num → real).",
					Hypotheses: []string{"i < 2", "v ∈ «ends»(i, c)"},
					Conclusion: "v ∈ «highest»(i, c) ∨ v ∈ «lowest»(i, c)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]()
					c := b.FixAs[Real]()
					v := b.FixAs[Fun[Nat, Real]]()
					endPoint := b.Assume()
					parts := b.Conjuncts(
						endPoint,
						"i is a coordinate of the plane",
						"v is an end point")
					index := parts[0]
					unpacked := b.Have(
						"v is a point of the side strictly between no two distinct points of it",
						"v ∈ sector_rear_side(I, r, i, c) ∧ "+
							"(∀u w:(num → real). ∀t:real. "+
							"    u ∈ sector_rear_side(I, r, i, c) ∧ "+
							"    w ∈ sector_rear_side(I, r, i, c) ∧ "+
							"    &0 < t ∧ "+
							"    t < &1 ∧ "+
							"    (∀k:num. v(k) = (&1 - t) * u(k) + t * w(k)) ⇒ "+
							"    u = w)",
						BySets(parts[1]))
					b.Cases(b.Term("∀u:(num → real). u ∈ sector_rear_side(I, r, i, c) ⇒ u(1 - i) ≤ v(1 - i)"))
					b.When(
						"no point of the side lies above v",
						func(d *Argument, top Fact) {
							d.Show(
								"so v is a highest point",
								BySets(top, unpacked))
						})
					b.Otherwise(
						"some point w of the side lies above v",
						func(d *Argument, notTop Fact) {
							w, above := d.ObtainAs[Fun[Nat, Real]](
								"a point of the side above v",
								"∃w:(num → real). w ∈ sector_rear_side(I, r, i, c) ∧ ¬(w(1 - i) ≤ v(1 - i))",
								By(notTop),
								Named("w"))
							strictly := d.Have(
								"w lies strictly above v",
								"v(1 - i) < w(1 - i)",
								ByArith(above))
							low := d.Have(
								"then no point of the side lies below v",
								"∀u:(num → real). u ∈ sector_rear_side(I, r, i, c) ⇒ v(1 - i) ≤ u(1 - i)",
								Derive(func(e *Argument) {
									u := e.FixAs[Fun[Nat, Real]]()
									inSide := e.Assume()
									e.Cases(e.Term("u(1 - i) < v(1 - i)"))
									e.When(
										"a point u below v would put v strictly between u and w",
										func(f *Argument, belowV Fact) {
											same := f.Have(
												"so u and w are one point",
												"u = w",
												By(
													sidePoints.At(i, c, u),
													sidePoints.At(i, c, v),
													sidePoints.At(i, c, w),
													index,
													inSide,
													belowV,
													above,
													strictly,
													unpacked,
													At(between, i, c, u, v, w)))
											f.Show(
												"and u lies above v as w does",
												same.Rw(),
												ByArith(strictly))
										})
									e.Otherwise(
										"u is not below v",
										func(f *Argument, notBelow Fact) {
											f.Show(
												"so it lies above or at v",
												ByArith(notBelow))
										})
								}))
							d.Show(
								"so v is a lowest point",
								BySets(low, unpacked))
						})
				}))
			single := a.Have(
				"a set of points of a side that share the other coordinate is finite, having at most one point",
				Statement{
					Binders: "∀i:num. ∀c:real. ∀X:set(num → real).",
					Hypotheses: []string{
						"i < 2",
						"X ⊆ sector_rear_side(I, r, i, c)",
						"∀p q:(num → real). p ∈ X ∧ q ∈ X ⇒ p(1 - i) = q(1 - i)",
					},
					Conclusion: "finite(X)",
				},
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]()
					c := b.FixAs[Real]()
					b.FixAs[Set[Fun[Nat, Real]]]()
					assumed := b.Assume()
					parts := b.Conjuncts(
						assumed,
						"i is a coordinate of the plane",
						"X lies on the side",
						"the points of X share the other coordinate")
					b.Cases(b.Term("X = ∅"))
					b.When(
						"the empty set is finite",
						func(d *Argument, empty Fact) {
							d.Show(
								"X is empty",
								By(Normalized, empty, finite_set.FiniteRules))
						})
					b.Otherwise(
						"X has a point p",
						func(d *Argument, nonempty Fact) {
							p, inX := d.ObtainAs[Fun[Nat, Real]](
								"a point of X",
								"∃p:(num → real). p ∈ X",
								BySets(nonempty),
								Named("p"))
							only := d.Have(
								"every point of X is p, the two sharing both coordinates",
								"∀q:(num → real). q ∈ X ⇒ q = p",
								Derive(func(e *Argument) {
									q := e.FixAs[Fun[Nat, Real]]()
									qInX := e.Assume()
									onSide := e.Have(
										"p and q lie on the side",
										"p ∈ sector_rear_side(I, r, i, c) ∧ q ∈ sector_rear_side(I, r, i, c)",
										BySets(inX, qInX, parts[1]))
									e.Show(
										"q and p share both coordinates",
										By(
											parts[2].At(q, p),
											sidePoints.At(i, c, p),
											sidePoints.At(i, c, q),
											parts[0],
											inX,
											qInX,
											onSide,
											At(sameCoordinate, i, c, q, p)))
								}))
							within := d.Have(
								"so X lies in {p}",
								"X ⊆ {p}",
								BySets(only))
							d.Show(
								"a subset of a singleton is finite",
								By(within, finite_set.FiniteSing, finite_set.FiniteSubset))
						})
				}))
			finiteEnds := a.Have(
				"each side has finitely many end points",
				"∀i:num. ∀c:real. i < 2 ⇒ finite(«ends»(i, c))",
				Derive(func(b *Argument) {
					i := b.FixAs[Nat]()
					c := b.FixAs[Real]()
					index := b.Assume()
					highest := b.TermAs[Set[Fun[Nat, Real]]]("«highest»(i, c)")
					lowest := b.TermAs[Set[Fun[Nat, Real]]]("«lowest»(i, c)")
					highOrder := b.Have(
						"two highest points lie each at or above the other",
						Statement{
							Binders: "∀p q:(num → real).",
							Hypotheses: []string{
								"p ∈ «highest»(i, c)",
								"q ∈ «highest»(i, c)",
							},
							Conclusion: "q(1 - i) ≤ p(1 - i) ∧ p(1 - i) ≤ q(1 - i)",
						},
						BySets())
					highLevel := b.Have(
						"so they share the other coordinate",
						"∀p q:(num → real). p ∈ «highest»(i, c) ∧ q ∈ «highest»(i, c) ⇒ p(1 - i) = q(1 - i)",
						Derive(func(d *Argument) {
							p := d.FixAs[Fun[Nat, Real]]()
							q := d.FixAs[Fun[Nat, Real]]()
							both := d.Assume()
							d.Show(
								"each at or above the other",
								ByArith(highOrder.At(p, q), both))
						}))
					lowOrder := b.Have(
						"two lowest points lie each at or below the other",
						Statement{
							Binders: "∀p q:(num → real).",
							Hypotheses: []string{
								"p ∈ «lowest»(i, c)",
								"q ∈ «lowest»(i, c)",
							},
							Conclusion: "p(1 - i) ≤ q(1 - i) ∧ q(1 - i) ≤ p(1 - i)",
						},
						BySets())
					lowLevel := b.Have(
						"so they share the other coordinate",
						"∀p q:(num → real). p ∈ «lowest»(i, c) ∧ q ∈ «lowest»(i, c) ⇒ p(1 - i) = q(1 - i)",
						Derive(func(d *Argument) {
							p := d.FixAs[Fun[Nat, Real]]()
							q := d.FixAs[Fun[Nat, Real]]()
							both := d.Assume()
							d.Show(
								"each at or below the other",
								ByArith(lowOrder.At(p, q), both))
						}))
					highFinite := b.Have(
						"a side has at most one highest point",
						"finite(«highest»(i, c))",
						BySets(highLevel, single.At(i, c, highest), index))
					lowFinite := b.Have(
						"and at most one lowest point",
						"finite(«lowest»(i, c))",
						BySets(lowLevel, single.At(i, c, lowest), index))
					split := b.Have(
						"its end points are highest or lowest points",
						"«ends»(i, c) ⊆ «highest»(i, c) ∪ «lowest»(i, c)",
						Simp(Fwd(set_basic.SubsetDef)),
						Derive(func(d *Argument) {
							v := d.FixAs[Fun[Nat, Real]]()
							end := d.Assume()
							d.Show(
								"by the extreme property of an end point",
								BySets(extreme.At(i, c, v), index, end))
						}))
					b.Show(
						"so they are finitely many",
						By(highFinite, lowFinite, split, finite_set.FiniteUnionImp, finite_set.FiniteSubset))
				}))
			sides := a.Have(
				"the end point sets of the four sides are finitely many",
				"finite({«ends»(i, c) | i, c | i ∈ {j:num | j < 2} ∧ c ∈ {r, -r}})",
				By(
					finite_set.FiniteProductDependent.At(
						a.TermAs[Fun2[Nat, Real, Set[Fun[Nat, Real]]]]("«ends»"),
						a.TermAs[Set[Nat]]("{j:num | j < 2}"),
						a.TermAs[Fun[Nat, Set[Real]]]("λi:num. {r, -r}")),
					num_segment.FiniteBelowStrict,
					finite_set.FiniteRules,
					finite_set.FiniteSing))
			eachFinite := a.Have(
				"and each is finite",
				"∀E:set(num → real). E ∈ {«ends»(i, c) | i, c | i ∈ {j:num | j < 2} ∧ c ∈ {r, -r}} ⇒ finite(E)",
				Derive(func(b *Argument) {
					b.FixAs[Set[Fun[Nat, Real]]]()
					member := b.Assume()
					i, c, named := b.Obtain2As[Nat, Real](
						"E is the set of end points of a side",
						"∃i:num. ∃c:real. i < 2 ∧ E = «ends»(i, c)",
						By(member),
						Named("i", "c"))
					b.Show(
						"which is finite",
						By(finiteEnds.At(i, c), named))
				}))
			cover := a.Have(
				"a rear point is an end point of one of the four sides",
				"sector_rear_points(I, r) ⊆ ⋃{«ends»(i, c) | i, c | i ∈ {j:num | j < 2} ∧ c ∈ {r, -r}}",
				Simp(Fwd(SectorRearPointsDef), Fwd(set_basic.SubsetDef)),
				Derive(func(b *Argument) {
					b.FixAs[Fun[Nat, Real]]()
					rear := b.Assume()
					side := b.Have(
						"x is an end point of a side",
						"∃i:num. ∃c:real. i < 2 ∧ (c = r ∨ c = -r) ∧ x ∈ «ends»(i, c)",
						BySets(rear))
					b.Show(
						"so it lies in the union",
						BySets(side))
				}))
			a.Show(
				"a subset of a finite union of finite sets",
				By(sides, eachFinite, cover, finite_set.FiniteUnions, finite_set.FiniteSubset))
		})
	}),
})}

// SectorRearPointsInPlane — the rear points of a sector at every radius are points of the plane: a
// rear point lies on a side of the square, inside the rear cone, a set of points of the plane.
var SectorRearPointsInPlane = sectorRearPointsInPlaneThm{family.Add(registry.ProofEntry{
	Name: "SectorRearPointsInPlane",
	Key:  "prop_ba841eb7012fad8e",
	Build: family.Theorem("∀I:prod(real, real). ∀r:real. sector_rear_points(I, r) ⊆ vec_plane",
		func(a *Argument, I *Expr[Prod[Real, Real]], r *Expr[Real]) {
			a.Show(
				"a rear point lies on a side, in the rear cone, a set of points of the plane",
				Simp(Fwd(SectorRearPointsDef), Fwd(SectorRearSideDef), Fwd(SectorRearConeDef)),
				BySets())
		}),
})}

// SectorRearPointsScaleIn — s times a rear point of a sector at the radius ρ is a rear point at the
// radius s·ρ, for s > 0. Scaling by s keeps the rear cone, a cone, and carries the side of the square
// of radius ρ at the coordinate value c into the side of radius s·ρ at s·c; scaling by 1/s carries
// it back. Two points of the side at s·c with s·w strictly between them are so s times two points
// of the side at c with w strictly between them, which w, an end point, makes one point.
var SectorRearPointsScaleIn = sectorRearPointsScaleInThm{family.Add(registry.ProofEntry{
	Name: "SectorRearPointsScaleIn",
	Key:  "prop_9cd8f61d7bbb2915",
	Build: family.Sections(Statement{
		Binders: "∀I:prod(real, real). ∀s ρ:real. ∀w:(num → real).",
		Hypotheses: []string{
			"&0 < s",
			"w ∈ sector_rear_points(I, ρ)",
		},
		Conclusion: "(λk:num. s * w(k)) ∈ sector_rear_points(I, s * ρ)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		coneScale := ctx.Lemma(Statement{
			Binders: "∀I:prod(real, real). ∀r:real. ∀w:(num → real).",
			Hypotheses: []string{
				"&0 < r",
				"w ∈ sector_rear_cone(I)",
			},
			Conclusion: "(λk:num. r * w(k)) ∈ sector_rear_cone(I)",
		}, func(
			a *Argument,
			I *Expr[Prod[Real, Real]],
			r *Expr[Real],
			w *Arrow[Nat, Real],
			positive, cone Fact,
		) {
			parts := a.Conjuncts(
				a.Unfolded(cone, SectorRearConeDef),
				"w lies in the plane",
				"its temperatures in the sector are at most zero")
			temperatures := a.Have(
				"the temperatures of r·w in the sector are r times those of w, so at most zero",
				"∀t:real. fst(I) ≤ t ∧ t ≤ snd(I) ⇒ ⟪λk:num. r * w(k), slope_direction(t)⟫_2 ≤ &0",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					inSector := b.Assume()
					b.Show(
						"r > 0 times a temperature at most zero",
						ByArith(
							parts[1].At(t),
							positive,
							inSector,
							tensor_mean_width.PlaneDotScale.At(r, w, b.TermAs[Fun[Nat, Real]]("slope_direction(t)")),
							real_order_ring.LessEqMulLeft.At(
								r,
								b.TermAs[Real]("⟪w, slope_direction(t)⟫_2"),
								b.TermAs[Real]("&0"))))
				}))
			a.Show(
				"r·w lies in the rear cone: it lies in the plane with w",
				Unfold(SectorRearConeDef),
				By(euclidean.PlaneScale.At(r, w), parts[0], temperatures))
		})
		sideScale := ctx.Lemma(Statement{
			Binders: "∀I:prod(real, real). ∀s ρ:real. ∀i:num. ∀c:real. ∀w:(num → real).",
			Hypotheses: []string{
				"&0 < s",
				"w ∈ sector_rear_side(I, ρ, i, c)",
			},
			Conclusion: "(λk:num. s * w(k)) ∈ sector_rear_side(I, s * ρ, i, s * c)",
		}, func(
			a *Argument,
			I *Expr[Prod[Real, Real]],
			s, ρ *Expr[Real],
			i *Expr[Nat],
			c *Expr[Real],
			w *Arrow[Nat, Real],
			positive, side Fact,
		) {
			a.Show(
				"multiplying by s > 0 keeps the rear cone and scales the coordinate i and the bound on the other",
				Simp(Fwd(SectorRearSideDef)),
				ByArith(
					positive,
					a.Unfolded(side, SectorRearSideDef),
					At(coneScale, I, s, w),
					real_sgn_abs.AbsMul.At(s, a.TermAs[Real]("w(1 - i)")),
					real_sgn_abs.AbsFixedIffNonneg.At(s)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			I *Expr[Prod[Real, Real]],
			s, ρ *Expr[Real],
			w *Arrow[Nat, Real],
			positive, rear Fact,
		) {
			i, c, endPoint := a.Unpack2As[Nat, Real](a.Unfolded(rear, SectorRearPointsDef), "i", "c")
			parts := a.Conjuncts(
				endPoint,
				"i is a coordinate of the plane",
				"c is ρ or -ρ",
				"w lies on the side at c",
				"w lies strictly between no two distinct points of the side")
			scaledEnd := a.Have(
				"s·w lies strictly between no two distinct points of the side of radius s·ρ at s·c",
				Statement{
					Binders: "∀u v:(num → real). ∀t:real.",
					Hypotheses: []string{
						"u ∈ sector_rear_side(I, s * ρ, i, s * c)",
						"v ∈ sector_rear_side(I, s * ρ, i, s * c)",
						"&0 < t",
						"t < &1",
						"∀k:num. s * w(k) = (&1 - t) * u(k) + t * v(k)",
					},
					Conclusion: "u = v",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[Nat, Real]]("u")
					v := b.FixAs[Fun[Nat, Real]]("v")
					t := b.FixAs[Real]("t")
					given := b.Conjuncts(
						b.Assume(),
						"u lies on the side",
						"v lies on the side",
						"t is positive",
						"t is below one",
						"s·w is the point at t between u and v")
					inverse := b.Have(
						"1/s is positive, and scaling by it undoes s on the radius and on the coordinate value",
						"&0 < &1 / s ∧ &1 / s * (s * ρ) = ρ ∧ &1 / s * (s * c) = c",
						ByArith(positive))
					undo := b.Have(
						"scaling by s undoes scaling by 1/s",
						"∀x:(num → real). (λk:num. s * (&1 / s * x(k))) = x",
						Derive(func(d *Argument) {
							d.FixAs[Fun[Nat, Real]]("x")
							d.Show(
								"coordinate by coordinate",
								Funext(),
								ByArith(positive))
						}))
					oneOverS := b.TermAs[Real]("&1 / s")
					sρ := b.TermAs[Real]("s * ρ")
					sc := b.TermAs[Real]("s * c")
					shrunk := b.Have(
						"u/s and v/s lie on the side of radius ρ at c",
						"(λk:num. &1 / s * u(k)) ∈ sector_rear_side(I, ρ, i, c) ∧ "+
							"(λk:num. &1 / s * v(k)) ∈ sector_rear_side(I, ρ, i, c)",
						By(
							inverse,
							given[0],
							given[1],
							At(sideScale, I, oneOverS, sρ, i, sc, u),
							At(sideScale, I, oneOverS, sρ, i, sc, v)))
					between := b.Have(
						"w is the point at t between u/s and v/s",
						"∀k:num. w(k) = (&1 - t) * (&1 / s * u(k)) + t * (&1 / s * v(k))",
						Derive(func(d *Argument) {
							k := d.FixAs[Nat]("k")
							d.Show(
								"divide the combination by s",
								ByArith(given[4].At(k), positive))
						}))
					same := b.Have(
						"so u/s = v/s, w being an end point of its side",
						"(λk:num. &1 / s * u(k)) = (λk:num. &1 / s * v(k))",
						By(
							parts[3].At(
								b.TermAs[Fun[Nat, Real]]("λk:num. &1 / s * u(k)"),
								b.TermAs[Fun[Nat, Real]]("λk:num. &1 / s * v(k)"),
								t),
							between,
							given[3],
							given[2],
							shrunk))
					b.Show(
						"and u = v",
						By(undo.At(u), undo.At(v), same))
				}))
			onSide := a.Have(
				"s·w lies on the side of radius s·ρ at s·c, and s·c is s·ρ or -(s·ρ)",
				"(λk:num. s * w(k)) ∈ sector_rear_side(I, s * ρ, i, s * c) ∧ (s * c = s * ρ ∨ s * c = -(s * ρ))",
				ByArith(positive, parts[2], parts[1], At(sideScale, I, s, ρ, i, c, w)))
			a.Show(
				"so s·w is a rear point at the radius s·ρ",
				Simp(Fwd(SectorRearPointsDef)),
				By(scaledEnd, parts[0], onSide))
		})
	}),
})}

// SectorRearPointsScaleUp — r times a rear point of a sector at the radius one is a rear point at the
// radius r, for r > 0: SectorRearPointsScaleIn at the radius one, r times one being r.
var SectorRearPointsScaleUp = sectorRearPointsScaleUpThm{family.Add(registry.ProofEntry{
	Name: "SectorRearPointsScaleUp",
	Key:  "prop_1aff82013d7d9a12",
	Build: family.Theorem(Statement{
		Binders: "∀I:prod(real, real). ∀r:real. ∀w:(num → real).",
		Hypotheses: []string{
			"&0 < r",
			"w ∈ sector_rear_points(I, &1)",
		},
		Conclusion: "(λk:num. r * w(k)) ∈ sector_rear_points(I, r)",
	}, func(
		a *Argument,
		I *Expr[Prod[Real, Real]],
		r *Expr[Real],
		w *Arrow[Nat, Real],
		positive, atOne Fact,
	) {
		a.Show(
			"w scaled by r is a rear point at the radius r times one",
			ByArith(positive, atOne, SectorRearPointsScaleIn.At(I, r, a.TermAs[Real]("&1"), w)))
	}),
})}

// SectorRearPointsScaleDown — for a rear point w of a sector at the radius r > 0, w/r is a rear point
// at the radius one: w/r is 1/r times w, and SectorRearPointsScaleIn at 1/r carries the radius r to
// 1/r times r, which is one.
var SectorRearPointsScaleDown = sectorRearPointsScaleDownThm{family.Add(registry.ProofEntry{
	Name: "SectorRearPointsScaleDown",
	Key:  "prop_67fa3d15d9427dbe",
	Build: family.Theorem(Statement{
		Binders: "∀I:prod(real, real). ∀r:real. ∀w:(num → real).",
		Hypotheses: []string{
			"&0 < r",
			"w ∈ sector_rear_points(I, r)",
		},
		Conclusion: "(λk:num. w(k) / r) ∈ sector_rear_points(I, &1)",
	}, func(
		a *Argument,
		I *Expr[Prod[Real, Real]],
		r *Expr[Real],
		w *Arrow[Nat, Real],
		positive, atR Fact,
	) {
		inverse := a.Have(
			"1/r is positive, and 1/r times r is one",
			"&0 < &1 / r ∧ &1 / r * r = &1",
			ByArith(positive))
		quotient := a.Have(
			"dividing w by r is multiplying it by 1/r",
			"(λk:num. w(k) / r) = (λk:num. &1 / r * w(k))",
			Funext(),
			ByArith(positive))
		a.Show(
			"1/r times the rear point w at the radius r",
			By(inverse, quotient, atR, SectorRearPointsScaleIn.At(I, a.TermAs[Real]("&1 / r"), r, w)))
	}),
})}

// SectorRearPointsScale — the rear points of a sector at a positive radius r are r times its rear
// points at the radius one: a rear point x at r is r times x/r, a rear point at the radius one
// (SectorRearPointsScaleDown), and r times a rear point at the radius one is a rear point at r
// (SectorRearPointsScaleUp).
var SectorRearPointsScale = sectorRearPointsScaleThm{family.Add(registry.ProofEntry{
	Name: "SectorRearPointsScale",
	Key:  "prop_938e7846211dd9d8",
	Build: family.Theorem(Statement{
		Binders:    "∀I:prod(real, real). ∀r:real.",
		Hypotheses: []string{"&0 < r"},
		Conclusion: "sector_rear_points(I, r) = {λk:num. r * w(k) | w | w ∈ sector_rear_points(I, &1)}",
	}, func(a *Argument, I *Expr[Prod[Real, Real]], r *Expr[Real], positive Fact) {
		a.Do(Simp(Fwd(set_basic.Extension)))
		x := a.FixAs[Fun[Nat, Real]]("x")
		a.Iff()
		a.Forward(
			"a rear point x at r is r times the rear point x/r at the radius one",
			func(b *Argument, rear Fact) {
				undo := b.Have(
					"x is r times x/r",
					"x = (λk:num. r * (x(k) / r))",
					Funext(),
					ByArith(positive))
				b.Show(
					"x/r is a rear point at the radius one",
					By(positive, rear, undo, SectorRearPointsScaleDown.At(I, r, x)))
			})
		a.Backward(
			"r times a rear point at the radius one is a rear point at r",
			func(b *Argument, image Fact) {
				w, scaled := b.UnpackAs[Fun[Nat, Real]](image, "w")
				b.Show(
					"by scaling w by r",
					By(Normalized, positive, scaled, SectorRearPointsScaleUp.At(I, r, w)))
			})
	}),
})}

// RearWidthScale — the width of the origin together with the rear points of a sector grows
// linearly with the radius: at the radius r > 0 the set is r times the set at the radius one, the
// origin being r times itself, and scaling a finite nonempty set by r scales its width by r.
var RearWidthScale = rearWidthScaleThm{family.Add(registry.ProofEntry{
	Name: "RearWidthScale",
	Key:  "prop_9227157b529d5c29",
	Build: family.Theorem(Statement{
		Binders:    "∀I:prod(real, real). ∀r:real.",
		Hypotheses: []string{"&0 < r"},
		Conclusion: "plane_width({λk:num. &0} ∪ sector_rear_points(I, r)) = " +
			"r * plane_width({λk:num. &0} ∪ sector_rear_points(I, &1))",
	}, func(a *Argument, I *Expr[Prod[Real, Real]], r *Expr[Real], positive Fact) {
		one := a.TermAs[Real]("&1")
		originFixed := a.Have(
			"r times the origin is the origin",
			"(λk:num. r * &0) = (λk:num. &0)",
			Funext(),
			ByArith())
		scaled := a.Have(
			"so the origin with the rear points at r is r times "+
				"the origin with the rear points at the radius one",
			"{λk:num. &0} ∪ sector_rear_points(I, r) = "+
				"{λk:num. r * u(k) | u | u ∈ {λk:num. &0} ∪ sector_rear_points(I, &1)}",
			BySets(positive, SectorRearPointsScale.At(I, r), originFixed))
		atOne := a.Have(
			"the origin with the rear points at the radius one is a finite nonempty set",
			"finite({λk:num. &0} ∪ sector_rear_points(I, &1)) ∧ {λk:num. &0} ∪ sector_rear_points(I, &1) ≠ ∅",
			BySets(SectorRearPointsFinite.At(I, one), finite_set.FiniteUnion, finite_set.FiniteSing))
		a.Show(
			"scaling by r scales the width by r",
			ByArith(
				scaled,
				positive,
				atOne,
				tensor_mean_width.PlaneWidthScale.At(
					a.TermAs[Set[Fun[Nat, Real]]]("{λk:num. &0} ∪ sector_rear_points(I, &1)"),
					r)))
	}),
})}

// SectorRearPointsOffOrigin — at a positive radius the origin is no rear point of a sector: one of
// the coordinates of a rear point is r or -r (SectorRearPointInCone), and the coordinates of the
// origin are zero.
var SectorRearPointsOffOrigin = sectorRearPointsOffOriginThm{family.Add(registry.ProofEntry{
	Name: "SectorRearPointsOffOrigin",
	Key:  "prop_3ab779d92395d064",
	Build: family.Theorem(Statement{
		Binders:    "∀I:prod(real, real). ∀r:real.",
		Hypotheses: []string{"&0 < r"},
		Conclusion: "(λk:num. &0) ∉ sector_rear_points(I, r)",
	}, func(a *Argument, I *Expr[Prod[Real, Real]], r *Expr[Real], positive Fact) {
		a.Show(
			"one of the coordinates of a rear point is r or -r, those of the origin are zero, and r is not",
			ByArith(positive, At(SectorRearPointInCone, I, r, a.TermAs[Fun[Nat, Real]]("λk:num. &0"))))
	}),
})}

// SectorRearSupportPositive — a point v ≠ 0 of the rear cone of a sector with v·u > 0 makes the
// support of the rear points at radius one positive in the direction u. With ρ the larger of
// |v(0)| and |v(1)|, v lies on a side of the square of radius ρ, so it is a convex combination of
// two rear points at radius ρ, one of which then has a positive dot product with u; the rear
// points at radius ρ are ρ times those at radius one, among them that point divided by ρ.
var SectorRearSupportPositive = sectorRearSupportPositiveThm{family.Add(registry.ProofEntry{
	Name: "SectorRearSupportPositive",
	Key:  "prop_ded9aae7cd3d0860",
	Build: family.Theorem(Statement{
		Binders: "∀I:prod(real, real). ∀v u:(num → real).",
		Hypotheses: []string{
			"v ∈ sector_rear_cone(I)",
			"v ≠ (λk:num. &0)",
			"&0 < ⟪v, u⟫_2",
		},
		Conclusion: "sector_rear_points(I, &1) ≠ ∅ ∧ &0 < plane_support(sector_rear_points(I, &1), u)",
	}, func(
		a *Argument,
		I *Expr[Prod[Real, Real]],
		v, u *Arrow[Nat, Real],
		inCone, nonzero, positive Fact,
	) {
		inPlane := a.Have(
			"v lies in the plane, as every point of the rear cone does",
			"v ∈ vec_plane",
			BySets(inCone, SectorRearConeDef))
		ρ, ρDef := a.LetAs[Real]("ρ", "max(|v(0)|, |v(1)|)")
		origin := a.TermAs[Fun[Nat, Real]]("λk:num. &0")
		ρPositive := a.Have(
			"ρ is positive: a point of the plane with both coordinates zero is the origin",
			"&0 < ρ",
			Derive(func(b *Argument) {
				flat := b.SupposeNot()
				zeros := b.Have(
					"both coordinates of v vanish",
					"v(0) = (λk:num. &0)(0) ∧ v(1) = (λk:num. &0)(1)",
					ByArith(flat, ρDef))
				b.Show(
					"so v would be the origin",
					By(nonzero, zeros, inPlane, euclidean.OriginInPlane, euclidean.PlaneExtensionality.At(v, origin)))
			}))
		i, c, side := a.Obtain2As[Nat, Real](
			"v lies on a side of the square of radius ρ: the one across its larger coordinate",
			"∃i:num. ∃c:real. i < 2 ∧ (c = ρ ∨ c = -ρ) ∧ v ∈ sector_rear_side(I, ρ, i, c)",
			Derive(func(b *Argument) {
				b.Cases(b.Term("|v(1)| ≤ |v(0)|"))
				b.When(
					"the first coordinate is the larger: v lies on a side x = ±ρ",
					func(d *Argument, first Fact) {
						d.Take(d.TermAs[Nat]("0"))
						d.Take(d.TermAs[Real]("v(0)"))
						d.Show(
							"v(0) is ρ or −ρ, and |v(1)| ≤ ρ",
							Simp(Fwd(SectorRearSideDef)),
							ByArith(inCone, first, ρDef))
					})
				b.Otherwise(
					"the second coordinate is the larger: v lies on a side y = ±ρ",
					func(d *Argument, second Fact) {
						d.Take(d.TermAs[Nat]("1"))
						d.Take(d.TermAs[Real]("v(1)"))
						d.Show(
							"v(1) is ρ or −ρ, and |v(0)| ≤ ρ",
							Simp(Fwd(SectorRearSideDef)),
							ByArith(inCone, second, ρDef))
					})
			}),
			Named("i", "c"))
		p, q, _, span := a.Unpack3As[Fun[Nat, Real], Fun[Nat, Real], Real](
			GroupPremises(side, At(SectorRearSideSpan, I, ρ, c, i, v)),
			"p",
			"q",
			"t")
		parts := a.Conjuncts(
			span,
			"p is a rear point at radius ρ",
			"q is a rear point at radius ρ",
			"t is at least zero",
			"t is at most one",
			"v is the point at t of the segment from p to q")
		combination := a.Have(
			"so v·u is the same combination of p·u and q·u",
			"⟪v, u⟫_2 = (&1 - t) * ⟪p, u⟫_2 + t * ⟪q, u⟫_2",
			ByArith(
				parts[4].At(a.TermAs[Nat]("0")),
				parts[4].At(a.TermAs[Nat]("1")),
				finite_polyhedra.PlaneDotCoordinates.At(v, u),
				finite_polyhedra.PlaneDotCoordinates.At(p, u),
				finite_polyhedra.PlaneDotCoordinates.At(q, u)))
		radius := a.TermAs[Set[Fun[Nat, Real]]]("sector_rear_points(I, ρ)")
		reach := a.Have(
			"one of p and q has a positive dot product with u, so "+
				"the support of the rear points at radius ρ is positive",
			"&0 < plane_support(sector_rear_points(I, ρ), u)",
			ByArith(
				parts[0],
				parts[1],
				parts[2],
				parts[3],
				combination,
				positive,
				SectorRearPointsFinite.At(I, ρ),
				finite_polyhedra.PointBelowSupport.At(radius, p, u),
				finite_polyhedra.PointBelowSupport.At(radius, q, u)))
		inhabited := a.Have(
			"p divided by ρ is a rear point at radius one",
			"sector_rear_points(I, &1) ≠ ∅",
			BySets(ρPositive, parts[0], SectorRearPointsScaleDown.At(I, ρ, p)))
		unit := a.TermAs[Set[Fun[Nat, Real]]]("sector_rear_points(I, &1)")
		scaled := a.Have(
			"the rear points at radius ρ are ρ times those at radius one, and so is their support",
			"plane_support(sector_rear_points(I, ρ), u) = ρ * plane_support(sector_rear_points(I, &1), u)",
			ByArith(
				ρPositive,
				inhabited,
				SectorRearPointsScale.At(I, ρ),
				SectorRearPointsFinite.At(I, a.TermAs[Real]("&1")),
				tensor_mean_width.PlaneSupportScale.At(unit, ρ, u)))
		a.Show(
			"so the support at radius one is positive too",
			ByArith(inhabited, scaled, reach, ρPositive))
	}),
})}

// SectorRearConeEdges — the two edge points of the rear cone of a sector: (−1, fst(I)) and
// (1, −snd(I)) lie in the rear cone, their dot products with the slope direction of every slope s
// of the sector, fst(I) − s and s − snd(I), being at most zero, and neither is the origin.
var SectorRearConeEdges = sectorRearConeEdgesThm{family.Add(registry.ProofEntry{
	Name: "SectorRearConeEdges",
	Key:  "prop_5e5440cd3fafa7b5",
	Build: family.Theorem(Statement{
		Binders: "∀I:prod(real, real).",
		Conclusion: "«low» ∈ sector_rear_cone(I) ∧ " +
			"«low» ≠ (λk:num. &0) ∧ " +
			"«high» ∈ sector_rear_cone(I) ∧ " +
			"«high» ≠ (λk:num. &0)",
		Abbrev: Abbrev{
			{Name: "low", Text: "λk:num. COND(k = 0, -&1, COND(k = 1, fst(I), &0))"},
			{Name: "high", Text: "λk:num. COND(k = 0, &1, COND(k = 1, -snd(I), &0))"},
		},
	}, func(a *Argument, I *Expr[Prod[Real, Real]]) {
		lowInCone := a.Have(
			"(−1, fst(I)) lies in the rear cone",
			"«low» ∈ sector_rear_cone(I)",
			Simp(Fwd(SectorRearConeDef), Fwd(finite_polyhedra.PlaneDotCoordinates), Fwd(SlopeDirectionDef)),
			ByArith(vec_space.VecDef))
		lowNonzero := a.Have(
			"it is not the origin, its first coordinate being −1",
			"«low» ≠ (λk:num. &0)",
			Derive(func(b *Argument) {
				equal := b.SupposeNot()
				atZero := b.Have(
					"equal points agree at the index zero",
					"COND(0 = 0, -&1, COND(0 = 1, fst(I), &0)) = &0",
					By(equal))
				b.Show(
					"but there one is −1 and the other zero",
					ByArith(atZero))
			}))
		highInCone := a.Have(
			"(1, −snd(I)) lies in the rear cone",
			"«high» ∈ sector_rear_cone(I)",
			Simp(Fwd(SectorRearConeDef), Fwd(finite_polyhedra.PlaneDotCoordinates), Fwd(SlopeDirectionDef)),
			ByArith(vec_space.VecDef))
		highNonzero := a.Have(
			"it is not the origin, its first coordinate being 1",
			"«high» ≠ (λk:num. &0)",
			Derive(func(b *Argument) {
				equal := b.SupposeNot()
				atZero := b.Have(
					"equal points agree at the index zero",
					"COND(0 = 0, &1, COND(0 = 1, -snd(I), &0)) = &0",
					By(equal))
				b.Show(
					"but there one is 1 and the other zero",
					ByArith(atZero))
			}))
		a.Show(
			"the two edge points",
			By(lowInCone, lowNonzero, highInCone, highNonzero))
	}),
})}

// SectorRearPointsNonempty — a sector has rear points at radius one: the point (−1, fst(I)) lies
// in the rear cone, at every slope s ≥ fst(I) of the sector its dot product fst(I) − s with the
// slope direction being at most zero, and it makes a positive dot product with itself.
var SectorRearPointsNonempty = sectorRearPointsNonemptyThm{family.Add(registry.ProofEntry{
	Name: "SectorRearPointsNonempty",
	Key:  "prop_2e3473457af48cbc",
	Build: family.Theorem("∀I:prod(real, real). sector_rear_points(I, &1) ≠ ∅",
		func(a *Argument, I *Expr[Prod[Real, Real]]) {
			edge := a.TermAs[Fun[Nat, Real]]("λk:num. COND(k = 0, -&1, COND(k = 1, fst(I), &0))")
			a.Show(
				"its dot product with itself is 1 + fst(I)² > 0",
				ByArith(
					At(SectorRearConeEdges, I),
					finite_polyhedra.PlaneDotCoordinates.At(edge, edge),
					At(SectorRearSupportPositive, I, edge, edge)))
		}),
})}

// SectorRearSupportOutside — at a direction u off the slopes of a sector, u(0) < fst(I)·u(1) or
// snd(I)·u(1) < u(0), the support of the rear points at radius one is positive. The points
// (−1, fst(I)) and (1, −snd(I)) lie in the rear cone, and the first makes the positive dot product
// fst(I)·u(1) − u(0) with u in the first case, the second u(0) − snd(I)·u(1) in the second.
var SectorRearSupportOutside = sectorRearSupportOutsideThm{family.Add(registry.ProofEntry{
	Name: "SectorRearSupportOutside",
	Key:  "prop_134440bb925dd3cb",
	Build: family.Theorem(Statement{
		Binders: "∀I:prod(real, real). ∀u:(num → real).",
		Hypotheses: []string{
			"u(0) < fst(I) * u(1) ∨ snd(I) * u(1) < u(0)",
		},
		Conclusion: "&0 < plane_support(sector_rear_points(I, &1), u)",
	}, func(a *Argument, I *Expr[Prod[Real, Real]], u *Arrow[Nat, Real], off Fact) {
		a.Cases(a.Term("u(0) < fst(I) * u(1)"))
		a.When(
			"u lies beyond the least slope: (−1, fst(I)) makes a positive dot product with it",
			func(b *Argument, beyond Fact) {
				edge := b.TermAs[Fun[Nat, Real]]("λk:num. COND(k = 0, -&1, COND(k = 1, fst(I), &0))")
				b.Show(
					"its dot product with u is fst(I)·u(1) − u(0) > 0",
					ByArith(
						beyond,
						At(SectorRearConeEdges, I),
						finite_polyhedra.PlaneDotCoordinates.At(edge, u),
						At(SectorRearSupportPositive, I, edge, u)))
			})
		a.Otherwise(
			"u lies beyond the greatest slope: (1, −snd(I)) makes a positive dot product with it",
			func(b *Argument, notBeyond Fact) {
				edge := b.TermAs[Fun[Nat, Real]]("λk:num. COND(k = 0, &1, COND(k = 1, -snd(I), &0))")
				b.Show(
					"its dot product with u is u(0) − snd(I)·u(1) > 0",
					ByArith(
						off,
						notBeyond,
						At(SectorRearConeEdges, I),
						finite_polyhedra.PlaneDotCoordinates.At(edge, u),
						At(SectorRearSupportPositive, I, edge, u)))
			})
	}),
})}

// SectorRearPointInCone — a rear point of a sector at the radius r lies in the rear cone, and one
// of its two coordinates is r or −r: it is a point of a side of the square of radius r, the points
// of the rear cone with one coordinate equal to ±r.
var SectorRearPointInCone = sectorRearPointInConeThm{family.Add(registry.ProofEntry{
	Name: "SectorRearPointInCone",
	Key:  "prop_d5c4a826a183295a",
	Build: family.Theorem(Statement{
		Binders:    "∀I:prod(real, real). ∀r:real. ∀v:(num → real).",
		Hypotheses: []string{"v ∈ sector_rear_points(I, r)"},
		Conclusion: "v ∈ sector_rear_cone(I) ∧ (v(0) = r ∨ v(0) = -r ∨ v(1) = r ∨ v(1) = -r)",
	}, func(
		a *Argument,
		I *Expr[Prod[Real, Real]],
		r *Expr[Real],
		v *Arrow[Nat, Real],
		rearPoint Fact,
	) {
		_, _, endPoint := a.Unpack2As[Nat, Real](a.Unfolded(rearPoint, SectorRearPointsDef), "i", "c")
		onSide := a.Conjuncts(
			endPoint,
			"i is a coordinate of the plane",
			"c is r or −r",
			"v lies on the side at coordinate i equal to c",
			"v is an end point of that side")
		sidePoint := a.Conjuncts(
			a.Unfolded(onSide[2], SectorRearSideDef),
			"v lies in the rear cone",
			"its coordinate i is c",
			"its other coordinate is at most r in size")
		coordinate := a.Have(
			"the coordinate i, the first or the second, is r or −r",
			"v(0) = r ∨ v(0) = -r ∨ v(1) = r ∨ v(1) = -r",
			Derive(func(b *Argument) {
				b.Cases(b.Term("i = 0"))
				b.When(
					"the side is across the first coordinate",
					func(d *Argument, atFirst Fact) {
						d.Show(
							"so v(0) is r or −r",
							ByArith(atFirst, onSide[1], sidePoint[1]))
					})
				b.Otherwise(
					"the side is across the second coordinate",
					func(d *Argument, second Fact) {
						atOne := d.Have(
							"i is one",
							"i = 1",
							ByArith(second, onSide[0]))
						d.Show(
							"so v(1) is r or −r",
							ByArith(atOne, onSide[1], sidePoint[1]))
					})
			}))
		a.Show(
			"a point of the rear cone with a coordinate r or −r",
			By(sidePoint[0], coordinate))
	}),
})}

// SectorRearSupportInside — at a direction u strictly inside the slopes of a sector,
// fst(I)·u(1) < u(0) < snd(I)·u(1), the support of the rear points at radius one is negative.
// u is the positive combination μ₁·(fst(I), 1) + μ₂·(snd(I), 1); a rear point w attaining the support
// lies in the rear cone (SectorRearPointInCone), so its dot products with the two slope directions
// are at most zero, and not both zero, since then both coordinates of w would vanish while one of
// them is ±1.
var SectorRearSupportInside = sectorRearSupportInsideThm{family.Add(registry.ProofEntry{
	Name: "SectorRearSupportInside",
	Key:  "prop_310be994723d5e6",
	Build: family.Theorem(Statement{
		Binders: "∀I:prod(real, real). ∀u:(num → real).",
		Hypotheses: []string{
			"fst(I) < snd(I)",
			"fst(I) * u(1) < u(0)",
			"u(0) < snd(I) * u(1)",
		},
		Conclusion: "plane_support(sector_rear_points(I, &1), u) < &0",
	}, func(a *Argument, I *Expr[Prod[Real, Real]], u *Arrow[Nat, Real], ordered, above, below Fact) {
		rear := a.TermAs[Set[Fun[Nat, Real]]]("sector_rear_points(I, &1)")
		w, attained := a.ObtainAs[Fun[Nat, Real]](
			"some rear point w attains the support in the direction u",
			"∃w:(num → real). "+
				"    w ∈ sector_rear_points(I, &1) ∧ plane_support(sector_rear_points(I, &1), u) = ⟪w, u⟫_2",
			By(
				SectorRearPointsFinite.At(I, a.TermAs[Real]("&1")),
				At(SectorRearPointsNonempty, I),
				finite_polyhedra.SupportAttained.At(rear, u)),
			Named("w"))
		found := a.Conjuncts(
			attained,
			"w is a rear point",
			"w attains the support")
		rearPoint := a.Conjuncts(
			GroupPremises(found[0], At(SectorRearPointInCone, I, a.TermAs[Real]("&1"), w)),
			"w lies in the rear cone",
			"and one of its coordinates is 1 or −1")
		cone := a.Conjuncts(
			a.Unfolded(rearPoint[0], SectorRearConeDef),
			"w lies in the plane",
			"w makes a dot product at most zero with every slope direction of the sector")
		low := a.TermAs[Real]("fst(I)")
		high := a.TermAs[Real]("snd(I)")
		atLow := a.Simplified(
			cone[1].At(low),
			Fwd(finite_polyhedra.PlaneDotCoordinates),
			Fwd(SlopeDirectionDef))
		atHigh := a.Simplified(
			cone[1].At(high),
			Fwd(finite_polyhedra.PlaneDotCoordinates),
			Fwd(SlopeDirectionDef))
		slopes := a.Have(
			"in particular with the directions of the two end slopes",
			"w(0) * fst(I) + w(1) ≤ &0 ∧ w(0) * snd(I) + w(1) ≤ &0",
			ByArith(ordered, atLow, atHigh))
		strict := a.Have(
			"and one of the two is negative",
			"w(0) * fst(I) + w(1) < &0 ∨ w(0) * snd(I) + w(1) < &0",
			Derive(func(b *Argument) {
				flat := b.SupposeNot()
				both := b.Have(
					"both would be zero",
					"w(0) * fst(I) + w(1) = &0 ∧ w(0) * snd(I) + w(1) = &0",
					ByArith(flat, slopes))
				factored := b.Have(
					"their difference w(0)·(snd(I) − fst(I)) would vanish",
					"w(0) * (snd(I) - fst(I)) = &0",
					ByArith(both))
				first := b.Have(
					"so w(0) = 0, the slopes being distinct",
					"w(0) = &0",
					ByArith(ordered, factored))
				vanish := b.Have(
					"and then w(1) = 0",
					"w(0) = &0 ∧ w(1) = &0",
					ByArith(first, both))
				b.Show(
					"while one coordinate of w is 1 or −1",
					ByArith(vanish, rearPoint[1]))
			}))
		_, firstDef := a.LetAs[Real]("μ₁", "(snd(I) * u(1) - u(0)) / (snd(I) - fst(I))")
		_, secondDef := a.LetAs[Real]("μ₂", "(u(0) - fst(I) * u(1)) / (snd(I) - fst(I))")
		weights := a.Have(
			"u is μ₁·(fst(I), 1) + μ₂·(snd(I), 1) with μ₁ and μ₂ positive",
			"&0 < μ₁ ∧ &0 < μ₂ ∧ u(0) = μ₁ * fst(I) + μ₂ * snd(I) ∧ u(1) = μ₁ + μ₂",
			ByArith(firstDef, secondDef, ordered, above, below))
		a.Show(
			"so w·u is μ₁ and μ₂ times the two dot products, at most zero and not both zero",
			ByArith(found[1], finite_polyhedra.PlaneDotCoordinates.At(w, u), weights, slopes, strict))
	}),
})}
