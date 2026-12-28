// rear_cone.go — the rear points of a sector span the rear points of every sector it contains: a
// point of a side of the square in the rear cone lies between the two rear points on that side, and
// a smaller sector has a larger rear cone, so a rear point of a sector lies on a segment between
// two rear points, at the same radius, of any sector within it.
//
// A site of a finite set, moved down the vertical axis past the set's temperature at the ends of a
// sector, lies in the sector's rear cone.
//
// A point moved to itself lies in the rear cone of every sector.

package plane_sector

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// SectorRearSideSpan — a point of a side of the square [-r, r]² in the rear
// cone of a sector lies on the segment between two rear points on that side.
// The points of the side are the points at the side's coordinate whose other
// coordinate, the height, lies in a set of heights bounded by r and cut out by
// one affine constraint for each slope of the sector. An affine constraint
// that holds on a bounded set holds at its supremum and at its infimum, so the
// points at the highest and the lowest height lie on the side; no point of the
// side lies above the first or below the second, so neither lies strictly
// between two distinct points of the side, and both are rear points. The
// given point has a height between theirs.
var SectorRearSideSpan = sectorRearSideSpanThm{family.Add(registry.ProofEntry{
	Name: "SectorRearSideSpan",
	Key:  "prop_41c468785aca80a4",
	Reading: "The side is read for any sector and any radius; at a radius below " +
		"zero no point lies on it, and at the radius zero the origin is its one point.",
	Build: family.Sections(Statement{
		Binders: "∀I:prod(real, real). ∀r c:real. ∀i:num. ∀d:(num → real).",
		Hypotheses: []string{
			"i < 2",
			"c = r ∨ c = -r",
			"d ∈ sector_rear_side(I, r, i, c)",
		},
		Conclusion: "∃u w:(num → real). ∃t:real. " +
			"    u ∈ sector_rear_points(I, r) ∧ " +
			"    w ∈ sector_rear_points(I, r) ∧ " +
			"    &0 ≤ t ∧ " +
			"    t ≤ &1 ∧ " +
			"    (∀k:num. d(k) = (&1 - t) * u(k) + t * w(k))",
		Abbrev: Abbrev{
			{Name: "point", Text: "λt:real. λk:num. COND(k = i, c, COND(k = 1 - i, t, &0))"},
			{Name: "heights", Text: "{t:real | «point»(t) ∈ sector_rear_side(I, r, i, c)}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		atSup := ctx.Lemma(Statement{
			Binders: "∀T:set(real). ∀B p q:real.",
			Hypotheses: []string{
				"T ≠ ∅",
				"∀x:real. x ∈ T ⇒ x ≤ B",
				"∀x:real. x ∈ T ⇒ p * x + q ≤ &0",
			},
			Conclusion: "p * sup(T) + q ≤ &0",
		}, func(a *Argument, T *Expr[Set[Real]], B, p, q *Expr[Real], nonempty, bounded, affine Fact) {
			upper := a.Have(
				"T is bounded above",
				"∃b:real. ∀x:real. x ∈ T ⇒ x ≤ b",
				Derive(func(b *Argument) {
					b.Take(B)
					b.Show(
						"B is such a bound",
						By(bounded))
				}))
			least := a.Conjuncts(
				GroupPremises(nonempty, upper, real_sup_inf.SupLeastUpperBound.At(T)),
				"sup(T) lies above every point of T",
				"and below every upper bound of T")
			a.Cases(a.Term("&0 < p"))
			a.When(
				"for p positive, -q / p bounds T above, so it bounds sup(T)",
				func(b *Argument, positive Fact) {
					bound := b.Have(
						"every point of T lies at most at -q / p",
						"∀x:real. x ∈ T ⇒ x ≤ -q / p",
						Derive(func(c *Argument) {
							x := c.FixAs[Real]("x")
							inT := c.Assume()
							c.Show(
								"dividing its constraint by p",
								ByArith(affine.At(x), positive, inT))
						}))
					capped := b.Have(
						"sup(T) lies at most at -q / p",
						"sup(T) ≤ -q / p",
						By(bound, least[1]))
					b.Show(
						"and the constraint holds there",
						ByArith(capped, positive))
				})
			a.Otherwise(
				"for p not positive, p · sup(T) lies below p · t at a point t of T",
				func(b *Argument, notPositive Fact) {
					t, inT := b.ObtainAs[Real](
						"a point of T",
						"∃t:real. t ∈ T",
						BySets(nonempty),
						Named("t"))
					b.Show(
						"and the constraint holds at t",
						ByArith(
							notPositive,
							affine.At(t),
							inT,
							least[0].At(t),
							real_order_ring.LessEqMulLeft.At(b.TermAs[Real]("-p"), t, b.TermAs[Real]("sup(T)"))))
				})
		})
		atInf := ctx.Lemma(Statement{
			Binders: "∀T:set(real). ∀B p q:real.",
			Hypotheses: []string{
				"T ≠ ∅",
				"∀x:real. x ∈ T ⇒ B ≤ x",
				"∀x:real. x ∈ T ⇒ p * x + q ≤ &0",
			},
			Conclusion: "p * inf(T) + q ≤ &0",
		}, func(a *Argument, T *Expr[Set[Real]], B, p, q *Expr[Real], nonempty, bounded, affine Fact) {
			lower := a.Have(
				"T is bounded below",
				"∃b:real. ∀x:real. x ∈ T ⇒ b ≤ x",
				Derive(func(b *Argument) {
					b.Take(B)
					b.Show(
						"B is such a bound",
						By(bounded))
				}))
			greatest := a.Conjuncts(
				GroupPremises(nonempty, lower, real_sup_inf.InfGreatestLowerBound.At(T)),
				"inf(T) lies below every point of T",
				"and above every lower bound of T")
			a.Cases(a.Term("p < &0"))
			a.When(
				"for p negative, -q / p bounds T below, so it bounds inf(T)",
				func(b *Argument, negative Fact) {
					bound := b.Have(
						"every point of T lies at least at -q / p",
						"∀x:real. x ∈ T ⇒ -q / p ≤ x",
						Derive(func(c *Argument) {
							x := c.FixAs[Real]("x")
							inT := c.Assume()
							c.Show(
								"dividing its constraint by p",
								ByArith(affine.At(x), negative, inT))
						}))
					floored := b.Have(
						"inf(T) lies at least at -q / p",
						"-q / p ≤ inf(T)",
						By(bound, greatest[1]))
					b.Show(
						"and the constraint holds there",
						ByArith(floored, negative))
				})
			a.Otherwise(
				"for p not negative, p · inf(T) lies below p · t at a point t of T",
				func(b *Argument, notNegative Fact) {
					t, inT := b.ObtainAs[Real](
						"a point of T",
						"∃t:real. t ∈ T",
						BySets(nonempty),
						Named("t"))
					b.Show(
						"and the constraint holds at t",
						ByArith(
							notNegative,
							affine.At(t),
							inT,
							greatest[0].At(t),
							real_order_ring.LessEqMulLeft.At(p, b.TermAs[Real]("inf(T)"), t)))
				})
		})
		endPoint := ctx.Lemma(Statement{
			Binders: "∀I:prod(real, real). ∀r c:real. ∀i:num. ∀t:real.",
			Hypotheses: []string{
				"i < 2",
				"c = r ∨ c = -r",
				"«point»(t) ∈ sector_rear_side(I, r, i, c)",
				"∀u w:(num → real). ∀τ:real. " +
					"    u ∈ sector_rear_side(I, r, i, c) ∧ " +
					"    w ∈ sector_rear_side(I, r, i, c) ∧ " +
					"    &0 < τ ∧ " +
					"    τ < &1 ∧ " +
					"    (∀k:num. «point»(t, k) = (&1 - τ) * u(k) + τ * w(k)) ⇒ " +
					"    u = w",
			},
			Conclusion: "«point»(t) ∈ sector_rear_points(I, r)",
		}, func(
			a *Argument,
			I *Expr[Prod[Real, Real]],
			r, c *Expr[Real],
			i *Expr[Nat],
			t *Expr[Real],
			index, sign, onSide, extreme Fact,
		) {
			end := a.Have(
				"it is an end point of the side at i and c",
				"∃j:num. ∃e:real. "+
					"    j < 2 ∧ "+
					"    (e = r ∨ e = -r) ∧ "+
					"    «point»(t) ∈ sector_rear_side(I, r, j, e) ∧ "+
					"    (∀u w:(num → real). ∀τ:real. "+
					"        u ∈ sector_rear_side(I, r, j, e) ∧ "+
					"        w ∈ sector_rear_side(I, r, j, e) ∧ "+
					"        &0 < τ ∧ "+
					"        τ < &1 ∧ "+
					"        (∀k:num. «point»(t, k) = (&1 - τ) * u(k) + τ * w(k)) ⇒ "+
					"        u = w)",
				Derive(func(b *Argument) {
					b.Take(i)
					b.Take(c)
					b.Show(
						"the side at i and c is such a side",
						By(index, sign, onSide, extreme))
				}))
			a.Show(
				"so it is a rear point",
				Simp(Fwd(SectorRearPointsDef)),
				BySets(end))
		})
		// A point of the side is the point at its height: it lies in the plane, at the side's
		// coordinate c.
		sideForm := ctx.Lemma(Statement{
			Binders:    "∀I:prod(real, real). ∀r c:real. ∀i:num. ∀v:(num → real).",
			Hypotheses: []string{"i < 2", "v ∈ sector_rear_side(I, r, i, c)"},
			Conclusion: "v = «point»(v(1 - i))",
		}, func(
			a *Argument,
			I *Expr[Prod[Real, Real]],
			r, c *Expr[Real],
			i *Expr[Nat],
			v *Arrow[Nat, Real],
			index, inSide Fact,
		) {
			plane := a.Have(
				"it lies in the plane, at the coordinate c of the side",
				"v ∈ vec_plane ∧ v(i) = c",
				BySets(a.Simplified(inSide, Fwd(SectorRearSideDef), Fwd(SectorRearConeDef))))
			a.Show(
				"two points of the plane with the same two coordinates are equal",
				ByArith(index, plane, euclidean.PlaneExtensionality, vec_space.VecDef))
		})
		// The point of the side at a height e that every height of the side lies below, or that
		// every height lies above, is a rear point: two points of the side with the point at e
		// strictly between them have heights on one side of e that average to e, so both lie at
		// the height e and are one point.
		rearEnd := ctx.Lemma(Statement{
			Binders: "∀I:prod(real, real). ∀r c:real. ∀i:num. ∀e:real.",
			Hypotheses: []string{
				"i < 2",
				"c = r ∨ c = -r",
				"«point»(e) ∈ sector_rear_side(I, r, i, c)",
				"(∀t:real. t ∈ «heights» ⇒ t ≤ e) ∨ (∀t:real. t ∈ «heights» ⇒ e ≤ t)",
			},
			Conclusion: "«point»(e) ∈ sector_rear_points(I, r)",
		}, func(
			a *Argument,
			I *Expr[Prod[Real, Real]],
			r, c *Expr[Real],
			i *Expr[Nat],
			e *Expr[Real],
			index, sign, onSide, oneSided Fact,
		) {
			extreme := a.Have(
				"the point at height e lies strictly between no two distinct points of the side",
				Statement{
					Binders: "∀u w:(num → real). ∀τ:real.",
					Hypotheses: []string{
						"u ∈ sector_rear_side(I, r, i, c)",
						"w ∈ sector_rear_side(I, r, i, c)",
						"&0 < τ",
						"τ < &1",
						"∀k:num. «point»(e, k) = (&1 - τ) * u(k) + τ * w(k)",
					},
					Conclusion: "u = w",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Fun[Nat, Real]]("u")
					w := b.FixAs[Fun[Nat, Real]]("w")
					τ := b.FixAs[Real]("τ")
					onSegment := b.Conjuncts(
						b.Assume(),
						"u lies on the side",
						"w lies on the side",
						"τ is positive",
						"and below one",
						"the point at height e is the point at τ of the segment from u to w")
					uHeight := b.TermAs[Real]("u(1 - i)")
					wHeight := b.TermAs[Real]("w(1 - i)")
					level := b.Have(
						"the height e is the point at τ between their heights",
						"e = (&1 - τ) * u(1 - i) + τ * w(1 - i)",
						ByArith(onSegment[4].At(b.TermAs[Nat]("1 - i")), index))
					same := b.Have(
						"so both lie at the height e",
						"u(1 - i) = w(1 - i)",
						Derive(func(d *Argument) {
							d.Cases(d.TermAs[Bool]("∀t:real. t ∈ «heights» ⇒ t ≤ e"))
							d.When(
								"every height lies at most at e",
								func(f *Argument, top Fact) {
									lower := f.Have(
										"u and w lie at most at the height e",
										"u(1 - i) ≤ e ∧ w(1 - i) ≤ e",
										By(
											index,
											At(sideForm, I, r, c, i, u),
											At(sideForm, I, r, c, i, w),
											top.At(uHeight),
											top.At(wHeight),
											onSegment[0],
											onSegment[1]))
									f.Show(
										"and average to it",
										ByArith(
											level,
											onSegment[2],
											onSegment[3],
											lower,
											real_order_ring.LessEqMulLeft.At(f.TermAs[Real]("&1 - τ"), uHeight, e),
											real_order_ring.LessEqMulLeft.At(τ, wHeight, e)))
								})
							d.Otherwise(
								"every height lies at least at e",
								func(f *Argument, notTop Fact) {
									bottom := f.Have(
										"the heights do not all lie at most at e, so they all lie at least at e",
										"∀t:real. t ∈ «heights» ⇒ e ≤ t",
										By(oneSided, notTop))
									upper := f.Have(
										"u and w lie at least at the height e",
										"e ≤ u(1 - i) ∧ e ≤ w(1 - i)",
										By(
											index,
											At(sideForm, I, r, c, i, u),
											At(sideForm, I, r, c, i, w),
											bottom.At(uHeight),
											bottom.At(wHeight),
											onSegment[0],
											onSegment[1]))
									f.Show(
										"and average to it",
										ByArith(
											level,
											onSegment[2],
											onSegment[3],
											upper,
											real_order_ring.LessEqMulLeft.At(f.TermAs[Real]("&1 - τ"), e, uHeight),
											real_order_ring.LessEqMulLeft.At(τ, e, wHeight)))
								})
						}))
					b.Show(
						"and are the point at that height",
						By(
							index,
							At(sideForm, I, r, c, i, u),
							At(sideForm, I, r, c, i, w),
							same,
							onSegment[0],
							onSegment[1]))
				}))
			a.Show(
				"so it is an end point of the side, a rear point",
				By(index, sign, onSide, extreme, At(endPoint, I, r, c, i, e)))
		})
		segment := ctx.Lemma(Statement{
			Binders:    "∀l x h:real.",
			Hypotheses: []string{"l ≤ x", "x ≤ h"},
			Conclusion: "∃t:real. &0 ≤ t ∧ t ≤ &1 ∧ x = (&1 - t) * l + t * h",
		}, func(a *Argument, l, x, h *Expr[Real], low, high Fact) {
			a.Cases(a.Term("l = h"))
			a.When(
				"a segment of one point",
				func(b *Argument, same Fact) {
					b.Take(b.TermAs[Real]("&0"))
					b.Show(
						"x is that point",
						ByArith(same, low, high))
				})
			a.Otherwise(
				"t is the share of the way from l to h that x has come",
				func(b *Argument, distinct Fact) {
					t, share := b.LetAs[Real]("t", "(x - l) / (h - l)")
					b.Take(t)
					b.Show(
						"which lies between 0 and 1 and places x",
						ByArith(share, distinct, low, high))
				})
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			I *Expr[Prod[Real, Real]],
			r, c *Expr[Real],
			i *Expr[Nat],
			d *Arrow[Nat, Real],
			index, sign, onSide Fact,
		) {
			temperature := a.Have(
				"at the height t and the slope s the temperature is c times "+
					"the coordinate i of the direction plus t times the other",
				"∀t s:real. "+
					"    ⟪«point»(t), slope_direction(s)⟫_2 = "+
					"    c * slope_direction(s, i) + t * slope_direction(s, 1 - i)",
				Derive(func(b *Argument) {
					b.FixAs[Real]("t")
					b.FixAs[Real]("s")
					coordinates := finite_polyhedra.PlaneDotCoordinates.At(
						b.TermAs[Fun[Nat, Real]]("«point»(t)"),
						b.TermAs[Fun[Nat, Real]]("slope_direction(s)"))
					b.Cases(b.Term("i = 0"))
					b.When(
						"the side fixes the first coordinate",
						func(e *Argument, first Fact) {
							e.Show(
								"and the height is the second",
								ByArith(first, coordinates))
						})
					b.Otherwise(
						"the side fixes the second coordinate",
						func(e *Argument, second Fact) {
							e.Show(
								"and the height is the first",
								ByArith(second, index, coordinates))
						})
				}))
			pointPlane := a.Have(
				"the point at each height lies in the plane, at that height",
				"∀t:real. «point»(t) ∈ vec_plane ∧ «point»(t, 1 - i) = t",
				ByArith(index, vec_space.VecDef))
			sideHeights := a.Have(
				"the point at height t lies on the side exactly when |t| ≤ "+
					"r and its temperature is at most zero at every slope of I",
				"∀t:real. "+
					"    «point»(t) ∈ sector_rear_side(I, r, i, c) ⇔ "+
					"    |t| ≤ r ∧ "+
					"    (∀s:real. "+
					"        fst(I) ≤ s ∧ s ≤ snd(I) ⇒ c * slope_direction(s, i) + t * slope_direction(s, 1 - i) ≤ &0)",
				Simp(Fwd(SectorRearSideDef), Fwd(SectorRearConeDef)),
				BySets(temperature, pointPlane))
			heights := a.Have(
				"a height of the side is at most r in size and obeys the constraint of every slope of I",
				Statement{
					Binders:    "∀t:real.",
					Hypotheses: []string{"t ∈ «heights»"},
					Conclusion: "|t| ≤ r ∧ " +
						"(∀s:real. " +
						"    fst(I) ≤ s ∧ s ≤ snd(I) ⇒ c * slope_direction(s, i) + t * slope_direction(s, 1 - i) ≤ &0)",
				},
				BySets(sideHeights))
			dHeight := a.Have(
				"the height of d is one of them",
				"d(1 - i) ∈ «heights»",
				By(index, At(sideForm, I, r, c, i, d), onSide))
			nonempty := a.Have(
				"so there are heights",
				"«heights» ≠ ∅",
				BySets(dHeight))
			above := a.Have(
				"r bounds the heights above",
				"∀t:real. t ∈ «heights» ⇒ t ≤ r",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					inT := b.Assume()
					b.Show(
						"its size is at most r",
						ByArith(heights.At(t), inT))
				}))
			below := a.Have(
				"and -r below",
				"∀t:real. t ∈ «heights» ⇒ -r ≤ t",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					inT := b.Assume()
					b.Show(
						"its size is at most r",
						ByArith(heights.At(t), inT))
				}))
			h, hDef := a.LetAs[Real]("h", "sup(«heights»)")
			l, lDef := a.LetAs[Real]("l", "inf(«heights»)")
			upper := a.Have(
				"the heights are bounded above",
				"∃b:real. ∀t:real. t ∈ «heights» ⇒ t ≤ b",
				Derive(func(b *Argument) {
					b.Take(r)
					b.Show(
						"r is such a bound",
						By(above))
				}))
			lower := a.Have(
				"and below",
				"∃b:real. ∀t:real. t ∈ «heights» ⇒ b ≤ t",
				Derive(func(b *Argument) {
					b.Take(b.TermAs[Real]("-r"))
					b.Show(
						"-r is such a bound",
						By(below))
				}))
			highest := a.Conjuncts(
				GroupPremises(
					nonempty,
					upper,
					real_sup_inf.SupLeastUpperBound.At(a.TermAs[Set[Real]]("«heights»"))),
				"h lies above every height",
				"and below every upper bound of the heights")
			lowest := a.Conjuncts(
				GroupPremises(
					nonempty,
					lower,
					real_sup_inf.InfGreatestLowerBound.At(a.TermAs[Set[Real]]("«heights»"))),
				"l lies below every height",
				"and above every lower bound of the heights")
			underH := a.Have(
				"every height lies at most at h",
				"∀t:real. t ∈ «heights» ⇒ t ≤ h",
				By(hDef, highest[0]))
			overL := a.Have(
				"and at least at l",
				"∀t:real. t ∈ «heights» ⇒ l ≤ t",
				By(lDef, lowest[0]))
			hConstraint := a.Have(
				"at the height h the temperature is at most zero at every slope of I",
				"∀s:real. fst(I) ≤ s ∧ s ≤ snd(I) ⇒ c * slope_direction(s, i) + h * slope_direction(s, 1 - i) ≤ &0",
				Derive(func(b *Argument) {
					b.FixAs[Real]("s")
					slope := b.Assume()
					affine := b.Have(
						"every height obeys the constraint of s",
						"∀x:real. x ∈ «heights» ⇒ slope_direction(s, 1 - i) * x + c * slope_direction(s, i) ≤ &0",
						Derive(func(e *Argument) {
							x := e.FixAs[Real]("x")
							inT := e.Assume()
							e.Show(
								"by the constraints of a height",
								ByArith(heights.At(x), inT, slope))
						}))
					b.Show(
						"so does their supremum",
						ByArith(
							hDef,
							At(
								atSup,
								b.TermAs[Set[Real]]("«heights»"),
								r,
								b.TermAs[Real]("slope_direction(s, 1 - i)"),
								b.TermAs[Real]("c * slope_direction(s, i)")),
							nonempty,
							above,
							affine))
				}))
			lConstraint := a.Have(
				"and so it is at the height l",
				"∀s:real. fst(I) ≤ s ∧ s ≤ snd(I) ⇒ c * slope_direction(s, i) + l * slope_direction(s, 1 - i) ≤ &0",
				Derive(func(b *Argument) {
					b.FixAs[Real]("s")
					slope := b.Assume()
					affine := b.Have(
						"every height obeys the constraint of s",
						"∀x:real. x ∈ «heights» ⇒ slope_direction(s, 1 - i) * x + c * slope_direction(s, i) ≤ &0",
						Derive(func(e *Argument) {
							x := e.FixAs[Real]("x")
							inT := e.Assume()
							e.Show(
								"by the constraints of a height",
								ByArith(heights.At(x), inT, slope))
						}))
					b.Show(
						"so does their infimum",
						ByArith(
							lDef,
							At(
								atInf,
								b.TermAs[Set[Real]]("«heights»"),
								b.TermAs[Real]("-r"),
								b.TermAs[Real]("slope_direction(s, 1 - i)"),
								b.TermAs[Real]("c * slope_direction(s, i)")),
							nonempty,
							below,
							affine))
				}))
			between := a.Have(
				"the height of d lies between l and h, both at most r in size",
				"l ≤ d(1 - i) ∧ d(1 - i) ≤ h ∧ |h| ≤ r ∧ |l| ≤ r",
				ByArith(
					hDef,
					lDef,
					underH.At(a.TermAs[Real]("d(1 - i)")),
					overL.At(a.TermAs[Real]("d(1 - i)")),
					highest[1].At(r),
					lowest[1].At(a.TermAs[Real]("-r")),
					dHeight,
					above,
					below))
			hSide := a.Have(
				"so the point at height h lies on the side",
				"«point»(h) ∈ sector_rear_side(I, r, i, c)",
				By(sideHeights.At(h), between, hConstraint))
			lSide := a.Have(
				"and so does the point at height l",
				"«point»(l) ∈ sector_rear_side(I, r, i, c)",
				By(sideHeights.At(l), between, lConstraint))
			hRear := a.Have(
				"no height lies above h, so the point at height h is a rear point",
				"«point»(h) ∈ sector_rear_points(I, r)",
				By(index, sign, hSide, underH, At(rearEnd, I, r, c, i, h)))
			lRear := a.Have(
				"and no height lies below l, so the point at height l is one too",
				"«point»(l) ∈ sector_rear_points(I, r)",
				By(index, sign, lSide, overL, At(rearEnd, I, r, c, i, l)))
			τ, share := a.ObtainAs[Real](
				"the height of d is the point at some τ of the way from l to h",
				"∃t:real. &0 ≤ t ∧ t ≤ &1 ∧ d(1 - i) = (&1 - t) * l + t * h",
				By(between, At(segment, l, a.TermAs[Real]("d(1 - i)"), h)),
				Named("τ"))
			along := a.Have(
				"coordinate by coordinate d is the point at τ of the segment from the one to the other",
				"∀k:num. d(k) = (&1 - τ) * «point»(l, k) + τ * «point»(h, k)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("k")
					atHeight := b.Have(
						"d is the point at its height",
						"d(k) = «point»(d(1 - i), k)",
						By(Normalized, index, At(sideForm, I, r, c, i, d), onSide))
					b.Show(
						"and its height is the point at τ from l to h",
						ByArith(atHeight, share, index))
				}))
			a.Take(a.TermAs[Fun[Nat, Real]]("«point»(l)"))
			a.Take(a.TermAs[Fun[Nat, Real]]("«point»(h)"))
			a.Take(τ)
			a.Show(
				"so d lies on the segment between the two rear points",
				By(lRear, hRear, share, along))
		})
	}),
})}

// SectorRearPointsWithin — a rear point of a sector at a radius lies on a
// segment between two rear points, at the same radius, of any sector within
// it: the rear point lies on a side of the square in the rear cone of the
// sector, the smaller sector has the larger rear cone, so the point lies on
// the same side of the square in that cone, between its two end points.
var SectorRearPointsWithin = sectorRearPointsWithinThm{family.Add(registry.ProofEntry{
	Name: "SectorRearPointsWithin",
	Key:  "prop_76b6ccee96154e7b",
	Build: family.Theorem(Statement{
		Binders: "∀I J:prod(real, real). ∀r:real. ∀d:(num → real).",
		Hypotheses: []string{
			"sector_within(J, I)",
			"d ∈ sector_rear_points(I, r)",
		},
		Conclusion: "∃u w:(num → real). ∃t:real. " +
			"    u ∈ sector_rear_points(J, r) ∧ " +
			"    w ∈ sector_rear_points(J, r) ∧ " +
			"    &0 ≤ t ∧ " +
			"    t ≤ &1 ∧ " +
			"    (∀k:num. d(k) = (&1 - t) * u(k) + t * w(k))",
	}, func(
		a *Argument,
		I, J *Expr[Prod[Real, Real]],
		r *Expr[Real],
		d *Arrow[Nat, Real],
		within, rear Fact,
	) {
		onSides := a.Have(
			"d lies on a side of the square in the rear cone of I",
			"∃i:num. ∃c:real. i < 2 ∧ (c = r ∨ c = -r) ∧ d ∈ sector_rear_side(I, r, i, c)",
			BySets(a.Simplified(rear, Fwd(SectorRearPointsDef))))
		i, c, side := a.Unpack2(onSides)
		onSide := a.Conjuncts(
			side,
			"i is a coordinate of the plane",
			"c is r or -r",
			"d lies on the side of I at i and c")
		slopes := a.Have(
			"the slopes of J are slopes of I",
			"∀s:real. fst(J) ≤ s ∧ s ≤ snd(J) ⇒ fst(I) ≤ s ∧ s ≤ snd(I)",
			Derive(func(b *Argument) {
				b.FixAs[Real]("s")
				slope := b.Assume()
				b.Show(
					"J lies within I",
					ByArith(slope, within, SectorWithinDef))
			}))
		wider := a.Have(
			"so d lies on the same side of the square in the rear cone of J",
			"d ∈ sector_rear_side(J, r, i, c)",
			Simp(Fwd(SectorRearSideDef), Fwd(SectorRearConeDef)),
			BySets(a.Simplified(onSide[2], Fwd(SectorRearSideDef), Fwd(SectorRearConeDef)), slopes))
		a.Show(
			"between the two rear points of J on that side",
			By(onSide[0], onSide[1], wider, At(SectorRearSideSpan, J, r, c, i, d)))
	}),
})}

// SectorRearDrop — a site z of a finite set Z of the plane, moved by the point of height t and back
// by the point of height h of the vertical axis, lies in the rear cone of the sector I once t plus
// the temperature of Z at the two ends of I is at most h. The temperature of z at the slope s,
// z₀·s + z₁, is affine in s, so across I it is at most its value at one end, which the temperature
// of Z there bounds (PointBelowSupport); the move lowers it by h − t.
var SectorRearDrop = sectorRearDropThm{family.Add(registry.ProofEntry{
	Name: "SectorRearDrop",
	Key:  "prop_e7c35ce304cb64c",
	Reading: "A site of a finite set of the plane, moved down the vertical axis by at least " +
		"the set's temperature at the two ends of a sector, lies in the sector's rear cone.",
	Build: family.Theorem(Statement{
		Binders: "∀I:prod(real, real). ∀Z:set(num → real). ∀z:(num → real). ∀t h:real.",
		Hypotheses: []string{
			"finite(Z)",
			"Z ⊆ vec_plane",
			"z ∈ Z",
			"t + max(plane_support(Z, slope_direction(fst(I))), plane_support(Z, slope_direction(snd(I)))) ≤ h",
		},
		Conclusion: "(λk:num. z(k) + depth_site(t)(k) - depth_site(h)(k)) ∈ sector_rear_cone(I)",
	}, func(
		a *Argument,
		I *Expr[Prod[Real, Real]],
		Z *Expr[Set[Fun[Nat, Real]]],
		z *Arrow[Nat, Real],
		t, h *Expr[Real],
		finite, plane, member, high Fact,
	) {
		moved := a.Have(
			"moved so, z is moved by the point of height t − h",
			"(λk:num. z(k) + depth_site(t)(k) - depth_site(h)(k)) = (λk:num. z(k) + depth_site(t - h)(k))",
			Derive(func(b *Argument) {
				b.Do(Funext())
				b.FixAs[Nat]("k")
				b.Show(
					"the points of the vertical axis read their heights at the index 1 and zero elsewhere",
					ByArith(DepthSiteDef))
			}))
		inPlane := a.Have(
			"so it lies in the plane",
			"(λk:num. z(k) + depth_site(t)(k) - depth_site(h)(k)) ∈ vec_plane",
			By(
				moved,
				member,
				plane,
				set_basic.SubsetDef,
				At(euclidean.PlaneAdd, z, a.TermAs[Fun[Nat, Real]]("depth_site(t - h)")),
				At(DepthSiteInPlane, a.TermAs[Real]("t - h"))))
		temperature := a.Have(
			"the temperature of z at the slope s is z₀·s + z₁",
			"∀s:real. ⟪z, slope_direction(s)⟫_2 = z(0) * s + z(1)",
			Derive(func(b *Argument) {
				b.FixAs[Real]("s")
				b.Show(
					"read at the two coordinates",
					Simp(Fwd(finite_polyhedra.PlaneDotCoordinates), Fwd(SlopeDirectionDef)),
					ByArith())
			}))
		lower := a.TermAs[Fun[Nat, Real]]("slope_direction(fst(I))")
		upper := a.TermAs[Fun[Nat, Real]]("slope_direction(snd(I))")
		cold := a.Have(
			"across I the moved point is nowhere warmer than zero",
			Statement{
				Binders:    "∀s:real.",
				Hypotheses: []string{"fst(I) ≤ s ∧ s ≤ snd(I)"},
				Conclusion: "⟪λk:num. z(k) + depth_site(t)(k) - depth_site(h)(k), slope_direction(s)⟫_2 ≤ &0",
			},
			Derive(func(b *Argument) {
				s := b.FixAs[Real]("s")
				slope := b.Assume()
				lowered := b.Have(
					"its temperature at s is that of z lowered by h − t",
					"⟪λk:num. z(k) + depth_site(t)(k) - depth_site(h)(k), slope_direction(s)⟫_2 = "+
						"z(0) * s + z(1) + t - h",
					Simp(Fwd(finite_polyhedra.PlaneDotCoordinates), Fwd(DepthSiteDef), Fwd(SlopeDirectionDef)),
					ByArith())
				lowerEnd := b.TermAs[Real]("fst(I)")
				upperEnd := b.TermAs[Real]("snd(I)")
				bound := At(
					real_sup_inf.MaxLessEq,
					b.TermAs[Real]("plane_support(Z, slope_direction(fst(I)))"),
					b.TermAs[Real]("plane_support(Z, slope_direction(snd(I)))"),
					b.TermAs[Real]("h - t"))
				b.Cases(b.TermAs[Bool]("&0 ≤ z(0)"))
				b.When(
					"z₀ ≥ 0: across I the temperature of z is largest at the upper end",
					func(c *Argument, nonnegative Fact) {
						c.Show(
							"there the temperature of Z bounds it",
							ByArith(
								nonnegative,
								slope,
								lowered,
								high,
								bound,
								temperature.At(upperEnd),
								At(finite_polyhedra.PointBelowSupport, Z, z, upper),
								finite,
								member,
								At(real_order_ring.LessEqMulLeft, c.TermAs[Real]("z(0)"), s, upperEnd)))
					})
				b.Otherwise(
					"z₀ < 0: across I the temperature of z is largest at the lower end",
					func(c *Argument, negative Fact) {
						c.Show(
							"there the temperature of Z bounds it",
							ByArith(
								negative,
								slope,
								lowered,
								high,
								bound,
								temperature.At(lowerEnd),
								At(finite_polyhedra.PointBelowSupport, Z, z, lower),
								finite,
								member,
								At(real_order_ring.LessEqMulLeft, c.TermAs[Real]("&0 - z(0)"), lowerEnd, s)))
					})
			}))
		a.Show(
			"so the moved point lies in the rear cone of I",
			Simp(Fwd(SectorRearConeDef)),
			BySets(inPlane, cold))
	}),
})}

// SectorRearConeSelf — a point moved to itself lies in the rear cone of every sector: the move is
// the origin, a point of the plane whose temperature is zero at every slope.
var SectorRearConeSelf = sectorRearConeSelfThm{family.Add(registry.ProofEntry{
	Name: "SectorRearConeSelf",
	Key:  "prop_5de3f05c5528989c",
	Build: family.Theorem(
		"∀I:prod(real, real). ∀d:(num → real). (λk:num. d(k) - d(k)) ∈ sector_rear_cone(I)",
		func(a *Argument, I *Expr[Prod[Real, Real]], d *Arrow[Nat, Real]) {
			a.Show(
				"the move is the origin, whose temperature is zero at every slope",
				Unfold(SectorRearConeDef),
				Simp(Fwd(real_ring.SubRefl)),
				ByArith(euclidean.OriginInPlane, finite_polyhedra.PlaneDotCoordinates))
		}),
})}
