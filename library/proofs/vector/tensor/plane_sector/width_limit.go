// width_limit.go — the width of a finite set beside the rear points of a sector at radius r, less
// that of the origin beside them, tends to the width of the set in the sector as r grows.
//
// The width a point adds to a set of sites, the rear points of a sector at a radius r beside them,
// tends as r grows to the width the point adds in the sector.

package plane_sector

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/finite_polyhedra"
	"github.com/euc-ai/xugo/library/proofs/measure/product_coordinates/polar_coordinates"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_function_limits"
	"github.com/euc-ai/xugo/library/proofs/real/real_integral"
	"github.com/euc-ai/xugo/library/proofs/real/real_inverse_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_mean_width"
	"github.com/euc-ai/xugo/library/registry"
)

// SectorWidthLimit — the width of a finite nonempty set S together with the rear points of a
// sector at radius r, less the width of the origin together with them, tends to the width of S in
// the sector as r → +∞. In the direction of angle t the difference of the two supports is
// max(h, r·g) − max(0, r·g), with h the support of S and g that of the rear points at radius one:
// it equals h where r·g ≤ −M and vanishes where r·g ≥ M, M bounding h. The support g is negative
// on the arc from θ₁ = π/2 − arctan(snd(I)) to θ₂ = π/2 − arctan(fst(I)), the directions of the
// slopes of the sector, and positive elsewhere on the turn, so off the ends of the arc the
// difference settles at h on the arc and at 0 off it; half the integral of h over the arc is the
// width of S in the sector.
var SectorWidthLimit = sectorWidthLimitThm{family.Add(registry.ProofEntry{
	Name: "SectorWidthLimit",
	Key:  "prop_227ee2b47c1651b9",
	Build: family.Sections(Statement{
		Binders: "∀I:prod(real, real). ∀S:set(num → real).",
		Hypotheses: []string{
			"fst(I) < snd(I)",
			"finite(S)",
			"S ≠ ∅",
		},
		Conclusion: "(λr:real. " +
			"    plane_width(S ∪ sector_rear_points(I, r)) - " +
			"    plane_width({λk:num. &0} ∪ sector_rear_points(I, r))) ⟶ " +
			"sector_width(I, S) (at +∞)",
		Abbrev: Abbrev{
			{Name: "support", Text: "λt:real. plane_support(S, polar_direction(t))"},
			{Name: "rear", Text: "λt:real. plane_support(sector_rear_points(I, &1), polar_direction(t))"},
			{Name: "gap", Text: "λr:real. λt:real. " +
				"    plane_support(S ∪ sector_rear_points(I, r), polar_direction(t)) - " +
				"    plane_support({λk:num. &0} ∪ sector_rear_points(I, r), polar_direction(t))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// The origin alone has support zero in every direction.
		originSupport := ctx.Lemma(
			"∀u:(num → real). plane_support({λk:num. &0}, u) = &0",
			func(a *Argument, u *Arrow[Nat, Real]) {
				origin := a.TermAs[Fun[Nat, Real]]("λk:num. &0")
				a.Show(
					"the support of a single point is its inner product with the direction, zero for the origin",
					ByArith(
						finite_polyhedra.PointSupport.At(origin, u),
						finite_polyhedra.PlaneDotCoordinates.At(origin, u)))
			})
		// The sign of y·sin t − cos t is that of sin(t − θ), θ = π/2 − arctan(y).
		angleSign := ctx.Lemma(Statement{
			Binders:    "∀y θ t:real.",
			Hypotheses: []string{"θ = π / &2 - arctan(y)"},
			Conclusion: "sin(t - θ) = cos(arctan(y)) * (y * sin(t) - cos(t))",
		}, func(a *Argument, y, θ, t *Expr[Real], angleOf Fact) {
			angle := a.TermAs[Real]("arctan(y)")
			sine := a.Have(
				"the tangent of arctan(y) is y, so its sine is y times its cosine",
				"sin(arctan(y)) = y * cos(arctan(y))",
				ByArith(
					real_inverse_trigonometry.TanArctan.At(y),
					real_inverse_trigonometry.RealTanDef.At(angle),
					real_inverse_trigonometry.ArctanBounds.At(y),
					real_trigonometry.CosPositiveHalfPi.At(angle)))
			a.Show(
				"expand the sine of the difference, with cos(π/2 − arctan(y)) = sin(arctan(y))",
				angleOf.Rw(),
				Simp(Fwd(real_trigonometry.SinSub), Fwd(real_trigonometry.CosSubHalfPi)),
				ByArith(sine, real_trigonometry.PiHalfZero, real_trigonometry.SinPiHalf))
		})
		// The sine is negative on (−π, 0) and on (π, 2π).
		sineNegative := ctx.Lemma(Statement{
			Binders:    "∀x:real.",
			Hypotheses: []string{"-π < x ∧ x < &0 ∨ π < x ∧ x < &2 * π"},
			Conclusion: "sin(x) < &0",
		}, func(a *Argument, x *Expr[Real], where Fact) {
			a.Cases(a.Term("x < &0"))
			a.When(
				"on (−π, 0) the sine is minus that of −x, which lies in (0, π)",
				func(b *Argument, negative Fact) {
					b.Show(
						"sin(x) = −sin(−x) < 0",
						ByArith(
							where,
							negative,
							real_trigonometry.SinNeg.At(x),
							real_trigonometry.SinPositivePi.At(b.TermAs[Real]("-x"))))
				})
			a.Otherwise(
				"on (π, 2π) the sine is minus that of x − π, which lies in (0, π)",
				func(b *Argument, positive Fact) {
					shifted := b.TermAs[Real]("x - π")
					b.Show(
						"sin(x) = −sin(x − π) < 0",
						ByArith(
							where,
							positive,
							real_trigonometry.SinAddPi.At(shifted),
							real_trigonometry.SinPositivePi.At(shifted)))
				})
		})
		// On a piece ⟦α, β⟧ of the turn inside which g is not zero, a family F(r) of functions
		// continuous on the line, at most B in size on the turn and zero inside the piece once
		// r·|g| ≥ B, has integrals over the piece that tend to zero.
		offPiece := ctx.Lemma(Statement{
			Binders: "∀α β B:real. ∀g:(real → real). ∀F:(real → real → real).",
			Hypotheses: []string{
				"&0 ≤ α",
				"α < β",
				"β ≤ &2 * π",
				"real_continuous_on(𝕌, g)",
				"∀t:real. α < t ∧ t < β ⇒ g(t) ≠ &0",
				"∀r:real. real_continuous_on(𝕌, F(r))",
				"∀r t:real. &0 < r ∧ &0 ≤ t ∧ t ≤ &2 * π ⇒ |F(r, t)| ≤ B",
				"∀r t:real. &0 < r ∧ α < t ∧ t < β ∧ B ≤ r * |g(t)| ⇒ F(r, t) = &0",
			},
			Conclusion: "(λr:real. real_integral(F(r), α, β)) ⟶ &0 (at +∞)",
		}, func(
			a *Argument,
			α, β, B *Expr[Real],
			g *Arrow[Real, Real],
			F *Arrow2[Real, Real, Real],
			from, ordered, upTo, onLine, apart, familyOnLine, bound, vanish Fact,
		) {
			line := a.TermAs[Set[Real]]("𝕌")
			piece := a.TermAs[Set[Real]]("⟦α, β⟧")
			onPiece := a.Have(
				"g is continuous on the piece",
				"real_continuous_on(⟦α, β⟧, g)",
				By(onLine, set_order.SubsetUniv.At(piece), real_continuous.ContinuousOnSubset.At(g, line, piece)))
			familyOnPiece := a.Have(
				"and so is every F(r)",
				"∀r:real. &0 < r ⇒ real_continuous_on(⟦α, β⟧, F(r))",
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					b.Assume()
					b.Show(
						"as on the whole line",
						By(
							familyOnLine.At(r),
							set_order.SubsetUniv.At(piece),
							real_continuous.ContinuousOnSubset.At(b.TermAs[Fun[Real, Real]]("F(r)"), line, piece)))
				}))
			boundOnPiece := a.Have(
				"F(r) is at most B in size on the piece, which lies within the turn",
				"∀r t:real. &0 < r ∧ α ≤ t ∧ t ≤ β ⇒ |F(r, t)| ≤ B",
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					t := b.FixAs[Real]("t")
					in := b.Assume()
					b.Show(
						"a point of the piece is a point of the turn",
						ByArith(in, from, upTo, bound.At(r, t)))
				}))
			a.Show(
				"so the integrals over the piece tend to zero",
				By(
					ordered,
					onPiece,
					apart,
					familyOnPiece,
					boundOnPiece,
					vanish,
					At(real_integral.IntegralLimitOffEnds, α, β, B, g, F)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			I *Expr[Prod[Real, Real]],
			S *Expr[Set[Fun[Nat, Real]]],
			ordered, finite, inhabited Fact,
		) {
			low := a.TermAs[Real]("fst(I)")
			high := a.TermAs[Real]("snd(I)")
			zero := a.TermAs[Real]("&0")
			turn := a.TermAs[Real]("&2 * π")
			line := a.TermAs[Set[Real]]("𝕌")
			circle := a.TermAs[Set[Real]]("⟦&0, &2 * π⟧")
			unit := a.TermAs[Set[Fun[Nat, Real]]]("sector_rear_points(I, &1)")
			origin := a.TermAs[Set[Fun[Nat, Real]]]("{λk:num. &0}")
			support := a.TermAs[Fun[Real, Real]]("«support»")
			rear := a.TermAs[Fun[Real, Real]]("«rear»")
			gap := a.TermAs[Fun[Real, Fun[Real, Real]]]("«gap»")
			θ1, θ1Def := a.LetAs[Real]("θ₁", "π / &2 - arctan(snd(I))")
			θ2, θ2Def := a.LetAs[Real]("θ₂", "π / &2 - arctan(fst(I))")
			arcs := a.Have(
				"the angles of the two end slopes lie in the upper half turn, that of snd(I) first",
				"&0 < θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < π ∧ π < &2 * π ∧ θ₂ < &2 * π",
				ByArith(
					θ1Def,
					θ2Def,
					ordered,
					real_trigonometry.PiBounds,
					real_inverse_trigonometry.ArctanBounds.At(low),
					real_inverse_trigonometry.ArctanBounds.At(high),
					At(real_inverse_trigonometry.ArctanStrictlyIncreasing, low, high)))
			coordinates := a.Have(
				"the direction of angle t is (cos t, sin t)",
				"∀t:real. polar_direction(t, 0) = cos(t) ∧ polar_direction(t, 1) = sin(t)",
				Derive(func(b *Argument) {
					b.FixAs[Real]("t")
					b.Show(
						"read its two coordinates",
						Simp(Fwd(polar_coordinates.PolarDirectionDef)),
						ByArith())
				}))
			positiveCosines := a.Have(
				"the cosines of the arctangents of the end slopes are positive",
				"&0 < cos(arctan(fst(I))) ∧ &0 < cos(arctan(snd(I)))",
				By(
					real_inverse_trigonometry.ArctanBounds.At(low),
					real_inverse_trigonometry.ArctanBounds.At(high),
					real_trigonometry.CosPositiveHalfPi.At(a.TermAs[Real]("arctan(fst(I))")),
					real_trigonometry.CosPositiveHalfPi.At(a.TermAs[Real]("arctan(snd(I))"))))
			beforeArc := a.Have(
				"before the arc the rear points have positive support",
				"∀t:real. &0 < t ∧ t < θ₁ ⇒ &0 < «rear»(t)",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					in := b.Assume()
					fromHigh := b.Simplified(GroupPremises(θ1Def, At(angleSign, high, θ1, t)))
					side := b.Have(
						"t − θ₁ lies in (−π, 0), where the sine is negative, so snd(I)·sin t < cos t",
						"snd(I) * sin(t) < cos(t)",
						ByArith(in, arcs, positiveCosines, fromHigh, At(sineNegative, b.TermAs[Real]("t - θ₁"))))
					b.Show(
						"so the direction of angle t lies past the greatest slope",
						ByArith(
							side,
							coordinates.At(t),
							At(SectorRearSupportOutside, I, b.TermAs[Fun[Nat, Real]]("polar_direction(t)"))))
				}))
			onArc := a.Have(
				"on the arc the rear points have negative support",
				"∀t:real. θ₁ < t ∧ t < θ₂ ⇒ «rear»(t) < &0",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					in := b.Assume()
					fromHigh := b.Simplified(GroupPremises(θ1Def, At(angleSign, high, θ1, t)))
					fromLow := b.Simplified(GroupPremises(θ2Def, At(angleSign, low, θ2, t)))
					aboveLow := b.Have(
						"t − θ₂ lies in (−π, 0), where the sine is negative, so fst(I)·sin t < cos t",
						"fst(I) * sin(t) < cos(t)",
						ByArith(in, arcs, positiveCosines, fromLow, At(sineNegative, b.TermAs[Real]("t - θ₂"))))
					belowHigh := b.Have(
						"t − θ₁ lies in (0, π), where the sine is positive, so cos t < snd(I)·sin t",
						"cos(t) < snd(I) * sin(t)",
						ByArith(
							in,
							arcs,
							positiveCosines,
							fromHigh,
							real_trigonometry.SinPositivePi.At(b.TermAs[Real]("t - θ₁"))))
					b.Show(
						"so the direction of angle t lies strictly inside the slopes",
						ByArith(
							ordered,
							aboveLow,
							belowHigh,
							coordinates.At(t),
							At(SectorRearSupportInside, I, b.TermAs[Fun[Nat, Real]]("polar_direction(t)"))))
				}))
			afterArc := a.Have(
				"after the arc the rear points have positive support again",
				"∀t:real. θ₂ < t ∧ t < &2 * π ⇒ &0 < «rear»(t)",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					in := b.Assume()
					fromHigh := b.Simplified(GroupPremises(θ1Def, At(angleSign, high, θ1, t)))
					fromLow := b.Simplified(GroupPremises(θ2Def, At(angleSign, low, θ2, t)))
					outside := b.Have(
						"the direction of angle t lies past the least slope or past the greatest",
						"cos(t) < fst(I) * sin(t) ∨ snd(I) * sin(t) < cos(t)",
						Derive(func(c *Argument) {
							c.Cases(c.Term("t - θ₂ < π"))
							c.When(
								"t − θ₂ lies in (0, π), where the sine is positive",
								func(d *Argument, near Fact) {
									d.Show(
										"so cos t < fst(I)·sin t",
										ByArith(
											in,
											near,
											positiveCosines,
											fromLow,
											real_trigonometry.SinPositivePi.At(d.TermAs[Real]("t - θ₂"))))
								})
							c.Otherwise(
								"t − θ₁ then lies in (π, 2π), where the sine is negative",
								func(d *Argument, far Fact) {
									d.Show(
										"so snd(I)·sin t < cos t",
										ByArith(in, far, arcs, positiveCosines, fromHigh, At(sineNegative, d.TermAs[Real]("t - θ₁"))))
								})
						}))
					b.Show(
						"so the support of the rear points is positive at its direction",
						ByArith(
							outside,
							coordinates.At(t),
							At(SectorRearSupportOutside, I, b.TermAs[Fun[Nat, Real]]("polar_direction(t)"))))
				}))
			turnOrdered := a.Have(
				"a turn has positive length",
				"&0 ≤ &2 * π",
				ByArith(real_trigonometry.PiBounds))
			supportContinuous := a.Have(
				"the support of S is continuous along the circle",
				"real_continuous_on(𝕌, «support»)",
				By(finite, inhabited, At(tensor_mean_width.PlaneSupportContinuous, S)))
			supportOnTurn := a.Have(
				"in particular on a turn",
				"real_continuous_on(⟦&0, &2 * π⟧, «support»)",
				By(
					supportContinuous,
					set_order.SubsetUniv.At(circle),
					real_continuous.ContinuousOnSubset.At(support, line, circle)))
			_, bounded := a.ObtainAs[Real](
				"so it is bounded on a turn, by M say",
				"∃M:real. ∀x:real. &0 ≤ x ∧ x ≤ &2 * π ⇒ |«support»(x)| ≤ M",
				By(
					turnOrdered,
					supportOnTurn,
					real_integral.ContinuousHasIntegral.At(support, zero, turn),
					real_integral.IntegrableBounded.At(
						support,
						zero,
						turn,
						a.TermAs[Real]("real_integral(«support», &0, &2 * π)"))),
				Named("M"))
			nonneg := a.Have(
				"M bounds an absolute value, so it is not negative",
				"&0 ≤ M",
				ByArith(turnOrdered, bounded.At(zero)))
			rearFinite := SectorRearPointsFinite.At(I, a.TermAs[Real]("&1"))
			rearInhabited := At(SectorRearPointsNonempty, I)
			rearContinuous := a.Have(
				"the support of the rear points at radius one is continuous along the circle",
				"real_continuous_on(𝕌, «rear»)",
				By(rearFinite, rearInhabited, At(tensor_mean_width.PlaneSupportContinuous, unit)))
			originFinite := a.Have(
				"the origin alone is a finite set with a point",
				"finite({λk:num. &0}) ∧ {λk:num. &0} ≠ ∅",
				BySets(finite_set.FiniteSing.At(a.TermAs[Fun[Nat, Real]]("λk:num. &0"))))
			joinedFinite := a.Have(
				"S beside the rear points at any radius is a finite set with a point",
				"∀r:real. finite(S ∪ sector_rear_points(I, r)) ∧ S ∪ sector_rear_points(I, r) ≠ ∅",
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					b.Show(
						"a union of two finite sets, S having a point",
						BySets(
							finite,
							inhabited,
							SectorRearPointsFinite.At(I, r),
							finite_set.FiniteUnion.At(S, b.TermAs[Set[Fun[Nat, Real]]]("sector_rear_points(I, r)"))))
				}))
			besideFinite := a.Have(
				"and so is the origin beside them",
				"∀r:real. "+
					"    finite({λk:num. &0} ∪ sector_rear_points(I, r)) ∧ {λk:num. &0} ∪ sector_rear_points(I, r) ≠ ∅",
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					b.Show(
						"a union of two finite sets, the origin a point of it",
						BySets(
							originFinite,
							SectorRearPointsFinite.At(I, r),
							finite_set.FiniteUnion.At(origin, b.TermAs[Set[Fun[Nat, Real]]]("sector_rear_points(I, r)"))))
				}))
			gapContinuous := a.Have(
				"the difference of the two supports is continuous along the circle",
				"∀r:real. real_continuous_on(𝕌, «gap»(r))",
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					joined := b.TermAs[Set[Fun[Nat, Real]]]("S ∪ sector_rear_points(I, r)")
					beside := b.TermAs[Set[Fun[Nat, Real]]]("{λk:num. &0} ∪ sector_rear_points(I, r)")
					b.Show(
						"each support is continuous, and so is their difference",
						By(
							joinedFinite.At(r),
							besideFinite.At(r),
							At(tensor_mean_width.PlaneSupportContinuous, joined),
							At(tensor_mean_width.PlaneSupportContinuous, beside),
							real_continuous.ContinuousOnSub.At(
								b.TermAs[Fun[Real, Real]](
									"λt:real. plane_support(S ∪ sector_rear_points(I, r), polar_direction(t))"),
								b.TermAs[Fun[Real, Real]](
									"λt:real. plane_support({λk:num. &0} ∪ sector_rear_points(I, r), polar_direction(t))"),
								line)))
				}))
			formula := a.Have(
				"at r > 0 the gap is max(h, r·g) − max(0, r·g)",
				"∀r t:real. &0 < r ⇒ «gap»(r, t) = max(«support»(t), r * «rear»(t)) - max(&0, r * «rear»(t))",
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					b.FixAs[Real]("t")
					positive := b.Assume()
					direction := b.TermAs[Fun[Nat, Real]]("polar_direction(t)")
					radius := b.TermAs[Set[Fun[Nat, Real]]]("sector_rear_points(I, r)")
					scaledInhabited := b.Have(
						"the rear points at radius r are r times those at radius one, so there are some",
						"sector_rear_points(I, r) ≠ ∅",
						BySets(positive, rearInhabited, SectorRearPointsScale.At(I, r)))
					scaledSupport := b.Have(
						"and their support is r times that at radius one",
						"plane_support(sector_rear_points(I, r), polar_direction(t)) = r * «rear»(t)",
						ByArith(
							positive,
							rearInhabited,
							rearFinite,
							SectorRearPointsScale.At(I, r),
							tensor_mean_width.PlaneSupportScale.At(unit, r, direction)))
					withS := b.Have(
						"the support of S beside them is the larger of the two supports",
						"plane_support(S ∪ sector_rear_points(I, r), polar_direction(t)) = "+
							"max(«support»(t), plane_support(sector_rear_points(I, r), polar_direction(t)))",
						By(
							finite,
							inhabited,
							SectorRearPointsFinite.At(I, r),
							scaledInhabited,
							At(tensor_mean_width.PlaneSupportUnion, S, radius, direction)))
					withOrigin := b.Have(
						"and so is that of the origin beside them, the origin's support being zero",
						"plane_support({λk:num. &0} ∪ sector_rear_points(I, r), polar_direction(t)) = "+
							"max(&0, plane_support(sector_rear_points(I, r), polar_direction(t)))",
						By(
							originFinite,
							SectorRearPointsFinite.At(I, r),
							scaledInhabited,
							At(originSupport, direction),
							At(tensor_mean_width.PlaneSupportUnion, origin, radius, direction)))
					b.Show(
						"the gap is the difference of the two",
						ByArith(withS, withOrigin, scaledSupport))
				}))
			estimates := a.Have(
				"on a turn the gap is at most M in size, vanishes once r·g ≥ M, and is h once r·g ≤ −M",
				Statement{
					Binders: "∀r t:real.",
					Hypotheses: []string{
						"&0 < r",
						"&0 ≤ t",
						"t ≤ &2 * π",
					},
					Conclusion: "|«gap»(r, t)| ≤ M ∧ " +
						"(M ≤ r * «rear»(t) ⇒ «gap»(r, t) = &0) ∧ " +
						"(r * «rear»(t) ≤ -M ⇒ «gap»(r, t) = «support»(t))",
				},
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					t := b.FixAs[Real]("t")
					in := b.Assume()
					b.Show(
						"read the two maxima, |h| being at most M",
						ByArith(in, nonneg, formula.At(r, t), bounded.At(t)))
				}))
			asIntegral := a.Have(
				"each width is half the integral of its support around "+
					"a turn, so their difference is half that of the gap",
				"∀r:real. "+
					"    plane_width(S ∪ sector_rear_points(I, r)) - "+
					"    plane_width({λk:num. &0} ∪ sector_rear_points(I, r)) = "+
					"    real_integral(«gap»(r), &0, &2 * π) / &2",
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					joined := b.TermAs[Set[Fun[Nat, Real]]]("S ∪ sector_rear_points(I, r)")
					beside := b.TermAs[Set[Fun[Nat, Real]]]("{λk:num. &0} ∪ sector_rear_points(I, r)")
					first := b.TermAs[Fun[Real, Real]](
						"λt:real. plane_support(S ∪ sector_rear_points(I, r), polar_direction(t))")
					second := b.TermAs[Fun[Real, Real]](
						"λt:real. plane_support({λk:num. &0} ∪ sector_rear_points(I, r), polar_direction(t))")
					firstIntegral := b.Have(
						"the first support has an integral around a turn",
						"real_has_integral(λt:real. plane_support(S ∪ sector_rear_points(I, r), polar_direction(t)), "+
							"    &0, "+
							"    &2 * π, "+
							"    real_integral(λt:real. plane_support(S ∪ sector_rear_points(I, r), polar_direction(t)), "+
							"        &0, "+
							"        &2 * π))",
						By(
							joinedFinite.At(r),
							turnOrdered,
							At(tensor_mean_width.PlaneSupportContinuous, joined),
							set_order.SubsetUniv.At(circle),
							real_continuous.ContinuousOnSubset.At(first, line, circle),
							real_integral.ContinuousHasIntegral.At(first, zero, turn)))
					secondIntegral := b.Have(
						"and so has the second",
						"real_has_integral( "+
							"    λt:real. plane_support({λk:num. &0} ∪ sector_rear_points(I, r), polar_direction(t)), "+
							"    &0, "+
							"    &2 * π, "+
							"    real_integral( "+
							"        λt:real. plane_support({λk:num. &0} ∪ sector_rear_points(I, r), polar_direction(t)), "+
							"        &0, "+
							"        &2 * π))",
						By(
							besideFinite.At(r),
							turnOrdered,
							At(tensor_mean_width.PlaneSupportContinuous, beside),
							set_order.SubsetUniv.At(circle),
							real_continuous.ContinuousOnSubset.At(second, line, circle),
							real_integral.ContinuousHasIntegral.At(second, zero, turn)))
					firstValue := b.TermAs[Real](
						"real_integral(λt:real. plane_support(S ∪ sector_rear_points(I, r), polar_direction(t)), " +
							"    &0, " +
							"    &2 * π)")
					secondValue := b.TermAs[Real](
						"real_integral( " +
							"    λt:real. plane_support({λk:num. &0} ∪ sector_rear_points(I, r), polar_direction(t)), " +
							"    &0, " +
							"    &2 * π)")
					difference := b.Have(
						"the integral of the gap is the difference of the two integrals",
						"real_integral(«gap»(r), &0, &2 * π) = "+
							"real_integral(λt:real. plane_support(S ∪ sector_rear_points(I, r), polar_direction(t)), "+
							"    &0, "+
							"    &2 * π) - "+
							"real_integral( "+
							"    λt:real. plane_support({λk:num. &0} ∪ sector_rear_points(I, r), polar_direction(t)), "+
							"    &0, "+
							"    &2 * π)",
						By(
							firstIntegral,
							secondIntegral,
							real_integral.HasIntegralSub.At(first, second, zero, turn, firstValue, secondValue),
							real_integral.HasIntegralValue.At(
								b.TermAs[Fun[Real, Real]]("«gap»(r)"),
								zero,
								turn,
								b.TermAs[Real](
									"real_integral(λt:real. plane_support(S ∪ sector_rear_points(I, r), polar_direction(t)), "+
										"    &0, "+
										"    &2 * π) - "+
										"real_integral( "+
										"    λt:real. plane_support({λk:num. &0} ∪ sector_rear_points(I, r), polar_direction(t)), "+
										"    &0, "+
										"    &2 * π)"))))
					b.Show(
						"each width is half its support's integral around a turn",
						ByArith(
							difference,
							tensor_mean_width.PlaneWidthDef.At(joined),
							tensor_mean_width.PlaneWidthDef.At(beside),
							tensor_mean_width.HalfArcDef.At(
								b.TermAs[Fun[Fun[Nat, Real], Real]]("plane_support(S ∪ sector_rear_points(I, r))")),
							tensor_mean_width.HalfArcDef.At(
								b.TermAs[Fun[Fun[Nat, Real], Real]]("plane_support({λk:num. &0} ∪ sector_rear_points(I, r))"))))
				}))
			pieces := a.Have(
				"cut the turn at θ₁ and θ₂, and on the arc take h out of the gap",
				"∀r:real. "+
					"    real_integral(«gap»(r), &0, &2 * π) = "+
					"    real_integral(«gap»(r), &0, θ₁) + "+
					"    real_integral(λt:real. «gap»(r, t) - «support»(t), θ₁, θ₂) + "+
					"    real_integral(«gap»(r), θ₂, &2 * π) + "+
					"    real_integral(«support», θ₁, θ₂)",
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					gapR := b.TermAs[Fun[Real, Real]]("«gap»(r)")
					onTurn := b.Have(
						"the gap is continuous on a turn",
						"real_continuous_on(⟦&0, &2 * π⟧, «gap»(r))",
						By(
							gapContinuous.At(r),
							set_order.SubsetUniv.At(circle),
							real_continuous.ContinuousOnSubset.At(gapR, line, circle)))
					arcGap := b.Have(
						"so it has an integral over the arc",
						"real_has_integral(«gap»(r), θ₁, θ₂, real_integral(«gap»(r), θ₁, θ₂))",
						ByArith(onTurn, arcs, real_integral.SubintervalHasIntegral.At(gapR, zero, turn, θ1, θ2)))
					arcSupport := b.Have(
						"and so has the support of S",
						"real_has_integral(«support», θ₁, θ₂, real_integral(«support», θ₁, θ₂))",
						ByArith(supportOnTurn, arcs, real_integral.SubintervalHasIntegral.At(support, zero, turn, θ1, θ2)))
					takenOut := b.Have(
						"the integral over the arc of the gap less h is the difference of the two",
						"real_integral(λt:real. «gap»(r, t) - «support»(t), θ₁, θ₂) = "+
							"real_integral(«gap»(r), θ₁, θ₂) - real_integral(«support», θ₁, θ₂)",
						By(
							arcGap,
							arcSupport,
							real_integral.HasIntegralSub.At(
								gapR,
								support,
								θ1,
								θ2,
								b.TermAs[Real]("real_integral(«gap»(r), θ₁, θ₂)"),
								b.TermAs[Real]("real_integral(«support», θ₁, θ₂)")),
							real_integral.HasIntegralValue.At(
								b.TermAs[Fun[Real, Real]]("λt:real. «gap»(r, t) - «support»(t)"),
								θ1,
								θ2,
								b.TermAs[Real]("real_integral(«gap»(r), θ₁, θ₂) - real_integral(«support», θ₁, θ₂)"))))
					b.Show(
						"the integral around the turn is the sum over its three pieces",
						ByArith(
							takenOut,
							onTurn,
							arcs,
							real_integral.IntegralAdditive.At(gapR, zero, turn, zero, θ1, θ2),
							real_integral.IntegralAdditive.At(gapR, zero, turn, zero, θ2, turn)))
				}))
			width := a.Have(
				"over the arc h integrates to twice the width of S in the sector",
				"real_integral(«support», θ₁, θ₂) = &2 * sector_width(I, S)",
				By(Normalized, ordered, finite, inhabited, θ1Def, θ2Def, At(ArcSectorWidth, I, S)))
			twice := a.TermAs[Real]("&2 * M")
			offset := a.TermAs[Fun[Real, Fun[Real, Real]]]("λr:real. λt:real. «gap»(r, t) - «support»(t)")
			turnPieces := a.Have(
				"the stretch before the arc, the arc and the stretch after it are pieces of the turn",
				"(&0 ≤ &0 ∧ &0 < θ₁ ∧ θ₁ ≤ &2 * π) ∧ "+
					"(&0 ≤ θ₁ ∧ θ₁ < θ₂ ∧ θ₂ ≤ &2 * π) ∧ "+
					"(&0 ≤ θ₂ ∧ θ₂ < &2 * π ∧ &2 * π ≤ &2 * π)",
				ByArith(arcs))
			gapBound := a.Have(
				"on the turn the gap is at most 2M in size",
				"∀r t:real. &0 < r ∧ &0 ≤ t ∧ t ≤ &2 * π ⇒ |«gap»(r, t)| ≤ &2 * M",
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					t := b.FixAs[Real]("t")
					in := b.Assume()
					b.Show(
						"it is at most M there",
						ByArith(in, nonneg, estimates.At(r, t)))
				}))
			offsetContinuous := a.Have(
				"the gap less h is continuous along the circle",
				"∀r:real. real_continuous_on(𝕌, λt:real. «gap»(r, t) - «support»(t))",
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					b.Show(
						"as the difference of two continuous functions",
						By(
							gapContinuous.At(r),
							supportContinuous,
							real_continuous.ContinuousOnSub.At(b.TermAs[Fun[Real, Real]]("«gap»(r)"), support, line)))
				}))
			offsetBound := a.Have(
				"and at most 2M in size on the turn",
				"∀r t:real. &0 < r ∧ &0 ≤ t ∧ t ≤ &2 * π ⇒ |«gap»(r, t) - «support»(t)| ≤ &2 * M",
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					t := b.FixAs[Real]("t")
					in := b.Assume()
					b.Show(
						"each of the gap and h is at most M in size",
						ByArith(in, estimates.At(r, t), bounded.At(t)))
				}))
			apartBefore := a.Have(
				"before the arc g is positive, so not zero",
				"∀t:real. &0 < t ∧ t < θ₁ ⇒ «rear»(t) ≠ &0",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					in := b.Assume()
					b.Show(
						"g is positive there",
						ByArith(in, beforeArc.At(t)))
				}))
			vanishBefore := a.Have(
				"and the gap vanishes there once r·|g| ≥ 2M",
				"∀r t:real. &0 < r ∧ &0 < t ∧ t < θ₁ ∧ &2 * M ≤ r * |«rear»(t)| ⇒ «gap»(r, t) = &0",
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					t := b.FixAs[Real]("t")
					in := b.Assume()
					b.Show(
						"g is positive there, so r·g ≥ M",
						ByArith(in, arcs, nonneg, beforeArc.At(t), estimates.At(r, t)))
				}))
			limitBefore := a.Have(
				"so the integral of the gap before the arc tends to zero",
				"(λr:real. real_integral(«gap»(r), &0, θ₁)) ⟶ &0 (at +∞)",
				By(
					turnPieces,
					rearContinuous,
					apartBefore,
					gapContinuous,
					gapBound,
					vanishBefore,
					At(offPiece, zero, θ1, twice, rear, gap)))
			apartOn := a.Have(
				"on the arc g is negative, so not zero",
				"∀t:real. θ₁ < t ∧ t < θ₂ ⇒ «rear»(t) ≠ &0",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					in := b.Assume()
					b.Show(
						"g is negative there",
						ByArith(in, onArc.At(t)))
				}))
			vanishOn := a.Have(
				"and the gap less h vanishes there once r·|g| ≥ 2M",
				"∀r t:real. &0 < r ∧ θ₁ < t ∧ t < θ₂ ∧ &2 * M ≤ r * |«rear»(t)| ⇒ «gap»(r, t) - «support»(t) = &0",
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					t := b.FixAs[Real]("t")
					in := b.Assume()
					b.Show(
						"g is negative there, so r·g ≤ −M and the gap is h",
						ByArith(in, arcs, nonneg, onArc.At(t), estimates.At(r, t)))
				}))
			limitOn := a.Have(
				"so the integral of the gap less h over the arc tends to zero",
				"(λr:real. real_integral(λt:real. «gap»(r, t) - «support»(t), θ₁, θ₂)) ⟶ &0 (at +∞)",
				By(
					turnPieces,
					rearContinuous,
					apartOn,
					offsetContinuous,
					offsetBound,
					vanishOn,
					At(offPiece, θ1, θ2, twice, rear, offset)))
			apartAfter := a.Have(
				"after the arc g is positive again, so not zero",
				"∀t:real. θ₂ < t ∧ t < &2 * π ⇒ «rear»(t) ≠ &0",
				Derive(func(b *Argument) {
					t := b.FixAs[Real]("t")
					in := b.Assume()
					b.Show(
						"g is positive there",
						ByArith(in, afterArc.At(t)))
				}))
			vanishAfter := a.Have(
				"and the gap vanishes there once r·|g| ≥ 2M",
				"∀r t:real. &0 < r ∧ θ₂ < t ∧ t < &2 * π ∧ &2 * M ≤ r * |«rear»(t)| ⇒ «gap»(r, t) = &0",
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					t := b.FixAs[Real]("t")
					in := b.Assume()
					b.Show(
						"g is positive there, so r·g ≥ M",
						ByArith(in, arcs, nonneg, afterArc.At(t), estimates.At(r, t)))
				}))
			limitAfter := a.Have(
				"so the integral of the gap after the arc tends to zero",
				"(λr:real. real_integral(«gap»(r), θ₂, &2 * π)) ⟶ &0 (at +∞)",
				By(
					turnPieces,
					rearContinuous,
					apartAfter,
					gapContinuous,
					gapBound,
					vanishAfter,
					At(offPiece, θ2, turn, twice, rear, gap)))
			before := a.TermAs[Fun[Real, Real]]("λr:real. real_integral(«gap»(r), &0, θ₁)")
			along := a.TermAs[Fun[Real, Real]](
				"λr:real. real_integral(λt:real. «gap»(r, t) - «support»(t), θ₁, θ₂)")
			after := a.TermAs[Fun[Real, Real]]("λr:real. real_integral(«gap»(r), θ₂, &2 * π)")
			firstTwo := a.TermAs[Fun[Real, Real]](
				"λr:real. " +
					"    real_integral(«gap»(r), &0, θ₁) + real_integral(λt:real. «gap»(r, t) - «support»(t), θ₁, θ₂)")
			allThree := a.TermAs[Fun[Real, Real]](
				"λr:real. " +
					"    real_integral(«gap»(r), &0, θ₁) + " +
					"    real_integral(λt:real. «gap»(r, t) - «support»(t), θ₁, θ₂) + " +
					"    real_integral(«gap»(r), θ₂, &2 * π)")
			halved := a.TermAs[Fun[Real, Real]](
				"λr:real. " +
					"    &1 / " +
					"    &2 * " +
					"    (real_integral(«gap»(r), &0, θ₁) + " +
					"        real_integral(λt:real. «gap»(r, t) - «support»(t), θ₁, θ₂) + " +
					"        real_integral(«gap»(r), θ₂, &2 * π))")
			constant := a.TermAs[Fun[Real, Real]]("λr:real. sector_width(I, S)")
			sumLimit := a.Have(
				"so half the three integrals, plus the width of S in the sector, tends to that width",
				"(λr:real. "+
					"    &1 / "+
					"    &2 * "+
					"    (real_integral(«gap»(r), &0, θ₁) + "+
					"        real_integral(λt:real. «gap»(r, t) - «support»(t), θ₁, θ₂) + "+
					"        real_integral(«gap»(r), θ₂, &2 * π)) + "+
					"    sector_width(I, S)) ⟶ "+
					"(&1 / &2 * (&0 + &0 + &0) + sector_width(I, S)) (at +∞)",
				By(
					limitBefore,
					limitOn,
					limitAfter,
					At(real_function_limits.LimitAtPosInfinityAdd, before, along, zero, zero),
					At(real_function_limits.LimitAtPosInfinityAdd, firstTwo, after, a.TermAs[Real]("&0 + &0"), zero),
					At(
						real_function_limits.LimitAtPosInfinityScale,
						allThree,
						a.TermAs[Real]("&0 + &0 + &0"),
						a.TermAs[Real]("&1 / &2")),
					At(real_function_limits.LimitAtPosInfinityConst, a.TermAs[Real]("sector_width(I, S)")),
					At(
						real_function_limits.LimitAtPosInfinityAdd,
						halved,
						constant,
						a.TermAs[Real]("&1 / &2 * (&0 + &0 + &0)"),
						a.TermAs[Real]("sector_width(I, S)"))))
			decomposition := a.Have(
				"and the difference of the widths is that half of "+
					"the three integrals plus the width of S in the sector",
				"(λr:real. "+
					"    plane_width(S ∪ sector_rear_points(I, r)) - "+
					"    plane_width({λk:num. &0} ∪ sector_rear_points(I, r))) = "+
					"(λr:real. "+
					"    &1 / "+
					"    &2 * "+
					"    (real_integral(«gap»(r), &0, θ₁) + "+
					"        real_integral(λt:real. «gap»(r, t) - «support»(t), θ₁, θ₂) + "+
					"        real_integral(«gap»(r), θ₂, &2 * π)) + "+
					"    sector_width(I, S))",
				Funext(),
				Derive(func(b *Argument) {
					r := b.FixAs[Real]("r")
					b.Show(
						"the width difference is half the gap integral, cut into its pieces",
						ByArith(asIntegral.At(r), pieces.At(r), width))
				}))
			a.Show(
				"so the difference of the widths tends to the width of S in the sector",
				decomposition.Rw(),
				ByArith(sumLimit))
		})
	}),
})}

// RearWidthIncreaseLimit — adding a point b to a finite nonempty set Z of sites raises the width of
// Z with the rear points of a sector I at the radius r by an amount that tends, as r grows, to the
// increase of the width of Z in I. The width of each set with the rear points, less that of the
// origin with them, tends to the set's width in I (SectorWidthLimit), at Z with b and at Z; the
// difference of the two differences is the increase, and it tends to the difference of the limits.
var RearWidthIncreaseLimit = rearWidthIncreaseLimitThm{family.Add(registry.ProofEntry{
	Name: "RearWidthIncreaseLimit",
	Key:  "prop_ff1c65897f45a992",
	Build: family.Theorem(Statement{
		Binders: "∀I:prod(real, real). ∀Z:set(num → real). ∀b:(num → real).",
		Hypotheses: []string{
			"fst(I) < snd(I)",
			"finite(Z)",
			"Z ≠ ∅",
		},
		Conclusion: "(λr:real. " +
			"    plane_width(Z ∪ {b} ∪ sector_rear_points(I, r)) - " +
			"    plane_width(Z ∪ sector_rear_points(I, r))) ⟶ " +
			"sector_width(I, Z ∪ {b}) - sector_width(I, Z) (at +∞)",
		Abbrev: Abbrev{
			// The width of Z with b and the rear points at the radius r, less that of the origin with them.
			{Name: "withB", Text: "λr:real. " +
				"    plane_width(Z ∪ {b} ∪ sector_rear_points(I, r)) - " +
				"    plane_width({λk:num. &0} ∪ sector_rear_points(I, r))"},
			// The same for Z alone.
			{Name: "withoutB", Text: "λr:real. " +
				"    plane_width(Z ∪ sector_rear_points(I, r)) - " +
				"    plane_width({λk:num. &0} ∪ sector_rear_points(I, r))"},
		},
	}, func(
		a *Argument,
		I *Expr[Prod[Real, Real]],
		Z *Expr[Set[Fun[Nat, Real]]],
		b *Arrow[Nat, Real],
		ordered, finite, nonempty Fact,
	) {
		limits := a.Conjuncts(
			a.Have(
				"each width with the rear points, less that of the origin "+
					"with them, tends to the width in I, at Z with b and at Z",
				"«withB» ⟶ sector_width(I, Z ∪ {b}) (at +∞) ∧ «withoutB» ⟶ sector_width(I, Z) (at +∞)",
				BySets(
					finite,
					nonempty,
					ordered,
					At(SectorWidthLimit, I, a.TermAs[Set[Fun[Nat, Real]]]("Z ∪ {b}")),
					At(SectorWidthLimit, I, Z),
					finite_set.FiniteUnion,
					finite_set.FiniteSing)),
			"with b the difference tends to the width of Z with b in I",
			"without b it tends to the width of Z in I")
		withBLimit, withoutBLimit := limits[0], limits[1]
		withoutB := a.TermAs[Fun[Real, Real]]("«withoutB»")
		widthZ := a.TermAs[Real]("sector_width(I, Z)")
		minusOne := a.TermAs[Real]("-&1")
		combined := a.Have(
			"the first difference less the second tends to the first limit less the second",
			"(λr:real. «withB»(r) + -&1 * «withoutB»(r)) ⟶ "+
				"sector_width(I, Z ∪ {b}) + -&1 * sector_width(I, Z) (at +∞)",
			By(
				withBLimit,
				withoutBLimit,
				At(real_function_limits.LimitAtPosInfinityScale, withoutB, widthZ, minusOne),
				At(
					real_function_limits.LimitAtPosInfinityAdd,
					a.TermAs[Fun[Real, Real]]("«withB»"),
					a.TermAs[Fun[Real, Real]]("λx:real. -&1 * «withoutB»(x)"),
					a.TermAs[Real]("sector_width(I, Z ∪ {b})"),
					a.TermAs[Real]("-&1 * sector_width(I, Z)"))))
		increase := a.Have(
			"the width of the origin with the rear points cancels from the difference",
			"(λr:real. «withB»(r) + -&1 * «withoutB»(r)) = "+
				"(λr:real. "+
				"    plane_width(Z ∪ {b} ∪ sector_rear_points(I, r)) - "+
				"    plane_width(Z ∪ sector_rear_points(I, r))) ∧ "+
				"sector_width(I, Z ∪ {b}) + -&1 * sector_width(I, Z) = "+
				"sector_width(I, Z ∪ {b}) - sector_width(I, Z)",
			SplitConj(
				Case(
					"at every radius the two widths of the origin with the rear points cancel",
					Funext(),
					ByArith()),
				Case(
					"and the limits subtract",
					ByArith())))
		a.Show(
			"so the increase tends to the increase of the width in I",
			By(combined, increase))
	}),
})}
