// pseudometric.go — a pseudometric: the distance of a metric space is one,
// it is read one clause at a time, and its distance is never negative;
// Busemann's convexity read at two segments; and what it gives on the whole
// type: balls are convex, and a map choosing a dividing point on every
// segment moves at unit fractional speed and obeys Busemann's inequality.

package metric_space

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// MetricSpacePseudometric — the distance of a metric space is a pseudometric
// on its carrier: a point is at distance zero from itself, the distance reads
// the same both ways, and a detour is never shorter.
var MetricSpacePseudometric = metricSpacePseudometricThm{family.Add(registry.ProofEntry{
	Name: "MetricSpacePseudometric",
	Key:  "prop_a2750a91378addaf",
	Build: MetricSpace.Law("pseudometric(M, d)",
		func(a *Argument, metric MetricSpaceFact[on.M]) {
			a.Show(
				"a point is at distance zero from itself, the distance is symmetric, and a detour is never shorter",
				Simp(Fwd(PseudometricDef)),
				By(DistSelf.Read(metric), DistSym.Read(metric), DistTriangle.Read(metric)))
		}),
})}

// PseudometricDistSelf — a point of M is at distance zero from itself.
var PseudometricDistSelf = pseudometricDistSelfThm{family.Add(registry.ProofEntry{
	Name: "PseudometricDistSelf",
	Key:  "prop_261e200414cf61bf",
	Build: PseudometricDef.Entry().Conjunct(Statement{
		Binders: "∀x:A.",
		Hypotheses: []string{
			"x ∈ M",
		},
		Conclusion: "d(x, x) = &0",
	}),
})}

// PseudometricDistSym — the distance reads the same both ways.
var PseudometricDistSym = pseudometricDistSymThm{family.Add(registry.ProofEntry{
	Name: "PseudometricDistSym",
	Key:  "prop_767c69444671dbdc",
	Build: PseudometricDef.Entry().Conjunct(Statement{
		Binders: "∀x y:A.",
		Hypotheses: []string{
			"x ∈ M",
			"y ∈ M",
		},
		Conclusion: "d(x, y) = d(y, x)",
	}),
})}

// PseudometricDistTriangle — a detour through a third point is never
// shorter.
var PseudometricDistTriangle = pseudometricDistTriangleThm{family.Add(registry.ProofEntry{
	Name: "PseudometricDistTriangle",
	Key:  "prop_8af6a4cb7f5f78ec",
	Build: PseudometricDef.Entry().Conjunct(Statement{
		Binders: "∀x y z:A.",
		Hypotheses: []string{
			"x ∈ M",
			"y ∈ M",
			"z ∈ M",
		},
		Conclusion: "d(x, z) ≤ d(x, y) + d(y, z)",
	}),
})}

// PseudometricDistNonneg — the distance of a pseudometric is never
// negative. Going from x to y and back is a detour from x to itself, so it
// is at least d(x, x), which is zero; the way back is as long as the way
// out, so twice d(x, y) is at least zero.
var PseudometricDistNonneg = pseudometricDistNonnegThm{family.Add(registry.ProofEntry{
	Name: "PseudometricDistNonneg",
	Key:  "prop_b87d1adb58f0ecff",
	Build: PseudometricDef.Entry().Law(Statement{
		Binders: "∀x y:A.",
		Hypotheses: []string{
			"x ∈ M",
			"y ∈ M",
		},
		Conclusion: "&0 ≤ d(x, y)",
	},
		func(a *Argument, pseudometric Fact, x, y *Expr[A], xIn, yIn Fact) {
			a.Show(
				"the round trip through y is no shorter than staying at x, which "+
					"covers no distance, and the way back is as long as the way out",
				ByArith(
					xIn,
					yIn,
					Read(PseudometricDistTriangle, pseudometric).At(x, y, x),
					Read(PseudometricDistSelf, pseudometric).At(x),
					Read(PseudometricDistSym, pseudometric).At(x, y)))
		}),
})}

// BusemannInequality — Busemann's inequality: where z lies the fraction t
// of the way from x to y and w the same fraction of the way from u to v, z
// and w are at most (1 − t)·d(x, u) + t·d(y, v) apart. It is the
// definition read at the two segments, each point between its ends.
var BusemannInequality = busemannInequalityThm{family.Add(registry.ProofEntry{
	Name: "BusemannInequality",
	Key:  "prop_4c9f481f01f94789",
	Build: BusemannConvexDef.Entry().Law(Statement{
		Binders: "∀x y z u v w:A. ∀t:real.",
		Hypotheses: []string{
			"x ∈ M",
			"y ∈ M",
			"z ∈ M",
			"u ∈ M",
			"v ∈ M",
			"w ∈ M",
			"&0 ≤ t",
			"t ≤ &1",
			"d(x, z) = t * d(x, y)",
			"d(z, y) = (&1 - t) * d(x, y)",
			"d(u, w) = t * d(u, v)",
			"d(w, v) = (&1 - t) * d(u, v)",
		},
		Conclusion: "d(z, w) ≤ (&1 - t) * d(x, u) + t * d(y, v)",
	},
		func(
			a *Argument,
			convex Fact,
			x, y, z, u, v, w *Expr[A],
			t *Expr[Real],
			xIn, yIn, zIn, uIn, vIn, wIn, tNonneg, tAtMostOne, fromX, toY, fromU, toV Fact,
		) {
			inequality := a.Simplified(convex, Fwd(BusemannConvexDef), Fwd(MetricBetweenDef))
			a.Show(
				"z lies the fraction t of the way from x to y, and w the fraction t of the way from u to v",
				By(
					xIn,
					yIn,
					zIn,
					uIn,
					vIn,
					wIn,
					tNonneg,
					tAtMostOne,
					fromX,
					toY,
					fromU,
					toV,
					inequality.At(x, y, z, u, v, w, t)))
		}),
})}

// InterpolantRadiusBound — balls about a point are convex for a Busemann-convex pseudometric:
// a point z dividing the segment from x to y is no farther from o than the farther of x and
// y, by Busemann's inequality for that segment and the constant segment at o.
var InterpolantRadiusBound = interpolantRadiusBoundThm{family.Add(registry.ProofEntry{
	Name: "InterpolantRadiusBound",
	Key:  "prop_6b4d75003c1bb08",
	Build: family.Theorem(Statement{
		Binders: "∀D:(A → A → real). ∀o x y z:A. ∀t:real.",
		Hypotheses: []string{
			"pseudometric(𝕌, D)",
			"busemann_convex(𝕌, D)",
			"&0 ≤ t",
			"t ≤ &1",
			"D(x, z) = t * D(x, y)",
			"D(z, y) = (&1 - t) * D(x, y)",
		},
		Conclusion: "D(o, z) ≤ max(D(o, x), D(o, y))",
	}, func(
		a *Argument,
		D *Arrow2[A, A, Real],
		pseudometric, convex Fact,
		o, x, y, z *Expr[A],
		t *Expr[Real],
		tNonneg, tAtMostOne, first, second Fact,
	) {
		symmetric := a.Have(
			"o is at distance 0 from itself, and D is symmetric",
			"D(o, o) = &0 ∧ D(o, z) = D(z, o) ∧ D(o, x) = D(x, o) ∧ D(o, y) = D(y, o)",
			By(
				set_basic.InUniv,
				Read(PseudometricDistSelf, pseudometric).At(o),
				Read(PseudometricDistSym, pseudometric).At(o, z),
				Read(PseudometricDistSym, pseudometric).At(o, x),
				Read(PseudometricDistSym, pseudometric).At(o, y)),
		)
		weighted := a.Have(
			"Busemann's inequality for the segment from x to y and the constant segment at o",
			"D(o, z) ≤ (&1 - t) * D(o, x) + t * D(o, y)",
			ByArith(
				set_basic.InUniv,
				Read(BusemannInequality, convex).At(x, y, z, o, o, o, t),
				symmetric,
				tNonneg,
				tAtMostOne,
				first,
				second),
		)
		a.Show(
			"a weighted mean of D(o, x) and D(o, y) is at most their maximum",
			ByArith(
				weighted,
				tNonneg,
				tAtMostOne,
				real_sup_inf.RealMaxDef.At(a.TermAs[Real]("D(o, x)"), a.TermAs[Real]("D(o, y)"))),
		)
	}),
})}

// BusemannInterpolationLaws — along a map I choosing, for every segment of a Busemann-convex
// pseudometric D and every fraction t, a point dividing the segment at t: I moves at unit fractional
// speed, I(x, y, s) and I(x, y, t) being (t − s)·D(x, y) apart; it obeys Busemann's inequality; and
// points at distance 0 have the same distances. Busemann's inequality for a segment and itself puts two
// points dividing it at one fraction at distance 0, which pins I(x, y, s) to the point a fraction s/t of
// the way to I(x, y, t).
var BusemannInterpolationLaws = busemannInterpolationLawsThm{family.Add(registry.ProofEntry{
	Name: "BusemannInterpolationLaws",
	Key:  "prop_7277f666afd0d209",
	Build: family.Sections(Statement{
		Binders: "∀D:(A → A → real). ∀I:(A → A → real → A).",
		Hypotheses: []string{
			"pseudometric(𝕌, D)",
			"busemann_convex(𝕌, D)",
			"∀x y:A. ∀t:real. " +
				"    &0 ≤ t ∧ t ≤ &1 ⇒ D(x, I(x, y, t)) = t * D(x, y) ∧ D(I(x, y, t), y) = (&1 - t) * D(x, y)",
		},
		Conclusion: "(∀x y:A. ∀s t:real. " +
			"    &0 ≤ s ∧ s ≤ t ∧ t ≤ &1 ⇒ D(I(x, y, s), I(x, y, t)) = (t - s) * D(x, y)) ∧ " +
			"(∀x y z w:A. ∀t:real. " +
			"    &0 ≤ t ∧ t ≤ &1 ⇒ D(I(x, y, t), I(z, w, t)) ≤ (&1 - t) * D(x, z) + t * D(y, w)) ∧ " +
			"(∀x y z w:A. D(x, y) = &0 ∧ D(z, w) = &0 ⇒ D(x, z) = D(y, w))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// Along a geodesic interpolation I in a pseudometric where points at prescribed distances
			// from the ends of a segment are unique up to distance zero, I(x, y, s) and I(x, y, t)
			// are (t − s)·D(x, y) apart.
			geodesicSegmentSpeed := ctx.Lemma(Statement{
				Binders: "∀D:(A → A → real). ∀I:(A → A → real → A). ∀x y:A. ∀s t:real.",
				Hypotheses: []string{
					"pseudometric(𝕌, D)",
					"∀x y:A. ∀t:real. " +
						"    &0 ≤ t ∧ t ≤ &1 ⇒ D(x, I(x, y, t)) = t * D(x, y) ∧ D(I(x, y, t), y) = (&1 - t) * D(x, y)",
					"∀x y z w:A. ∀t:real. " +
						"    &0 ≤ t ∧ " +
						"    t ≤ &1 ∧ " +
						"    D(x, z) = t * D(x, y) ∧ " +
						"    D(z, y) = (&1 - t) * D(x, y) ∧ " +
						"    D(x, w) = t * D(x, y) ∧ " +
						"    D(w, y) = (&1 - t) * D(x, y) ⇒ " +
						"    D(z, w) = &0",
					"&0 ≤ s",
					"s ≤ t",
					"t ≤ &1",
				},
				Conclusion: "D(I(x, y, s), I(x, y, t)) = (t - s) * D(x, y)",
			},
				func(
					a *Argument,
					D *Arrow2[A, A, Real],
					I *Expr[Fun3[A, A, Real, A]],
					pseudometric, interpolation, unique Fact,
					x, y *Expr[A],
					s, t *Expr[Real],
					sNonneg, sAtMostT, tAtMostOne Fact,
				) {
					symmetric := Read(PseudometricDistSym, pseudometric)
					triangle := Read(PseudometricDistTriangle, pseudometric)
					a.Cases(a.TermAs[Bool]("t = &0"))
					a.When(
						"at t = 0 both points are I(x, y, 0)",
						func(b *Argument, zero Fact) {
							sZero := b.Have(
								"then s = 0 too",
								"s = &0",
								ByArith(sNonneg, sAtMostT, zero),
							)
							start := b.TermAs[A]("I(x, y, &0)")
							b.Show(
								"a point is at distance 0 from itself",
								ByArith(set_basic.InUniv, Read(PseudometricDistSelf, pseudometric).At(start), sZero, zero),
							)
						})
					a.Otherwise(
						"for t > 0, I(x, y, s) is the point a fraction s/t of the way from x to I(x, y, t)",
						func(b *Argument, nonzero Fact) {
							tPositive := b.Have(
								"t is positive",
								"&0 < t",
								ByArith(nonzero, sNonneg, sAtMostT),
							)
							fraction := b.Have(
								"s/t lies in [0, 1]",
								"&0 ≤ s / t ∧ s / t ≤ &1",
								ByArith(
									tPositive,
									sNonneg,
									sAtMostT,
									real_order_field.LessEqDivMulLeft.At(b.TermAs[Real]("&0"), s, t),
									real_order_field.LessEqDivMulRight.At(s, b.TermAs[Real]("&1"), t)),
							)
							cancel := b.Have(
								"(s/t)·t = s",
								"s / t * t = s",
								ByArith(tPositive, real_order_field.EqDivMulLeft.At(b.TermAs[Real]("s / t"), s, t)),
							)
							weights := b.Have(
								"s and t are weights in [0, 1]",
								"&0 ≤ t ∧ t ≤ &1 ∧ &0 ≤ s ∧ s ≤ &1",
								ByArith(sNonneg, sAtMostT, tAtMostOne),
							)
							far := b.TermAs[A]("I(x, y, t)")
							near := b.TermAs[A]("I(x, y, s)")
							inner := b.TermAs[A]("I(x, I(x, y, t), s / t)")
							atS := b.Have(
								"I(x, y, s) is s·D(x, y) from x and (1 − s)·D(x, y) from y",
								"D(x, I(x, y, s)) = s * D(x, y) ∧ D(I(x, y, s), y) = (&1 - s) * D(x, y)",
								By(interpolation.At(x, y, s), weights),
							)
							atT := b.Have(
								"I(x, y, t) is t·D(x, y) from x and (1 − t)·D(x, y) from y",
								"D(x, I(x, y, t)) = t * D(x, y) ∧ D(I(x, y, t), y) = (&1 - t) * D(x, y)",
								By(interpolation.At(x, y, t), weights),
							)
							onSubsegment := b.Have(
								"the point a fraction s/t from x to I(x, y, t) splits that segment",
								"D(x, I(x, I(x, y, t), s / t)) = s / t * D(x, I(x, y, t)) ∧ "+
									"D(I(x, I(x, y, t), s / t), I(x, y, t)) = (&1 - s / t) * D(x, I(x, y, t))",
								By(interpolation.At(x, far, b.TermAs[Real]("s / t")), fraction),
							)
							fromEnds := b.Have(
								"so it is s·D(x, y) from x and (t − s)·D(x, y) from I(x, y, t)",
								"D(x, I(x, I(x, y, t), s / t)) = s * D(x, y) ∧ "+
									"D(I(x, I(x, y, t), s / t), I(x, y, t)) = (t - s) * D(x, y)",
								ByArith(atT, onSubsegment, Scaled(b.TermAs[Real]("D(x, y)"), cancel)),
							)
							toY := b.Have(
								"and (1 − s)·D(x, y) from y, by the triangle inequality both ways",
								"D(I(x, I(x, y, t), s / t), y) = (&1 - s) * D(x, y)",
								ByArith(set_basic.InUniv, triangle.At(inner, far, y), triangle.At(x, inner, y), fromEnds, atT),
							)
							coincide := b.Have(
								"so it is at distance 0 from I(x, y, s), the point at those distances",
								"D(I(x, y, s), I(x, I(x, y, t), s / t)) = &0",
								By(unique.At(x, y, near, inner, s), fromEnds, toY, atS, weights),
							)
							coincideBack := b.Have(
								"in either order",
								"D(I(x, I(x, y, t), s / t), I(x, y, s)) = &0",
								By(set_basic.InUniv, symmetric.At(inner, near), coincide),
							)
							b.Show(
								"hence I(x, y, s) is as far from I(x, y, t) as that point, (t − s)·D(x, y)",
								ByArith(
									set_basic.InUniv,
									triangle.At(near, inner, far),
									triangle.At(inner, near, far),
									coincide,
									coincideBack,
									fromEnds),
							)
						})
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					D *Arrow2[A, A, Real],
					I *Expr[Fun3[A, A, Real, A]],
					pseudometric, convex, interpolation Fact,
				) {
					self := Read(PseudometricDistSelf, pseudometric)
					symmetric := Read(PseudometricDistSym, pseudometric)
					triangle := Read(PseudometricDistTriangle, pseudometric)
					busemann := Read(BusemannInequality, convex)
					unique := a.Have(
						"points at the same distances from the two ends of a segment are at distance 0",
						Statement{
							Binders: "∀x y z w:A. ∀t:real.",
							Hypotheses: []string{
								"&0 ≤ t",
								"t ≤ &1",
								"D(x, z) = t * D(x, y)",
								"D(z, y) = (&1 - t) * D(x, y)",
								"D(x, w) = t * D(x, y)",
								"D(w, y) = (&1 - t) * D(x, y)",
							},
							Conclusion: "D(z, w) = &0",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[A]()
							y := b.FixAs[A]()
							z := b.FixAs[A]()
							w := b.FixAs[A]()
							t := b.FixAs[Real]()
							both := b.Assume()
							b.Show(
								"Busemann's inequality for the segment and itself bounds D(z, w) by 0",
								ByArith(
									set_basic.InUniv,
									busemann.At(x, y, z, x, y, w, t),
									both,
									self.At(x),
									self.At(y),
									Read(PseudometricDistNonneg, pseudometric).At(z, w)),
							)
						}),
					)
					speed := a.Have(
						"I moves at unit fractional speed along each segment",
						"∀x y:A. ∀s t:real. &0 ≤ s ∧ s ≤ t ∧ t ≤ &1 ⇒ D(I(x, y, s), I(x, y, t)) = (t - s) * D(x, y)",
						By(
							pseudometric,
							interpolation,
							unique,
							At(ctx.AtTypeVars(geodesicSegmentSpeed, TypeBinder.BindA[A]()), D, I)),
					)
					comparison := a.Have(
						"I obeys Busemann's inequality",
						Statement{
							Binders: "∀x y z w:A. ∀t:real.",
							Hypotheses: []string{
								"&0 ≤ t",
								"t ≤ &1",
							},
							Conclusion: "D(I(x, y, t), I(z, w, t)) ≤ (&1 - t) * D(x, z) + t * D(y, w)",
						},
						Derive(func(b *Argument) {
							x := b.FixAs[A]()
							y := b.FixAs[A]()
							z := b.FixAs[A]()
							w := b.FixAs[A]()
							t := b.FixAs[Real]()
							ratio := b.Assume()
							b.Show(
								"I(x, y, t) and I(z, w, t) divide their segments in the ratio t",
								By(
									set_basic.InUniv,
									busemann.At(x, y, b.TermAs[A]("I(x, y, t)"), z, w, b.TermAs[A]("I(z, w, t)"), t),
									interpolation.At(x, y, t),
									interpolation.At(z, w, t),
									ratio),
							)
						}),
					)
					transfer := a.Have(
						"points at distance 0 have the same distances",
						"∀x y z w:A. D(x, y) = &0 ∧ D(z, w) = &0 ⇒ D(x, z) = D(y, w)",
						Derive(func(b *Argument) {
							x := b.FixAs[A]()
							y := b.FixAs[A]()
							z := b.FixAs[A]()
							w := b.FixAs[A]()
							zeros := b.Assume()
							b.Show(
								"the triangle inequality both ways through the coinciding points",
								ByArith(
									set_basic.InUniv,
									zeros,
									triangle.At(x, y, z),
									triangle.At(y, w, z),
									triangle.At(y, x, w),
									triangle.At(x, z, w),
									symmetric.At(x, y),
									symmetric.At(z, w)),
							)
						}),
					)
					a.Show(
						"the three laws of the interpolation",
						By(speed, comparison, transfer),
					)
				})
		}),
})}
