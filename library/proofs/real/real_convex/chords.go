// chords.go — convexity read through the slopes of chords: the
// three-chord lemma, its converse, no fall after a rise, and what a
// bound above forces.

package real_convex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/registry"
)

// ConvexChordSlopes — the three-chord lemma: for x < y < z with x and z
// in a set where f is convex, the chord from x to y is no steeper than
// the chord from x to z, and that one no steeper than the chord from y
// to z. The point y is z weighted by t = (y − x)/(z − x) and x by 1 − t,
// so convexity puts f(y) below the chord from x to z; each slope
// inequality is that bound with its positive denominator cleared.
var ConvexChordSlopes = convexChordSlopesThm{family.Add(registry.ProofEntry{
	Name: "ConvexChordSlopes",
	Key:  "prop_6b4d5091a1485a7d",
	Build: family.Theorem(Statement{
		Binders: "∀f:real → real. ∀s:set(real). ∀x y z:real.",
		Hypotheses: []string{
			"real_convex_on(s, f)",
			"x ∈ s",
			"z ∈ s",
			"x < y",
			"y < z",
		},
		Conclusion: "(f(y) - f(x)) / (y - x) ≤ (f(z) - f(x)) / (z - x) ∧ " +
			"(f(z) - f(x)) / (z - x) ≤ (f(z) - f(y)) / (z - y)",
	}, func(a *Argument, f *Arrow[Real, Real], s *Expr[Set[Real]], x, y, z *Expr[Real],
		convex, xIn, zIn, xy, yz Fact) {
		chord := a.Unfolded(convex, RealConvexOnDef)
		t := a.TermAs[Real]("(y - x) / (z - x)")
		weight := a.Have(
			"the weight t lies in ⟦0, 1⟧, since 0 < y − x < z − x",
			"&0 ≤ (y - x) / (z - x) ∧ (y - x) / (z - x) ≤ &1",
			ByArith(
				xy,
				yz,
				real_order_field.LessEqDivMulLeft.At(
					a.TermAs[Real]("&0"), a.TermAs[Real]("y - x"), a.TermAs[Real]("z - x")),
				real_order_field.LessEqDivMulRight.At(
					a.TermAs[Real]("y - x"), a.TermAs[Real]("&1"), a.TermAs[Real]("z - x"))),
		)
		point := a.Have(
			"y is z weighted by t and x by 1 − t",
			"(y - x) / (z - x) * z + (&1 - (y - x) / (z - x)) * x = y",
			ByArith(xy, yz),
		)
		below := a.Have(
			"convexity puts f(y) below the chord from x to z",
			"f(y) ≤ (y - x) / (z - x) * f(z) + (&1 - (y - x) / (z - x)) * f(x)",
			By(chord.At(z, x, t), zIn, xIn, weight, point),
		)
		a.Show(
			"the bound, divided by y − x and compared with the chord from y to z",
			ByArith(
				below,
				xy,
				yz,
				real_order_field.LessEqDivMulRight.At(
					a.TermAs[Real]("f(y) - f(x)"), a.TermAs[Real]("(f(z) - f(x)) / (z - x)"), a.TermAs[Real]("y - x")),
				real_order_field.LessEqDivMulLeft.At(
					a.TermAs[Real]("(f(z) - f(x)) / (z - x)"), a.TermAs[Real]("f(z) - f(y)"), a.TermAs[Real]("z - y"))),
		)
	}),
})}

// ConvexIffChordSlopes — a function is convex on a set exactly when, for
// x < y < z with x and z in the set, the chord from x to y is no steeper
// than the chord from y to z. Forward, it is the three-chord lemma. Back,
// clearing the two positive denominators turns the slope inequality into
// the chord bound (z − x)·f(y) ≤ (z − y)·f(x) + (y − x)·f(z), which holds
// with y at either end as well; read at the ends of the segment from x to
// y and its point t·x + (1 − t)·y, and divided by its length, it is
// convexity.
var ConvexIffChordSlopes = convexIffChordSlopesThm{family.Add(registry.ProofEntry{
	Name: "ConvexIffChordSlopes",
	Key:  "prop_722860b7fb300c82",
	Build: family.Theorem(
		"∀f:real → real. ∀s:set(real). "+
			"    real_convex_on(s, f) ⇔ "+
			"    (∀x y z:real. "+
			"        x ∈ s ∧ z ∈ s ∧ x < y ∧ y < z ⇒ (f(y) - f(x)) / (y - x) ≤ (f(z) - f(y)) / (z - y))",
		func(a *Argument, f *Arrow[Real, Real], s *Expr[Set[Real]]) {
			a.Iff()
			a.Forward(
				"the three-chord lemma, its outer two slopes compared",
				func(b *Argument, convex Fact) {
					x := b.FixAs[Real]()
					y := b.FixAs[Real]()
					z := b.FixAs[Real]()
					points := b.Assume()
					b.Show(
						"the slope from x to y is at most that from x to z, which is at most that from y to z",
						ByArith(ConvexChordSlopes.At(f, s, x, y, z), convex, points),
					)
				})
			a.Backward(
				"slopes that increase put the graph below every chord",
				func(b *Argument, slopes Fact) {
					chord := b.Have(
						"between two points of s, the graph lies below the chord",
						"∀x y z:real. x ∈ s ∧ z ∈ s ∧ x ≤ y ∧ y ≤ z ⇒ (z - x) * f(y) ≤ (z - y) * f(x) + (y - x) * f(z)",
						Derive(func(c *Argument) {
							x := c.FixAs[Real]()
							y := c.FixAs[Real]()
							z := c.FixAs[Real]()
							given := c.Conjuncts(
								c.Assume(),
								"x lies in s",
								"z lies in s",
								"x ≤ y",
								"y ≤ z")
							xy := c.Assuming(
								c.Term("x < y"),
								"at y = x both sides are (z − x)·f(x)",
								Given(func(d *Argument, notLess Fact) {
									same := d.Have(
										"y is x",
										"x = y",
										ByArith(notLess, given[2]))
									d.Show(
										"the chord bound at its left end",
										same.Rw(),
										ByArith())
								}))
							yz := c.Assuming(
								c.Term("y < z"),
								"at y = z both sides are (z − x)·f(z)",
								Given(func(d *Argument, notLess Fact) {
									same := d.Have(
										"y is z",
										"y = z",
										ByArith(notLess, given[3]))
									d.Show(
										"the chord bound at its right end",
										same.Rw(),
										ByArith())
								}))
							partly := c.Have(
								"the slopes compared at x < y < z, with y − x cleared",
								"f(y) - f(x) ≤ (f(z) - f(y)) / (z - y) * (y - x)",
								ByArith(
									slopes.At(x, y, z),
									given[0],
									given[1],
									xy,
									yz,
									real_order_field.LessEqDivMulRight.At(
										c.TermAs[Real]("f(y) - f(x)"), c.TermAs[Real]("(f(z) - f(y)) / (z - y)"), c.TermAs[Real]("y - x"))),
							)
							c.Show(
								"with z − y cleared as well, the slope inequality is the chord bound",
								ByArith(
									partly,
									yz,
									real_order_field.LessEqDivMulLeft.At(
										c.TermAs[Real]("f(y) - f(x)"), c.TermAs[Real]("(f(z) - f(y)) * (y - x)"), c.TermAs[Real]("z - y"))),
							)
						}),
					)
					b.Do(Unfold(RealConvexOnDef))
					x := b.FixAs[Real]()
					y := b.FixAs[Real]()
					b.FixAs[Real]("t")
					given := b.Conjuncts(
						b.Assume(),
						"x lies in s",
						"y lies in s",
						"t is nonnegative",
						"t is at most 1")
					point := b.TermAs[Real]("t * x + (&1 - t) * y")
					b.Cases(b.Term("x < y"))
					b.When(
						"x < y: the point lies on the segment from x to y",
						func(c *Argument, xy Fact) {
							weak := c.Have(
								"x is at most y",
								"x ≤ y",
								ByArith(xy))
							between := c.Have(
								"the point lies between x and y",
								"x ≤ t * x + (&1 - t) * y ∧ t * x + (&1 - t) * y ≤ y",
								ByArith(weak, given[2], given[3]),
							)
							c.Show(
								"the chord bound at the point, divided by y − x",
								ByArith(chord.At(x, point, y), given[0], given[1], between, xy),
							)
						})
					b.Otherwise(
						"y ≤ x: the point lies on the segment from y to x",
						func(c *Argument, notLess Fact) {
							distinct := c.Unless(
								c.Term("x = y"),
								"x = y: the point is x itself",
								Given(func(d *Argument, same Fact) {
									d.Do(same.Rw())
									collapse := d.Have(
										"the point is y",
										"t * y + (&1 - t) * y = y",
										ByArith())
									d.Show(
										"f at the point is f(y), and so is the right side",
										ByArith(collapse))
								}))
							yx := c.Have(
								"y lies strictly below x",
								"y < x",
								ByArith(notLess, distinct))
							between := c.Have(
								"the point lies between y and x",
								"y ≤ t * x + (&1 - t) * y ∧ t * x + (&1 - t) * y ≤ x",
								ByArith(notLess, given[2], given[3]),
							)
							c.Show(
								"the chord bound at the point, divided by x − y",
								ByArith(chord.At(y, point, x), given[1], given[0], between, yx),
							)
						})
				})
		}),
})}

// ConvexNoFallAfterRise — a convex function does not fall after a rise:
// for x < y < z with x and z in a set where f is convex, f(x) ≤ f(y)
// gives f(y) ≤ f(z). By the three-chord lemma the chord from y to z is
// at least as steep as the chord from x to y, which does not fall.
var ConvexNoFallAfterRise = convexNoFallAfterRiseThm{family.Add(registry.ProofEntry{
	Name: "ConvexNoFallAfterRise",
	Key:  "prop_a845032e7107ab00",
	Build: family.Theorem(Statement{
		Binders: "∀f:real → real. ∀s:set(real). ∀x y z:real.",
		Hypotheses: []string{
			"real_convex_on(s, f)",
			"x ∈ s",
			"z ∈ s",
			"x < y",
			"y < z",
			"f(x) ≤ f(y)",
		},
		Conclusion: "f(y) ≤ f(z)",
	}, func(
		a *Argument,
		f *Arrow[Real, Real],
		s *Expr[Set[Real]],
		x, y, z *Expr[Real],
		convex, xIn, zIn, xy, yz, rise Fact,
	) {
		a.Show(
			"the chord from y to z is at least as steep as the chord from x to y, which does not fall",
			ByArith(ConvexChordSlopes.At(f, s, x, y, z), convex, xIn, zIn, xy, yz, rise))
	}),
})}

// ConvexBoundedAboveNoRise — a function convex on a set s that holds every
// point above each of its points, and bounded above on s, does not increase
// on s. Were f to rise from x to y, its chord slope m there would be
// positive, and by the three-chord lemma the chord from y to y + h, a point
// of s since it lies above x, is at least as steep, so
// f(y + h) ≥ f(y) + m·h, which is B + 1 at h = (B − f(y) + 1)/m.
var ConvexBoundedAboveNoRise = convexBoundedAboveNoRiseThm{family.Add(registry.ProofEntry{
	Name: "ConvexBoundedAboveNoRise",
	Key:  "prop_f178d3d60c41f18a",
	Build: family.Theorem(Statement{
		Binders: "∀f:real → real. ∀s:set(real). ∀x y:real.",
		Hypotheses: []string{
			"real_convex_on(s, f)",
			"∃B:real. ∀t:real. t ∈ s ⇒ f(t) ≤ B",
			"∀t u:real. t ∈ s ∧ t ≤ u ⇒ u ∈ s",
			"x ∈ s",
			"x ≤ y",
		},
		Conclusion: "f(y) ≤ f(x)",
	}, func(
		a *Argument,
		f *Arrow[Real, Real],
		s *Expr[Set[Real]],
		x, y *Expr[Real],
		convex, bounded, upward, xIn, order Fact,
	) {
		_, bound := a.UnpackAs[Real](bounded, "B")
		rises := a.SupposeNot()
		xy := a.Have(
			"x lies strictly below y, since f differs at the two",
			"x < y",
			ByArith(rises, order))
		_, mDef := a.LetAs[Real]("m", "(f(y) - f(x)) / (y - x)")
		mPos := a.Have(
			"the chord from x to y rises",
			"&0 < m",
			ByArith(rises, mDef, xy))
		_, hDef := a.LetAs[Real]("h", "(B - f(y) + &1) / m")
		hPos := a.Have(
			"the step h is positive, since f(y) ≤ B",
			"&0 < h",
			ByArith(bound.At(y), upward.At(x, y), xIn, order, hDef, mPos))
		z := a.TermAs[Real]("y + h")
		zIn := a.Have(
			"y + h lies in s, above x",
			"y + h ∈ s",
			ByArith(upward.At(x, z), xIn, xy, hPos))
		chord := a.Have(
			"the chord from y to y + h is at least as steep as the chord from x to y",
			"m ≤ (f(y + h) - f(y)) / h",
			ByArith(ConvexChordSlopes.At(f, s, x, y, z), convex, xIn, zIn, xy, hPos, mDef))
		a.Show(
			"so f(y + h) ≥ f(y) + m·h = B + 1, above the bound",
			ByArith(bound.At(z), zIn, chord, hDef, hPos, mPos))
	}),
})}

// ConvexBoundedAboveDecreasing — a function convex on the positive
// half-line and bounded above there does not increase: the half-line holds
// every point above each of its points, so ConvexBoundedAboveNoRise
// applies.
var ConvexBoundedAboveDecreasing = convexBoundedAboveDecreasingThm{family.Add(registry.ProofEntry{
	Name: "ConvexBoundedAboveDecreasing",
	Key:  "prop_e163e5d85a99c888",
	Build: family.Theorem(Statement{
		Binders: "∀f:real → real. ∀x y:real.",
		Hypotheses: []string{
			"real_convex_on({t:real | &0 < t}, f)",
			"∃B:real. ∀t:real. &0 < t ⇒ f(t) ≤ B",
			"&0 < x",
			"x ≤ y",
		},
		Conclusion: "f(y) ≤ f(x)",
	}, func(
		a *Argument,
		f *Arrow[Real, Real],
		convex, bounded Fact,
		x, y *Expr[Real],
		positive, order Fact,
	) {
		half := a.TermAs[Set[Real]]("{t:real | &0 < t}")
		a.Show(
			"the positive half-line holds every point above each of its points, so f does not rise there",
			ByArith(ConvexBoundedAboveNoRise.At(f, half, x, y), convex, bounded, positive, order))
	}),
})}

// ConvexBoundedAboveConstant — a convex function on the whole real line
// that is bounded above is constant. It does not rise, the whole line
// holding every point above each of its points (ConvexBoundedAboveNoRise).
// Nor does its reflection x ↦ f(−x), which is convex with the same bound, and
// so f does not fall.
var ConvexBoundedAboveConstant = convexBoundedAboveConstantThm{family.Add(registry.ProofEntry{
	Name: "ConvexBoundedAboveConstant",
	Key:  "prop_9cc360cf104ebcc9",
	Reading: "Convexity is asked on all of ℝ, the set 𝕌: on a half-line a convex function " +
		"bounded above need not be constant, as exp(−x) on the nonnegative reals shows.",
	Build: family.Theorem(Statement{
		Binders: "∀f:real → real. ∀s t:real.",
		Hypotheses: []string{
			"real_convex_on(𝕌, f)",
			"∃B:real. ∀x:real. f(x) ≤ B",
		},
		Conclusion: "f(s) = f(t)",
	}, func(a *Argument, f *Arrow[Real, Real], convex, bounded Fact, s, t *Expr[Real]) {
		line := a.TermAs[Set[Real]]("𝕌")
		noRise := a.Have(
			"f never rises, the whole line holding every point above each of its points",
			"∀x y:real. x ≤ y ⇒ f(y) ≤ f(x)",
			BySets(convex, bounded, At(ConvexBoundedAboveNoRise, f, line)))
		reflected := a.TermAs[Fun[Real, Real]]("λx:real. f(-x)")
		reflectedConvex := a.Have(
			"the reflection x ↦ f(−x) is convex too: −(c·x + (1 − c)·y) is −x and −y weighted alike",
			"real_convex_on(𝕌, λx:real. f(-x))",
			Unfold(RealConvexOnDef),
			Derive(func(b *Argument) {
				b.FixAs[Real]("x")
				b.FixAs[Real]("y")
				c := b.FixAs[Real]("c")
				weight := b.Assume()
				opposite := b.Have(
					"the opposite of the weighted point is the weighted point of the opposites",
					"-(c * x + (&1 - c) * y) = c * -x + (&1 - c) * -y",
					ByArith())
				b.Show(
					"so the bound is that of f at −x and −y",
					opposite.Rw(),
					BySets(weight, convex.At(b.TermAs[Real]("-x"), b.TermAs[Real]("-y"), c)))
			}))
		noFall := a.Have(
			"so the reflection never rises, and f never falls",
			"∀x y:real. x ≤ y ⇒ f(-y) ≤ f(-x)",
			BySets(reflectedConvex, bounded, At(ConvexBoundedAboveNoRise, reflected, line)))
		minusS := a.TermAs[Real]("-s")
		minusT := a.TermAs[Real]("-t")
		a.Show(
			"neither rising nor falling between s and t, in either order, f takes one value at both",
			ByArith(noRise.At(s, t), noRise.At(t, s), noFall.At(minusS, minusT), noFall.At(minusT, minusS)))
	}),
})}
