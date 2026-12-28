package real_convex

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/registry"
)

// ConvexInteriorSecant — a two-sided bound on a convex function controls
// its secants away from the ends of the interval. Extend the chord to
// the right to bound a rise and to the left to bound a fall. Each long
// chord spans at least a quarter of the scale b.
var ConvexInteriorSecant = convexInteriorSecantThm{family.Add(registry.ProofEntry{
	Name: "ConvexInteriorSecant",
	Key:  "prop_de4a94374f3e8e1c",
	Build: family.Theorem(Statement{
		Binders: "∀f:(real → real). ∀b B x y:real.",
		Hypotheses: []string{
			"&0 < b",
			"real_convex_on(⟦b / &2, &2 * b⟧, f)",
			"∀t:real. b / &2 ≤ t ∧ t ≤ &2 * b ⇒ |f(t)| ≤ B",
			"&3 * b / &4 ≤ x",
			"x ≤ y",
			"y ≤ &3 * b / &2",
		},
		Conclusion: "b * |f(y) - f(x)| ≤ &8 * B * (y - x)",
	},
		func(
			a *Argument,
			f *Arrow[Real, Real],
			b, B, x, y *Expr[Real],
			positive, convex, bounded, lower, ordered, upper Fact,
		) {
			chord := a.Have(
				"the graph lies below the chord from u to w, including at either endpoint",
				Statement{
					Binders:    "∀u v w:real.",
					Hypotheses: []string{"b / &2 ≤ u", "u ≤ v", "v ≤ w", "w ≤ &2 * b", "u < w"},
					Conclusion: "(w - u) * (f(v) - f(u)) ≤ (v - u) * (f(w) - f(u))",
				},
				Derive(func(c *Argument) {
					u := c.FixAs[Real]()
					c.FixAs[Real]()
					w := c.FixAs[Real]()
					points := c.Assume()
					ends := c.Have(
						"both endpoints belong to the interval",
						"u ∈ ⟦b / &2, &2 * b⟧ ∧ w ∈ ⟦b / &2, &2 * b⟧",
						Simp(Fwd(real_topology.RealClosedIntervalDef)),
						ByArith(points))
					r, ratio := c.LetAs[Real]("r", "(v - u) / (w - u)")
					mix := c.Have(
						"the fraction r of the way from u to w gives v",
						"&0 ≤ r ∧ r ≤ &1 ∧ v = r * w + (&1 - r) * u",
						ByArith(ratio, points))
					combine := c.Unfolded(convex, RealConvexOnDef)
					below := c.Have(
						"convexity bounds f at that mixture",
						"f(v) ≤ r * f(w) + (&1 - r) * f(u)",
						By(ends, mix, combine.At(w, u, r)))
					c.Show(
						"multiply by the positive length of the chord",
						ByArith(below, points, ratio))
				}))
			inside := a.Have(
				"both points are strictly interior",
				"b / &2 < x ∧ y < &2 * b",
				ByArith(upper, lower, positive))
			left := a.TermAs[Real]("b / &2")
			right := a.TermAs[Real]("&2 * b")
			rise := a.Have(
				"compare y with the chord from x to the right endpoint",
				"(&2 * b - x) * (f(y) - f(x)) ≤ &2 * B * (y - x)",
				ByArith(ordered, inside, chord.At(x, y, right), bounded.At(right), bounded.At(x)))
			fall := a.Have(
				"compare x with the chord from the left endpoint to y",
				"(y - b / &2) * (f(x) - f(y)) ≤ &2 * B * (y - x)",
				ByArith(ordered, inside, chord.At(left, x, y), bounded.At(left), bounded.At(y)))
			a.Show(
				"each chord has length at least b / 4",
				ByArith(ordered, upper, lower, fall, rise, positive))
		}),
})}
