package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/convolution_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawConvexComparison bounds a cost at the origin by comparison at b and 2b.
// Only the midpoint inequality is needed for the first cost. The second
// can have an unbounded baseline along the filter.
var RawConvexComparison = rawConvexComparisonThm{family.Add(registry.ProofEntry{
	Name: "RawConvexComparison",
	Key:  "prop_2e75ee4660657332",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). ∀F H:(real → D → real). ∀b B M:real.",
		Hypotheses: []string{
			"ultra_on(U)",
			"&0 ≤ b",
			"&0 ≤ B",
			"∀x y a:real. " +
				"    &0 ≤ a ∧ a ≤ &1 ⇒ " +
				"    ultra_below(U, H((&1 - a) * x + a * y), λi:D. (&1 - a) * H(x, i) + a * H(y, i))",
			"∀x:real. ultra_below(U, H(x), λi:D. H(b, i) + M + B * |x|)",
			"ultra_below(U, F(b), λi:D. (F(&0, i) + F(&2 * b, i)) / &2)",
			"ultra_below(U, H(b), F(b))",
			"ultra_below(U, F(&2 * b), H(&2 * b))",
		},
		Conclusion: "ultra_below(U, λi:D. H(&0, i) - &2 * B * b, F(&0))"},
		func(ctx *Script, headline string) *GoalStackNode {
			ray := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). ∀H:(real → D → real). ∀b B M r:real.",
				Hypotheses: []string{
					"ultra_on(U)",
					"&0 ≤ b",
					"&0 ≤ B",
					"∀x y a:real. " +
						"    &0 ≤ a ∧ a ≤ &1 ⇒ " +
						"    ultra_below(U, H((&1 - a) * x + a * y), λi:D. (&1 - a) * H(x, i) + a * H(y, i))",
					"∀x:real. ultra_below(U, H(x), λi:D. H(b, i) + M + B * |x|)",
					"|r| ≤ b",
				},
				Conclusion: "ultra_below(U, λi:D. H(b + r, i) - B * b, H(b))"},
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					H *Arrow[Real, Fun[D, Real]],
					b, B, M, r *Expr[Real],
					filter, radius, slope, chords, growth, step Fact,
				) {
					adjusted := a.TermAs[Fun2[Real, D, Real]]("λt:real. λi:D. H(b + t * r, i) - t * (B * b)")
					majorant := a.Have(
						"The adjusted costs have bounded increase along this ray",
						Statement{
							Binders: "∀t:real.",
							Hypotheses: []string{
								"&1 ≤ t",
							},
							Conclusion: "ultra_below(U, λi:D. H(b + t * r, i) - t * (B * b), λi:D. H(b, i) + (M + B * b))",
						},
						Derive(func(c *Argument) {
							c.FixAs[Real]("t")
							far := c.Assume()
							bound := c.Simplified(growth.At(c.TermAs[Real]("b + t * r")), Fwd(probe_limit.UltraBelowDef))
							c.Do(Simp(Fwd(probe_limit.UltraBelowDef)))
							e := c.FixAs[Real]("e")
							pos := c.Assume()
							dist := c.Have(
								"The distance from zero grows by at most b per unit parameter",
								"|b + t * r| ≤ b + t * b",
								ByArith(radius, step, far))
							estimate := c.Have(
								"The subtracted slope covers the growth beyond b",
								Statement{
									Binders: "∀i:D.",
									Hypotheses: []string{
										"H(b + t * r, i) < H(b, i) + M + B * |b + t * r| + e",
									},
									Conclusion: "H(b + t * r, i) - t * (B * b) < H(b, i) + (M + B * b) + e",
								},
								ByArith(slope, dist))
							within := c.Have(
								"The comparison set contains the set given by the growth bound",
								"{i:D | H(b + t * r, i) < H(b, i) + M + B * |b + t * r| + e} ⊆ "+
									"{i:D | H(b + t * r, i) - t * (B * b) < H(b, i) + (M + B * b) + e}",
								BySets(estimate))
							c.Show(
								"Pass to the larger set",
								By(filter, pos, bound.At(e), within, ultrafilter.UltraOnDef.At(U)))
						}))
					segment := a.Have(
						"Subtracting the linear term preserves the chord at parameter one",
						Statement{
							Binders: "∀v:real.",
							Hypotheses: []string{
								"&0 < v",
								"v ≤ &1",
							},
							Conclusion: "ultra_below(U, " +
								"    λi:D. H(b + r, i) - B * b, " +
								"    λi:D. (&1 - v) * H(b, i) + v * (H(b + &1 / v * r, i) - &1 / v * (B * b)))",
						},
						Derive(func(c *Argument) {
							v := c.FixAs[Real]("v")
							weight := c.Assume()
							endpoint := c.TermAs[Real]("b + (&1 / v) * r")
							point := c.Have(
								"The weighted endpoint is one step along the ray",
								"(&1 - v) * b + v * (b + (&1 / v) * r) = b + r",
								ByArith(weight))
							chord := c.Simplified(chords.At(b, endpoint, v), Fwd(probe_limit.UltraBelowDef))
							c.Do(Simp(Fwd(probe_limit.UltraBelowDef)))
							e := c.FixAs[Real]("e")
							pos := c.Assume()
							large := c.Have(
								"Apply convexity between the base and the distant point",
								"{i:D | H(b + r, i) < (&1 - v) * H(b, i) + v * H(b + (&1 / v) * r, i) + e} ∈ U",
								ByArith(point, weight, pos, chord.At(e)))
							cancel := c.Have(
								"The distant endpoint has weight v",
								Statement{
									Binders: "∀i:D.",
									Hypotheses: []string{
										"H(b + r, i) < (&1 - v) * H(b, i) + v * H(b + &1 / v * r, i) + e",
									},
									Conclusion: "H(b + r, i) - B * b < " +
										"(&1 - v) * H(b, i) + v * (H(b + &1 / v * r, i) - &1 / v * (B * b)) + e",
								},
								ByArith(weight))
							within := c.Have(
								"Cancel the linear part on the same large set",
								"{i:D | H(b + r, i) < (&1 - v) * H(b, i) + v * H(b + (&1 / v) * r, i) + e} ⊆ "+
									"{i:D | "+
									"    H(b + r, i) - B * b < "+
									"    (&1 - v) * H(b, i) + v * (H(b + (&1 / v) * r, i) - (&1 / v) * (B * b)) + e}",
								BySets(cancel))
							c.Show(
								"Pass to the comparison set",
								By(filter, large, within, ultrafilter.UltraOnDef.At(U)))
						}))
					base := a.Have(
						"At parameter zero the adjustment vanishes",
						"∀i:D. H(b + &0 * r, i) - &0 * (B * b) = H(b, i)",
						ByArith())
					stepCost := a.Have(
						"At parameter one the adjustment is the slope budget",
						"∀i:D. H(b + &1 * r, i) - &1 * (B * b) = H(b + r, i) - B * b",
						ByArith())
					noRise := a.Simplified(
						convolution_window.ConvexIncrementNoRise.At(U, adjusted, a.TermAs[Real]("M + B * b")),
						Fwd(base),
						Fwd(stepCost))
					a.Show(
						"The adjusted cost cannot rise along the ray",
						By(filter, majorant, segment, noRise))
				})
			return ctx.Theorem(headline, func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				F, H *Arrow[Real, Fun[D, Real]],
				b, B, M *Expr[Real],
				filter, radius, slope, chords, growth, midpoint, first, last Fact,
			) {
				origin := a.Have(
					"A step of minus b reaches the origin",
					"b + (-b) = &0",
					ByArith())
				end := a.Have(
					"A step of b reaches twice the threshold",
					"b + b = &2 * b",
					ByArith())
				left := a.Have(
					"Bound the comparison cost one step to the left",
					"ultra_below(U, λi:D. H(&0, i) - B * b, H(b))",
					ByArith(
						filter,
						radius,
						slope,
						chords,
						growth,
						a.Simplified(At(ray, U, H, b, B, M, a.TermAs[Real]("-b")), Fwd(origin))))
				right := a.Have(
					"Bound it one step to the right",
					"ultra_below(U, λi:D. H(&2 * b, i) - B * b, H(b))",
					ByArith(filter, radius, slope, chords, growth, a.Simplified(At(ray, U, H, b, B, M, b), Fwd(end))))
				a.Do(Simp(Fwd(probe_limit.UltraBelowDef)))
				a.FixAs[Real]("e")
				positive := a.Assume()
				small := a.TermAs[Real]("e / &8")
				leftSet := a.Have(
					"Use the left ray",
					"{i:D | H(&0, i) - B * b < H(b, i) + e / &8} ∈ U",
					ByArith(positive, a.Simplified(left, Fwd(probe_limit.UltraBelowDef)).At(small)))
				rightSet := a.Have(
					"Use the right ray",
					"{i:D | H(&2 * b, i) - B * b < H(b, i) + e / &8} ∈ U",
					ByArith(positive, a.Simplified(right, Fwd(probe_limit.UltraBelowDef)).At(small)))
				midpointSet := a.Have(
					"Use the midpoint chord",
					"{i:D | F(b, i) < (F(&0, i) + F(&2 * b, i)) / &2 + e / &8} ∈ U",
					ByArith(positive, a.Simplified(midpoint, Fwd(probe_limit.UltraBelowDef)).At(small)))
				firstSet := a.Have(
					"Compare at the midpoint",
					"{i:D | H(b, i) < F(b, i) + e / &8} ∈ U",
					ByArith(positive, a.Simplified(first, Fwd(probe_limit.UltraBelowDef)).At(small)))
				lastSet := a.Have(
					"Compare at the far endpoint",
					"{i:D | F(&2 * b, i) < H(&2 * b, i) + e / &8} ∈ U",
					ByArith(positive, a.Simplified(last, Fwd(probe_limit.UltraBelowDef)).At(small)))
				estimate := a.Have(
					"Combine the two slopes and the midpoint chord",
					Statement{
						Binders: "∀i:D.",
						Hypotheses: []string{
							"H(&0, i) - B * b < H(b, i) + e / &8",
							"H(&2 * b, i) - B * b < H(b, i) + e / &8",
							"F(b, i) < (F(&0, i) + F(&2 * b, i)) / &2 + e / &8",
							"H(b, i) < F(b, i) + e / &8",
							"F(&2 * b, i) < H(&2 * b, i) + e / &8",
						},
						Conclusion: "H(&0, i) - &2 * B * b < F(&0, i) + e"},
					ByArith(positive))
				within := a.Have(
					"Intersect the five comparison sets",
					"{i:D | H(&0, i) - B * b < H(b, i) + e / &8} ∩ "+
						"{i:D | H(&2 * b, i) - B * b < H(b, i) + e / &8} ∩ "+
						"{i:D | F(b, i) < (F(&0, i) + F(&2 * b, i)) / &2 + e / &8} ∩ "+
						"{i:D | H(b, i) < F(b, i) + e / &8} ∩ "+
						"{i:D | F(&2 * b, i) < H(&2 * b, i) + e / &8} ⊆ "+
						"{i:D | H(&0, i) - &2 * B * b < F(&0, i) + e}",
					BySets(estimate))
				a.Show(
					"The desired inequality holds in the ultrafilter order",
					By(filter, within, leftSet, rightSet, midpointSet, firstSet, lastSet, ultrafilter.UltraOnDef.At(U)))
			})
		}),
})}
