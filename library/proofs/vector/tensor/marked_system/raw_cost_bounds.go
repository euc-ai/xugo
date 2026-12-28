package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawCostBounds transfers the field deficit L to both normalized costs.
// The readings at b and twice b may be compared in opposite directions.
// Only the errors in the field estimate and the shadow are normalized.
var RawCostBounds = rawCostBoundsThm{family.Add(registry.ProofEntry{
	Name: "RawCostBounds",
	Key:  "prop_4409bc10ea446045",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). ∀F H:(real → D → real). ∀b B M S T L η u v ε:real.",
		Hypotheses: []string{
			"ultra_on(U)",
			"&0 ≤ b",
			"&0 ≤ B",
			"∀x y a:real. " +
				"    &0 ≤ a ∧ a ≤ &1 ⇒ " +
				"    ultra_below(U, H((&1 - a) * x + a * y), λi:D. (&1 - a) * H(x,i) + a * H(y,i))",
			"∀x:real. ultra_below(U, H(x), λi:D. H(b,i) + M + B * |x|)",
			"ultra_below(U, F(b), λi:D. (F(&0, i) + F(&2 * b, i)) / &2)",
			"ultra_below(U, H(b), F(b))",
			"ultra_below(U, F(&2 * b), H(&2 * b))",
			"&0 < S",
			"ultra_below(U, λi:D. S * (T - L), H(&0))",
			"ultra_below(U, F(&0), λi:D. S * (u + η))",
			"u ≤ v",
			"v ≤ T",
			"S * (L + η) + &2 * B * b ≤ S * ε",
		},
		Conclusion: "|u - T| ≤ ε ∧ |v - T| ≤ ε",
	},
		func(
			a *Argument,
			U *Expr[Set[Set[D]]],
			F, H *Arrow[Real, Fun[D, Real]],
			b, B, M, S, T, L, η, u, v, ε *Expr[Real],
			filter, radius, slope, chords, growth, midpoint, first, last, scale, field, shadow, lower, upper, budget Fact,
		) {
			origin := a.Have(
				"Extrapolate the two readings to zero gradient",
				"ultra_below(U, λi:D. H(&0, i) - &2 * B * b, F(&0))",
				By(
					filter,
					radius,
					slope,
					chords,
					growth,
					midpoint,
					first,
					last,
					RawConvexComparison.At(U, F, H, b, B, M)))
			comparison := a.Have(
				"The field deficit, convexity loss and shadow charge bound the shortfall",
				"∀e:real. &0 < e ⇒ S * (T - L) - &2 * B * b < S * (u + η) + &3 * e",
				Derive(func(c *Argument) {
					e := c.FixAs[Real]("e")
					positive := c.Assume()
					bounds := c.Have(
						"Take the same tolerance in all three comparisons",
						"{i:D | S * (T - L) < H(&0, i) + e} ∈ U ∧ "+
							"{i:D | H(&0, i) - &2 * B * b < F(&0, i) + e} ∈ U ∧ "+
							"{i:D | F(&0, i) < S * (u + η) + e} ∈ U",
						By(
							positive,
							c.Simplified(field, Fwd(probe_limit.UltraBelowDef)).At(e),
							c.Simplified(origin, Fwd(probe_limit.UltraBelowDef)).At(e),
							c.Simplified(shadow, Fwd(probe_limit.UltraBelowDef)).At(e)))
					_, together := c.ObtainAs[D](
						"Three large sets share an index; choose one for all three bounds",
						"∃i:D. "+
							"    S * (T - L) < H(&0, i) + e ∧ "+
							"    H(&0, i) - &2 * B * b < F(&0, i) + e ∧ "+
							"    F(&0, i) < S * (u + η) + e",
						By(
							filter,
							bounds,
							ultrafilter.UltraCommonIndex.At(
								U,
								c.TermAs[Set[D]]("{i:D | S * (T - L) < H(&0, i) + e}"),
								c.TermAs[Set[D]]("{i:D | H(&0, i) - &2 * B * b < F(&0, i) + e}"),
								c.TermAs[Set[D]]("{i:D | F(&0, i) < S * (u + η) + e}"))))
					c.Show(
						"Cancel both zero-gradient costs at that index",
						ByArith(together))
				}))
			gap := a.Have(
				"A positive gap would contradict the comparison at one third of that gap",
				"S * (T - L) - &2 * B * b ≤ S * (u + η)",
				ByArith(comparison.At(a.TermAs[Real]("(S * (T - L) - &2 * B * b - S * (u + η)) / &3"))))
			normalized := a.Have(
				"Divide the combined error by the positive mass",
				"T - u ≤ ε",
				ByArith(gap, scale, budget))
			a.Show(
				"The literal cost lies between the quotient cost and capacity",
				ByArith(normalized, lower, upper))
		}),
})}
