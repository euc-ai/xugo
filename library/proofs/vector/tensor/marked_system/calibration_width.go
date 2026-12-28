package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// CalibrationPitchSmall puts the pitch below any prescribed positive
// threshold. The same scale comparison guarantees a nonempty batch.
var CalibrationPitchSmall = calibrationPitchSmallThm{family.Add(registry.ProofEntry{
	Name: "CalibrationPitchSmall",
	Key:  "prop_b9f53c561768274",
	Build: family.Theorem(Statement{
		Binders:    "∀e:real.",
		Hypotheses: []string{"&0 < e"},
		Conclusion: "∃J:num. ∀G:num. " +
			"    J ≤ G ⇒ &0 < calibration_pitch(G) ∧ calibration_pitch(G) ≤ e ∧ 0 < calibration_batch(G)",
	}, func(a *Argument, e *Expr[Real], threshold Fact) {
		zero := a.TermAs[Nat]("0")
		firstPowers := a.Have(
			"Compare successive scales with the first power of G",
			"∃J:num. ∀G:num. "+
				"    J ≤ G ⇒ "+
				"    &G ^ 1 ≤ &calibration_batch(G) ∧ "+
				"    &G ^ 1 * calibration_pitch(G) ≤ calibration_slack(G) ∧ "+
				"    &G ^ 1 * calibration_slack(G) ≤ calibration_error(G) ∧ "+
				"    &G ^ 1 * calibration_error(G) ≤ &1",
			By(CalibrationScalesOrdered.At(zero, a.TermAs[Nat]("1"))))
		_, scales := a.ObtainAs[Nat](
			"Use one threshold for the batch size and the three scale comparisons",
			"∃J:num. ∀G:num. "+
				"    J ≤ G ⇒ "+
				"    &G ≤ &calibration_batch(G) ∧ "+
				"    &G * calibration_pitch(G) ≤ calibration_slack(G) ∧ "+
				"    &G * calibration_slack(G) ≤ calibration_error(G) ∧ "+
				"    &G * calibration_error(G) ≤ &1",
			ByArith(firstPowers))
		one := a.TermAs[Real]("&1")
		_, large := a.ObtainAs[Nat](
			"Choose a multiple of the angular threshold exceeding one",
			"∃N:num. &1 < &N * e",
			By(threshold, real_archimedean.Archimedean.At(e, one)))
		a.Take(a.TermAs[Nat]("J₀ + N₀ + 1"))
		G := a.FixAs[Nat]("G")
		beyond := a.Assume()
		positive := a.Have(
			"The pitch is an exponential",
			"&0 < calibration_pitch(G)",
			By(CalibrationPitchDef.At(G), real_exp_log.ExpPositive.At(a.TermAs[Real]("-log(&G) ^ 4"))))
		size := a.TermAs[Real]("&G")
		pitch := a.TermAs[Real]("calibration_pitch(G)")
		bounded := a.Have(
			"The slack and the error successively bound G times the pitch",
			"&G * calibration_pitch(G) ≤ &1",
			ByArith(
				scales.At(G),
				beyond,
				positive,
				real_order_ring.LessEqMulRight.At(one, size, pitch),
				real_order_ring.LessEqMulRight.At(one, size, a.TermAs[Real]("calibration_slack(G)")),
				real_order_ring.LessEqMulRight.At(one, size, a.TermAs[Real]("calibration_error(G)"))))
		small := a.Have(
			"Cancel G to place the pitch below the threshold",
			"calibration_pitch(G) ≤ e",
			ByArith(
				beyond,
				bounded,
				large,
				threshold,
				real_order_ring.LessEqMulRight.At(a.TermAs[Real]("&N₀"), size, e),
				real_order_ring.LessEqCancelMulLeft.At(size, pitch, e)))

		a.Show(
			"The batch is at least G, which is positive",
			ByArith(positive, small, beyond, scales.At(G)))
	}),
})}

// CalibrationRootWidthNonneg — eventually the pitch is small enough for
// the quadratic lower bound on the width of the root sector.
var CalibrationRootWidthNonneg = calibrationRootWidthNonnegThm{family.Add(registry.ProofEntry{
	Name: "CalibrationRootWidthNonneg",
	Key:  "prop_d6f50fd487210dfa",
	Build: family.Theorem("∃J:num. ∀G:num. "+
		"    J ≤ G ⇒ &0 ≤ sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)})",
		func(a *Argument) {
			zero := a.TermAs[Nat]("0")
			e, lower := a.ObtainAs[Real](
				"Use the root estimate at depth zero",
				"∃e:real. "+
					"    &0 < e ∧ "+
					"    (∀η:real. &0 < η ∧ η ≤ e ⇒ η ^ 2 / &4 ≤ sector_width(root_sector(η), {depth_site(&1)}))",
				By(TreeSectorShares.At(zero)))
			positive := a.Have(
				"The angular threshold is positive",
				"&0 < e₀",
				By(lower))
			threshold, pitches := a.UnpackAs[Nat](GroupPremises(positive, CalibrationPitchSmall.At(e)), "J")
			a.Take(threshold)
			G := a.FixAs[Nat]("G")
			beyond := a.Assume()
			small := a.Have(
				"The root estimate applies at this pitch",
				"&0 < calibration_pitch(G) ∧ calibration_pitch(G) ≤ e₀",
				By(beyond, pitches.At(G)))
			a.Show(
				"The quadratic lower bound is nonnegative",
				ByArith(small, lower))
		}),
})}
