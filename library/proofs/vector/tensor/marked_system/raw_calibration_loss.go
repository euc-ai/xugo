package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/registry"
)

// RawCalibrationLoss — the loss in the raw packet comparison beats every
// inverse power, and the batch of pitches meets the digit gain bound at
// the same threshold. Rounding the reciprocal costs at most one slack.
var RawCalibrationLoss = rawCalibrationLossThm{family.Add(registry.ProofEntry{
	Name: "RawCalibrationLoss",
	Key:  "prop_7a4f58478242c159",
	Build: family.Theorem(Statement{
		Binders:    "∀A:num. ∀C:real.",
		Hypotheses: []string{"&0 < C"},
		Conclusion: "∃G₀:num. ∀G:num. " +
			"    G₀ ≤ G ⇒ " +
			"    «loss»(G) ≤ &1 / &G ^ A ∧ C * &G ^ 100 * &calibration_batch(G) * calibration_pitch(G) ≤ &1",
		Abbrev: Abbrev{
			{Name: "B", Text: "λk:num. &k ^ (A + 501)"},
			{Name: "B₂", Text: "λk:num. &k ^ (2 * (A + 501))"},
			{Name: "batchPitch", Text: "λk:num. &calibration_batch(k) * calibration_pitch(k)"},
			{Name: "errors", Text: "λk:num. &1 / real_sqrt(&calibration_batch(k)) + «batchPitch»(k)"},
			{Name: "loss", Text: "λk:num. C * &k ^ 500 * «errors»(k) + calibration_pitch(k)"},
		},
	}, func(a *Argument, A *Expr[Nat], C *Expr[Real], positive Fact) {
		_, scales := a.UnpackAs[Nat](
			CalibrationScalesOrdered.At(a.TermAs[Nat]("0"), a.TermAs[Nat]("2 * (A + 501)")), "J")
		_, constant := a.UnpackAs[Nat](
			real_archimedean.ExistsNumAbove.At(a.TermAs[Real]("&3 * C + &2")), "M")
		a.Take(a.TermAs[Nat]("J + M"))
		G := a.FixAs[Nat]("G")
		beyond := a.Assume()
		inRange := a.Have(
			"The scale comparisons apply",
			"J ≤ G",
			ByArith(beyond))
		large := a.Have(
			"The threshold also puts G above one",
			"&2 ≤ &G",
			ByArith(beyond, constant, positive))
		g := a.TermAs[Real]("&G")
		B := a.TermAs[Real]("«B»(G)")
		lower := a.Have(
			"Reserve one factor of G to absorb the constants",
			"&2 ≤ «B»(G)",
			ByArith(large, real_pow.OneLessEqPow.At(g, a.TermAs[Nat]("A + 500"))))
		pitch := a.Have(
			"The pitch is an exponential",
			"&0 < calibration_pitch(G)",
			By(CalibrationPitchDef.At(G), real_exp_log.ExpPositive.At(a.TermAs[Real]("-log(&G) ^ 4"))))
		bounds := a.Have(
			"Take the rounding bound and the two comparisons at twice the exponent",
			"&calibration_batch(G) < &1 / calibration_slack(G) + &1 ∧ "+
				"«B₂»(G) ≤ &calibration_batch(G) ∧ "+
				"«B₂»(G) * calibration_pitch(G) ≤ calibration_slack(G)",
			By(inRange, scales.At(G)))
		root := a.Have(
			"Taking square roots recovers the reserved power",
			"«B»(G) ≤ real_sqrt(&calibration_batch(G))",
			ByArith(bounds, real_sqrt.SqrtLowerBound.At(B, a.TermAs[Real]("&calibration_batch(G)"))))
		square := a.Have(
			"The square dominates the power",
			"«B»(G) ≤ «B₂»(G)",
			ByArith(lower))
		slack := a.Have(
			"The slack bounds a positive multiple of the pitch",
			"&0 < calibration_slack(G)",
			ByArith(bounds, lower, square, pitch))
		rounded := a.Have(
			"Since the batch size is at least two, rounding up at most doubles the reciprocal",
			"&calibration_batch(G) * calibration_slack(G) ≤ &2",
			ByArith(bounds, slack, lower, square))
		allPitches := a.Have(
			"Sum the pitch comparison over the batch",
			"«B₂»(G) * &calibration_batch(G) * calibration_pitch(G) ≤ &2",
			ByArith(bounds, rounded, lower, square))
		gain := a.Have(
			"One copy of the power absorbs the rounding factor",
			"«B»(G) * &calibration_batch(G) * calibration_pitch(G) ≤ &1",
			ByArith(allPitches, lower, pitch))
		both := a.Have(
			"The reciprocal root and the full batch of pitches each contribute at most one",
			"«B»(G) * «errors»(G) ≤ &2",
			ByArith(root, gain, lower))
		single := a.Have(
			"A single pitch fits the same bound",
			"«B»(G) * calibration_pitch(G) ≤ &1",
			ByArith(gain, bounds, lower, square, pitch))
		shadow := a.Have(
			"The shadow charge needs only the requested power and one extra factor of G",
			"&G ^ (A + 1) * calibration_pitch(G) ≤ &1",
			ByArith(single, pitch, large, real_pow.OneLessEqPow.At(g, a.TermAs[Nat]("500"))))
		total := a.Have(
			"The extra factor of G covers twice the constant and one shadow charge",
			"&G ^ (A + 1) * «loss»(G) ≤ &G",
			ByArith(shadow, both, constant, positive, beyond))
		loss := a.Have(
			"Divide by the positive power",
			"«loss»(G) ≤ &1 / &G ^ A",
			ByArith(total, large, real_pow.OneLessEqPow.At(g, A)))
		reserve := a.Have(
			"The gain comparison needs only the first 101 factors",
			"&G ^ 101 ≤ «B»(G)",
			ByArith(large, real_pow.OneLessEqPow.At(g, a.TermAs[Nat]("A + 400"))))
		coefficient := a.Have(
			"Replace one factor by the constant",
			"C * &G ^ 100 ≤ «B»(G)",
			ByArith(
				reserve,
				constant,
				beyond,
				positive,
				real_order_ring.LessEqMulRight.At(C, g, a.TermAs[Real]("&G ^ 100"))))
		a.Show(
			"Scale the full batch of pitches by the gain coefficient",
			ByArith(
				loss,
				gain,
				coefficient,
				pitch,
				real_order_ring.LessEqMulRight.At(
					a.TermAs[Real]("C * &G ^ 100"), B, a.TermAs[Real]("«batchPitch»(G)"))))
	}),
})}
