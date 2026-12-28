package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/registry"
)

// RawUniformBudget — one calibration threshold suffices both for the
// remainder gain and for the combined field, comparison and shadow costs.
// The coefficient of each error is bounded before the scale S enters.
var RawUniformBudget = rawUniformBudgetThm{family.Add(registry.ProofEntry{
	Name: "RawUniformBudget",
	Key:  "prop_adb6eb25cd45ba94",
	Build: family.Theorem(Statement{
		Binders: "∀A:num. ∀C:real.",
		Hypotheses: []string{
			"&1 ≤ C",
		},
		Conclusion: "∃G₀:num. ∀G:num. ∀S T r q K c d:real. " +
			"    G₀ ≤ G ∧ " +
			"    &0 ≤ S ∧ " +
			"    &0 ≤ T ∧ " +
			"    T ≤ C * &G ^ 400 ∧ " +
			"    &0 ≤ r ∧ " +
			"    r ≤ C ∧ " +
			"    &0 ≤ q ∧ " +
			"    q ≤ C ∧ " +
			"    &0 ≤ K ∧ " +
			"    K ≤ C * &calibration_batch(G) * &G ^ 100 ∧ " +
			"    &0 ≤ c ∧ " +
			"    c ≤ C ∧ " +
			"    &0 ≤ d ∧ " +
			"    d ≤ C ⇒ " +
			"    &2 * (&2 * r * (c * calibration_pitch(G))) * (q * K) ≤ &1 ∧ " +
			"    S * (T * d * («root»(G) + calibration_pitch(G)) + calibration_pitch(G)) + " +
			"    &2 * (S * T * r * (c * calibration_pitch(G))) * (&2 * (q * K)) ≤ " +
			"    S * (&1 / &G ^ A)",
		Abbrev: Abbrev{
			{Name: "root", Text: "λk:num. &1 / real_sqrt(&calibration_batch(k))"},
			{Name: "batchPitch", Text: "λk:num. &calibration_batch(k) * calibration_pitch(k)"},
			{Name: "error", Text: "λk:num. «root»(k) + «batchPitch»(k)"},
			{Name: "B", Text: "&8 * C ^ 5"},
			{Name: "factor", Text: "λk:num. C ^ 4 * &k ^ 100"},
			{Name: "field", Text: "λk:num. λv:real. v * («root»(k) + calibration_pitch(k))"},
			{Name: "correction", Text: "λk:num. λu v w z:real. &4 * u * (v * calibration_pitch(k)) * (w * z)"},
		},
	},
		func(a *Argument, A *Expr[Nat], C *Expr[Real], unit Fact) {
			positive := a.Have(
				"Use the fifth power to cover all five coefficients",
				"&0 < «B»",
				ByArith(unit, real_pow.OneLessEqPow.At(C, a.TermAs[Nat]("5"))))
			_, small := a.UnpackAs[Nat](
				GroupPremises(positive, RawCalibrationLoss.At(A, a.TermAs[Real]("«B»"))), "J")
			zero := a.TermAs[Nat]("0")
			_, scales := a.UnpackAs[Nat](CalibrationScalesOrdered.At(zero, zero), "L")
			a.Take(a.TermAs[Nat]("J + L + 1"))
			G := a.FixAs[Nat]("G")
			a.FixAs[Real]("S")
			a.FixAs[Real]("T")
			a.FixAs[Real]("r")
			a.FixAs[Real]("q")
			a.FixAs[Real]("K")
			a.FixAs[Real]("c")
			a.FixAs[Real]("d")
			bounds := a.Conjuncts(
				a.Assume(),
				"G reaches the common threshold",
				"The normalization is nonnegative",
				"The width times the height is nonnegative",
				"Its growth is bounded by the four hundredth power",
				"The tree depth is nonnegative",
				"The tree depth is bounded",
				"The reciprocal share is nonnegative",
				"The reciprocal share is bounded",
				"The digit count is nonnegative",
				"The digit count grows with the batch size",
				"The share error coefficient is nonnegative",
				"The share error coefficient is bounded",
				"The field error coefficient is nonnegative",
				"The field error coefficient is bounded")
			large := a.Have(
				"Both scalar estimates apply and G is positive",
				"J ≤ G ∧ L ≤ G ∧ &1 ≤ &G",
				ByArith(bounds[0]))
			budget := a.Have(
				"At this scale the loss and the gain have a common bound on their coefficients",
				"«B» * &G ^ 500 * «error»(G) + calibration_pitch(G) ≤ &1 / &G ^ A ∧ "+
					"«B» * &G ^ 100 * &calibration_batch(G) * calibration_pitch(G) ≤ &1",
				By(large, small.At(G)))
			batch := a.Have(
				"The batch contains at least one entry",
				"&1 ≤ &calibration_batch(G)",
				ByArith(large, scales.At(G)))
			pitch := a.Have(
				"The pitch is an exponential",
				"&0 < calibration_pitch(G)",
				By(CalibrationPitchDef.At(G), real_exp_log.ExpPositive.At(a.TermAs[Real]("-log(&G) ^ 4"))))
			root := a.Have(
				"The reciprocal square root is nonnegative",
				"&0 ≤ «root»(G)",
				ByArith(batch, real_sqrt.SqrtPos.At(a.TermAs[Real]("&calibration_batch(G)"))))
			shares := a.Have(
				"Accumulate the share error over the tree depth",
				"&0 ≤ r * c ∧ r * c ≤ C ^ 2",
				ByArith(bounds[4], bounds[10], bounds[5], bounds[11], unit))
			digits := a.Have(
				"Scale the digit count by the reciprocal share",
				"&0 ≤ q * K ∧ q * K ≤ C ^ 2 * &calibration_batch(G) * &G ^ 100",
				ByArith(bounds[6], bounds[8], bounds[7], bounds[9], unit))
			coefficient := a.Have(
				"Together the two pairs contribute four factors of C",
				"&0 ≤ r * c * (q * K) ∧ r * c * (q * K) ≤ C ^ 4 * &calibration_batch(G) * &G ^ 100",
				ByArith(shares, digits))
			correction := a.Have(
				"The correction per unit of T is controlled by the full batch of pitches",
				"&0 ≤ «correction»(G,r,c,q,K) ∧ «correction»(G,r,c,q,K) ≤ &4 * «factor»(G) * «batchPitch»(G)",
				ByArith(coefficient, pitch))
			gain := a.Have(
				"The accumulated error fits within the digit gain",
				"&2 * (&2 * r * (c * calibration_pitch(G))) * (q * K) ≤ &1",
				ByArith(correction, unit, budget, batch, pitch))
			extra := a.Have(
				"The extra three factors and the hundredth power of G are at least one",
				"&1 ≤ C ^ 3 * &G ^ 100",
				ByArith(
					unit,
					large,
					real_pow.OneLessEqPow.At(C, a.TermAs[Nat]("3")),
					real_pow.OneLessEqPow.At(a.TermAs[Real]("&G"), a.TermAs[Nat]("100"))))
			fieldCoefficient := a.Have(
				"Use the same coefficient for the field loss",
				"d ≤ «factor»(G)",
				ByArith(bounds[13], unit, extra))
			comparison := a.Have(
				"Enlarging one pitch to a batch of pitches dominates the field error",
				"&0 ≤ «root»(G) + calibration_pitch(G) ∧ «root»(G) + calibration_pitch(G) ≤ «error»(G)",
				ByArith(root, pitch, batch))
			field := a.Have(
				"Scale the field error by its coefficient",
				"&0 ≤ «field»(G,d) ∧ «field»(G,d) ≤ «factor»(G) * «error»(G)",
				ByArith(bounds[12], fieldCoefficient, comparison))
			combined := a.Have(
				"Add the comparison correction to the field loss",
				"&0 ≤ «field»(G,d) + «correction»(G,r,c,q,K) ∧ "+
					"«field»(G,d) + «correction»(G,r,c,q,K) ≤ &8 * «factor»(G) * «error»(G)",
				ByArith(
					correction,
					field,
					root,
					real_order_ring.LessEqMulLeft.At(
						a.TermAs[Real]("«factor»(G)"), a.TermAs[Real]("«batchPitch»(G)"), a.TermAs[Real]("«error»(G)"))))
			weighted := a.Have(
				"The width times the height supplies the remaining four hundred powers of G",
				"T * d * («root»(G) + calibration_pitch(G)) + "+
					"&4 * T * r * (c * calibration_pitch(G)) * (q * K) ≤ "+
					"«B» * &G ^ 500 * «error»(G)",
				ByArith(combined, bounds[2], bounds[3], unit))
			a.Show(
				"Include the shadow charge and restore the normalization",
				ByArith(gain, weighted, bounds[1], budget))
		}),
})}
