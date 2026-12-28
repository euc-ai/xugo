package tensor_array

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/phase_schedule"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// TensorRowTileOrbits — the upper envelope of all readings assigned
// to one tile can rise above the floor only once per orbit. In logarithmic
// radius, a positive power of the auxiliary prime translates a band by
// a nonzero whole number of periods, disjoint from every placed band.
var TensorRowTileOrbits = tensorRowTileOrbitsThm{family.Add(registry.ProofEntry{
	Name: "TensorRowTileOrbits",
	Key:  "prop_51223d4fd41636b8",
	Build: family.Sections(Statement{
		Binders: "∀𝒲:double_window. " +
			"∀G:num. " +
			"∀P:(num → num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀I:prod(real, real). " +
			"∀a:real. " +
			"∀k c:num. " +
			"∀tile:(num → num). " +
			"∀f:(num → (num → real) → real).",
		Hypotheses: []string{
			"band_placement(𝒲, G, P, T, Λ, Y)",
			"0 < P(3)",
			"∀j:num. ∀ξ:(num → real). j < k ∧ tile(j) = c ∧ f(j, ξ) ≠ a ⇒ «inside»(ξ(1))",
		},
		Conclusion: "momentum_orbit_simple(P(3), I, a, «envelope»)",
		Abbrev: Abbrev{
			{Name: "bands", Text: "placed_bands(𝒲, G, T, Y)"},
			{Name: "inside", Text: "λr:real. ∃β:prod(real, real). " +
				"    β ∈ «bands» ∧ fst(β) ≤ log(r) ∧ log(r) ≤ fst(β) + snd(β)"},
			{Name: "heights", Text: "λξ:(num → real). " +
				"    {y:real | y = a ∨ (∃j:num. j < k ∧ tile(j) = c ∧ y = f(j, ξ))}"},
			{Name: "envelope", Text: "λξ:(num → real). sup(«heights»(ξ))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			separate := ctx.Lemma(Statement{
				Binders: "∀𝒲:double_window. " +
					"∀G:num. " +
					"∀P:(num → num). " +
					"∀T:filler_table. " +
					"∀Λ:real. " +
					"∀Y:band_positions. " +
					"∀r:real. " +
					"∀j:num.",
				Hypotheses: []string{
					"band_placement(𝒲, G, P, T, Λ, Y)",
					"0 < P(3)",
					"&0 < r",
					"0 < j",
					"«inside»(r)",
				},
				Conclusion: "¬«inside»(&P(3) ^ j * r)",
			},
				func(
					a *Argument,
					𝒲 *Expr[DoubleWindow],
					G *Expr[Nat],
					P *Arrow[Nat, Nat],
					T *Expr[FillerTable],
					Λ *Expr[Real],
					Y *Expr[BandPositions],
					r *Expr[Real],
					j *Expr[Nat],
					placement, prime, radius, step, inside Fact,
				) {

					gap := a.Conjuncts(
						a.Unfolded(placement, phase_schedule.BandPlacementDef),
						"placement of candidate intervals",
						"placement of filler intervals",
						"separation modulo the auxiliary period")[2]
					original, start := a.Unpack(inside)
					again := a.SupposeNot()
					translated, finish := a.Obtain(
						"locate the translated radius in a second band",
						"«inside»(&P(3) ^ j * r)",
						By(again))
					positive := a.Have(
						"the period prime is positive in the reals",
						"&0 < &P(3)",
						ByArith(prime))
					q := a.TermAs[Real]("&P(3)")
					shift := a.Have(
						"dilation adds j periods in logarithmic radius",
						"log(&P(3) ^ j * r) = log(r) + &j * log(&P(3))",
						ByArith(
							positive,
							radius,
							real_pow.PowPos.At(q, j),
							real_exp_log.LogPow.At(q, j),
							real_exp_log.LogMul.At(a.TermAs[Real]("&P(3) ^ j"), r)))
					a.Show(
						"the two bands would meet despite the half-unit gap",
						ByArith(
							step,
							shift,
							start,
							finish,
							gap.At(translated, original, a.TermAs[Int]("int_of_num(j)")),
							real_int.OfNumBridge.At(j)))
				})
			return ctx.Theorem(headline,
				func(
					arg *Argument,
					𝒲 *Expr[DoubleWindow],
					G *Expr[Nat],
					P *Arrow[Nat, Nat],
					T *Expr[FillerTable],
					Λ *Expr[Real],
					Y *Expr[BandPositions],
					I *Expr[Prod[Real, Real]],
					a *Expr[Real],
					k, c *Expr[Nat],
					tile *Arrow[Nat, Nat],
					f *Arrow2[Nat, Fun[Nat, Real], Real],
					placement, prime, support Fact,
				) {

					off := arg.Have(
						"away from the placed bands the envelope equals the floor",
						"∀ξ:(num → real). ¬«inside»(ξ(1)) ⇒ «envelope»(ξ) = a",
						Derive(func(b *Argument) {
							b.Fix("ξ")
							outside := b.Assume()
							only := b.Have(
								"the floor is the only height on this tile",
								"«heights»(ξ) = {a}",
								BySets(outside, support))
							b.Show(
								"take the supremum of the singleton",
								By(only, real_sup_inf.SupSingleton.At(a)))
						}))
					arg.Do(Simp(Fwd(tensor_window.MomentumOrbitSimpleDef)))
					ξ := arg.FixAs[Fun[Nat, Real]]("ξ")
					j := arg.FixAs[Nat]("j")
					above := arg.Assume()
					start := arg.Have(
						"an elevated reading starts in a placed band",
						"«inside»(ξ(1))",
						ByArith(off.At(ξ), above))
					finish := arg.Have(
						"every positive dilation leaves the bands",
						"¬«inside»(&P(3) ^ j * ξ(1))",
						By(start, prime, above, placement, At(separate, 𝒲, G, P, T, Λ, Y, arg.TermAs[Real]("ξ(1)"), j)))
					arg.Show(
						"the envelope has returned to the floor",
						ByArith(finish, off.At(arg.TermAs[Fun[Nat, Real]]("λv:num. &P(3) ^ j * ξ(v)"))))
				})
		}),
})}
