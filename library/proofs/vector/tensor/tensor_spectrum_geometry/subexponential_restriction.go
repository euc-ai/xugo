package tensor_spectrum_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// SubexponentialRestrictionMonotone compares the prices of two tensors when
// every positive logarithmic copy rate eventually suffices for their powers.
var SubexponentialRestrictionMonotone = subexponentialRestrictionMonotoneThm{family.Add(registry.ProofEntry{
	Name: "SubexponentialRestrictionMonotone",
	Key:  "prop_39808725bd95ef11",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J:set(B). ∀T U:site_tensor(A, B). ∀f:(site_tensor(A, B) → real).",
		Hypotheses: []string{
			"finite(J)", "J ≠ ∅", "site_tensor_on(R, J, T)", "site_tensor_on(R, J, U)",
			"∀e:real. " +
				"    &0 < e ⇒ " +
				"    ∃N:num. ∀n:num. N ≤ n ⇒ ∃k:num. 0 < k ∧ log(&k) ≤ e * &n ∧ power_copies(R, J, T, U, n, k)",
			"asymptotic_spectrum(R, J, f)",
		},
		Conclusion: "f(T) ≤ f(U)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		priceCopies := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀J:set(B). " +
				"∀f:(site_tensor(A, B) → real). " +
				"∀T U:site_tensor(A, B). " +
				"∀n k:num.",
			Hypotheses: []string{
				"finite(J)", "J ≠ ∅", "asymptotic_spectrum(R, J, f)",
				"site_tensor_on(R, J, T)", "site_tensor_on(R, J, U)", "power_copies(R, J, T, U, n, k)",
			},
			Conclusion: "f(T) ^ n ≤ &k * f(U) ^ n",
		}, func(
			a *Argument,
			R comm_ring.CommRingFact[on.R],
			J *Expr[Set[B]],
			f *Arrow[SiteTensor[A, B], Real],
			T, U *Expr[SiteTensor[A, B]],
			n, k *Expr[Nat],
			finiteSites, nonemptySites, spectrum, onT, onU, copies Fact,
		) {
			ring := a.TermAs[RingOps[A]]("R")
			labels := a.TermAs[Set[Fun[Nat, Nat]]]("number_labels(k)")
			diagonal := a.TermAs[SiteTensor[A, B]]("site_diagonal(R, J, number_labels(k))")
			targetPower := a.TermAs[SiteTensor[A, B]]("site_power(R, U, n)")
			sourcePower := a.TermAs[SiteTensor[A, B]]("site_power(R, T, n)")
			copiedTarget := a.TermAs[SiteTensor[A, B]](
				"site_product(R, site_diagonal(R, J, number_labels(k)), site_power(R, U, n))")
			restriction := a.Unfolded(copies, PowerCopiesDef)
			a.Show(
				"price the restriction using the diagonal count and the tensor powers",
				By(
					finiteSites,
					nonemptySites,
					spectrum,
					onT,
					onU,
					restriction,
					At(site_tensor.NumberLabelsCard, k),
					At(site_tensor.PowerOn.Read(R), J, U, n),
					At(SitePowerDef.Inst(TypeBinder.BindA[A](), TypeBinder.BindB[B]()), ring, U, n),
					At(site_tensor.DiagonalOn.Read(R), J, J, labels),
					set_order.SubsetRefl.At(J),
					At(asymptotic_spectrum.SpectralMonotone.Read(spectrum), sourcePower, copiedTarget),
					At(asymptotic_spectrum.SpectralProduct.Read(spectrum), diagonal, targetPower),
					At(asymptotic_spectrum.SpectralDiagonal.Read(R), J, f, labels),
					SpectralPowerValue.At(ring, J, f, T, n),
					SpectralPowerValue.At(ring, J, f, U, n)))
		})

		return ctx.Theorem(headline, func(a *Argument, R comm_ring.CommRingFact[on.R], J *Expr[Set[B]],
			T, U *Expr[SiteTensor[A, B]], finiteSites, nonemptySites, onT, onU, restrictionBounds Fact,
			f *Arrow[SiteTensor[A, B], Real], spectrum Fact) {
			priceBounds := a.Have(
				"each copy rate bounds the prices of the powers",
				Statement{
					Binders:    "∀e:real.",
					Hypotheses: []string{"&0 < e"},
					Conclusion: "∃N:num. ∀n:num. N ≤ n ⇒ ∃k:num. 0 < k ∧ log(&k) ≤ e * &n ∧ f(T) ^ n ≤ &k * f(U) ^ n",
				},
				Derive(func(rate *Argument) {
					e := rate.FixAs[Real]()
					positive := rate.Assume()
					N, eventual := rate.ObtainAs[Nat](
						"use the threshold for tensor restriction",
						"∃N:num. ∀n:num. N ≤ n ⇒ ∃k:num. 0 < k ∧ log(&k) ≤ e * &n ∧ power_copies(R, J, T, U, n, k)",
						By(restrictionBounds.At(e), positive))
					rate.Take(N)
					n := rate.FixAs[Nat]()
					late := rate.Assume()
					k, restriction := rate.ObtainAs[Nat](
						"choose an admissible number of copies",
						"∃k:num. 0 < k ∧ log(&k) ≤ e * &n ∧ power_copies(R, J, T, U, n, k)",
						By(eventual.At(n), late))
					rate.Take(k)
					comparison := ctx.AtTypeVars(priceCopies, TypeBinder.BindA[A](), TypeBinder.BindB[B]())
					rate.Show(
						"the same copy count bounds the prices of the powers",
						By(
							R,
							finiteSites,
							nonemptySites,
							restriction,
							spectrum,
							onT,
							onU,
							At(comparison, rate.TermAs[RingOps[A]]("R"), J, f, T, U, n, k)))
				}))
			a.Show(
				"the price bounds order the two base prices",
				By(
					priceBounds,
					onU,
					At(asymptotic_spectrum.SpectralNonneg.Read(spectrum), U),
					real_exp_log.SubexponentialFactorsKeepOrder.At(a.TermAs[Real]("f(T)"), a.TermAs[Real]("f(U)"))))
		})
	}),
})}
