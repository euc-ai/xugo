package tensor_array

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_convex"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_polynomial"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/real/real_topology"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/marked_system"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/registry"
)

// CalibrationShiftScale — for any fixed shift bound and logarithmic
// exponent, the basal depth eventually leaves room for a shift, and the
// corresponding secant bound costs at most G before division by G⁶.
// At u = log G the square of the logarithmic factor grows at most
// like exp(u/2), which absorbs its own constant once G is large.
var CalibrationShiftScale = calibrationShiftScaleThm{family.Add(registry.ProofEntry{
	Name: "CalibrationShiftScale",
	Key:  "prop_406ecb923a804fe4",
	Build: family.Theorem("∀ρ:num. ∀s:real. ∃N:num. ∀G:num. "+
		"    N ≤ G ⇒ 1 ≤ G ∧ &4 * s ≤ calibration_depth(G) ∧ &8 * s * real_sqrt(&G) * log(&G) ^ ρ ≤ &G",
		func(a *Argument, ρ *Expr[Nat], s *Expr[Real]) {

			square := a.TermAs[Fun[Real, Real]]("λu:real. (&8 * s * u ^ ρ) ^ 2")
			polynomial := a.Have(
				"the square of the scaled power is polynomial",
				"polynomial_function(λu:real. (&8 * s * u ^ ρ) ^ 2)",
				By(
					real_polynomial.Id,
					real_polynomial.Pow.At(a.TermAs[Fun[Real, Real]]("λu:real. u"), ρ),
					real_polynomial.ScalarLeft.At(
						a.TermAs[Fun[Real, Real]]("λu:real. u ^ ρ"), a.TermAs[Real]("&8 * s")),
					real_polynomial.Pow.At(a.TermAs[Fun[Real, Real]]("λu:real. &8 * s * u ^ ρ"), a.TermAs[Nat]("2"))))
			_, growth := a.ObtainAs[Real](
				"bound that polynomial by an exponential of rate one half",
				"∃C:real. ∀u:real. &0 ≤ u ⇒ |(&8 * s * u ^ ρ) ^ 2| ≤ C * exp(&1 / &2 * u)",
				ByArith(polynomial, real_exp_log.ExpDominatesPolynomial.At(square, a.TermAs[Real]("&1 / &2"))))
			_, threshold := a.ObtainAs[Nat](
				"dominate both the squared constant and four shifts",
				"∃M:num. C ^ 2 + &4 * |s| ≤ &M",
				By(real_archimedean.ExistsNumAbove))
			a.Take(a.TermAs[Nat]("M + 1"))
			G := a.FixAs[Nat]()
			later := a.Assume()
			size := a.Have(
				"G exceeds both bounds",
				"&1 ≤ &G ∧ &4 * s ≤ &G ∧ C ^ 2 ≤ &G",
				ByArith(later, threshold))
			index := a.TermAs[Real]("&G")
			halfLog := a.TermAs[Real]("&1 / &2 * log(&G)")
			root := a.Have(
				"the exponential at half the logarithm squares to G",
				"exp(&1 / &2 * log(&G)) ^ 2 = &G",
				ByArith(size, real_exp_log.ExpAdd.At(halfLog, halfLog), real_exp_log.ExpLog.At(index)))
			squareBound := a.Have(
				"the constant and the exponential each cost at most the square root of G",
				"(&8 * s * log(&G) ^ ρ) ^ 2 ≤ &G",
				ByArith(
					size,
					root,
					growth.At(a.TermAs[Real]("log(&G)")),
					real_exp_log.LogNonneg.At(index),
					real_exp_log.ExpPositive.At(halfLog)))
			shiftBound := a.Have(
				"take the square root and multiply by the square root of G",
				"&8 * s * real_sqrt(&G) * log(&G) ^ ρ ≤ &G",
				ByArith(
					squareBound,
					size,
					real_sqrt.SqrtLowerBound.At(a.TermAs[Real]("&8 * s * log(&G) ^ ρ"), index),
					real_sqrt.SqrtPowTwo.At(index),
					real_sqrt.SqrtNonneg.At(index)))
			a.Show(
				"the basal depth is at least G",
				ByArith(
					later,
					shiftBound,
					size,
					real_pow.PowMonoExp.At(index, a.TermAs[Nat]("1"), a.TermAs[Nat]("6")),
					marked_system.CalibrationDepthDef.At(G)))
		}),
})}

// TensorCommonShiftOfConvexCost — if the cost is convex in the common
// depth on the calibration interval, every bounded shift near its centre
// changes the discrepancy by at most G⁻⁵ for large G. The prediction is
// affine, so the interior secant estimate applies to the discrepancy
// itself, with the same threshold for all arrays.
var TensorCommonShiftOfConvexCost = tensorCommonShiftOfConvexCostThm{family.Add(registry.ProofEntry{
	Name: "TensorCommonShiftOfConvexCost",
	Key:  "prop_4ff14ad4181ccd65",
	Build: family.Sections(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀n₀:num. ∀h₀ s₀:real.",
		Hypotheses: []string{
			"double_window_on(𝒲)",
		},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀G p d a₁ a₂:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀g:num. " +
			"∀n:(num → num). " +
			"∀σ:(num → num → num). " +
			"∀Z:(num → set(num)). " +
			"∀κ:(num → num). " +
			"∀B P:(num → tree_packet). " +
			"∀m:(num → num → num → complex). " +
			"∀h:(num → num → real). " +
			"∀L:num. " +
			"∀t θ:real. " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    tensor_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, n₀, g, n, σ, Z, κ, B, P) ∧ " +
			"    tensor_rows_on(𝒲.host, G, g, n, m) ∧ " +
			"    tensor_rise_on(G, g, n, h₀, h) ∧ " +
			"    1 ≤ L ∧ " +
			"    L ≤ 2 * calibration_prefix_levels(G) ∧ " +
			"    real_convex_on(⟦calibration_depth(G) / &2, &2 * calibration_depth(G)⟧, " +
			"        λu:real. " +
			"            tensor_cost(C, " +
			"                𝒲.host, " +
			"                Θ, " +
			"                𝒲.offset, " +
			"                G, " +
			"                δ, " +
			"                μ, " +
			"                F, " +
			"                n, " +
			"                P, " +
			"                L, " +
			"                m, " +
			"                tensor_depth(G, n, u, h))) ∧ " +
			"    |t| ≤ s₀ ∧ " +
			"    &0 ≤ θ ∧ " +
			"    θ ≤ s₀ ⇒ " +
			"    |tensor_discrepancy(C, " +
			"            𝒲, " +
			"            Θ, " +
			"            G, " +
			"            δ, " +
			"            μ, " +
			"            F, " +
			"            p, " +
			"            d, " +
			"            a₁, " +
			"            a₂, " +
			"            g, " +
			"            n, " +
			"            σ, " +
			"            Z, " +
			"            P, " +
			"            L, " +
			"            m, " +
			"            tensor_depth(G, n, calibration_depth(G) + t + θ, h)) - " +
			"        tensor_discrepancy(C, " +
			"            𝒲, " +
			"            Θ, " +
			"            G, " +
			"            δ, " +
			"            μ, " +
			"            F, " +
			"            p, " +
			"            d, " +
			"            a₁, " +
			"            a₂, " +
			"            g, " +
			"            n, " +
			"            σ, " +
			"            Z, " +
			"            P, " +
			"            L, " +
			"            m, " +
			"            tensor_depth(G, n, calibration_depth(G) + t, h))| ≤ " +
			"    &1 / &G ^ 5",
		Abbrev: Abbrev{
			{Name: "prediction", Text: "λu:real. " +
				"    tensor_prediction(𝒲, G, D, W, g, n, σ, Z, m, tensor_depth(G, n, u, h))"},
			{Name: "width", Text: "λj:num. tensor_width(𝒲, G, D, W, g, n, σ, Z, m, j)"},
			{Name: "charge", Text: "λu:real. λj:num. tensor_depth(G, n, u, h, j) * «width»(j)"},
			{Name: "cost", Text: "λu:real. " +
				"    tensor_cost(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, n, P, L, m, tensor_depth(G, n, u, h))"},
			{Name: "discrepancy", Text: "λu:real. " +
				"    tensor_discrepancy(C, " +
				"        𝒲, " +
				"        Θ, " +
				"        G, " +
				"        δ, " +
				"        μ, " +
				"        F, " +
				"        p, " +
				"        d, " +
				"        a₁, " +
				"        a₂, " +
				"        g, " +
				"        n, " +
				"        σ, " +
				"        Z, " +
				"        P, " +
				"        L, " +
				"        m, " +
				"        tensor_depth(G, n, u, h))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			affine := ctx.Lemma("∀𝒲:double_window. "+
				"∀G:num. "+
				"∀D W:real. "+
				"∀g:num. "+
				"∀n:(num → num). "+
				"∀σ:(num → num → num). "+
				"∀Z:(num → set(num)). "+
				"∀m:(num → num → num → complex). "+
				"∀h:(num → num → real). "+
				"∀x y r:real. "+
				"    «prediction»(r * x + (&1 - r) * y) = r * «prediction»(x) + (&1 - r) * «prediction»(y)",
				func(
					a *Argument,
					𝒲 *Expr[DoubleWindow],
					G *Expr[Nat],
					D, W *Expr[Real],
					g *Expr[Nat],
					n *Arrow[Nat, Nat],
					σ *Arrow2[Nat, Nat, Nat],
					Z *Arrow[Nat, Set[Nat]],
					m *Expr[Fun3[Nat, Nat, Nat, Complex]],
					h *Arrow2[Nat, Nat, Real],
					x, y, r *Expr[Real],
				) {
					row := a.Have(
						"each row adds a fixed increment to the common depth",
						"∀j:num. «charge»(r * x + (&1 - r) * y, j) = r * «charge»(x, j) + (&1 - r) * «charge»(y, j)",
						StripQuant(),
						Simp(Fwd(TensorDepthDef)),
						ByArith())
					words := a.TermAs[Set[Nat]]("{j:num | j < tensor_words(G, n)}")
					total := a.Have(
						"sum the weighted row costs over the words",
						"Σ_{j<tensor_words(G, n)} «charge»(r * x + (&1 - r) * y, j) = "+
							"r * (Σ_{j<tensor_words(G, n)} «charge»(x, j)) + "+
							"(&1 - r) * Σ_{j<tensor_words(G, n)} «charge»(y, j)",
						By(
							row,
							num_segment.FiniteBelowStrict.At(a.TermAs[Nat]("tensor_words(G, n)")),
							real_sum.ScalarLeft.At(r, a.TermAs[Fun[Nat, Real]]("λj:num. «charge»(x, j)"), words),
							real_sum.ScalarLeft.At(
								a.TermAs[Real]("&1 - r"), a.TermAs[Fun[Nat, Real]]("λj:num. «charge»(y, j)"), words),
							real_sum.Add.At(
								a.TermAs[Fun[Nat, Real]]("λj:num. r * «charge»(x, j)"),
								a.TermAs[Fun[Nat, Real]]("λj:num. (&1 - r) * «charge»(y, j)"),
								words),
							real_sum.CongruenceEverywhere.At(
								words,
								a.TermAs[Fun[Nat, Real]]("λj:num. «charge»(r * x + (&1 - r) * y, j)"),
								a.TermAs[Fun[Nat, Real]]("λj:num. r * «charge»(x, j) + (&1 - r) * «charge»(y, j)"))))
					a.Show(
						"the three predictions have the same denominator",
						Simp(Fwd(TensorPredictionDef)),
						ByArith(total))

				})
			convexError := ctx.Lemma(Statement{
				Binders: "∀C:(window_test → real). " +
					"∀𝒲:double_window. " +
					"∀Θ:set(real). " +
					"∀G:num. " +
					"∀δ:complex. " +
					"∀μ:(num → num → num → complex). " +
					"∀F:set(num). " +
					"∀p d a₁ a₂ g:num. " +
					"∀n:(num → num). " +
					"∀σ:(num → num → num). " +
					"∀Z:(num → set(num)). " +
					"∀P:(num → tree_packet). " +
					"∀L:num. " +
					"∀m:(num → num → num → complex). " +
					"∀h:(num → num → real). " +
					"∀s:set(real).",
				Hypotheses: []string{
					"real_convex_on(s, «cost»)",
				},
				Conclusion: "real_convex_on(s, «discrepancy»)",
			},
				func(
					a *Argument,
					C *Arrow[WindowTest, Real],
					𝒲 *Expr[DoubleWindow],
					Θ *Expr[Set[Real]],
					G *Expr[Nat],
					δ *Expr[Complex],
					μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
					F *Expr[Set[Nat]],
					p, d, a1, a2, g *Expr[Nat],
					n *Arrow[Nat, Nat],
					σ *Arrow2[Nat, Nat, Nat],
					Z *Arrow[Nat, Set[Nat]],
					P *Arrow[Nat, TreePacket],
					L *Expr[Nat],
					m *Expr[Fun3[Nat, Nat, Nat, Complex]],
					h *Arrow2[Nat, Nat, Real],
					s *Expr[Set[Real]],
					convex Fact,
				) {
					bound := a.Unfolded(convex, real_convex.RealConvexOnDef)
					a.Do(Unfold(real_convex.RealConvexOnDef))
					x := a.FixAs[Real]()
					y := a.FixAs[Real]()
					t := a.FixAs[Real]()
					mixture := a.Assume()
					a.Show(
						"subtract the same mixture of predictions from the two sides of the cost bound",
						Simp(Fwd(TensorDiscrepancyDef)),
						ByArith(
							mixture,
							bound.At(x, y, t),
							At(
								affine,
								𝒲,
								G,
								a.TermAs[Real]("&(2 * window_far_leaves(𝒲.offset)) * log(&p)"),
								a.TermAs[Real](
									"raw_width(G, p, d, raw_modulus(𝒲.offset, F, p, a₁, a₂, 0)) - log(&prefix_modulus(F, L))"),
								g,
								n,
								σ,
								Z,
								m,
								h,
								x,
								y,
								t)))
				})
			return ctx.Theorem(headline, func(
				a *Argument,
				𝒲 *Expr[DoubleWindow],
				F *Expr[Set[Nat]],
				n0 *Expr[Nat],
				h0, s0 *Expr[Real],
				window Fact,
			) {
				ρ, _, uniform := a.Unpack2As[Nat, Nat](
					GroupPremises(window, TensorDiscrepancy.At(𝒲, F, n0, h0)), "ρ", "J")
				_, scales := a.UnpackAs[Nat](CalibrationShiftScale.At(ρ, s0))
				a.Take(a.TermAs[Nat]("J + N"))
				H := a.FixAs[Fun[site_tensor.SiteTensor[Complex, Fun[Nat, Real]], Real]]()
				Θ := a.FixAs[Set[Real]]()
				V := a.FixAs[Set[Set[Nat]]]()
				C := a.FixAs[Fun[WindowTest, Real]]()
				G := a.FixAs[Nat]("G")
				p, d := a.FixAs[Nat](), a.FixAs[Nat]()
				a1, a2 := a.FixAs[Nat]("a₁"), a.FixAs[Nat]("a₂")
				δ := a.FixAs[Complex]()
				μ := a.FixAs[Fun3[Nat, Nat, Nat, Complex]]()
				R := a.FixAs[Fun[Nat, Nat]]()
				T := a.FixAs[FillerTable]()
				Λ := a.FixAs[Real]()
				Y := a.FixAs[BandPositions]()
				g := a.FixAs[Nat]()
				n := a.FixAs[Fun[Nat, Nat]]("n")
				σ := a.FixAs[Fun2[Nat, Nat, Nat]]()
				Z := a.FixAs[Fun[Nat, Set[Nat]]]()
				κ := a.FixAs[Fun[Nat, Nat]]()
				B, P := a.FixAs[Fun[Nat, TreePacket]](), a.FixAs[Fun[Nat, TreePacket]]()
				m := a.FixAs[Fun3[Nat, Nat, Nat, Complex]]()
				h := a.FixAs[Fun2[Nat, Nat, Real]]("h")
				L := a.FixAs[Nat]()
				a.FixAs[Real]()
				a.FixAs[Real]()
				test := a.Conjuncts(
					a.Assume(),
					"both thresholds are met",
					"the window has its zero scale cost",
					"the array is calibrated",
					"the matrices give tensor rows",
					"the increments are admissible",
					"the prefix is nonempty",
					"the prefix is short",
					"the cost is convex in the common depth",
					"the initial displacement is bounded",
					"the shift raises depths",
					"the shift is bounded")
				threshold, costLaw, calibrated := test[0], test[1], test[2]
				rows, rises, prefixPositive := test[3], test[4], test[5]
				prefixBound, convexCost, displacement := test[6], test[7], test[8]
				forward, shiftBound := test[9], test[10]
				convex := a.Have(
					"subtracting the affine prediction preserves convexity",
					"real_convex_on(⟦calibration_depth(G) / &2, &2 * calibration_depth(G)⟧, «discrepancy»)",
					By(
						convexCost,
						At(
							convexError,
							C,
							𝒲,
							Θ,
							G,
							δ,
							μ,
							F,
							p,
							d,
							a1,
							a2,
							g,
							n,
							σ,
							Z,
							P,
							L,
							m,
							h,
							a.TermAs[Set[Real]]("⟦calibration_depth(G) / &2, &2 * calibration_depth(G)⟧"))))
				bounded := a.Have(
					"the discrepancy bound holds over the whole interval",
					Statement{
						Binders:    "∀u:real.",
						Hypotheses: []string{"calibration_depth(G) / &2 ≤ u", "u ≤ &2 * calibration_depth(G)"},
						Conclusion: "|«discrepancy»(u)| ≤ real_sqrt(&G) * log(&G) ^ ρ",
					},
					Derive(func(b *Argument) {
						u := b.FixAs[Real]()
						inside := b.Assume()
						b.Show(
							"apply the uniform bound at this common depth",
							ByArith(
								prefixBound,
								prefixPositive,
								threshold,
								inside,
								rises,
								rows,
								costLaw,
								calibrated,
								uniform.At(H, Θ, V, C, G, p, d, a1, a2, δ, μ, R, T, Λ, Y, g, n, σ, Z, κ, B, P, m, h, L, u)))
					}))
				scale := a.Have(
					"G is large enough for the bounded shifts at exponent ρ",
					"1 ≤ G ∧ &4 * s₀ ≤ calibration_depth(G) ∧ &8 * s₀ * real_sqrt(&G) * log(&G) ^ ρ ≤ &G",
					ByArith(threshold, scales.At(G)))
				depth := a.TermAs[Real]("calibration_depth(G)")
				change := a.Have(
					"the secant estimate controls the change over the shift",
					"calibration_depth(G) * "+
						"|«discrepancy»(calibration_depth(G) + t + θ) - «discrepancy»(calibration_depth(G) + t)| ≤ "+
						"&8 * real_sqrt(&G) * log(&G) ^ ρ * θ",
					Derive(func(b *Argument) {
						interior := b.Have(
							"both depths lie between three quarters and three halves of the basal depth",
							"&0 < calibration_depth(G) ∧ "+
								"&3 * calibration_depth(G) / &4 ≤ calibration_depth(G) + t ∧ "+
								"calibration_depth(G) + t ≤ calibration_depth(G) + t + θ ∧ "+
								"calibration_depth(G) + t + θ ≤ &3 * calibration_depth(G) / &2",
							ByArith(
								shiftBound,
								displacement,
								forward,
								scale,
								marked_system.CalibrationDepthDef.At(G),
								real_pow.OneLessEqPow.At(b.TermAs[Real]("&G"), b.TermAs[Nat]("6"))))
						b.Show(
							"the two depths differ by θ",
							ByArith(
								bounded,
								convex,
								interior,
								real_convex.ConvexInteriorSecant.At(
									b.TermAs[Fun[Real, Real]]("«discrepancy»"),
									depth,
									b.TermAs[Real]("real_sqrt(&G) * log(&G) ^ ρ"),
									b.TermAs[Real]("calibration_depth(G) + t"),
									b.TermAs[Real]("calibration_depth(G) + t + θ"))))
					}))
				small := a.Have(
					"the discrepancy bound is nonnegative at the basal depth, so use the largest shift",
					"&8 * real_sqrt(&G) * log(&G) ^ ρ * θ ≤ &G",
					ByArith(shiftBound, forward, scale, bounded.At(depth)))
				a.Show(
					"divide by the basal depth G⁶",
					ByArith(change, small, scale, marked_system.CalibrationDepthDef.At(G)))
			})
		}),
})}

// TensorCommonShift — the uniform bound over zero-scale costs forces
// admissibility of the endpoint tests. The depths are affine, so convexity
// of the net cost puts the discrepancy under the interior secant estimate.
var TensorCommonShift = tensorCommonShiftThm{family.Add(registry.ProofEntry{
	Name: "TensorCommonShift",
	Key:  "prop_2f0e462f5f8f6501",
	Reading: "At every large calibration integer, moving the common depth of a tensor test by a " +
		"bounded amount, within a bounded distance of the basal depth, changes the discrepancy by at " +
		"most 1/G⁵: near the basal depth a common shift of all the rows costs what the prediction says.",
	Build: family.Sections(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀n₀:num. ∀h₀ s₀:real.",
		Hypotheses: []string{
			"double_window_on(𝒲)",
		},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀G p d a₁ a₂:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀g:num. " +
			"∀n:(num → num). " +
			"∀σ:(num → num → num). " +
			"∀Z:(num → set(num)). " +
			"∀κ:(num → num). " +
			"∀B P:(num → tree_packet). " +
			"∀m:(num → num → num → complex). " +
			"∀h:(num → num → real). " +
			"∀L:num. " +
			"∀t θ:real. " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    tensor_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, n₀, g, n, σ, Z, κ, B, P) ∧ " +
			"    tensor_rows_on(𝒲.host, G, g, n, m) ∧ " +
			"    tensor_rise_on(G, g, n, h₀, h) ∧ " +
			"    1 ≤ L ∧ " +
			"    L ≤ 2 * calibration_prefix_levels(G) ∧ " +
			"    |t| ≤ s₀ ∧ " +
			"    &0 ≤ θ ∧ " +
			"    θ ≤ s₀ ⇒ " +
			"    |tensor_discrepancy(C, " +
			"            𝒲, " +
			"            Θ, " +
			"            G, " +
			"            δ, " +
			"            μ, " +
			"            F, " +
			"            p, " +
			"            d, " +
			"            a₁, " +
			"            a₂, " +
			"            g, " +
			"            n, " +
			"            σ, " +
			"            Z, " +
			"            P, " +
			"            L, " +
			"            m, " +
			"            tensor_depth(G, n, calibration_depth(G) + t + θ, h)) - " +
			"        tensor_discrepancy(C, " +
			"            𝒲, " +
			"            Θ, " +
			"            G, " +
			"            δ, " +
			"            μ, " +
			"            F, " +
			"            p, " +
			"            d, " +
			"            a₁, " +
			"            a₂, " +
			"            g, " +
			"            n, " +
			"            σ, " +
			"            Z, " +
			"            P, " +
			"            L, " +
			"            m, " +
			"            tensor_depth(G, n, calibration_depth(G) + t, h))| ≤ " +
			"    &1 / &G ^ 5",
		Abbrev: Abbrev{
			{Name: "tops", Text: "λu:real. tensor_top(G, n, tensor_depth(G, n, u, h))"},
			{Name: "range", Text: "⟦calibration_depth(G) / &2, &2 * calibration_depth(G)⟧"},
			{Name: "bound", Text: "real_sqrt(&G) * log(&G) ^ ρ"},
			{Name: "price", Text: "λu:real. " +
				"    tensor_prediction(𝒲, " +
				"        G, " +
				"        &(2 * window_far_leaves(𝒲.offset)) * log(&p), " +
				"        raw_width(G, p, d, raw_modulus(𝒲.offset, F, p, a₁, a₂, 0)) - " +
				"        log(&prefix_modulus(F, L)), " +
				"        g, " +
				"        n, " +
				"        σ, " +
				"        Z, " +
				"        m, " +
				"        tensor_depth(G, n, u, h))"},
			{Name: "cost", Text: "λu:real. " +
				"    tensor_cost(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, n, P, L, m, tensor_depth(G, n, u, h))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		affine := ctx.Lemma("∀G:num. ∀n:(num → num). ∀h:(num → num → real). ∀a b r:real. "+
			"    «tops»(r * a + (&1 - r) * b) = (λi:num. r * «tops»(a, i) + (&1 - r) * «tops»(b, i))",
			func(
				arg *Argument,
				G *Expr[Nat],
				n *Arrow[Nat, Nat],
				h *Arrow2[Nat, Nat, Real],
				a, b, r *Expr[Real],
			) {
				arg.Show(
					"row depths translate with the parameter and prefix depths stay fixed",
					Simp(Fwd(TensorTopDef), Fwd(TensorDepthDef)),
					Funext(),
					ByArith())
			})
		return ctx.Theorem(headline, func(
			a *Argument,
			𝒲 *Expr[DoubleWindow],
			F *Expr[Set[Nat]],
			n0 *Expr[Nat],
			h0, s0 *Expr[Real],
			window Fact,
		) {
			_, _, uniform := a.Unpack2As[Nat, Nat](
				GroupPremises(window, TensorDiscrepancy.At(𝒲, F, n0, h0)), "ρ", "J")
			_, shift := a.UnpackAs[Nat](
				GroupPremises(window, TensorCommonShiftOfConvexCost.At(𝒲, F, n0, h0, s0)), "N")
			_, widths := a.UnpackAs[Nat](marked_system.CalibrationRootWidthNonneg, "M")
			a.Take(a.TermAs[Nat]("J + N + M"))
			H := a.FixAs[Fun[site_tensor.SiteTensor[Complex, Fun[Nat, Real]], Real]]()
			Θ := a.FixAs[Set[Real]]()
			V := a.FixAs[Set[Set[Nat]]]()
			C := a.FixAs[Fun[WindowTest, Real]]()
			G := a.FixAs[Nat]("G")
			p, d := a.FixAs[Nat](), a.FixAs[Nat]()
			a1, a2 := a.FixAs[Nat]("a₁"), a.FixAs[Nat]("a₂")
			δ := a.FixAs[Complex]()
			μ := a.FixAs[Fun3[Nat, Nat, Nat, Complex]]()
			R := a.FixAs[Fun[Nat, Nat]]()
			T := a.FixAs[FillerTable]()
			Λ := a.FixAs[Real]()
			Y := a.FixAs[BandPositions]()
			g := a.FixAs[Nat]()
			n := a.FixAs[Fun[Nat, Nat]]("n")
			σ := a.FixAs[Fun2[Nat, Nat, Nat]]()
			Z := a.FixAs[Fun[Nat, Set[Nat]]]()
			κ := a.FixAs[Fun[Nat, Nat]]()
			B, P := a.FixAs[Fun[Nat, TreePacket]](), a.FixAs[Fun[Nat, TreePacket]]()
			m := a.FixAs[Fun3[Nat, Nat, Nat, Complex]]()
			h := a.FixAs[Fun2[Nat, Nat, Real]]("h")
			L := a.FixAs[Nat]()
			t, θ := a.FixAs[Real](), a.FixAs[Real]()

			test := a.Assume()
			bounded := a.Have(
				"the same discrepancy bound holds at every common depth and for every zero-scale cost",
				Statement{
					Binders:    "∀u:real.",
					Hypotheses: []string{"u ∈ «range»"},
					Conclusion: "∀D:(window_test → real). " +
						"    window_zero_cost(H, 𝒲.host, Θ, V, D) ⇒ " +
						"    |tensor_discrepancy(D, " +
						"            𝒲, " +
						"            Θ, " +
						"            G, " +
						"            δ, " +
						"            μ, " +
						"            F, " +
						"            p, " +
						"            d, " +
						"            a₁, " +
						"            a₂, " +
						"            g, " +
						"            n, " +
						"            σ, " +
						"            Z, " +
						"            P, " +
						"            L, " +
						"            m, " +
						"            tensor_depth(G, n, u, h))| ≤ " +
						"    «bound»",
				},
				Derive(func(b *Argument) {
					u := b.FixAs[Real]()
					inside := b.Assume()
					D := b.FixAs[Fun[WindowTest, Real]]()
					cost := b.Assume()
					b.Show(
						"use the uniform threshold at this cost",
						ByArith(
							test,
							cost,
							inside,
							uniform.At(H, Θ, V, D, G, p, d, a1, a2, δ, μ, R, T, Λ, Y, g, n, σ, Z, κ, B, P, m, h, L, u),
							real_topology.ClosedIntervalMembership))
				}))
			convex := a.Have(
				"the net cost is convex along these affine depths",
				"real_convex_on(«range», «cost»)",
				Derive(func(b *Argument) {
					estimate := b.Simplified(bounded, Fwd(TensorDiscrepancyDef), Fwd(TensorCostDef))
					width := b.Have(
						"the calibration is large enough for nonnegative root width",
						"&0 ≤ sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)})",
						ByArith(test, widths.At(G)))
					b.Show(
						"the two taps per word share the same normalization",
						Simp(Fwd(TensorCostDef)),
						By(
							estimate,
							width,
							test,
							PacketNetCostConvex.At(
								H,
								b.TermAs[FieldOps[Complex]]("𝒲.host"),
								Θ,
								V,
								C,
								b.TermAs[Real]("𝒲.offset"),
								G,
								δ,
								μ,
								b.TermAs[Nat]("tensor_words(G, n)"),
								P,
								b.TermAs[Fun2[Nat, Fun2[Nat, Nat, Complex], Nat]]("tensor_letter(𝒲.host, G, F, n, L, m)"),
								b.TermAs[Fun2[Real, Nat, Real]]("«tops»"),
								b.TermAs[Set[Real]]("«range»"),
								b.TermAs[Real]("&nf_degree(𝒲.host) * calibration_prefix_top(G) * log(&prefix_modulus(F, L))"),
								b.TermAs[Real]("«bound»"),
								b.TermAs[Fun[Real, Real]]("«price»")),
							At(affine, G, n, h)))
				}))
			a.Show(
				"the convex cost satisfies the common shift bound",
				ByArith(
					test,
					convex,
					shift.At(H, Θ, V, C, G, p, d, a1, a2, δ, μ, R, T, Λ, Y, g, n, σ, Z, κ, B, P, m, h, L, t, θ)))
		})
	}),
})}
