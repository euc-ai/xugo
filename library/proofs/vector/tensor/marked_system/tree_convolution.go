package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_inverse_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// GateConvolutionBand — both inputs of a separated gate stay in their
// dilation bands on a common output band. Its logarithmic length loses
// at most eight times the shortfall of either share from one half.
var GateConvolutionBand = gateConvolutionBandThm{family.Add(registry.ProofEntry{
	Name: "GateConvolutionBand",
	Key:  "prop_5295b6fc493b1136",
	Build: family.Sections(Statement{
		Binders: "∀I₁ I₂ J:prod(real, real). ∀δ A:real. ∀m:num.",
		Hypotheses: []string{
			"fst(I₁) ≤ snd(I₁)",
			"fst(I₂) ≤ snd(I₂)",
			"sector_between(I₁, J, I₂)",
			"«least» ≤ gate_share(I₁, I₂, J)",
			"«least» ≤ gate_share(I₂, I₁, J)",
			"&0 ≤ δ",
			"δ ≤ &1 / &8",
			"&0 < A",
			"2 ≤ m",
		},
		Conclusion: "&0 < «lower» ∧ " +
			"«lower» < «upper» ∧ " +
			"log(&m) - &8 * δ ≤ log(«upper» / «lower») ∧ " +
			"(∀ξ ψ:(num → real). " +
			"    ξ ∈ momentum_cone(I₁) ∧ " +
			"    ψ ∈ momentum_cone(I₂) ∧ " +
			"    (λi:num. ξ(i) + ψ(i)) ∈ momentum_cone(J) ∧ " +
			"    «lower» ≤ ξ(1) + ψ(1) ∧ " +
			"    ξ(1) + ψ(1) < «upper» ⇒ " +
			"    ξ ∈ momentum_band(I₁, A, m) ∧ ψ ∈ momentum_band(I₂, A, m))",
		Abbrev: Abbrev{
			{Name: "least", Text: "&1 / &2 - δ"},
			{Name: "most", Text: "&1 / &2 + δ"},
			{Name: "lower", Text: "A / «least»"},
			{Name: "upper", Text: "&m * A / «most»"},
			{Name: "ratio", Text: "«most» / «least»"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		orderedShares := ctx.Lemma(Statement{
			Binders: "∀I₁ I₂ J:prod(real, real). ∀ξ ψ:(num → real).",
			Hypotheses: []string{
				"fst(I₁) ≤ snd(I₁)",
				"snd(I₁) < fst(J)",
				"fst(J) ≤ snd(J)",
				"snd(J) < fst(I₂)",
				"fst(I₂) ≤ snd(I₂)",
				"ξ ∈ momentum_cone(I₁)",
				"ψ ∈ momentum_cone(I₂)",
				"(λi:num. ξ(i) + ψ(i)) ∈ momentum_cone(J)",
			},
			Conclusion: "gate_share(I₁, I₂, J) * (ξ(1) + ψ(1)) ≤ ξ(1) ∧ " +
				"gate_share(I₂, I₁, J) * (ξ(1) + ψ(1)) ≤ ψ(1)",
		},
			func(
				a *Argument,
				I1, I2, J *Expr[Prod[Real, Real]],
				ξ, ψ *Arrow[Nat, Real],
				left, gapLeft, middle, gapRight, right, inLeft, inRight, inMiddle Fact,
			) {
				shares := a.Have(
					"the gaps between the three sectors determine the least shares",
					"gate_share(I₁, I₂, J) = (fst(I₂) - snd(J)) / (fst(I₂) - fst(I₁)) ∧ "+
						"gate_share(I₂, I₁, J) = (fst(J) - snd(I₁)) / (snd(I₂) - snd(I₁))",
					By(
						left,
						gapLeft,
						middle,
						gapRight,
						right,
						term_circuit.GateShareFormula.At(I1, I2, J, a.TermAs[Real]("&1"), a.TermAs[Real]("&0"))))
				slopes := a.Have(
					"the horizontal components and their sum lie between the bounding rays",
					"fst(I₁) * ξ(1) ≤ ξ(0) ∧ "+
						"ξ(0) ≤ snd(I₁) * ξ(1) ∧ "+
						"fst(I₂) * ψ(1) ≤ ψ(0) ∧ "+
						"ψ(0) ≤ snd(I₂) * ψ(1) ∧ "+
						"fst(J) * (ξ(1) + ψ(1)) ≤ ξ(0) + ψ(0) ∧ "+
						"ξ(0) + ψ(0) ≤ snd(J) * (ξ(1) + ψ(1))",
					BySets(inLeft, inRight, inMiddle, tensor_window.MomentumConeDef))
				a.Show(
					"each input carries at least its share of the total vertical component",
					ByArith(left, gapLeft, middle, gapRight, right, shares, slopes))
			})
		eitherOrder := ctx.Lemma(Statement{
			Binders: "∀I₁ I₂ J:prod(real, real). ∀ξ ψ:(num → real).",
			Hypotheses: []string{
				"fst(I₁) ≤ snd(I₁)",
				"sector_between(I₁, J, I₂)",
				"fst(I₂) ≤ snd(I₂)",
				"ξ ∈ momentum_cone(I₁)",
				"ψ ∈ momentum_cone(I₂)",
				"(λi:num. ξ(i) + ψ(i)) ∈ momentum_cone(J)",
			},
			Conclusion: "gate_share(I₁, I₂, J) * (ξ(1) + ψ(1)) ≤ ξ(1) ∧ " +
				"gate_share(I₂, I₁, J) * (ξ(1) + ψ(1)) ≤ ψ(1)",
		},
			func(
				a *Argument,
				I1, I2, J *Expr[Prod[Real, Real]],
				ξ, ψ *Arrow[Nat, Real],
				first, between, second, inFirst, inSecond, inMiddle Fact,
			) {
				orders := a.Unfolded(between, term_circuit.SectorBetweenDef)
				commute := a.Have(
					"exchanging the children preserves their sum",
					"(λi:num. ψ(i) + ξ(i)) = (λi:num. ξ(i) + ψ(i))",
					Funext(),
					StripQuant(),
					ByArith())
				reverse := a.Have(
					"the reversed sum still lies in the output cone",
					"(λi:num. ψ(i) + ξ(i)) ∈ momentum_cone(J)",
					By(Normalized, commute, inMiddle))
				a.Show(
					"apply the share bounds with the lower sector first",
					ByArith(
						first,
						second,
						inFirst,
						inSecond,
						inMiddle,
						reverse,
						orders,
						At(orderedShares, I1, I2, J, ξ, ψ),
						At(orderedShares, I2, I1, J, ψ, ξ)))
			})
		bandLength := ctx.Lemma(Statement{
			Binders:    "∀δ A:real. ∀m:num.",
			Hypotheses: []string{"&0 ≤ δ", "δ ≤ &1 / &8", "&0 < A", "2 ≤ m"},
			Conclusion: "&0 < «lower» ∧ «lower» < «upper» ∧ log(&m) - &8 * δ ≤ log(«upper» / «lower»)",
		}, func(a *Argument, δ, A *Expr[Real], m *Expr[Nat], nonneg, small, positive, dilation Fact) {
			signs := a.Have(
				"both extreme shares are positive",
				"&2 ≤ &m ∧ &0 < «least» ∧ &0 < «most»",
				ByArith(dilation, small, nonneg))
			overlap := a.Have(
				"dilation exceeds the ratio of the extreme shares",
				"«most» < &m * «least»",
				ByArith(small, nonneg, signs))
			interval := a.Have(
				"the common band has positive length",
				"&0 < «lower» ∧ «lower» < «upper»",
				ByArith(positive, overlap, signs))
			distortion := a.Have(
				"the excess of the ratio over one is at most eight times the shortfall",
				"&0 < «ratio» ∧ «ratio» ≤ &1 + &8 * δ",
				ByArith(small, nonneg, signs))
			loss := a.Have(
				"the tangent bound for the exponential controls the logarithmic loss",
				"log(«ratio») ≤ &8 * δ",
				ByArith(
					distortion,
					real_exp_log.ExpTangent.At(a.TermAs[Real]("log(«ratio»)")),
					real_exp_log.ExpLog.At(a.TermAs[Real]("«ratio»"))))
			positiveFactors := a.Have(
				"each factor of the upper endpoint admits a logarithm",
				"&0 < &m ∧ &0 < &m * A ∧ &0 < «upper»",
				ByArith(positive, interval, signs))
			least, most := a.TermAs[Real]("«least»"), a.TermAs[Real]("«most»")
			a.Show(
				"the scale cancels and only the ratio of the shares costs logarithmic length",
				ByArith(
					loss,
					positive,
					interval,
					signs,
					positiveFactors,
					real_exp_log.LogDiv.At(a.TermAs[Real]("«upper»"), a.TermAs[Real]("«lower»")),
					real_exp_log.LogDiv.At(a.TermAs[Real]("&m * A"), most),
					real_exp_log.LogDiv.At(A, least),
					real_exp_log.LogDiv.At(most, least),
					real_exp_log.LogMul.At(a.TermAs[Real]("&m"), A)))
		})
		return ctx.Theorem(headline, func(
			a *Argument,
			I1, I2, J *Expr[Prod[Real, Real]],
			δ, A *Expr[Real],
			m *Expr[Nat],
			first, second, between, left, right, nonneg, small, positive, dilation Fact,
		) {
			length := a.Have(
				"the common band retains the claimed logarithmic length",
				"&0 < «lower» ∧ «lower» < «upper» ∧ log(&m) - &8 * δ ≤ log(«upper» / «lower»)",
				By(dilation, small, nonneg, positive, bandLength))
			inside := a.Have(
				"every decomposition in the output band puts both summands in their dilation bands",
				Statement{
					Binders: "∀ξ ψ:(num → real).",
					Hypotheses: []string{
						"ξ ∈ momentum_cone(I₁)",
						"ψ ∈ momentum_cone(I₂)",
						"(λi:num. ξ(i) + ψ(i)) ∈ momentum_cone(J)",
						"«lower» ≤ ξ(1) + ψ(1)",
						"ξ(1) + ψ(1) < «upper»",
					},
					Conclusion: "ξ ∈ momentum_band(I₁, A, m) ∧ ψ ∈ momentum_band(I₂, A, m)",
				},
				Derive(func(b *Argument) {
					ξ, ψ := b.FixAs[Fun[Nat, Real]](), b.FixAs[Fun[Nat, Real]]()
					decomposition := b.Assume()
					shares := b.Have(
						"both radii carry at least the prescribed fraction",
						"«least» * (ξ(1) + ψ(1)) ≤ ξ(1) ∧ «least» * (ξ(1) + ψ(1)) ≤ ψ(1)",
						ByArith(
							first,
							second,
							left,
							right,
							length,
							decomposition,
							between,
							At(eitherOrder, I1, I2, J, ξ, ψ)))
					radii := b.Have(
						"each radius is bounded above by subtracting the other from the total",
						"A ≤ ξ(1) ∧ ξ(1) < &m * A ∧ A ≤ ψ(1) ∧ ψ(1) < &m * A",
						ByArith(small, nonneg, shares, decomposition))
					b.Show(
						"the two radii belong to the same half-open interval",
						BySets(radii, decomposition, tensor_window.MomentumBandDef))
				}))
			a.Show(
				"the band works simultaneously for both children",
				By(inside, length))
		})
	}),
})}

// GateChildSubsectors — when the parent covers a symmetric interval
// about its central slope, both tilted children contain intervals of
// the same prescribed width. At equal vertical radii their momenta
// add into the parent cone.
var GateChildSubsectors = gateChildSubsectorsThm{family.Add(registry.ProofEntry{
	Name: "GateChildSubsectors",
	Key:  "prop_2d4f55ffeee875b2",
	Build: family.Sections(Statement{
		Binders: "∀J:prod(real, real). ∀η s:real.",
		Hypotheses: []string{
			"&0 < η",
			"η ≤ &1",
			"s ≤ &1 / &64",
			"-s ≤ «a»",
			"«a» ≤ s",
			"fst(J) ≤ «a» - «r»",
			"«a» + «r» ≤ snd(J)",
		},
		Conclusion: "∃I₁ I₂:prod(real, real). " +
			"    fst(gate_child(η, J, 0)) ≤ fst(I₁) ∧ " +
			"    snd(I₁) ≤ snd(gate_child(η, J, 0)) ∧ " +
			"    fst(gate_child(η, J, 1)) ≤ fst(I₂) ∧ " +
			"    snd(I₂) ≤ snd(gate_child(η, J, 1)) ∧ " +
			"    fst(I₁) < snd(I₁) ∧ " +
			"    fst(I₂) < snd(I₂) ∧ " +
			"    snd(I₁) - fst(I₁) = (&1 - &16 * s) * η ^ 2 ∧ " +
			"    snd(I₂) - fst(I₂) = (&1 - &16 * s) * η ^ 2 ∧ " +
			"    (∀ξ ψ:(num → real). " +
			"        ξ ∈ momentum_cone(I₁) ∧ ψ ∈ momentum_cone(I₂) ∧ ξ(1) = ψ(1) ⇒ " +
			"        (λi:num. ξ(i) + ψ(i)) ∈ momentum_cone(J))",
		Abbrev: Abbrev{
			{Name: "mid", Text: "(arctan(fst(J)) + arctan(snd(J))) / &2"},
			{Name: "a", Text: "tan(«mid»)"},
			{Name: "r", Text: "(&1 - &16 * s) * (η ^ 2 / &2)"},
			{Name: "offset", Text: "(&1 + «a» ^ 2) * η"},
			{Name: "left", Text: "(«a» - «offset» - «r», «a» - «offset» + «r»)"},
			{Name: "right", Text: "(«a» + «offset» - «r», «a» + «offset» + «r»)"},
			{Name: "denominator", Text: "&1 - tan(θ) * x"},
			{Name: "stretch", Text: "&1 + tan(θ) ^ 2"},
			{Name: "edge", Text: "COND(k = 0, -η, η)"},
			{Name: "margin", Text: "&8 * s * η ^ 2"},
		},
	},

		func(ctx *Script, headline string) *GoalStackNode {
			slopeChange := ctx.Lemma(Statement{
				Binders: "∀θ x:real.",
				Hypotheses: []string{
					"&0 < cos(θ)",
					"&0 < «denominator»",
				},
				Conclusion: "tan(θ + arctan(x)) = (tan(θ) + x) / «denominator»",
			},
				func(a *Argument, θ, x *Expr[Real], positive, denominator Fact) {
					sine := a.Have(
						"the central slope is measured against the vertical",
						"sin(θ) = tan(θ) * cos(θ)",
						ByArith(positive, real_inverse_trigonometry.RealTanDef.At(θ)))
					angle := a.TermAs[Real]("arctan(x)")
					components := a.Have(
						"the two rotated components have the same cosine factor",
						"sin(θ + arctan(x)) = (tan(θ) + x) * (cos(θ) * cos(arctan(x))) ∧ "+
							"cos(θ + arctan(x)) = «denominator» * (cos(θ) * cos(arctan(x)))",
						ByArith(
							sine,
							real_trigonometry.CosAdd.At(θ, angle),
							real_trigonometry.SinAdd.At(θ, angle),
							real_inverse_trigonometry.SinArctanCos.At(x)))
					a.Show(
						"cancel that positive factor in the slope",
						ByArith(
							positive,
							denominator,
							components,
							real_inverse_trigonometry.CosArctanPositive.At(x),
							real_inverse_trigonometry.RealTanDef.At(a.TermAs[Real]("θ + arctan(x)"))))
				})
			slopeError := ctx.Lemma(Statement{
				Binders: "∀θ x η s:real.",
				Hypotheses: []string{
					"&0 < cos(θ)",
					"-s ≤ tan(θ)",
					"tan(θ) ≤ s",
					"&0 ≤ s",
					"s ≤ &1 / &64",
					"&0 < η",
					"η ≤ &1",
					"-(&2 * η) ≤ x",
					"x ≤ &2 * η",
				},
				Conclusion: "tan(θ) + «stretch» * (x - «margin») ≤ tan(θ + arctan(x)) ∧ " +
					"tan(θ + arctan(x)) ≤ tan(θ) + «stretch» * (x + «margin»)",
			},
				func(
					a *Argument,
					θ, x, η, s *Expr[Real],
					positive, tiltBelow, tiltAbove, nonneg, small, pitch, bounded, lower, upper Fact,
				) {
					bounds := a.Have(
						"the denominator stays above one half and the local slope is small",
						"&1 / &2 ≤ «denominator» ∧ &0 < «denominator» ∧ x ^ 2 ≤ &4 * η ^ 2",
						ByArith(small, upper, bounded, tiltBelow, lower, nonneg, tiltAbove, pitch))
					square := a.Have(
						"the tilt multiplies a squared slope in the error term",
						"-s * x ^ 2 ≤ tan(θ) * x ^ 2 ∧ tan(θ) * x ^ 2 ≤ s * x ^ 2 ∧ s * x ^ 2 ≤ &4 * s * η ^ 2",
						ByArith(tiltBelow, nonneg, tiltAbove, bounds, real_order_ring.SquareNonneg.At(x)))
					errorBound := a.Have(
						"the margin times the denominator dominates the quadratic remainder",
						"-(&4 * s * η ^ 2) ≤ tan(θ) * x ^ 2 ∧ "+
							"tan(θ) * x ^ 2 ≤ &4 * s * η ^ 2 ∧ "+
							"&4 * s * η ^ 2 ≤ «denominator» * («margin»)",
						ByArith(nonneg, pitch, bounds, square))
					distortion := a.Have(
						"division changes the local slope by at most the margin",
						"x - «margin» ≤ x / «denominator» ∧ x / «denominator» ≤ x + «margin»",
						ByArith(errorBound, bounds))
					displacement := a.Have(
						"subtract the central slope before estimating the displacement",
						"tan(θ + arctan(x)) = tan(θ) + «stretch» * (x / «denominator»)",
						ByArith(positive, bounds, At(slopeChange, θ, x)))
					a.Show(
						"the stretch is positive so the bounds remain ordered",
						ByArith(displacement, distortion, real_order_ring.SquareNonneg.At(a.TermAs[Real]("tan(θ)"))))
				})
			childInterval := ctx.Lemma(Statement{
				Binders: "∀J:prod(real, real). ∀θ η s:real. ∀k:num.",
				Hypotheses: []string{
					"θ = «mid»",
					"&0 < cos(θ)",
					"-s ≤ tan(θ)",
					"tan(θ) ≤ s",
					"&0 ≤ s",
					"s ≤ &1 / &64",
					"&0 < η",
					"η ≤ &1",
				},
				Conclusion: "fst(gate_child(η, J, k)) ≤ tan(θ) + «stretch» * «edge» - «r» ∧ " +
					"tan(θ) + «stretch» * «edge» + «r» ≤ snd(gate_child(η, J, k))",
			},
				func(
					a *Argument,
					J *Expr[Prod[Real, Real]],
					θ, η, s *Expr[Real],
					k *Expr[Nat],
					mid, positive, tiltBelow, tiltAbove, nonneg, small, pitch, bounded Fact,
				) {
					endpoints := a.Have(
						"the child endpoints are the rotated local endpoints",
						"fst(gate_child(η, J, k)) = tan(θ + arctan(«edge» - η ^ 2 / &2)) ∧ "+
							"snd(gate_child(η, J, k)) = tan(θ + arctan(«edge» + η ^ 2 / &2))",
						By(mid, GateChildDef, pairs.Fst, pairs.Snd))
					rangeBound := a.Have(
						"both endpoints are within two pitches of the local vertical",
						"-(&2 * η) ≤ «edge» - η ^ 2 / &2 ∧ "+
							"«edge» - η ^ 2 / &2 ≤ &2 * η ∧ "+
							"-(&2 * η) ≤ «edge» + η ^ 2 / &2 ∧ "+
							"«edge» + η ^ 2 / &2 ≤ &2 * η",
						ByArith(bounded, pitch))
					retained := a.Have(
						"the margin leaves positive width and the stretch is at least one",
						"&0 < η ^ 2 / &2 - «margin» ∧ &1 ≤ «stretch»",
						ByArith(
							small,
							pitch,
							real_order_ring.SquareNonneg.At(a.TermAs[Real]("tan(θ)")),
							real_order_ring.MulPos.At(a.TermAs[Real]("&1 - &16 * s"), a.TermAs[Real]("η ^ 2"))))
					wide := a.Have(
						"the retained half-width fits after stretching",
						"«r» ≤ «stretch» * (η ^ 2 / &2 - «margin»)",
						ByArith(
							retained,
							real_order_ring.LessEqMulRight.At(
								a.TermAs[Real]("&1"), a.TermAs[Real]("«stretch»"), a.TermAs[Real]("η ^ 2 / &2 - «margin»"))))
					a.Show(
						"the two endpoint estimates enclose the claimed interval",
						ByArith(
							small,
							bounded,
							tiltBelow,
							nonneg,
							tiltAbove,
							wide,
							pitch,
							positive,
							endpoints,
							rangeBound,
							At(slopeError, θ, a.TermAs[Real]("«edge» - η ^ 2 / &2"), η, s),
							At(slopeError, θ, a.TermAs[Real]("«edge» + η ^ 2 / &2"), η, s)))
				})
			planeSum := ctx.Lemma(Statement{
				Binders: "∀ξ ψ:(num → real).",
				Hypotheses: []string{
					"ξ ∈ vec_plane",
					"ψ ∈ vec_plane",
				},
				Conclusion: "(λi:num. ξ(i) + ψ(i)) ∈ vec_plane",
			},
				func(a *Argument, ξ, ψ *Arrow[Nat, Real], first, second Fact) {
					vectors := a.Have(
						"both momenta have only two coordinates",
						"vec⟨2⟩(&0, ξ) ∧ vec⟨2⟩(&0, ψ)",
						BySets(first, second))
					outside := a.Have(
						"all later coordinates of their sum vanish",
						"∀i:num. 2 ≤ i ⇒ ξ(i) + ψ(i) = &0",
						Derive(func(b *Argument) {
							b.FixAs[Nat]()
							off := b.Assume()
							b.Show(
								"both summands vanish",
								ByArith(off, vectors, vec_space.VecDef))
						}))
					a.Show(
						"the sum lies in the plane",
						BySets(outside, vec_space.VecDef))
				})
			equalRadii := ctx.Lemma(Statement{
				Binders: "∀I₁ I₂ J:prod(real, real). ∀ξ ψ:(num → real).",
				Hypotheses: []string{
					"&2 * fst(J) ≤ fst(I₁) + fst(I₂)",
					"snd(I₁) + snd(I₂) ≤ &2 * snd(J)",
					"ξ ∈ momentum_cone(I₁)",
					"ψ ∈ momentum_cone(I₂)",
					"ξ(1) = ψ(1)",
				},
				Conclusion: "(λi:num. ξ(i) + ψ(i)) ∈ momentum_cone(J)",
			},
				func(
					a *Argument,
					I1, I2, J *Expr[Prod[Real, Real]],
					ξ, ψ *Arrow[Nat, Real],
					lower, upper, first, second, equal Fact,
				) {
					components := a.Have(
						"each horizontal component lies between the two rays of its cone",
						"ξ ∈ vec_plane ∧ "+
							"ψ ∈ vec_plane ∧ "+
							"&0 ≤ ξ(1) ∧ "+
							"fst(I₁) * ξ(1) ≤ ξ(0) ∧ "+
							"ξ(0) ≤ snd(I₁) * ξ(1) ∧ "+
							"fst(I₂) * ψ(1) ≤ ψ(0) ∧ "+
							"ψ(0) ≤ snd(I₂) * ψ(1)",
						BySets(first, second, tensor_window.MomentumConeDef))
					sum := a.Have(
						"at equal radii the endpoint averages bound the slope of the sum",
						"&0 ≤ ξ(1) + ψ(1) ∧ fst(J) * (ξ(1) + ψ(1)) ≤ ξ(0) + ψ(0) ∧ ξ(0) + ψ(0) ≤ snd(J) * (ξ(1) + ψ(1))",
						ByArith(equal, upper, lower, components))
					a.Show(
						"the sum lies in the parent cone",
						BySets(sum, components, At(planeSum, ξ, ψ), tensor_window.MomentumConeDef))
				})
			return ctx.Theorem(headline, func(
				a *Argument,
				J *Expr[Prod[Real, Real]],
				η, s *Expr[Real],
				pitch, bounded, small, tiltBelow, tiltAbove, lower, upper Fact,
			) {
				nonneg := a.Have(
					"The tilt lies between −s and s",
					"&0 ≤ s",
					ByArith(tiltBelow, tiltAbove))
				mid := a.TermAs[Real]("«mid»")
				positive := a.Have(
					"the central angle is strictly between the horizontal directions",
					"&0 < cos(«mid»)",
					ByArith(
						real_inverse_trigonometry.ArctanBounds.At(a.TermAs[Real]("fst(J)")),
						real_inverse_trigonometry.ArctanBounds.At(a.TermAs[Real]("snd(J)")),
						real_trigonometry.CosPositiveHalfPi.At(mid)))
				left, right := a.TermAs[Prod[Real, Real]]("«left»"), a.TermAs[Prod[Real, Real]]("«right»")
				a.Take(left)
				a.Take(right)
				edges := a.Have(
					"take two intervals at opposite offsets from the central slope",
					"fst(«left») = «a» - «offset» - «r» ∧ "+
						"snd(«left») = «a» - «offset» + «r» ∧ "+
						"fst(«right») = «a» + «offset» - «r» ∧ "+
						"snd(«right») = «a» + «offset» + «r»",
					Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
					Basic())
				inside := a.Have(
					"the intervals fit inside the two children",
					"fst(gate_child(η, J, 0)) ≤ fst(«left») ∧ "+
						"snd(«left») ≤ snd(gate_child(η, J, 0)) ∧ "+
						"fst(gate_child(η, J, 1)) ≤ fst(«right») ∧ "+
						"snd(«right») ≤ snd(gate_child(η, J, 1))",
					ByArith(
						small,
						bounded,
						tiltBelow,
						nonneg,
						tiltAbove,
						pitch,
						positive,
						edges,
						At(childInterval, J, mid, η, s, a.TermAs[Nat]("0")),
						At(childInterval, J, mid, η, s, a.TermAs[Nat]("1"))))
				width := a.Have(
					"the two slope widths agree and are positive",
					"fst(«left») < snd(«left») ∧ "+
						"fst(«right») < snd(«right») ∧ "+
						"snd(«left») - fst(«left») = (&1 - &16 * s) * η ^ 2 ∧ "+
						"snd(«right») - fst(«right») = (&1 - &16 * s) * η ^ 2",
					ByArith(
						small,
						pitch,
						edges,
						real_order_ring.MulPos.At(a.TermAs[Real]("&1 - &16 * s"), a.TermAs[Real]("η ^ 2"))))
				average := a.Have(
					"the offsets cancel when the endpoints are averaged",
					"&2 * fst(J) ≤ fst(«left») + fst(«right») ∧ snd(«left») + snd(«right») ≤ &2 * snd(J)",
					ByArith(lower, upper, edges))
				a.Show(
					"the intervals have the prescribed width and their equal-radius sums lie in the parent cone",
					By(average, inside, width, At(equalRadii, left, right, J)))
			})
		}),
})}
