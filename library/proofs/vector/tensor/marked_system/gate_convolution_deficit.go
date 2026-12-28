package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// GateConvolutionDeficit bounds the shortfall of the output tap from its full
// vector capacity. The cost estimate loses a square root of the dimension
// and a fraction proportional to the distortion of the input sectors.
var GateConvolutionDeficit = gateConvolutionDeficitThm{family.Add(registry.ProofEntry{
	Name: "GateConvolutionDeficit",
	Key:  "prop_1dc7efdda267886c",
	Build: family.Sections(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀C:(D → cone_context(A)). " +
			"∀Z:(num → D → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀l:(num → D → (num → num) → num). " +
			"∀t:(num → gate_term(D)). " +
			"∀F:field_ops(num). " +
			"∀N k:num. " +
			"∀Y:group_ops(num). " +
			"∀ψ:(num → num → num). " +
			"∀I₁ I₂ J:prod(real, real). " +
			"∀h c η w:real.",
		Hypotheses: []string{
			"probe_limit_system(U, K, ν, p)",
			"field_on(F)",
			"finite(F.carrier)",
			"vector_coding(F, 2 * N, Y, ψ)",
			"0 < N",
			"2 * N ≤ k",
			"&0 ≤ h",
			"&1 ≤ c",
			"&0 < η",
			"c * η ≤ &1 / &8",
			"&0 ≤ w",
			"fst(J) < snd(J)",
			"«width» ≤ w",
			"(&1 - c * η) * w ≤ «common»",
			"ultra_below(U, λi:D. «floor», «cost»)",
		},
		Conclusion: "ultra_below(U, «deficit», λi:D. «budget»)",
		Abbrev: Abbrev{
			{Name: "ratio", Text: "(&1 - (&1 / &2 - c * η)) / (&1 / &2 - c * η)"},
			{Name: "factor", Text: "(&1 + &8 / log(&2)) * c"},
			{Name: "taps", Text: "λi:D. λj:num. probe_tap(K(i), Y, J, depth_site(h))"},
			{Name: "cost", Text: "term_list_cost(U, K, ν, p, C, Z, S, l, t, «taps», 1)"},
			{Name: "deficit", Text: "term_list_deficit(U, K, ν, p, C, Z, S, l, t, «taps», λj:num. &0, 1)"},
			{Name: "width", Text: "sector_width(J, {depth_site(&1)})"},
			{Name: "common", Text: "min(sector_width(I₁, {depth_site(&1)}), " +
				"    sector_width(I₂, {depth_site(&1)}))"},
			{Name: "floor", Text: "h * " +
				"(log(&card(F.carrier)) - log(«ratio»)) * " +
				"«common» * " +
				"(&2 * &N - real_sqrt(&2 * &N))"},
			{Name: "budget", Text: "h * " +
				"(«factor» * (w * &k * log(&card(F.carrier))) * (&1 / real_sqrt(&k) + η))"},
			{Name: "capacity", Text: "h * «width» * (&2 * &N) * log(&card(F.carrier))"},
			{Name: "retained", Text: "&m - real_sqrt(&m)"},
			{Name: "loss", Text: "c * η * log(&Q) + (&1 - c * η) * log(«ratio»)"},
			{Name: "gap", Text: "&m * log(&Q) - (log(&Q) - log(«ratio»)) * (&1 - c * η) * «retained»"},
			{Name: "bound", Text: "«factor» * &k * log(&Q) * (&1 / real_sqrt(&k) + η)"},
			{Name: "costBound", Text: "λe:real. {i:D | «floor» < «cost»(i) + e}"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			lossBound := ctx.Lemma(Statement{
				Binders: "∀k m Q:num. ∀h c η w r v:real.",
				Hypotheses: []string{
					"0 < m",
					"m ≤ k",
					"2 ≤ Q",
					"&0 ≤ h",
					"&1 ≤ c",
					"&0 < η",
					"c * η ≤ &1 / &8",
					"&0 ≤ w",
					"r ≤ w",
					"(&1 - c * η) * w ≤ v",
				},
				Conclusion: "h * r * &m * log(&Q) - h * (log(&Q) - log(«ratio»)) * v * «retained» ≤ " +
					"h * («factor» * (w * &k * log(&Q)) * (&1 / real_sqrt(&k) + η))",
			},
				func(
					a *Argument,
					k, m, Q *Expr[Nat],
					h, c, η, w, r, v *Expr[Real],
					positive, bounded, alphabet, height, scale, tolerance, narrow, width, output, inputs Fact,
				) {
					delta := a.Have(
						"The relative error is positive",
						"&0 < c * η",
						ByArith(scale, tolerance))
					ratio := a.Have(
						"The ratio of the two parts lies between one and two",
						"&1 ≤ «ratio» ∧ «ratio» ≤ &2",
						ByArith(delta, narrow))
					logs := a.Have(
						"Each letter carries at least the logarithm of two",
						"&0 < log(&2) ∧ log(&2) ≤ log(&Q)",
						ByArith(
							alphabet,
							real_exp_log.LogPos.At(a.TermAs[Real]("&2")),
							real_exp_log.LogLessIff.At(a.TermAs[Real]("&Q"), a.TermAs[Real]("&2"))))
					penalty := a.Have(
						"The logarithmic penalty cannot exceed the value of a letter",
						"&0 ≤ log(«ratio») ∧ log(«ratio») ≤ log(&Q)",
						ByArith(
							ratio,
							alphabet,
							real_exp_log.LogNonneg.At(a.TermAs[Real]("«ratio»")),
							real_exp_log.LogLessIff.At(a.TermAs[Real]("&Q"), a.TermAs[Real]("«ratio»"))))
					tangent := a.Have(
						"The tangent to the logarithm at one bounds it from above",
						"log(«ratio») ≤ «ratio» - &1",
						ByArith(
							ratio,
							penalty,
							real_exp_log.ExpLowerBound.At(a.TermAs[Real]("log(«ratio»)")),
							real_exp_log.ExpLog.At(a.TermAs[Real]("«ratio»"))))
					linear := a.Have(
						"The lower bound on the denominator makes the penalty at most eight times the relative error",
						"log(«ratio») ≤ &8 * (c * η)",
						ByArith(tangent, narrow, delta))
					dimensions := a.Have(
						"The dimension is positive and bounded by k",
						"&1 ≤ &m ∧ &m ≤ &k",
						ByArith(positive, bounded))
					root := a.Have(
						"Removing the square root leaves a nonnegative length",
						"&0 ≤ real_sqrt(&m) ∧ real_sqrt(&m) ≤ &m",
						ByArith(
							dimensions,
							real_sqrt.SqrtNonneg.At(a.TermAs[Real]("&m")),
							real_sqrt.SqrtUpperBound.At(a.TermAs[Real]("&m"), a.TermAs[Real]("&m"))))
					growth := a.Have(
						"The square root increases with dimension",
						"real_sqrt(&m) ≤ real_sqrt(&k)",
						ByArith(
							dimensions,
							real_sqrt.SqrtLowerBound.At(a.TermAs[Real]("real_sqrt(&m)"), a.TermAs[Real]("&k")),
							real_sqrt.SqrtPowTwo.At(a.TermAs[Real]("&m"))))
					fraction := a.Have(
						"Express the square root as a fraction of the full length",
						"real_sqrt(&k) = &k * (&1 / real_sqrt(&k))",
						ByArith(
							dimensions,
							real_sqrt.SqrtPos.At(a.TermAs[Real]("&k")),
							real_sqrt.SqrtPowTwo.At(a.TermAs[Real]("&k"))))
					perLetter := a.Have(
						"Add the lost width and the penalty on the retained width",
						"«loss» ≤ «factor» * η * log(&Q)",
						ByArith(linear, penalty, delta, logs))
					factor := a.Have(
						"The common coefficient covers a full letter",
						"&1 ≤ «factor»",
						ByArith(logs, scale))
					rounding := a.Have(
						"Allow a full letter for each coordinate lost to the square root",
						"real_sqrt(&m) * log(&Q) ≤ «factor» * &k * log(&Q) * (&1 / real_sqrt(&k))",
						Derive(func(b *Argument) {
							count := b.Have(
								"Bound the number of lost coordinates",
								"real_sqrt(&m) ≤ «factor» * (&k * (&1 / real_sqrt(&k)))",
								ByArith(growth, fraction, factor, root, logs))
							b.Show(
								"Multiply by the value of a letter",
								ByArith(count, logs))
						}))
					remaining := a.TermAs[Real]("«retained»")
					allowance := a.TermAs[Real]("«factor» * η * log(&Q)")
					distortion := a.Have(
						"Charge the remaining coordinates for distortion only",
						"«retained» * «loss» ≤ «factor» * &k * log(&Q) * η",
						Derive(func(b *Argument) {
							scaled := b.Have(
								"Apply the per-letter estimate to the retained length",
								"«retained» * «loss» ≤ «retained» * («factor» * η * log(&Q))",
								ByArith(
									perLetter,
									root,
									real_order_ring.LessEqMulLeft.At(remaining, b.TermAs[Real]("«loss»"), allowance)))
							b.Show(
								"There are at most k such coordinates",
								ByArith(
									scaled,
									root,
									dimensions,
									factor,
									logs,
									tolerance,
									real_order_ring.LessEqMulRight.At(remaining, b.TermAs[Real]("&k"), allowance)))
						}))
					capacity := a.Have(
						"Enlarge the output width to the common upper bound",
						"h * r * &m * log(&Q) ≤ h * w * &m * log(&Q)",
						ByArith(
							height,
							output,
							logs,
							real_order_ring.LessEqMulLeft.At(a.TermAs[Real]("h * &m * log(&Q)"), r, w)))
					cost := a.Have(
						"Use the guaranteed input width in the cost lower bound",
						"h * (log(&Q) - log(«ratio»)) * ((&1 - c * η) * w) * «retained» ≤ "+
							"h * (log(&Q) - log(«ratio»)) * v * «retained»",
						Derive(func(b *Argument) {
							rate := b.Have(
								"The coefficient of the input width is nonnegative",
								"&0 ≤ h * (log(&Q) - log(«ratio»)) * «retained»",
								ByArith(
									height,
									penalty,
									root,
									real_order_ring.LessEqMulLeft.At(h, b.TermAs[Real]("&0"), b.TermAs[Real]("log(&Q) - log(«ratio»)")),
									real_order_ring.LessEqMulLeft.At(
										b.TermAs[Real]("h * (log(&Q) - log(«ratio»))"), b.TermAs[Real]("&0"), remaining)))
							b.Show(
								"Decrease the input width",
								ByArith(
									rate,
									inputs,
									real_order_ring.LessEqMulLeft.At(
										b.TermAs[Real]("h * (log(&Q) - log(«ratio»)) * «retained»"),
										b.TermAs[Real]("(&1 - c * η) * w"),
										v)))
						}))
					combined := a.Have(
						"Separate the loss per unit height and width into the two contributions",
						"«gap» ≤ «bound»",
						ByArith(rounding, distortion))
					a.Show(
						"Restore the height and width and compare with the actual sectors",
						ByArith(
							capacity,
							cost,
							combined,
							height,
							width,
							real_order_ring.LessEqMulLeft.At(
								a.TermAs[Real]("h * w"), a.TermAs[Real]("«gap»"), a.TermAs[Real]("«bound»"))))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					C *Arrow[D, ConeContext[A]],
					Z *Arrow2[Nat, D, GroupOps[Nat]],
					S *Arrow[Nat, Prod[Real, Real]],
					l *Expr[Fun3[Nat, D, Fun[Nat, Nat], Nat]],
					t *Arrow[Nat, term_circuit.GateTerm[D]],
					F *Expr[FieldOps[Nat]],
					N, k *Expr[Nat],
					Y *Expr[GroupOps[Nat]],
					ψ *Arrow2[Nat, Nat, Nat],
					I1, I2, J *Expr[Prod[Real, Real]],
					h, c, η, w *Expr[Real],
					system, fieldOn, finiteF, coding, positive, bounded Fact,
					height, scale, tolerance, narrow, width, sector, output, inputs, lower Fact,
				) {
					code := readVectorCoding(a, coding)
					dimension := a.TermAs[Nat]("2 * N")
					size := a.Have(
						"Each output coordinate can be chosen independently",
						"finite(Y.carrier) ∧ card(Y.carrier) = card(F.carrier) ^ (2 * N)",
						By(
							finiteF,
							code.values,
							code.onto,
							code.unique,
							finite_field.CodedGroupSize.At(F, dimension, Y, ψ)))
					alphabet := a.Have(
						"The finite field is a subfield of itself and has at least two elements",
						"2 ≤ card(F.carrier)",
						By(
							finiteF,
							field.CarrierSubfield.Read(fieldOn),
							finite_field.FiniteSubfieldAtLeastTwo.Read(fieldOn).At(a.TermAs[Set[Nat]]("F.carrier"))))
					q := a.TermAs[Nat]("card(F.carrier)")
					length := a.Have(
						"Taking logarithms converts the vector count into a sum over coordinates",
						"log(&card(Y.carrier)) = &2 * &N * log(&card(F.carrier))",
						ByArith(
							size,
							alphabet,
							real_pow.OfNumPow.At(q, dimension),
							real_exp_log.LogPow.At(a.TermAs[Real]("&card(F.carrier)"), dimension)))
					loss := a.Have(
						"The budget covers the difference between full capacity and the cost floor",
						"«capacity» - «floor» ≤ «budget»",
						ByArith(
							positive,
							bounded,
							alphabet,
							height,
							scale,
							tolerance,
							narrow,
							width,
							output,
							inputs,
							At(lossBound, k, dimension, q, h, c, η, w, a.TermAs[Real]("«width»"), a.TermAs[Real]("«common»"))))
					price := a.Have(
						"On the functional indices the deficit is exactly the shortfall from vector capacity",
						"∀i:D. tensor_functional(K(i), ν(i), p(i)) ⇒ «deficit»(i) = «capacity» - «cost»(i)",
						Derive(func(b *Argument) {
							i := b.FixAs[D]("i")
							functional := b.Assume()
							capacity := b.Have(
								"Read the output tap at depth zero",
								"probe_capacity(K(i), p(i), probe_tap(K(i), Y, J, depth_site(h)), depth_site(&0)) = "+
									"(h - &0) * «width» * log(&card(Y.carrier))",
								By(
									functional,
									code.group,
									size,
									sector,
									probe_lattice.ProbeDepthCapacity.At(
										K.Apply(i),
										b.TermAs[Fun[A, Real]]("ν(i)"),
										b.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)"),
										Y,
										J,
										b.TermAs[Real]("&0"),
										h)))
							b.Show(
								"The single capacity in the sum accounts for all output coordinates",
								Simp(Fwd(term_circuit.TermListDeficitDef), Fwd(capacity)),
								ByArith(
									length,
									real_sum.ConstBelow.At(
										b.TermAs[Nat]("1"), b.TermAs[Real]("(h - &0) * «width» * log(&card(Y.carrier))"))))
						}))
					data := a.Unfolded(system, probe_limit.ProbeLimitSystemDef)
					a.Do(Simp(Fwd(probe_limit.UltraBelowDef)))
					e := a.FixAs[Real]("e")
					errorPositive := a.Assume()
					large := a.Have(
						"The cost reaches the floor within this tolerance on a large set",
						"«costBound»(e) ∈ U",
						By(errorPositive, a.Simplified(lower, Fwd(probe_limit.UltraBelowDef)).At(e)))
					cancel := a.Have(
						"The same tolerance absorbs the error in the deficit",
						"∀i:D. tensor_functional(K(i), ν(i), p(i)) ∧ «floor» < «cost»(i) + e ⇒ «deficit»(i) < «budget» + e",
						Derive(func(b *Argument) {
							i := b.FixAs[D]("i")
							both := b.Assume()
							b.Show(
								"Subtract the cost from the capacity",
								ByArith(both, price.At(i), loss))
						}))
					a.Show(
						"The deficit estimate holds wherever the price is a functional and the cost reaches the floor",
						By(
							data,
							large,
							cancel,
							ultrafilter.UltraLargeOfTwo.At(
								U,
								a.TermAs[Set[D]]("{i:D | tensor_functional(K(i), ν(i), p(i))}"),
								a.TermAs[Set[D]]("«costBound»(e)"),
								a.TermAs[Set[D]]("{i:D | «deficit»(i) < «budget» + e}"))))
				})
		}),
})}
