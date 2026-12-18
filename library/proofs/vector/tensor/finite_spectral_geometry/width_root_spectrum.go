package finite_spectral_geometry

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_rpow"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/sets/set_order"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/asymptotic_spectrum"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/site_tensor"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum_geometry"
	"github.com/euc-ai/xugo/library/registry"
)

// WidthRootSpectrum — over a field, the w-th root of a spectral point F on J is a spectral point on
// a nonempty part S of J whose binary width w in F is positive: real powers keep the unit, the
// restriction order and products, and the local direct-sum law makes the w-th root of the spectral
// value of a direct sum the sum of the summands' w-th roots, a zero summand contributing zero.
var WidthRootSpectrum = widthRootSpectrumThm{family.Add(registry.ProofEntry{
	Name: "WidthRootSpectrum",
	Key:  "prop_16b1df5d361adccd",
	Build: family.Sections(Statement{
		Binders: "∀R:comm_ring_on(A). ∀J S:set(B). ∀F:(site_tensor(A, B) → real). ∀w:real.",
		Hypotheses: []string{
			"∃D:field_on(A). R = field_ring(D)",
			"finite(J)",
			"S ⊆ J",
			"S ≠ ∅",
			"asymptotic_spectrum(R, J, F)",
			"&0 < w",
			"w = log(F(site_diagonal(R, S, number_labels(2)))) / log(&2)",
		},
		Conclusion: "asymptotic_spectrum(R, S, λT:site_tensor(A, B). real_rpow(F(T), &1 / w))",
		Abbrev: Abbrev{
			{Name: "exponential sum", Text: "exp(log(u) / w) + exp(log(v) / w)"},
			{Name: "sum on S", Text: "λT U:site_tensor(A, B). site_direct_sum(R, S, T, U)"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		powerOfSoftSum := ctx.Lemma(Statement{
			Binders: "∀u v s w:real.",
			Hypotheses: []string{
				"&0 < u",
				"&0 < v",
				"&0 < s",
				"&0 < w",
				"log(s) = w * log(«exponential sum»)",
			},
			Conclusion: "real_rpow(s, &1 / w) = real_rpow(u, &1 / w) + real_rpow(v, &1 / w)",
		}, func(
			a *Argument,
			u, v, s, w *Expr[Real],
			positiveU, positiveV, positiveSum, positiveWidth, softSum Fact,
		) {
			exponent := a.TermAs[Real]("&1 / w")
			logU := a.TermAs[Real]("log(u) / w")
			logV := a.TermAs[Real]("log(v) / w")
			expSum := a.TermAs[Real]("«exponential sum»")
			scaledLogs := a.Have(
				"dividing the three logarithms by the width gives the exponents of the w-th roots",
				"&1 / w * log(s) = log(«exponential sum») ∧ "+
					"&1 / w * log(u) = log(u) / w ∧ "+
					"&1 / w * log(v) = log(v) / w",
				ByArith(positiveWidth, softSum))
			expSumPositive := a.Have(
				"both exponential summands are positive",
				"&0 < «exponential sum»",
				ByArith(real_exp_log.ExpPositive.At(logU), real_exp_log.ExpPositive.At(logV)))
			a.Show(
				"exponentiating yields the sum of the two w-th roots",
				ByArith(
					scaledLogs,
					expSumPositive,
					positiveWidth,
					positiveU,
					positiveV,
					positiveSum,
					real_rpow.RpowExp.At(u, exponent),
					real_rpow.RpowExp.At(v, exponent),
					real_rpow.RpowExp.At(s, exponent),
					real_exp_log.ExpLog.At(expSum)))
		})

		zeroSummand := ctx.Lemma(Statement{
			Binders: "∀R:comm_ring_on(A). " +
				"∀J S:set(B). " +
				"∀F:(site_tensor(A, B) → real). " +
				"∀T U:site_tensor(A, B).",
			Hypotheses: []string{
				"finite(J)",
				"S ⊆ J",
				"S ≠ ∅",
				"asymptotic_spectrum(R, J, F)",
				"site_tensor_on(R, S, T)",
				"site_tensor_on(R, S, U)",
				"¬site_nonzero(R, U)",
			},
			Conclusion: "F(U) = &0 ∧ F(«sum on S»(T, U)) = F(T) ∧ F(«sum on S»(U, T)) = F(T)",
		}, func(
			a *Argument, R comm_ring.CommRingFact[on.R], J, S *Expr[Set[B]],
			F *Arrow[SiteTensor[A, B], Real], T, U *Expr[SiteTensor[A, B]],
			finiteJ, subset, nonempty, spectral, onT, onU, vanishes Fact,
		) {
			ring := a.TermAs[RingOps[A]]("R")
			emptyLabels := a.TermAs[Set[Fun[Nat, Nat]]]("∅")
			empty, emptyDef := a.LetAs[SiteTensor[A, B]]("Z", "site_diagonal(R, S, ∅)")
			sum := a.TermAs[SiteTensor[A, B]]("«sum on S»(T, U)")
			sumWithEmpty := a.TermAs[SiteTensor[A, B]]("«sum on S»(T, Z)")
			swapped := a.TermAs[SiteTensor[A, B]]("«sum on S»(U, T)")
			zeroU := a.Have(
				"every coefficient of the zero summand vanishes",
				"∀y:(B → num → num). U.coeff(y) = R.zero",
				By(Normalized, vanishes, site_tensor.SiteNonzeroDef.At(ring, U)))
			zeroEmpty := a.Have(
				"the empty diagonal also has vanishing coefficients",
				"∀y:(B → num → num). Z.coeff(y) = R.zero",
				emptyDef.Rw(),
				Simp(Fwd(site_tensor.SiteDiagonalDef), Fwd(site_tensor.SiteCoeffDef), Fwd(set_basic.NotInEmpty)),
				Arith(),
				TrivialNormalized())
			onEmpty := a.Have(
				"the empty diagonal is a tensor on S",
				"site_tensor_on(R, S, Z)",
				By(
					Normalized,
					R,
					emptyDef,
					onT,
					site_tensor.OnFinite.At(ring, S, T),
					set_order.SubsetRefl.At(S),
					finite_set.FiniteRules.Inst[Fun[Nat, Nat]](),
					site_tensor.DiagonalOn.At(ring, S, S, emptyLabels)))
			replaceZero := a.Have(
				"the zero summand restricts to the empty diagonal",
				"site_restriction(R, S, U, Z)",
				By(R, zeroU, zeroEmpty, onU, onEmpty, site_tensor.ZeroRestriction.At(ring, S, U, empty)))
			replaceInSum := a.Have(
				"the replacement lifts to the tagged sum",
				"site_restriction(R, S, «sum on S»(T, U), «sum on S»(T, Z))",
				By(
					R,
					nonempty,
					onT,
					replaceZero,
					site_tensor.RestrictionRefl.At(ring, S, T),
					tensor_spectrum_geometry.DirectSumPreservesBothRestrictions.At(ring, S, T, T, U, empty)))
			sumRestricts := a.Have(
				"the empty diagonal leaves just the first summand",
				"site_restriction(R, S, «sum on S»(T, U), T)",
				By(
					R,
					emptyDef,
					onT,
					replaceInSum,
					tensor_spectrum_geometry.DirectSumWithEmptyDiagonal.At(ring, S, T),
					site_tensor.RestrictionTrans.At(ring, S, sum, sumWithEmpty, T)))
			leftRestricts := a.Have(
				"the first summand embeds in its tagged sum",
				"site_restriction(R, S, T, «sum on S»(T, U))",
				By(R, nonempty, onT, onU, tensor_spectrum_geometry.LeftSummandRestricts.At(ring, S, T, U)))
			swapRestricts := a.Have(
				"the two tag orders restrict to each other",
				"site_restriction(R, S, «sum on S»(U, T), «sum on S»(T, U)) ∧ "+
					"site_restriction(R, S, «sum on S»(T, U), «sum on S»(U, T))",
				By(
					R,
					nonempty,
					onT,
					onU,
					tensor_spectrum_geometry.DirectSumCommutativeUpToRestriction.At(ring, S, T, U)))
			monotone := asymptotic_spectrum.SpectralMonotone.Read(spectral)
			sumValue := a.Have(
				"mutual restriction equates the spectral values of the sum and the first summand",
				"F(«sum on S»(T, U)) = F(T)",
				ByArith(
					finiteJ,
					subset,
					sumRestricts,
					leftRestricts,
					site_tensor.RestrictionMono.At(ring, S, J, sum, T),
					monotone.At(sum, T),
					site_tensor.RestrictionMono.At(ring, S, J, T, sum),
					monotone.At(T, sum)))
			a.Show(
				"a zero summand vanishes in either order",
				SplitConjAll(
					Case(
						"the zero summand has spectral value zero on the ambient sites",
						By(
							R,
							zeroU,
							onU,
							finiteJ,
							subset,
							spectral,
							site_tensor.OnMono.At(ring, S, J, U),
							asymptotic_spectrum.SpectralZero.At(ring, J, F, U))),
					Case(
						"the spectral value of the first summand is retained",
						By(sumValue)),
					Case(
						"swapping the tags preserves that spectral value",
						ByArith(
							finiteJ,
							subset,
							sumValue,
							swapRestricts,
							site_tensor.RestrictionMono.At(ring, S, J, sum, swapped),
							monotone.At(sum, swapped),
							site_tensor.RestrictionMono.At(ring, S, J, swapped, sum),
							monotone.At(swapped, sum)))))
		})

		return ctx.Theorem(headline, func(
			a *Argument, R comm_ring.CommRingFact[on.R], J, S *Expr[Set[B]],
			F *Arrow[SiteTensor[A, B], Real], w *Expr[Real],
			fieldExists, finiteJ, subset, nonempty, spectral, positiveWidth, binaryWidth Fact,
		) {
			ring := a.TermAs[RingOps[A]]("R")
			exponent := a.TermAs[Real]("&1 / w")
			positiveExponent := a.Have(
				"the reciprocal of positive width is positive",
				"&0 < &1 / w",
				ByArith(positiveWidth, real_order_field.DivPos.At(a.TermAs[Real]("&1"), w)))
			monotone := asymptotic_spectrum.SpectralMonotone.Read(spectral)
			nonnegative := asymptotic_spectrum.SpectralNonneg.Read(spectral)
			a.Show(
				"the reciprocal-width power satisfies the five spectral point laws on S",
				Simp(Fwd(asymptotic_spectrum.AsymptoticSpectrumDef)),
				SplitConjAll(
					Case(
						"real powers are nonnegative",
						By(Where(real_rpow.RpowNonneg, "a", exponent))),
					Case(
						"the unit retains value one",
						By(
							Normalized,
							asymptotic_spectrum.SpectralUnit.At(ring, J, F),
							spectral,
							real_rpow.RpowOneBase.At(exponent))),
					Case(
						"positive powers preserve the restriction order",
						Derive(func(b *Argument) {
							T := b.FixAs[SiteTensor[A, B]]("T")
							U := b.FixAs[SiteTensor[A, B]]("U")
							restriction := b.Assume()
							ambient := b.Have(
								"a restriction on S is also a restriction on J",
								"site_restriction(R, J, T, U)",
								By(finiteJ, subset, restriction, site_tensor.RestrictionMono.At(ring, S, J, T, U)))
							onT := b.Have(
								"the restricted tensor is an ambient tensor",
								"site_tensor_on(R, J, T)",
								By(
									R,
									finiteJ,
									subset,
									restriction,
									site_tensor.RestrictionOn.At(ring, S, T, U),
									site_tensor.OnMono.At(ring, S, J, T)))
							b.Show(
								"the smaller spectral value is nonnegative and remains smaller after taking powers",
								By(
									positiveExponent,
									onT,
									ambient,
									nonnegative.At(T),
									monotone.At(T, U),
									real_rpow.RpowLessEqBase.At(F.Apply(T), F.Apply(U), exponent)))
						})),
					Case(
						"powers of nonnegative values preserve products",
						Derive(func(b *Argument) {
							T := b.FixAs[SiteTensor[A, B]]("T")
							U := b.FixAs[SiteTensor[A, B]]("U")
							onSummands := b.Assume()
							ambient := b.Have(
								"both tensors lie on the ambient set of sites",
								"site_tensor_on(R, J, T) ∧ site_tensor_on(R, J, U)",
								By(
									finiteJ,
									subset,
									onSummands,
									site_tensor.OnMono.At(ring, S, J, T),
									site_tensor.OnMono.At(ring, S, J, U)))
							b.Show(
								"the w-th root of the spectral value of a product is the product of the w-th roots",
								By(
									positiveExponent,
									ambient,
									nonnegative.At(T),
									nonnegative.At(U),
									asymptotic_spectrum.SpectralProduct.Read(spectral).At(T, U),
									real_rpow.RpowMulBase.At(F.Apply(T), F.Apply(U), exponent)))
						})),
					Case(
						"the w-th root adds across the tagged sum",
						Derive(func(b *Argument) {
							T := b.FixAs[SiteTensor[A, B]]("T")
							U := b.FixAs[SiteTensor[A, B]]("U")
							onSummands := b.Assume()
							sum := b.TermAs[SiteTensor[A, B]]("«sum on S»(T, U)")
							zeroRoot := real_rpow.RpowZeroBase.At(exponent)
							zeroSummandAt := ctx.AtTypeVars(zeroSummand, TypeBinder.BindA[A](), TypeBinder.BindB[B]())
							b.Cases(b.TermAs[Bool]("site_nonzero(R, T)"))
							b.When(
								"the first summand is nonzero",
								func(c *Argument, nonzeroT Fact) {
									c.Cases(c.TermAs[Bool]("site_nonzero(R, U)"))
									c.When(
										"both summands are nonzero",
										func(d *Argument, nonzeroU Fact) {
											nonemptyJ := d.Have(
												"J contains the nonempty set S",
												"J ≠ ∅",
												BySets(subset, nonempty))
											nonzeroSum := d.Have(
												"the first summand restricts from the sum, so the sum is nonzero",
												"site_nonzero(R, «sum on S»(T, U))",
												By(
													R,
													nonempty,
													onSummands,
													nonzeroT,
													tensor_spectrum_geometry.LeftSummandRestricts.At(ring, S, T, U),
													site_tensor.RestrictionNonzero.At(ring, S, T, sum)))
											ambient := d.Have(
												"the summands and their sum are tensors on the ambient sites",
												"site_tensor_on(R, J, T) ∧ site_tensor_on(R, J, U) ∧ site_tensor_on(R, J, «sum on S»(T, U))",
												By(
													R,
													finiteJ,
													subset,
													onSummands,
													site_tensor.DirectSumOn.At(ring, S, T, U),
													site_tensor.OnMono.At(ring, S, J, T),
													site_tensor.OnMono.At(ring, S, J, U),
													site_tensor.OnMono.At(ring, S, J, sum)))
											positiveValues := d.Have(
												"nonzero tensors have strictly positive values",
												"&0 < F(T) ∧ &0 < F(U) ∧ &0 < F(«sum on S»(T, U))",
												ByArith(
													fieldExists,
													nonemptyJ,
													spectral,
													ambient,
													nonzeroT,
													nonzeroU,
													nonzeroSum,
													SpectralNonzeroAtLeastOne.At(ring, J, F, T),
													SpectralNonzeroAtLeastOne.At(ring, J, F, U),
													SpectralNonzeroAtLeastOne.At(ring, J, F, sum)))
											d.Show(
												"the positive-width sum law becomes ordinary addition",
												By(
													fieldExists,
													finiteJ,
													subset,
													nonempty,
													spectral,
													binaryWidth,
													positiveWidth,
													onSummands,
													nonzeroT,
													nonzeroU,
													positiveValues,
													SoftDirectSum.At(ring, J, F, S, T, U, w),
													At(powerOfSoftSum, F.Apply(T), F.Apply(U), F.Apply(sum), w)))
										})
									c.Otherwise(
										"the second summand vanishes",
										func(d *Argument, zeroU Fact) {
											d.Show(
												"the reciprocal-width power leaves the zero summand at zero",
												ByArith(
													R,
													finiteJ,
													subset,
													nonempty,
													spectral,
													onSummands,
													zeroU,
													positiveExponent,
													At(zeroSummandAt, ring, J, S, F, T, U),
													zeroRoot))
										})
								})
							b.Otherwise(
								"the first summand vanishes",
								func(c *Argument, zeroT Fact) {
									c.Show(
										"the reciprocal-width power leaves just the second summand's w-th root",
										ByArith(
											R,
											finiteJ,
											subset,
											nonempty,
											spectral,
											onSummands,
											zeroT,
											positiveExponent,
											At(zeroSummandAt, ring, J, S, F, U, T),
											zeroRoot))
								})
						}))))
		})
	}),
})}
