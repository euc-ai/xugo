package product_coordinates

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/extended_nonneg_real"
	"github.com/euc-ai/xugo/library/proofs/real/lebesgue_measure"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_field"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sgn_abs"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/registry"
)

// LebesgueAffinePreimage — an affine map x ↦ qx + p of the line with q ≠ 0
// scales Lebesgue outer measure by |q|: |q| times the outer measure of the
// preimage of any set E is the outer measure of E. A cover of E by open
// intervals pulls back, dilated by 1/q and shifted, to a cover of the
// preimage with total length divided by |q|, and conversely; the infima agree.
var LebesgueAffinePreimage = lebesgueAffinePreimageThm{family.Add(registry.ProofEntry{
	Name: "LebesgueAffinePreimage",
	Key:  "prop_22df4e783e2177c8",
	Build: family.Sections(Statement{
		Binders:    "∀q p:real. ∀E:set(real).",
		Hypotheses: []string{"q ≠ &0"},
		Conclusion: "extended_of_real(|q|) * " +
			"lebesgue_outer_measure(preimage_on(𝕌, λx:real. q * x + p, E)) = " +
			"lebesgue_outer_measure(E)",
		Abbrev: Abbrev{
			{Name: "scaledLower", Text: "λq a b:real. COND(&0 < q, q * a, q * b)"},
			{Name: "scaledUpper", Text: "λq a b:real. COND(&0 < q, q * b, q * a)"},
			{Name: "clippedUpper", Text: "λl u:(num → real). λk:num. COND(l(k) ≤ u(k), u(k), l(k))"},
			{Name: "coverLower", Text: "λq:real. λl u:(num → real). λk:num. " +
				"    «scaledLower»(q, l(k), «clippedUpper»(l, u, k))"},
			{Name: "coverUpper", Text: "λq:real. λl u:(num → real). λk:num. " +
				"    «scaledUpper»(q, l(k), «clippedUpper»(l, u, k))"},
			{Name: "lineImage", Text: "λq:real. λE:set(real). image(λx:real. q * x, E)"},
			{Name: "linePull", Text: "λq:real. λE:set(real). preimage_on(𝕌, λx:real. q * x, E)"},
			{Name: "lineShift", Text: "λp:real. λE:set(real). image(λx:real. x + p, E)"},
			{Name: "shiftBound", Text: "λp:real. λa:(num → real). λk:num. a(k) + p"},
			{Name: "coverTotals", Text: "λE:set(real). " +
				"    {m:extended_nonneg_real | " +
				"        ∃a b:(num → real). " +
				"            (∀x:real. x ∈ E ⇒ ∃k:num. a(k) < x ∧ x < b(k)) ∧ " +
				"            m = extended_series(λk:num. extended_of_real(b(k) - a(k)))}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		type endpoints = Fun[Nat, Real]
		boundsAfterDilation := ctx.Lemma(Statement{
			Binders:    "∀q l u:real.",
			Hypotheses: []string{"q ≠ &0"},
			Conclusion: "(∀x:real. " +
				"    l < x ∧ x < u ⇒ «scaledLower»(q,l,u) < q*x ∧ q*x < «scaledUpper»(q,l,u)) ∧ " +
				"«scaledUpper»(q,l,u) - «scaledLower»(q,l,u) = |q|*(u-l)",
		}, func(a *Argument, q, l, u *Expr[Real], nonzero Fact) {
			a.Cases(a.Term("&0 < q"))
			a.When(
				"a positive factor preserves the order",
				func(b *Argument, positive Fact) {
					absolute := b.Have(
						"the positive factor is its absolute value",
						"|q| = q",
						ByArith(positive, real_sgn_abs.AbsFixedIffNonneg.At(q)))
					b.Show(
						"the dilated interval contains each dilated point and gains the factor q",
						SplitConj(
							Case(
								"the endpoint inequalities retain their orientation",
								Derive(func(c *Argument) {
									x := c.FixAs[Real]("x")
									between := c.Assume()
									c.Show(
										"multiply each endpoint inequality by q",
										ByArith(
											positive,
											between,
											real_order_ring.LessThanMulLeft.At(q, l, x),
											real_order_ring.LessThanMulLeft.At(q, x, u)))
								})),
							Case(
								"the factor distributes over the endpoint difference",
								absolute.Rw(),
								ByArith(positive))))
				})
			a.Otherwise(
				"a negative factor reverses the order",
				func(b *Argument, notPositive Fact) {
					minus := b.TermAs[Real]("-q")
					positiveMinus := b.Have(
						"the opposite of the factor is positive",
						"&0 < -q",
						ByArith(nonzero, notPositive))
					absolute := b.Have(
						"the absolute value is the opposite of the factor",
						"|q| = -q",
						ByArith(notPositive, real_sgn_abs.AbsNegatedIffNonpos.At(q)))
					b.Show(
						"reverse the endpoints and measure their positive distance",
						SplitConj(
							Case(
								"multiplication by -q preserves both inequalities before negating",
								Derive(func(c *Argument) {
									x := c.FixAs[Real]("x")
									between := c.Assume()
									c.Show(
										"negation reverses the two inequalities",
										ByArith(
											notPositive,
											positiveMinus,
											between,
											real_order_ring.LessThanMulLeft.At(minus, l, x),
											real_order_ring.LessThanMulLeft.At(minus, x, u)))
								})),
							Case(
								"the reversed difference gains the factor -q",
								absolute.Rw(),
								ByArith(notPositive))))
				})
		})

		dilatedCover := ctx.Lemma(Statement{
			Binders: "∀q:real. ∀l u:(num → real). ∀E:set(real).",
			Hypotheses: []string{
				"q ≠ &0",
				"∀x:real. x∈E ⇒ ∃k:num. l(k)<x ∧ x<u(k)",
			},
			Conclusion: "(∀y:real. " +
				"    y∈«lineImage»(q,E) ⇒ ∃k:num. «coverLower»(q,l,u,k)<y ∧ y<«coverUpper»(q,l,u,k)) ∧ " +
				"extended_series(λk:num. extended_of_real(«coverUpper»(q,l,u,k)-«coverLower»(q,l,u,k))) = " +
				"extended_of_real(|q|)*extended_series(λk:num. extended_of_real(u(k)-l(k)))",
		}, func(
			a *Argument,
			q *Expr[Real],
			l, u *Expr[endpoints],
			E *Expr[Set[Real]],
			nonzero, covers Fact,
		) {
			factor := a.TermAs[Real]("|q|")
			lengths := a.TermAs[Fun[Nat, ExtendedNonnegReal]]("λk:num. extended_of_real(u(k)-l(k))")
			a.Show(
				"dilating an interval cover scales its total length",
				SplitConj(
					Case(
						"the dilated intervals cover the image",
						Derive(func(b *Argument) {
							b.FixAs[Real]("y")
							inImage := b.Assume()
							x, source := b.ObtainAs[Real](
								"choose a point mapping to y",
								"∃x:real. x∈E ∧ y=q*x",
								Named("x"),
								BySets(inImage))
							k, inside := b.ObtainAs[Nat](
								"choose an interval covering the source point",
								"∃k:num. l(k)<x ∧ x<u(k)",
								Named("k"),
								By(source, covers.At(x)))
							lower := b.TermAs[Real]("l(k)")
							upper := b.TermAs[Real]("«clippedUpper»(l,u,k)")
							insideClipped := b.Have(
								"clipping a reversed interval does not remove points",
								"l(k)<x ∧ x<«clippedUpper»(l,u,k)",
								ByArith(inside))
							interval := b.Conjuncts(
								GroupPremises(nonzero, At(boundsAfterDilation, q, lower, upper)),
								"points map into the dilated interval",
								"the length scales")
							b.Take(k)
							b.Show(
								"the chosen dilated interval contains y",
								By(source, insideClipped, interval[0].At(x)))
						})),
					Case(
						"sum the scaled lengths",
						Derive(func(b *Argument) {
							pointwise := b.Have(
								"the length at every index scales by the same factor",
								"(λk:num. extended_of_real(«coverUpper»(q,l,u,k)-«coverLower»(q,l,u,k))) = "+
									"λk:num. extended_of_real(|q|)*extended_of_real(u(k)-l(k))",
								Funext(),
								Derive(func(c *Argument) {
									c.FixAs[Nat]("k")
									lower := c.TermAs[Real]("l(k)")
									upper := c.TermAs[Real]("«clippedUpper»(l,u,k)")
									length := c.Have(
										"the new ordinary length uses the clipped interval",
										"«coverUpper»(q,l,u,k) - «coverLower»(q,l,u,k) = |q|*(«clippedUpper»(l,u,k)-l(k))",
										By(nonzero, At(boundsAfterDilation, q, lower, upper)))
									c.Cases(c.Term("l(k) ≤ u(k)"))
									c.When(
										"ordered endpoints are unchanged",
										func(d *Argument, ordered Fact) {
											unchanged := d.Have(
												"the clipped endpoint is the old upper endpoint",
												"«clippedUpper»(l,u,k) = u(k)",
												ByArith(ordered))
											d.Show(
												"the old real length multiplies by the scale",
												length.Rw(),
												unchanged.Rw(),
												By(
													real_sgn_abs.AbsNonneg.At(q),
													extended_nonneg_real.OfRealMul.At(factor, d.TermAs[Real]("u(k)-l(k)"))))
										})
									c.Otherwise(
										"reversed endpoints contribute zero",
										func(d *Argument, reversed Fact) {
											clipped := d.Have(
												"the clipped length is zero",
												"|q|*(«clippedUpper»(l,u,k)-l(k)) = &0",
												ByArith(reversed))
											old := d.Have(
												"the original endpoint difference is nonpositive",
												"u(k)-l(k) ≤ &0",
												ByArith(reversed))
											d.Show(
												"both extended lengths vanish",
												By(
													length,
													clipped,
													old,
													extended_nonneg_real.OfRealNeg.At(d.TermAs[Real]("u(k)-l(k)")),
													extended_nonneg_real.MulZero.At(d.TermAs[ExtendedNonnegReal]("extended_of_real(|q|)"))))
										})
								}))
							b.Show(
								"factor the scale out of the series",
								pointwise.Rw(),
								By(real_sgn_abs.AbsNonneg.At(q), extended_nonneg_real.SeriesScale.At(factor, lengths)))
						}))))
		})

		cancelScale := ctx.Lemma(Statement{
			Binders:    "∀r s x:extended_nonneg_real.",
			Hypotheses: []string{"r*s = extended_of_real(&1)"},
			Conclusion: "r*(s*x) = x",
		}, func(a *Argument, r, s, x *Expr[ExtendedNonnegReal], reciprocal Fact) {
			one := a.TermAs[ExtendedNonnegReal]("extended_of_real(&1)")
			a.Show(
				"the reciprocal scales cancel",
				By(
					Normalized,
					reciprocal,
					extended_nonneg_real.MulAssoc.At(r, s, x),
					extended_nonneg_real.MulComm.At(one, x),
					extended_nonneg_real.MulOne.At(x)))
		})

		dilationUpper := ctx.Lemma(Statement{
			Binders:    "∀q:real. ∀E:set(real).",
			Hypotheses: []string{"q ≠ &0"},
			Conclusion: "lebesgue_outer_measure(«lineImage»(q,E)) ≤ " +
				"extended_of_real(|q|)*lebesgue_outer_measure(E)",
		}, func(a *Argument, q *Expr[Real], E *Expr[Set[Real]], nonzero Fact) {
			image := a.TermAs[Set[Real]]("«lineImage»(q,E)")
			imageMass := a.TermAs[ExtendedNonnegReal]("lebesgue_outer_measure(«lineImage»(q,E))")
			mass := a.TermAs[ExtendedNonnegReal]("lebesgue_outer_measure(E)")
			scale := a.TermAs[ExtendedNonnegReal]("extended_of_real(|q|)")
			inverse := a.TermAs[ExtendedNonnegReal]("extended_of_real(real_inv(|q|))")
			absolute := a.TermAs[Real]("|q|")
			reciprocal := a.TermAs[Real]("real_inv(|q|)")
			positive := a.Have(
				"nonzero dilations have positive absolute factor",
				"&0 < |q|",
				By(nonzero, real_sgn_abs.AbsPosIffNonzero.At(q)))
			inversePositive := a.Have(
				"the reciprocal factor is positive",
				"&0 < real_inv(|q|)",
				By(positive, real_order_field.InvPos.At(absolute)))
			realCancellation := a.Have(
				"the real factors multiply to one",
				"real_inv(|q|)*|q| = &1",
				ByArith(positive, real_construction.MulLeftInverse.At(absolute)))
			cancellation := a.Have(
				"the extended factors multiply to one",
				"extended_of_real(real_inv(|q|))*extended_of_real(|q|) = extended_of_real(&1)",
				ByArith(inversePositive, realCancellation, extended_nonneg_real.OfRealMul.At(reciprocal, absolute)))
			lowerBound := a.Have(
				"inverse-weighted image mass bounds every cover length below",
				Statement{
					Binders: "∀m:extended_nonneg_real.",
					Hypotheses: []string{
						"m ∈ «coverTotals»(E)",
					},
					Conclusion: "extended_of_real(real_inv(|q|)) * lebesgue_outer_measure(«lineImage»(q, E)) ≤ m",
				},
				Derive(func(b *Argument) {
					total := b.FixAs[ExtendedNonnegReal]("m")
					coverLength := b.Assume()
					l, u, cover := b.Obtain2As[endpoints, endpoints](
						"choose the endpoints of this interval cover",
						"∃l u:(num → real). "+
							"    (∀x:real. x∈E ⇒ ∃k:num. l(k)<x ∧ x<u(k)) ∧ "+
							"    m=extended_series(λk:num. extended_of_real(u(k)-l(k)))",
						Named("l", "u"),
						BySets(coverLength))
					parts := b.Conjuncts(
						cover,
						"every point is covered",
						"the sum of the lengths is m")
					mapped := b.Conjuncts(
						GroupPremises(nonzero, parts[0], At(dilatedCover, q, l, u, E)),
						"the dilated intervals cover the image",
						"their lengths scale by the absolute factor")
					lower := b.TermAs[endpoints]("«coverLower»(q,l,u)")
					upper := b.TermAs[endpoints]("«coverUpper»(q,l,u)")
					scaledBound := b.Have(
						"the image mass bounds the dilated cover below",
						"lebesgue_outer_measure(«lineImage»(q,E)) ≤ extended_of_real(|q|)*m",
						By(parts[1], mapped[0], mapped[1], lebesgue_measure.OuterMeasureCoverBound.At(image, lower, upper)))
					b.Show(
						"divide the upper bound by the absolute factor",
						By(
							scaledBound,
							cancellation,
							extended_nonneg_real.MulLeMono.At(
								imageMass, b.TermAs[ExtendedNonnegReal]("extended_of_real(|q|)*m"), inverse),
							At(cancelScale, inverse, scale, total)))
				}))
			weightedMass := a.TermAs[ExtendedNonnegReal](
				"extended_of_real(real_inv(|q|))*lebesgue_outer_measure(«lineImage»(q,E))")
			bound := a.Have(
				"take the infimum of the cover lengths",
				"extended_of_real(real_inv(|q|))*lebesgue_outer_measure(«lineImage»(q,E)) ≤ "+
					"lebesgue_outer_measure(E)",
				By(
					lowerBound,
					lebesgue_measure.LebesgueOuterMeasureDef.At(E),
					extended_nonneg_real.InfGreatest.At(
						a.TermAs[Set[ExtendedNonnegReal]]("«coverTotals»(E)"), weightedMass)))
			reverseCancellation := a.Have(
				"the factor and reciprocal also cancel in the reverse order",
				"extended_of_real(|q|)*extended_of_real(real_inv(|q|)) = extended_of_real(&1)",
				By(cancellation, extended_nonneg_real.MulComm.At(scale, inverse)))
			a.Show(
				"multiply the infimum bound by the absolute factor",
				By(
					bound,
					reverseCancellation,
					extended_nonneg_real.MulLeMono.At(weightedMass, mass, scale),
					At(cancelScale, scale, inverse, imageMass)))
		})

		dilationMeasure := ctx.Lemma(Statement{
			Binders:    "∀q:real. ∀E:set(real).",
			Hypotheses: []string{"q ≠ &0"},
			Conclusion: "extended_of_real(|q|)*lebesgue_outer_measure(«linePull»(q,E)) = " +
				"lebesgue_outer_measure(E)",
		}, func(a *Argument, q *Expr[Real], E *Expr[Set[Real]], nonzero Fact) {
			reciprocal := a.TermAs[Real]("real_inv(q)")
			scale := a.TermAs[ExtendedNonnegReal]("extended_of_real(|q|)")
			inverseScale := a.TermAs[ExtendedNonnegReal]("extended_of_real(|real_inv(q)|)")
			D := a.TermAs[Set[Real]]("«linePull»(q,E)")
			R := a.TermAs[Set[Real]]("«lineImage»(q,«linePull»(q,E))")
			S := a.TermAs[Set[Real]]("«lineImage»(real_inv(q),E)")
			mass := a.TermAs[ExtendedNonnegReal]("lebesgue_outer_measure(E)")
			preimageMass := a.TermAs[ExtendedNonnegReal]("lebesgue_outer_measure(«linePull»(q,E))")
			weighted := a.TermAs[ExtendedNonnegReal](
				"extended_of_real(|q|)*lebesgue_outer_measure(«linePull»(q,E))")
			leftInverse := a.Have(
				"the reciprocal is a left inverse",
				"real_inv(q)*q = &1",
				By(nonzero, real_construction.MulLeftInverse.At(q)))
			rightInverse := a.Have(
				"the reciprocal is a right inverse",
				"q*real_inv(q) = &1",
				By(Normalized, leftInverse, real_construction.MulSym.At(q, reciprocal)))
			reciprocalNonzero := a.Have(
				"the reciprocal is nonzero",
				"real_inv(q) ≠ &0",
				ByArith(leftInverse))
			applyReciprocal := a.Have(
				"undo dilation by the reciprocal",
				"∀x:real. real_inv(q)*(q*x)=x",
				Simp(Fwd(real_construction.MulAssoc), Fwd(leftInverse), Fwd(real_construction.MulLeftId)),
				ByArith())
			applyDilation := a.Have(
				"undo reciprocal dilation by the original factor",
				"∀x:real. q*(real_inv(q)*x)=x",
				Simp(Fwd(real_construction.MulAssoc), Fwd(rightInverse), Fwd(real_construction.MulLeftId)),
				ByArith())
			insideImage := a.Have(
				"each target point is the image of a preimage point",
				"E⊆«lineImage»(q,«linePull»(q,E))",
				BySets(applyDilation))
			insideInverse := a.Have(
				"each preimage point is a reciprocal image point",
				"«linePull»(q,E)⊆«lineImage»(real_inv(q),E)",
				BySets(applyReciprocal))
			lower := a.Have(
				"image comparison bounds the target mass below",
				"lebesgue_outer_measure(E) ≤ extended_of_real(|q|)*lebesgue_outer_measure(«linePull»(q,E))",
				By(
					nonzero,
					insideImage,
					At(dilationUpper, q, D),
					lebesgue_measure.OuterMeasureMono.At(E, R),
					extended_nonneg_real.LeTrans.At(
						mass,
						a.TermAs[ExtendedNonnegReal]("lebesgue_outer_measure(«lineImage»(q,«linePull»(q,E)))"),
						weighted)))
			inverseWeighted := a.TermAs[ExtendedNonnegReal](
				"extended_of_real(|real_inv(q)|)*lebesgue_outer_measure(E)")
			upper := a.Have(
				"reciprocal image comparison bounds the preimage mass",
				"lebesgue_outer_measure(«linePull»(q,E)) ≤ "+
					"extended_of_real(|real_inv(q)|)*lebesgue_outer_measure(E)",
				By(
					reciprocalNonzero,
					insideInverse,
					At(dilationUpper, reciprocal, E),
					lebesgue_measure.OuterMeasureMono.At(D, S),
					extended_nonneg_real.LeTrans.At(
						preimageMass,
						a.TermAs[ExtendedNonnegReal]("lebesgue_outer_measure(«lineImage»(real_inv(q),E))"),
						inverseWeighted)))
			absoluteProduct := a.Have(
				"the absolute factors multiply to one",
				"|q|*|real_inv(q)|=&1",
				ByArith(
					rightInverse,
					real_sgn_abs.AbsMul.At(q, reciprocal),
					real_sgn_abs.AbsFixedIffNonneg.At(a.TermAs[Real]("&1"))))
			cancel := a.Have(
				"the absolute scales cancel after embedding",
				"extended_of_real(|q|)*extended_of_real(|real_inv(q)|)=extended_of_real(&1)",
				By(
					absoluteProduct,
					real_sgn_abs.AbsNonneg.At(q),
					extended_nonneg_real.OfRealMul.At(a.TermAs[Real]("|q|"), a.TermAs[Real]("|real_inv(q)|"))))

			upperWeighted := a.Have(
				"return the same scale to the preimage mass",
				"extended_of_real(|q|)*lebesgue_outer_measure(«linePull»(q,E)) ≤ lebesgue_outer_measure(E)",
				By(
					upper,
					cancel,
					extended_nonneg_real.MulLeMono.At(preimageMass, inverseWeighted, scale),
					At(cancelScale, scale, inverseScale, mass)))
			a.Show(
				"the two estimates give equality",
				By(lower, upperWeighted, extended_nonneg_real.LeAntisym.At(weighted, mass)))
		})

		translationUpper := ctx.Lemma(
			"∀p:real. ∀E:set(real). lebesgue_outer_measure(«lineShift»(p,E)) ≤ lebesgue_outer_measure(E)",
			func(a *Argument, p *Expr[Real], E *Expr[Set[Real]]) {
				image := a.TermAs[Set[Real]]("«lineShift»(p,E)")
				imageMass := a.TermAs[ExtendedNonnegReal]("lebesgue_outer_measure(«lineShift»(p,E))")
				bound := a.Have(
					"a translated cover gives the same bound for the translated set",
					"∀m:extended_nonneg_real. m∈«coverTotals»(E) ⇒ lebesgue_outer_measure(«lineShift»(p,E)) ≤ m",
					Derive(func(b *Argument) {
						b.FixAs[ExtendedNonnegReal]("m")
						coverLength := b.Assume()
						_, _, cover := b.Obtain2As[endpoints, endpoints](
							"choose a cover of the source set",
							"∃l u:(num → real). "+
								"    (∀x:real. x∈E ⇒ ∃k:num. l(k)<x ∧ x<u(k)) ∧ "+
								"    m=extended_series(λk:num. extended_of_real(u(k)-l(k)))",
							Named("l", "u"),
							BySets(coverLength))
						parts := b.Conjuncts(
							cover,
							"the covering intervals",
							"the total length")
						mapped := b.Have(
							"translating both endpoints covers the translated set",
							"∀y:real. y∈«lineShift»(p,E) ⇒ ∃k:num. «shiftBound»(p,l,k)<y ∧ y<«shiftBound»(p,u,k)",
							Derive(func(c *Argument) {
								c.FixAs[Real]("y")
								inImage := c.Assume()
								x, preimage := c.ObtainAs[Real](
									"choose the point before translation",
									"∃x:real. x∈E ∧ y=x+p",
									Named("x"),
									BySets(inImage))
								k, inside := c.ObtainAs[Nat](
									"choose a covering interval for that point",
									"∃k:num. l(k)<x ∧ x<u(k)",
									Named("k"),
									By(preimage, parts[0].At(x)))
								c.Take(k)
								c.Show(
									"the translated interval contains y",
									ByArith(preimage, inside))
							}))
						lengths := b.Have(
							"translating both endpoints preserves each interval length",
							"(λk:num. extended_of_real(«shiftBound»(p,u,k)-«shiftBound»(p,l,k))) = "+
								"λk:num. extended_of_real(u(k)-l(k))",
							Funext(),
							Derive(func(c *Argument) {
								c.FixAs[Nat]("k")
								c.Show(
									"the common shift cancels in the difference",
									Congr(),
									ByArith())
							}))
						b.Show(
							"the translated outer measure lies below that cover length",
							By(
								mapped,
								lengths,
								parts[1],
								lebesgue_measure.OuterMeasureCoverBound.At(image,
									b.TermAs[endpoints]("«shiftBound»(p,l)"), b.TermAs[endpoints]("«shiftBound»(p,u)"))))
					}))
				a.Show(
					"take the infimum over all cover lengths",
					By(
						bound,
						lebesgue_measure.LebesgueOuterMeasureDef.At(E),
						extended_nonneg_real.InfGreatest.At(
							a.TermAs[Set[ExtendedNonnegReal]]("«coverTotals»(E)"), imageMass)))
			})

		translationMeasure := ctx.Lemma(
			"∀p:real. ∀E:set(real). "+
				"    lebesgue_outer_measure(preimage_on(𝕌, λx:real. x+p, E)) = lebesgue_outer_measure(E)",
			func(a *Argument, p *Expr[Real], E *Expr[Set[Real]]) {
				preimage := a.TermAs[Set[Real]]("preimage_on(𝕌, λx:real. x+p, E)")
				shifted := a.TermAs[Set[Real]]("«lineShift»(p,preimage_on(𝕌, λx:real. x+p, E))")
				inverseShifted := a.TermAs[Set[Real]]("«lineShift»(-p,E)")
				preimageMass := a.TermAs[ExtendedNonnegReal](
					"lebesgue_outer_measure(preimage_on(𝕌, λx:real. x+p, E))")
				mass := a.TermAs[ExtendedNonnegReal]("lebesgue_outer_measure(E)")
				undoShift := a.Have(
					"the opposite shift undoes translation",
					"∀x:real. x+p+(-p)=x",
					Derive(func(b *Argument) {
						b.FixAs[Real]("x")
						b.Show(
							"the shifts cancel",
							ByArith())
					}))
				undoOpposite := a.Have(
					"translation undoes the opposite shift",
					"∀x:real. x+(-p)+p=x",
					Derive(func(b *Argument) {
						b.FixAs[Real]("x")
						b.Show(
							"the opposite shifts cancel",
							ByArith())
					}))
				subset := a.Have(
					"the preimage lies in the image under the opposite shift",
					"preimage_on(𝕌, λx:real. x+p, E) ⊆ «lineShift»(-p,E)",
					BySets(undoShift))
				reverseSubset := a.Have(
					"the target is covered by translating the preimage",
					"E ⊆ «lineShift»(p,preimage_on(𝕌, λx:real. x+p, E))",
					BySets(undoOpposite))
				upper := a.Have(
					"opposite translation bounds the preimage mass",
					"lebesgue_outer_measure(preimage_on(𝕌, λx:real. x+p, E)) ≤ lebesgue_outer_measure(E)",
					By(
						subset,
						At(translationUpper, a.TermAs[Real]("-p"), E),
						lebesgue_measure.OuterMeasureMono.At(preimage, inverseShifted),
						extended_nonneg_real.LeTrans.At(
							preimageMass, a.TermAs[ExtendedNonnegReal]("lebesgue_outer_measure(«lineShift»(-p,E))"), mass)))
				lower := a.Have(
					"forward translation bounds the target mass",
					"lebesgue_outer_measure(E) ≤ lebesgue_outer_measure(preimage_on(𝕌, λx:real. x+p, E))",
					By(
						reverseSubset,
						At(translationUpper, p, preimage),
						lebesgue_measure.OuterMeasureMono.At(E, shifted),
						extended_nonneg_real.LeTrans.At(
							mass,
							a.TermAs[ExtendedNonnegReal](
								"lebesgue_outer_measure(«lineShift»(p,preimage_on(𝕌, λx:real. x+p, E)))"),
							preimageMass)))
				a.Show(
					"the translated preimage has the original mass",
					By(upper, lower, extended_nonneg_real.LeAntisym.At(preimageMass, mass)))
			})

		return ctx.Theorem(headline, func(a *Argument, q, p *Expr[Real], E *Expr[Set[Real]], nonzero Fact) {
			shifted := a.TermAs[Set[Real]]("preimage_on(𝕌, λx:real. x+p, E)")
			composition := a.Have(
				"the affine preimage takes the two preimages in reverse order",
				"preimage_on(𝕌, λx:real. q*x+p, E) = «linePull»(q,preimage_on(𝕌, λx:real. x+p, E))",
				BySets())
			a.Show(
				"dilation supplies the weight and translation leaves the mass unchanged",
				By(composition, nonzero, At(dilationMeasure, q, shifted), At(translationMeasure, p, E)))
		})
	}),
})}
