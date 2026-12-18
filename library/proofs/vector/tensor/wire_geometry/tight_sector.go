package wire_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/registry"
)

// TightSector — a wire family obeys the squared CAT(0) comparison at every point z of a segment of
// one of its tables, seen from a fourth point w, and when the family is not flat the distance from w
// to z obeys the tripod law. On a degenerate segment both hold outright. Otherwise the tangent cone at
// z carries two sectors whose seminorms obey cosine laws with cosines summing to at most 0, which
// weighs the two sides into the comparison; without a planar table both cosines are ±1, which pins
// the tripod law.
var TightSector = tightSectorThm{family.Add(registry.ProofEntry{
	Name: "TightSector",
	Key:  "prop_919716568d732347",
	Reading: "A wire-distance family obeys the squared CAT(0) comparison. If some finite planar " +
		"table is absent, distances from a segment point to a third point satisfy the tripod equality.",
	Build: family.Sections(Statement{
		Binders: "∀W:(num → (num → num → real) → bool). " +
			"∀n:num. " +
			"∀d:(num → num → real). " +
			"∀x y z w:num. " +
			"∀t:real.",
		Hypotheses: []string{
			"wire_family(W)",
			"W(n, d)",
			"x < n",
			"y < n",
			"z < n",
			"w < n",
			"d(x, z) = t * d(x, y)",
			"d(z, y) = (&1 - t) * d(x, y)",
		},
		Conclusion: "d(w, z) ^ 2 ≤ " +
			"(&1 - t) * d(w, x) ^ 2 + t * d(w, y) ^ 2 - t * (&1 - t) * d(x, y) ^ 2 ∧ " +
			"(¬wire_flat(W) ⇒ d(w, z) = max(d(w, x) - d(x, z), d(w, y) - d(y, z)))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			// The squared comparison at a point of the segment: each side obeys a law of cosines
			// against the radial distance R, and the two cosines have a nonpositive sum.
			weightedSquares := ctx.Lemma(Statement{
				Binders: "∀D R P Q c e t:real.",
				Hypotheses: []string{
					"&0 ≤ D",
					"&0 ≤ R",
					"&0 ≤ t",
					"t ≤ &1",
					"c + e ≤ &0",
					"R ^ 2 + (t * D) ^ 2 - &2 * t * D * R * c ≤ P ^ 2",
					"R ^ 2 + ((&1 - t) * D) ^ 2 - &2 * (&1 - t) * D * R * e ≤ Q ^ 2",
				},
				Conclusion: "R ^ 2 ≤ (&1 - t) * P ^ 2 + t * Q ^ 2 - t * (&1 - t) * D ^ 2",
			},
				func(
					a *Argument,
					D, R, P, Q, c, e, t *Expr[Real],
					lengthNonneg, radiusNonneg, tNonneg, tAtMostOne, cosines, firstSide, secondSide Fact,
				) {
					complement := a.Have(
						"the complementary weight 1 − t is nonnegative",
						"&0 ≤ &1 - t",
						ByArith(tAtMostOne),
					)
					firstWeighted := a.Have(
						"weight the first side by 1 − t",
						"(&1 - t) * (R ^ 2 + (t * D) ^ 2 - &2 * t * D * R * c) ≤ (&1 - t) * P ^ 2",
						ByArith(
							complement,
							firstSide,
							real_order_ring.LessEqMulLeft.At(
								a.TermAs[Real]("&1 - t"),
								a.TermAs[Real]("R ^ 2 + (t * D) ^ 2 - &2 * t * D * R * c"),
								a.TermAs[Real]("P ^ 2"))),
					)
					secondWeighted := a.Have(
						"and the second side by t",
						"t * (R ^ 2 + ((&1 - t) * D) ^ 2 - &2 * (&1 - t) * D * R * e) ≤ t * Q ^ 2",
						ByArith(
							tNonneg,
							secondSide,
							real_order_ring.LessEqMulLeft.At(
								t,
								a.TermAs[Real]("R ^ 2 + ((&1 - t) * D) ^ 2 - &2 * (&1 - t) * D * R * e"),
								a.TermAs[Real]("Q ^ 2"))),
					)
					cosineTerm := a.Have(
						"the cosine term t(1 − t)·D·R·(c + e) is not positive",
						"t * (&1 - t) * D * R * (c + e) ≤ &0",
						ByArith(
							tNonneg,
							complement,
							lengthNonneg,
							radiusNonneg,
							cosines,
							real_construction.LessEqMul.At(t, a.TermAs[Real]("&1 - t")),
							real_construction.LessEqMul.At(a.TermAs[Real]("t * (&1 - t)"), D),
							real_construction.LessEqMul.At(a.TermAs[Real]("t * (&1 - t) * D"), R),
							real_order_ring.LessEqMulLeft.At(
								a.TermAs[Real]("t * (&1 - t) * D * R"),
								a.TermAs[Real]("c + e"),
								a.TermAs[Real]("&0"))),
					)
					a.Show(
						"summed, the weighted sides leave t(1 − t)·D² and the cosine term",
						ByArith(secondWeighted, cosineTerm, firstWeighted),
					)
				})
			// Two sector cosines c and e whose sides, at every scale h, reach at least 2 together have
			// a nonpositive sum.
			oppositeCosineSum := ctx.Lemma(Statement{
				Binders: "∀f g:(real → real). ∀c e:real.",
				Hypotheses: []string{
					"∀h:real. " +
						"    &0 < h ⇒ " +
						"    &2 ≤ f(h) + g(h) ∧ f(h) ^ 2 = &1 + h ^ 2 - &2 * h * c ∧ g(h) ^ 2 = &1 + h ^ 2 - &2 * h * e",
				},
				Conclusion: "c + e ≤ &0",
			},
				func(a *Argument, f, g *Arrow[Real, Real], c, e *Expr[Real], sides Fact) {
					contrary := a.SupposeNot()
					h, hDef := a.LetAs[Real]("h", "(c + e) / &2")
					a.Show(
						"at h = (c + e)/2 > 0 the sides give (f(h) − 1)² + (g(h) − 1)² ≤ 2h² − 2h(c + e) = −2h² < 0",
						ByArith(
							contrary,
							hDef,
							sides.At(h),
							real_pow.PowTwoNonneg.At(a.TermAs[Real]("f(h) - &1")),
							real_pow.PowTwoNonneg.At(a.TermAs[Real]("g(h) - &1"))),
					)
				})
			// The tripod law in rank one: when one sector points straight away from the radial ray
			// (its cosine is −1), its leg is tight and R is the larger leg excess.
			tripodFromRankOne := ctx.Lemma(Statement{
				Binders: "∀R a b P Q c e:real.",
				Hypotheses: []string{
					"&0 ≤ P",
					"&0 ≤ Q",
					"P ≤ R + a",
					"Q ≤ R + b",
					"R ^ 2 + a ^ 2 - &2 * a * R * c ≤ P ^ 2",
					"R ^ 2 + b ^ 2 - &2 * b * R * e ≤ Q ^ 2",
					"c + e ≤ &0",
					"c = -&1 ∨ c = &1",
					"e = -&1 ∨ e = &1",
				},
				Conclusion: "R = max(P - a, Q - b)",
			},
				func(
					arg *Argument,
					R, a, b, P, Q, c, e *Expr[Real],
					pNonneg, qNonneg, firstLeg, secondLeg, firstSide, secondSide, cosines, cSign, eSign Fact,
				) {
					opposite := arg.Have(
						"with c + e ≤ 0 and c, e = ±1, one of the cosines is −1",
						"c = -&1 ∨ e = -&1",
						ByArith(cosines, cSign, eSign),
					)
					arg.Show(
						"the sector pointing away from the radial ray makes its leg tight",
						opposite.SplitDisj(
							LeftHolds(
								"the first sector points away from the radial ray",
								Given(func(branch *Argument, away Fact) {
									squared := branch.Have(
										"its side law reads (R + a)² ≤ P²",
										"(R + a) ^ 2 ≤ P ^ 2",
										ByArith(away, firstSide),
									)
									tight := branch.Have(
										"so R + a ≤ P, P being nonnegative",
										"R + a ≤ P",
										ByArith(
											pNonneg,
											squared,
											real_pow.PowMonoBaseStrict.At(P, branch.TermAs[Real]("R + a"), branch.TermAs[Nat]("2"))),
									)
									branch.Show(
										"the first leg is tight, R = P − a, and the second leg gives Q − b ≤ R",
										ByArith(
											tight,
											firstLeg,
											secondLeg,
											real_sup_inf.RealMaxDef.At(branch.TermAs[Real]("P - a"), branch.TermAs[Real]("Q - b"))),
									)
								}),
							),
							RightHolds(
								"the second sector points away from the radial ray",
								Given(func(branch *Argument, away Fact) {
									squared := branch.Have(
										"its side law reads (R + b)² ≤ Q²",
										"(R + b) ^ 2 ≤ Q ^ 2",
										ByArith(away, secondSide),
									)
									tight := branch.Have(
										"so R + b ≤ Q, Q being nonnegative",
										"R + b ≤ Q",
										ByArith(
											qNonneg,
											squared,
											real_pow.PowMonoBaseStrict.At(Q, branch.TermAs[Real]("R + b"), branch.TermAs[Nat]("2"))),
									)
									branch.Show(
										"the second leg is tight, R = Q − b, and the first leg gives P − a ≤ R",
										ByArith(
											tight,
											firstLeg,
											secondLeg,
											real_sup_inf.RealMaxDef.At(branch.TermAs[Real]("P - a"), branch.TermAs[Real]("Q - b"))),
									)
								}),
							),
						),
					)
				})
			// The comparison and the tripod law hold outright on a degenerate segment: when the point
			// is an endpoint, the endpoints coincide, or the radial distance is zero.
			degenerateSegmentCases := ctx.Lemma(Statement{
				Binders: "∀D R P Q a b t:real.",
				Hypotheses: []string{
					"a = t * D",
					"b = (&1 - t) * D",
					"P ≤ R + a",
					"R ≤ P + a",
					"a ≤ P + R",
					"Q ≤ R + b",
					"R ≤ Q + b",
					"b ≤ Q + R",
					"t = &0 ∨ t = &1 ∨ D = &0 ∨ R = &0",
				},
				Conclusion: "R ^ 2 ≤ (&1 - t) * P ^ 2 + t * Q ^ 2 - t * (&1 - t) * D ^ 2 ∧ R = max(P - a, Q - b)",
			},
				func(
					arg *Argument,
					D, R, P, Q, a, b, t *Expr[Real],
					firstLength, secondLength, pFirst, rFirst, aFirst, qSecond, rSecond, bSecond, degenerate Fact,
				) {
					firstExcess := arg.TermAs[Real]("P - a")
					secondExcess := arg.TermAs[Real]("Q - b")
					arg.Show(
						"each degenerate case pins the lengths down",
						degenerate.SplitDisj(
							LeftHolds(
								"a side of the segment has length zero",
								Given(func(branch *Argument, side Fact) {
									branch.Show(
										"the point is an endpoint, or the endpoints coincide",
										side.SplitDisj(
											LeftHolds(
												"the point is an endpoint",
												Given(func(endpoint *Argument, which Fact) {
													endpoint.Show(
														"at either endpoint one triangle collapses",
														which.SplitDisj(
															LeftHolds(
																"the point is the first endpoint, t = 0",
																Given(func(first *Argument, start Fact) {
																	same := first.Have(
																		"then a = 0 and P = R",
																		"P = R",
																		ByArith(start, pFirst, rFirst, firstLength),
																	)
																	first.Show(
																		"both claims reduce to the second triangle",
																		ByArith(
																			start,
																			same,
																			firstLength,
																			secondLength,
																			pFirst,
																			qSecond,
																			real_sup_inf.RealMaxDef.At(firstExcess, secondExcess)),
																	)
																}),
															),
															RightHolds(
																"the point is the second endpoint, t = 1",
																Given(func(second *Argument, end Fact) {
																	same := second.Have(
																		"then b = 0 and Q = R",
																		"Q = R",
																		ByArith(end, qSecond, rSecond, secondLength),
																	)
																	second.Show(
																		"both claims reduce to the first triangle",
																		ByArith(
																			end,
																			same,
																			firstLength,
																			secondLength,
																			pFirst,
																			qSecond,
																			real_sup_inf.RealMaxDef.At(firstExcess, secondExcess)),
																	)
																}),
															),
														),
													)
												}),
											),
											RightHolds(
												"the endpoints coincide, D = 0",
												Given(func(endpoint *Argument, collapsed Fact) {
													firstSame := endpoint.Have(
														"then a = 0 and P = R",
														"P = R",
														ByArith(collapsed, pFirst, rFirst, firstLength),
													)
													secondSame := endpoint.Have(
														"and b = 0 and Q = R",
														"Q = R",
														ByArith(collapsed, qSecond, rSecond, secondLength),
													)
													endpoint.Show(
														"both claims hold with equality",
														ByArith(
															collapsed,
															firstSame,
															secondSame,
															firstLength,
															secondLength,
															pFirst,
															qSecond,
															real_sup_inf.RealMaxDef.At(firstExcess, secondExcess)),
													)
												}),
											),
										),
									)
								}),
							),
							RightHolds(
								"the radial distance is zero, R = 0",
								Given(func(branch *Argument, origin Fact) {
									firstSame := branch.Have(
										"then P = a = t·D",
										"P = t * D",
										ByArith(origin, aFirst, pFirst, firstLength),
									)
									secondSame := branch.Have(
										"and Q = b = (1 − t)·D",
										"Q = (&1 - t) * D",
										ByArith(origin, bSecond, qSecond, secondLength),
									)
									branch.Show(
										"both claims hold with equality",
										ByArith(
											origin,
											firstSame,
											secondSame,
											firstLength,
											secondLength,
											pFirst,
											qSecond,
											real_sup_inf.RealMaxDef.At(firstExcess, secondExcess)),
									)
								}),
							),
						),
					)
				})
			// The cosine law of a sector seminorm: N(x, −y)² is a quadratic form with cosine c,
			// and when the family is not flat the seminorm has rank one and c = ±1.
			sectorCosineFromRank := ctx.Lemma(Statement{
				Binders: "∀N:(real → real → real). ∀flat:bool.",
				Hypotheses: []string{
					"∀a b x y:real. N(a + x, b + y) ≤ N(a, b) + N(x, y)",
					"∀a b t:real. N(t * a, t * b) = |t| * N(a, b)",
					"N(&1, &0) = &1",
					"N(&0, &1) = &1",
					"(∀a b:real. N(a, b) = &0 ⇒ a = &0 ∧ b = &0) ⇒ " +
						"flat ∧ (∃c:real. ∀x y:real. N(x, -y) ^ 2 = x ^ 2 + y ^ 2 - &2 * x * y * c)",
				},
				Conclusion: "∃c:real. " +
					"    (∀x y:real. N(x, -y) ^ 2 = x ^ 2 + y ^ 2 - &2 * x * y * c) ∧ (¬flat ⇒ c = -&1 ∨ c = &1)",
			},
				func(
					a *Argument,
					N *Arrow2[Real, Real, Real],
					flat *Expr[Bool],
					subadditive, homogeneous, firstUnit, secondUnit, definiteCase Fact,
				) {
					a.Cases(a.TermAs[Bool]("∀a b:real. N(a, b) = &0 ⇒ a = &0 ∧ b = &0"))
					a.When(
						"a definite N is flat with a cosine law",
						func(b *Argument, definite Fact) {
							flatLaw := b.Conjuncts(
								b.Have(
									"then the family is flat and N(x, −y)² is a quadratic form",
									"flat ∧ (∃c:real. ∀x y:real. N(x, -y) ^ 2 = x ^ 2 + y ^ 2 - &2 * x * y * c)",
									By(definite, definiteCase),
								),
								"the family is flat",
								"N(x, −y)² is a quadratic form")
							c, law := b.Unpack(flatLaw[1], "c")
							b.Take(c)
							b.Show(
								"its cosine c satisfies the law, and flatness leaves the sign free",
								By(flatLaw[0], law),
							)
						})
					a.Otherwise(
						"an N vanishing at a nonzero vector has rank one",
						func(b *Argument, degenerate Fact) {
							null := b.Have(
								"N vanishes at some nonzero vector",
								"∃a b:real. (a ≠ &0 ∨ b ≠ &0) ∧ N(a, b) = &0",
								By(degenerate),
							)
							c, kernel := b.ObtainAs[Real](
								"it vanishes at (1, −c) with c = ±1",
								"∃c:real. (c = -&1 ∨ c = &1) ∧ N(&1, -c) = &0",
								By(subadditive, homogeneous, firstUnit, secondUnit, null, At(RankOneKernel, N)),
							)
							b.Take(c)
							b.Show(
								"then N(x, −y)² = x² + y² − 2xyc with c = ±1",
								By(subadditive, homogeneous, firstUnit, kernel, At(RankOneSeminormSquare, N, c)),
							)
						})
				})
			// The tangent sectors of a table at a point z of a segment, read as seminorms: realized in a
			// geodesic admissible pseudometric, the table keeps the segment, the tangent cone at z
			// carries the two sectors toward x and w and toward y and w, and each sector is the
			// seminorm U or V of the difference, with unit axes, opposite first axes reaching 2
			// together, and at the original lengths at most the original sides.
			tangentSectorSeminorms := ctx.Lemma(Statement{
				Binders: "∀W:(num → (num → num → real) → bool). " +
					"∀n:num. " +
					"∀d:(num → num → real). " +
					"∀x y z w:num. " +
					"∀t:real.",
				Hypotheses: []string{
					"wire_family(W)",
					"W(n, d)",
					"x < n",
					"y < n",
					"z < n",
					"w < n",
					"&0 ≤ t",
					"t ≤ &1",
					"d(x, z) = t * d(x, y)",
					"d(z, y) = (&1 - t) * d(x, y)",
					"∀i j k:num. " +
						"    i < n ∧ j < n ∧ k < n ⇒ " +
						"    &0 ≤ d(i, j) ∧ d(i, i) = &0 ∧ d(i, j) = d(j, i) ∧ d(i, k) ≤ d(i, j) + d(j, k)",
					"¬(t = &0 ∨ t = &1 ∨ d(x, y) = &0 ∨ d(w, z) = &0)",
				},
				Conclusion: "∃U V:(real → real → real). " +
					"    (∀a b:real. &0 ≤ U(a, b)) ∧ " +
					"    (∀a b x y:real. U(a + x, b + y) ≤ U(a, b) + U(x, y)) ∧ " +
					"    (∀a b t:real. U(t * a, t * b) = |t| * U(a, b)) ∧ " +
					"    U(&1, &0) = &1 ∧ " +
					"    U(&0, &1) = &1 ∧ " +
					"    (∀m:num. ∀u v:(num → real). W(m, λi:num. λj:num. U(u(i) - u(j), v(i) - v(j)))) ∧ " +
					"    ((∀a b:real. &0 ≤ V(a, b)) ∧ " +
					"        (∀a b x y:real. V(a + x, b + y) ≤ V(a, b) + V(x, y)) ∧ " +
					"        (∀a b t:real. V(t * a, t * b) = |t| * V(a, b)) ∧ " +
					"        V(&1, &0) = &1 ∧ " +
					"        V(&0, &1) = &1 ∧ " +
					"        (∀m:num. ∀u v:(num → real). W(m, λi:num. λj:num. V(u(i) - u(j), v(i) - v(j))))) ∧ " +
					"    (∀h:real. &0 < h ⇒ &2 ≤ U(&1, -h) + V(&1, -h)) ∧ " +
					"    U(d(x, z), -d(w, z)) ≤ d(w, x) ∧ " +
					"    V(d(z, y), -d(w, z)) ≤ d(w, y)",
			},
				func(
					arg *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					n *Expr[Nat],
					d *Arrow2[Nat, Nat, Real],
					x, y, z, w *Expr[Nat],
					t *Expr[Real],
					wire, table, xBelow, yBelow, zBelow, wBelow, tNonneg, tAtMostOne, first, second, metric, proper Fact,
				) {
					lengths := arg.Have(
						"the two parts of the segment and the distance from "+
							"w to z are positive, and d is symmetric on them",
						"&0 < d(x, z) ∧ "+
							"&0 < d(z, y) ∧ "+
							"&0 < d(w, z) ∧ "+
							"d(x, y) = d(x, z) + d(z, y) ∧ "+
							"d(z, x) = d(x, z) ∧ "+
							"d(z, w) = d(w, z)",
						Derive(func(b *Argument) {
							distinct := b.Have(
								"t is neither 0 nor 1, and neither d(x, y) nor d(w, z) is 0",
								"t ≠ &0 ∧ t ≠ &1 ∧ d(x, y) ≠ &0 ∧ d(w, z) ≠ &0",
								By(proper),
							)
							nonnegative := b.Have(
								"d(x, y) and d(w, z) are nonnegative",
								"&0 ≤ d(x, y) ∧ &0 ≤ d(w, z)",
								By(metric.At(x, y, z), metric.At(w, z, w), wBelow, xBelow, yBelow, zBelow),
							)
							interior := b.Have(
								"so t lies strictly between 0 and 1, and d(x, y) and d(w, z) are positive",
								"&0 < t ∧ t < &1 ∧ &0 < d(x, y) ∧ &0 < d(w, z)",
								ByArith(tAtMostOne, tNonneg, nonnegative, distinct),
							)
							b.Show(
								"d(x, z) = t·d(x, y) and d(z, y) = (1 − t)·d(x, y) are positive and add up to d(x, y)",
								ByArith(metric.At(z, x, z), metric.At(w, z, w), wBelow, xBelow, zBelow, first, second, interior),
							)
						}),
					)
					nonempty := arg.Have(
						"the table has a label",
						"0 < n",
						ByArith(xBelow),
					)
					D, _, realization := arg.Obtain2As[
						Fun2[Prod[Real, Fun[Nat, Nat]], Prod[Real, Fun[Nat, Nat]], Real],
						Fun[Nat, Prod[Real, Fun[Nat, Nat]]]](
						"realize the table in a geodesic admissible pseudometric D, the label i at the point E(i)",
						"∃D:(prod(real, num → num) → prod(real, num → num) → real). ∃E:(num → prod(real, num → num)). "+
							"    (∀m:num. ∀f:(num → prod(real, num → num)). W(m, λi:num. λj:num. D(f(i), f(j)))) ∧ "+
							"    (∀x y:prod(real, num → num). ∀t:real. "+
							"        &0 ≤ t ∧ t ≤ &1 ⇒ "+
							"        ∃z:prod(real, num → num). D(x, z) = t * D(x, y) ∧ D(z, y) = (&1 - t) * D(x, y)) ∧ "+
							"    (∀i j:num. i < n ∧ j < n ⇒ D(E(i), E(j)) = d(i, j))",
						By(wire, table, nonempty, At(GeodesicRealization, W, n, d)),
					)
					realized := arg.Conjuncts(
						realization,
						"the tables of D belong to W",
						"D is geodesic",
						"E carries d to D")
					embedded := arg.Have(
						"in the realization E(z) still divides the segment "+
							"from E(x) to E(y), with the same positive lengths",
						"&0 < D(E(z), E(x)) ∧ "+
							"&0 < D(E(z), E(y)) ∧ "+
							"&0 < D(E(z), E(w)) ∧ "+
							"D(E(x), E(y)) = D(E(z), E(x)) + D(E(z), E(y))",
						ByArith(
							realized[2].At(z, x),
							realized[2].At(z, y),
							realized[2].At(z, w),
							realized[2].At(x, y),
							wBelow,
							xBelow,
							yBelow,
							zBelow,
							lengths),
					)
					S, T, tangent := arg.Obtain2As[Fun[Real, Fun3[Real, Real, Real, Real]], Fun[Real, Fun3[Real, Real, Real, Real]]](
						"take the two tangent sectors S and T at E(z), toward E(x) and E(w) and toward E(y) and E(w)",
						"∃S T:(real → real → real → real → real). "+
							"    (∀n:num. ∀p q:(num → real). "+
							"        (∀i:num. i < n ⇒ &0 < p(i) ∧ &0 < q(i)) ⇒ "+
							"        W(n, λi:num. λj:num. S(p(i), q(i), p(j), q(j)))) ∧ "+
							"    (∀a b c e:real. "+
							"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ⇒ "+
							"        &0 ≤ S(a, b, c, e) ∧ S(a, b, c, e) = S(c, e, a, b)) ∧ "+
							"    (∀a b c e p q:real. "+
							"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ p ∧ &0 ≤ q ⇒ "+
							"        S(a, b, p, q) ≤ S(a, b, c, e) + S(c, e, p, q)) ∧ "+
							"    (∀a b c e t:real. "+
							"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ t ∧ t ≤ &1 ⇒ "+
							"        S(a, b, (&1 - t) * a + t * c, (&1 - t) * b + t * e) = t * S(a, b, c, e)) ∧ "+
							"    (∀a b c e x y t:real. "+
							"        &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ x ∧ &0 ≤ y ∧ &0 ≤ t ∧ t ≤ &1 ⇒ "+
							"        S((&1 - t) * x + t * a, "+
							"            (&1 - t) * y + t * b, "+
							"            (&1 - t) * x + t * c, "+
							"            (&1 - t) * y + t * e) ≤ "+
							"        t * S(a, b, c, e)) ∧ "+
							"    ((∀n:num. ∀p q:(num → real). "+
							"            (∀i:num. i < n ⇒ &0 < p(i) ∧ &0 < q(i)) ⇒ "+
							"            W(n, λi:num. λj:num. T(p(i), q(i), p(j), q(j)))) ∧ "+
							"        (∀a b c e:real. "+
							"            &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ⇒ "+
							"            &0 ≤ T(a, b, c, e) ∧ T(a, b, c, e) = T(c, e, a, b)) ∧ "+
							"        (∀a b c e p q:real. "+
							"            &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ p ∧ &0 ≤ q ⇒ "+
							"            T(a, b, p, q) ≤ T(a, b, c, e) + T(c, e, p, q)) ∧ "+
							"        (∀a b c e t:real. "+
							"            &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ t ∧ t ≤ &1 ⇒ "+
							"            T(a, b, (&1 - t) * a + t * c, (&1 - t) * b + t * e) = t * T(a, b, c, e)) ∧ "+
							"        (∀a b c e x y t:real. "+
							"            &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ∧ &0 ≤ x ∧ &0 ≤ y ∧ &0 ≤ t ∧ t ≤ &1 ⇒ "+
							"            T((&1 - t) * x + t * a, "+
							"                (&1 - t) * y + t * b, "+
							"                (&1 - t) * x + t * c, "+
							"                (&1 - t) * y + t * e) ≤ "+
							"            t * T(a, b, c, e))) ∧ "+
							"    S(&0, &0, &1, &0) = &1 ∧ "+
							"    S(&0, &0, &0, &1) = &1 ∧ "+
							"    T(&0, &0, &1, &0) = &1 ∧ "+
							"    T(&0, &0, &0, &1) = &1 ∧ "+
							"    (∀h:real. &0 < h ⇒ &2 ≤ S(&0, h, &1, &0) + T(&0, h, &1, &0)) ∧ "+
							"    S(&0, D(E(z), E(w)), D(E(z), E(x)), &0) ≤ D(E(w), E(x)) ∧ "+
							"    T(&0, D(E(z), E(w)), D(E(z), E(y)), &0) ≤ D(E(w), E(y))",
						By(
							wire,
							realized[0],
							realized[1],
							embedded,
							At(
								ctx.AtTypeVars(SegmentTangentSectors, TypeBinder.BindA[Prod[Real, Fun[Nat, Nat]]]()),
								W,
								D,
								arg.TermAs[Prod[Real, Fun[Nat, Nat]]]("E(z)"),
								arg.TermAs[Prod[Real, Fun[Nat, Nat]]]("E(x)"),
								arg.TermAs[Prod[Real, Fun[Nat, Nat]]]("E(y)"),
								arg.TermAs[Prod[Real, Fun[Nat, Nat]]]("E(w)"))),
					)
					sectors := arg.Conjuncts(
						tangent,
						"the tables of S on the open quadrant belong to W",
						"S is nonnegative and symmetric",
						"S obeys the triangle inequality",
						"S scales along rays",
						"S contracts under dilations",
						"the tables of T on the open quadrant belong to W",
						"T is nonnegative and symmetric",
						"T obeys the triangle inequality",
						"T scales along rays",
						"T contracts under dilations",
						"S is 1 from the origin to (1, 0)",
						"S is 1 from the origin to (0, 1)",
						"T is 1 from the origin to (1, 0)",
						"T is 1 from the origin to (0, 1)",
						"the first axes of S and T reach at least 2 together",
						"at the realized lengths S is at most the side toward E(x)",
						"and T at most the side toward E(y)")
					sides := arg.Have(
						"at the original lengths S and T are at most the sides d(w, x) and d(w, y)",
						"S(&0, d(w, z), d(x, z), &0) ≤ d(w, x) ∧ T(&0, d(w, z), d(z, y), &0) ≤ d(w, y)",
						By(
							sectors[15],
							sectors[16],
							lengths,
							realized[2].At(z, w),
							realized[2].At(z, x),
							realized[2].At(z, y),
							realized[2].At(w, x),
							realized[2].At(w, y),
							xBelow,
							yBelow,
							zBelow,
							wBelow),
					)
					U, firstSector := arg.ObtainAs[Fun2[Real, Real, Real]](
						"S is the seminorm U of the difference",
						"∃U:(real → real → real). "+
							"    (∀a b c e:real. &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ⇒ S(a, b, c, e) = U(c - a, e - b)) ∧ "+
							"    (∀x y:real. &0 ≤ U(x, y)) ∧ "+
							"    (∀x y a b:real. U(x + a, y + b) ≤ U(x, y) + U(a, b)) ∧ "+
							"    (∀x y t:real. U(t * x, t * y) = |t| * U(x, y)) ∧ "+
							"    (∀n:num. ∀p q:(num → real). W(n, λi:num. λj:num. U(p(i) - p(j), q(i) - q(j))))",
						By(wire, sectors[0], sectors[4], sectors[2], sectors[3], sectors[1], At(SectorSeminorm, W, S)),
					)
					uLaws := arg.Conjuncts(
						firstSector,
						"S(a, b, c, e) = U(c − a, e − b)",
						"U is nonnegative",
						"U is subadditive",
						"U is absolutely homogeneous",
						"the difference tables of U belong to W")
					V, secondSector := arg.ObtainAs[Fun2[Real, Real, Real]](
						"and T is the seminorm V of the difference",
						"∃V:(real → real → real). "+
							"    (∀a b c e:real. &0 ≤ a ∧ &0 ≤ b ∧ &0 ≤ c ∧ &0 ≤ e ⇒ T(a, b, c, e) = V(c - a, e - b)) ∧ "+
							"    (∀x y:real. &0 ≤ V(x, y)) ∧ "+
							"    (∀x y a b:real. V(x + a, y + b) ≤ V(x, y) + V(a, b)) ∧ "+
							"    (∀x y t:real. V(t * x, t * y) = |t| * V(x, y)) ∧ "+
							"    (∀n:num. ∀p q:(num → real). W(n, λi:num. λj:num. V(p(i) - p(j), q(i) - q(j))))",
						By(wire, sectors[5], sectors[9], sectors[7], sectors[8], sectors[6], At(SectorSeminorm, W, T)),
					)
					vLaws := arg.Conjuncts(
						secondSector,
						"T(a, b, c, e) = V(c − a, e − b)",
						"V is nonnegative",
						"V is subadditive",
						"V is absolutely homogeneous",
						"the difference tables of V belong to W")
					zero := arg.TermAs[Real]("&0")
					one := arg.TermAs[Real]("&1")
					uAxes := arg.Have(
						"U is 1 at the unit vectors, S being 1 there",
						"U(&1, &0) = &1 ∧ U(&0, &1) = &1",
						ByArith(
							uLaws[0].At(zero, zero, one, zero),
							uLaws[0].At(zero, zero, zero, one),
							sectors[10],
							sectors[11]),
					)
					vAxes := arg.Have(
						"and so is V, T being 1 there",
						"V(&1, &0) = &1 ∧ V(&0, &1) = &1",
						ByArith(
							vLaws[0].At(zero, zero, one, zero),
							vLaws[0].At(zero, zero, zero, one),
							sectors[12],
							sectors[13]),
					)
					opposite := arg.Have(
						"U(1, −h) and V(1, −h) reach at least 2 together, being S and T on their first axes",
						"∀h:real. &0 < h ⇒ &2 ≤ U(&1, -h) + V(&1, -h)",
						Derive(func(b *Argument) {
							h := b.FixAs[Real]()
							positive := b.Assume()
							b.Show(
								"S(0, h, 1, 0) = U(1, −h) and T(0, h, 1, 0) = V(1, −h)",
								ByArith(
									sectors[14].At(h),
									positive,
									uLaws[0].At(zero, h, one, zero),
									vLaws[0].At(zero, h, one, zero)),
							)
						}),
					)
					seminormSides := arg.Have(
						"so U(d(x, z), −d(w, z)) ≤ d(w, x) and V(d(z, y), −d(w, z)) ≤ d(w, y)",
						"U(d(x, z), -d(w, z)) ≤ d(w, x) ∧ V(d(z, y), -d(w, z)) ≤ d(w, y)",
						ByArith(
							uLaws[0].At(zero, arg.TermAs[Real]("d(w, z)"), arg.TermAs[Real]("d(x, z)"), zero),
							vLaws[0].At(zero, arg.TermAs[Real]("d(w, z)"), arg.TermAs[Real]("d(z, y)"), zero),
							sides,
							lengths),
					)
					arg.Take(U)
					arg.Take(V)
					arg.Show(
						"U and V are the seminorms of the two sectors",
						By(
							uLaws[1],
							uLaws[2],
							uLaws[3],
							uAxes,
							uLaws[4],
							vLaws[1],
							vLaws[2],
							vLaws[3],
							vAxes,
							vLaws[4],
							opposite,
							seminormSides),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					W *Arrow2[Nat, Fun2[Nat, Nat, Real], Bool],
					n *Expr[Nat],
					d *Arrow2[Nat, Nat, Real],
					x, y, z, w *Expr[Nat],
					t *Expr[Real],
					wire, table, xBelow, yBelow, zBelow, wBelow, first, second Fact,
				) {
					metric := a.Have(
						"d is a pseudometric on the labels below n, the table being admissible",
						Statement{
							Binders: "∀i j k:num.",
							Hypotheses: []string{
								"i < n",
								"j < n",
								"k < n",
							},
							Conclusion: "&0 ≤ d(i, j) ∧ d(i, i) = &0 ∧ d(i, j) = d(j, i) ∧ d(i, k) ≤ d(i, j) + d(j, k)",
						},
						Derive(func(b *Argument) {
							laws := b.Conjuncts(
								b.Unfolded(wire, WireFamilyDef),
								"admissible tables carry the metric and extension laws",
								"the family is closed under approximation")
							b.Show(
								"the metric laws of the admissible table d",
								By(Normalized, table, laws[0].At(n, d)),
							)
						}),
					)
					triangles := a.Have(
						"the distances among w, x, z and among w, y, z obey the triangle inequality",
						"d(w, x) ≤ d(w, z) + d(x, z) ∧ "+
							"d(w, z) ≤ d(w, x) + d(x, z) ∧ "+
							"d(x, z) ≤ d(w, x) + d(w, z) ∧ "+
							"d(w, y) ≤ d(w, z) + d(z, y) ∧ "+
							"d(w, z) ≤ d(w, y) + d(z, y) ∧ "+
							"d(z, y) ≤ d(w, y) + d(w, z) ∧ "+
							"d(y, z) = d(z, y)",
						ByArith(
							xBelow,
							yBelow,
							zBelow,
							wBelow,
							metric.At(w, z, x),
							metric.At(x, z, w),
							metric.At(w, x, z),
							metric.At(x, w, z),
							metric.At(w, z, y),
							metric.At(w, y, z),
							metric.At(y, z, w),
							metric.At(z, w, y)),
					)
					a.Cases(a.TermAs[Bool]("t = &0 ∨ t = &1 ∨ d(x, y) = &0 ∨ d(w, z) = &0"))
					a.When(
						"on a degenerate segment, z an endpoint, x at distance 0 from y or w from z, both hold outright",
						func(b *Argument, degenerate Fact) {
							both := b.Have(
								"the comparison and the tripod law hold on the degenerate segment",
								"d(w, z) ^ 2 ≤ (&1 - t) * d(w, x) ^ 2 + t * d(w, y) ^ 2 - t * (&1 - t) * d(x, y) ^ 2 ∧ "+
									"d(w, z) = max(d(w, x) - d(x, z), d(w, y) - d(z, y))",
								By(
									first,
									second,
									triangles,
									degenerate,
									At(
										degenerateSegmentCases,
										b.TermAs[Real]("d(x, y)"),
										b.TermAs[Real]("d(w, z)"),
										b.TermAs[Real]("d(w, x)"),
										b.TermAs[Real]("d(w, y)"),
										b.TermAs[Real]("d(x, z)"),
										b.TermAs[Real]("d(z, y)"),
										t)),
							)
							b.Show(
								"so the tripod law holds whether or not the family is flat, d being symmetric",
								By(Normalized, both, triangles),
							)
						})
					a.Otherwise(
						"on a proper segment the two tangent sectors at z decide both",
						func(b *Argument, proper Fact) {
							nonnegative := b.Have(
								"the distances among the four points are nonnegative",
								"&0 ≤ d(w, x) ∧ &0 ≤ d(w, y) ∧ &0 ≤ d(w, z) ∧ &0 ≤ d(x, y) ∧ &0 ≤ d(x, z) ∧ &0 ≤ d(z, y)",
								By(
									metric.At(w, x, w),
									metric.At(w, y, w),
									metric.At(w, z, w),
									metric.At(x, y, x),
									metric.At(x, z, x),
									metric.At(z, y, z),
									wBelow,
									xBelow,
									yBelow,
									zBelow),
							)
							fraction := b.Have(
								"so t lies between 0 and 1, both parts of the proper segment being nonnegative",
								"&0 ≤ t ∧ t ≤ &1",
								ByArith(proper, nonnegative, first, second),
							)
							U, V, seminorms := b.Obtain2As[Fun2[Real, Real, Real], Fun2[Real, Real, Real]](
								"realize the table and take the seminorms U and V of the two tangent sectors at z",
								"∃U V:(real → real → real). "+
									"    (∀a b:real. &0 ≤ U(a, b)) ∧ "+
									"    (∀a b x y:real. U(a + x, b + y) ≤ U(a, b) + U(x, y)) ∧ "+
									"    (∀a b t:real. U(t * a, t * b) = |t| * U(a, b)) ∧ "+
									"    U(&1, &0) = &1 ∧ "+
									"    U(&0, &1) = &1 ∧ "+
									"    (∀m:num. ∀u v:(num → real). W(m, λi:num. λj:num. U(u(i) - u(j), v(i) - v(j)))) ∧ "+
									"    ((∀a b:real. &0 ≤ V(a, b)) ∧ "+
									"        (∀a b x y:real. V(a + x, b + y) ≤ V(a, b) + V(x, y)) ∧ "+
									"        (∀a b t:real. V(t * a, t * b) = |t| * V(a, b)) ∧ "+
									"        V(&1, &0) = &1 ∧ "+
									"        V(&0, &1) = &1 ∧ "+
									"        (∀m:num. ∀u v:(num → real). W(m, λi:num. λj:num. V(u(i) - u(j), v(i) - v(j))))) ∧ "+
									"    (∀h:real. &0 < h ⇒ &2 ≤ U(&1, -h) + V(&1, -h)) ∧ "+
									"    U(d(x, z), -d(w, z)) ≤ d(w, x) ∧ "+
									"    V(d(z, y), -d(w, z)) ≤ d(w, y)",
								By(
									wire,
									table,
									xBelow,
									yBelow,
									zBelow,
									wBelow,
									fraction,
									first,
									second,
									metric,
									proper,
									At(tangentSectorSeminorms, W, n, d, x, y, z, w, t)),
							)
							sector := b.Conjuncts(
								seminorms,
								"U is nonnegative",
								"U is subadditive",
								"U is absolutely homogeneous",
								"U is 1 at (1, 0)",
								"U is 1 at (0, 1)",
								"the difference tables of U belong to W",
								"V is nonnegative",
								"V is subadditive",
								"V is absolutely homogeneous",
								"V is 1 at (1, 0)",
								"V is 1 at (0, 1)",
								"the difference tables of V belong to W",
								"U(1, −h) and V(1, −h) reach at least 2 together",
								"U(d(x, z), −d(w, z)) is at most d(w, x)",
								"V(d(z, y), −d(w, z)) is at most d(w, y)")
							uDefinite := b.Have(
								"were U definite, the family would be flat with a cosine law for U",
								Statement{
									Hypotheses: []string{
										"∀a b:real. U(a, b) = &0 ⇒ a = &0 ∧ b = &0",
									},
									Conclusion: "wire_flat(W) ∧ (∃c:real. ∀x y:real. U(x, -y) ^ 2 = x ^ 2 + y ^ 2 - &2 * x * y * c)",
								},
								By(At(WireNormFlat, W, U), wire, sector[5], sector[1], sector[2], sector[0], sector[4], sector[3]),
							)
							c, uCosine := b.ObtainAs[Real](
								"so U has a cosine c, which is ±1 unless the family is flat",
								"∃c:real. "+
									"    (∀x y:real. U(x, -y) ^ 2 = x ^ 2 + y ^ 2 - &2 * x * y * c) ∧ "+
									"    (¬wire_flat(W) ⇒ c = -&1 ∨ c = &1)",
								By(
									sector[1],
									sector[2],
									sector[4],
									sector[3],
									uDefinite,
									At(sectorCosineFromRank, U, b.TermAs[Bool]("wire_flat(W)"))),
							)
							uLaw := b.Conjuncts(
								uCosine,
								"U(x, −y)² = x² + y² − 2xy·c",
								"c = ±1 unless the family is flat")
							vDefinite := b.Have(
								"were V definite, the family would be flat with a cosine law for V",
								Statement{
									Hypotheses: []string{
										"∀a b:real. V(a, b) = &0 ⇒ a = &0 ∧ b = &0",
									},
									Conclusion: "wire_flat(W) ∧ (∃c:real. ∀x y:real. V(x, -y) ^ 2 = x ^ 2 + y ^ 2 - &2 * x * y * c)",
								},
								By(
									At(WireNormFlat, W, V),
									wire,
									sector[11],
									sector[7],
									sector[8],
									sector[6],
									sector[10],
									sector[9]),
							)
							e, vCosine := b.ObtainAs[Real](
								"and V has a cosine e, which is ±1 unless the family is flat",
								"∃e:real. "+
									"    (∀x y:real. V(x, -y) ^ 2 = x ^ 2 + y ^ 2 - &2 * x * y * e) ∧ "+
									"    (¬wire_flat(W) ⇒ e = -&1 ∨ e = &1)",
								By(
									sector[7],
									sector[8],
									sector[10],
									sector[9],
									vDefinite,
									At(sectorCosineFromRank, V, b.TermAs[Bool]("wire_flat(W)"))),
							)
							vLaw := b.Conjuncts(
								vCosine,
								"V(x, −y)² = x² + y² − 2xy·e",
								"e = ±1 unless the family is flat")
							one := b.TermAs[Real]("&1")
							unitSides := b.Have(
								"at every h > 0 the sides U(1, −h) and V(1, −h) reach 2 together and obey the cosine laws",
								Statement{
									Binders: "∀h:real.",
									Hypotheses: []string{
										"&0 < h",
									},
									Conclusion: "&2 ≤ U(&1, -h) + V(&1, -h) ∧ " +
										"U(&1, -h) ^ 2 = &1 + h ^ 2 - &2 * h * c ∧ " +
										"V(&1, -h) ^ 2 = &1 + h ^ 2 - &2 * h * e",
								},
								Derive(func(cc *Argument) {
									h := cc.FixAs[Real]()
									positive := cc.Assume()
									cc.Show(
										"the opposite-ray bound and the cosine laws at (1, h)",
										ByArith(positive, sector[12].At(h), uLaw[0].At(one, h), vLaw[0].At(one, h)),
									)
								}),
							)
							cosineSum := b.Have(
								"so the two cosines have a nonpositive sum",
								"c + e ≤ &0",
								By(
									unitSides,
									At(
										oppositeCosineSum,
										b.TermAs[Fun[Real, Real]]("λh:real. U(&1, -h)"),
										b.TermAs[Fun[Real, Real]]("λh:real. V(&1, -h)"),
										c,
										e)),
							)
							toX := b.TermAs[Real]("d(x, z)")
							toY := b.TermAs[Real]("d(z, y)")
							radial := b.TermAs[Real]("d(w, z)")
							firstSide := b.Have(
								"squaring U(d(x, z), −d(w, z)) ≤ d(w, x) by the cosine law of U",
								"d(w, z) ^ 2 + d(x, z) ^ 2 - &2 * d(x, z) * d(w, z) * c ≤ d(w, x) ^ 2",
								ByArith(
									uLaw[0].At(toX, radial),
									sector[0].At(toX, b.TermAs[Real]("-d(w, z)")),
									sector[13],
									real_pow.PowMonoBase.At(
										b.TermAs[Real]("U(d(x, z), -d(w, z))"),
										b.TermAs[Real]("d(w, x)"),
										b.TermAs[Nat]("2"))),
							)
							secondSide := b.Have(
								"and V(d(z, y), −d(w, z)) ≤ d(w, y) by the cosine law of V",
								"d(w, z) ^ 2 + d(z, y) ^ 2 - &2 * d(z, y) * d(w, z) * e ≤ d(w, y) ^ 2",
								ByArith(
									vLaw[0].At(toY, radial),
									sector[6].At(toY, b.TermAs[Real]("-d(w, z)")),
									sector[14],
									real_pow.PowMonoBase.At(
										b.TermAs[Real]("V(d(z, y), -d(w, z))"),
										b.TermAs[Real]("d(w, y)"),
										b.TermAs[Nat]("2"))),
							)
							b.Show(
								"the comparison, and the tripod law when the family is not flat",
								SplitConj(
									Case(
										"the squared comparison: the sides weighted by 1 − t and t, the cosines summing to at most 0",
										Derive(func(cc *Argument) {
											firstWeighted := cc.Have(
												"the first side in the coordinates of the segment",
												"d(w, z) ^ 2 + (t * d(x, y)) ^ 2 - &2 * t * d(x, y) * d(w, z) * c ≤ d(w, x) ^ 2",
												ByArith(first, firstSide),
											)
											secondWeighted := cc.Have(
												"and the second",
												"d(w, z) ^ 2 + ((&1 - t) * d(x, y)) ^ 2 - &2 * (&1 - t) * d(x, y) * d(w, z) * e ≤ d(w, y) ^ 2",
												ByArith(second, secondSide),
											)
											cc.Show(
												"by the weighted sum of the two sides",
												By(
													nonnegative,
													fraction,
													cosineSum,
													firstWeighted,
													secondWeighted,
													At(
														weightedSquares,
														cc.TermAs[Real]("d(x, y)"),
														radial,
														cc.TermAs[Real]("d(w, x)"),
														cc.TermAs[Real]("d(w, y)"),
														c,
														e,
														t)),
											)
										}),
									),
									Case(
										"without a planar table both cosines are signs, which pins the tripod law",
										Derive(func(cc *Argument) {
											notFlat := cc.Assume()
											signs := cc.Have(
												"c and e are ±1",
												"(c = -&1 ∨ c = &1) ∧ (e = -&1 ∨ e = &1)",
												By(notFlat, uLaw[1], vLaw[1]),
											)
											tripod := cc.Have(
												"by the tripod law in rank one",
												"d(w, z) = max(d(w, x) - d(x, z), d(w, y) - d(z, y))",
												By(
													cosineSum,
													nonnegative,
													triangles,
													firstSide,
													secondSide,
													signs,
													At(
														tripodFromRankOne,
														radial,
														toX,
														toY,
														cc.TermAs[Real]("d(w, x)"),
														cc.TermAs[Real]("d(w, y)"),
														c,
														e)),
											)
											cc.Show(
												"d being symmetric",
												By(Normalized, tripod, triangles),
											)
										}),
									),
								),
							)
						})
				})
		}),
})}
