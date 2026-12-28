package weak_compositions

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/binomial"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/registry"
)

// CompositionMinimumLowerBound estimates the mean of a majorant of the
// smaller first-column sum. Inspect a left row and, if its first part
// is positive, a right row. Each zero removes a row. Two positive
// parts contribute one unit to both sums.
var CompositionMinimumLowerBound = compositionMinimumLowerBoundThm{family.Add(registry.ProofEntry{
	Name: "CompositionMinimumLowerBound",
	Key:  "prop_b20369276ccc23a1",
	Build: family.Sections(Statement{
		Binders: "∀n k M:num. ∀A B:set(num). ∀m:(num → num). ∀g:((num → num) → real). ∀t:real.",
		Hypotheses: []string{
			"0 < n",
			"finite(A)",
			"finite(B)",
			"disjoint(A, B)",
			"card(B) ≤ k",
			"∀i:num. i ∈ A ∪ B ⇒ M ≤ m(i)",
			"∀v:(num → num). t + min(«col»(A, v), «col»(B, v)) ≤ g(v)",
		},
		Conclusion: "t + &M * «waitMin»(card(A), card(B)) / (&n + &k) - &card(B) ≤ " +
			"«columnMean»(A ∪ B, m, g)",
		Abbrev: Abbrev{
			{Name: "col", Text: "λE:set(num). λv:(num → num). Σ_{i∈E} &v(i)"},
			{Name: "inc", Text: "λj:num. λv:(num → num). λh:num. COND(h = j, v(h) + 1, v(h))"},
			{Name: "down", Text: "λj:num. λm:(num → num). λh:num. COND(h = j, m(h) - 1, m(h))"},
			{Name: "shift", Text: "λj:num. λg:((num → num) → real). λv:(num → num). g(«inc»(j, v))"},
			{Name: "p", Text: "λa:num. (&n - &1) / (&n - &1 + &a)"},
			{Name: "q", Text: "λa:num. &a / (&n - &1 + &a)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			averageFloor := ctx.Lemma(Statement{
				Binders: "∀n:num. ∀J:set(num). ∀m:(num → num). ∀g:((num → num) → real). ∀t:real.",
				Hypotheses: []string{
					"0 < n",
					"finite(J)",
					"∀v:(num → num). t ≤ g(v)",
				},
				Conclusion: "t ≤ «columnMean»(J, m, g)",
			},
				func(
					a *Argument,
					n *Expr[Nat],
					J *Expr[Set[Nat]],
					m *Arrow[Nat, Nat],
					g *Arrow[Fun[Nat, Nat], Real],
					t *Expr[Real],
					positive, finite, lower Fact) {
					rows := a.Have(
						"each row admits a composition",
						"∀i:num. i ∈ J ⇒ ∃u:(num → num). u ∈ weak_compositions(n, m(i))",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							b.Assume()
							count := b.Have(
								"the stars and bars count is nonzero",
								"card(weak_compositions(n, m(i))) ≠ 0",
								ByArith(
									positive,
									CompositionFirstPartTail.At(n, b.TermAs[Nat]("m(i)"), b.TermAs[Nat]("0")),
									binomial.EqZero.At(b.TermAs[Nat]("m(i) + n - 1"), b.TermAs[Nat]("n - 1"))))
							b.Show(
								"take a composition from this row",
								By(count, cardinality.CardNonzeroHasPoint))
						}))
					tables := a.Have(
						"there are finitely many tables",
						"finite(«rowTables»(J, m))",
						By(finite, indexed_functions.IndexedFunctionsFinite, WeakCompositionsFinite))
					exists := a.Have(
						"choose the rows independently",
						"∃w:(num → num → num). w ∈ «rowTables»(J, m)",
						By(
							rows,
							indexed_functions.IndexedChoice.At(J,
								a.TermAs[Op[Nat]]("λi:num. λc:num. 0"),
								a.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("λi:num. weak_compositions(n, m(i))"),
								a.TermAs[Fun2[Nat, Fun[Nat, Nat], Bool]]("λi:num. λu:(num → num). ⊤"))),
					)
					all := a.TermAs[Set[Op[Nat]]]("«rowTables»(J, m)")
					nonzero := a.Have(
						"the number of tables is nonzero",
						"card(«rowTables»(J, m)) ≠ 0",
						BySets(exists, tables, cardinality.CardEqZero.At(all)))
					total := a.Have(
						"sum the pointwise lower bound",
						"Σ_{w∈«rowTables»(J, m)} t ≤ Σ_{w∈«rowTables»(J, m)} g(λi:num. w(i, 0))",
						By(tables, lower, real_sum.Monotone))
					denominator := a.Have(
						"the averaging denominator is positive",
						"&0 < &card(«rowTables»(J, m))",
						Simp(Fwd(real_order_ring.OfNumLessThan)),
						ByArith(nonzero))
					a.Show(
						"divide the sum by the number of tables",
						ByArith(tables, denominator, total, real_sum.Const.At(all, t)))
				})

			increment := ctx.Lemma(Statement{
				Binders: "∀E:set(num). ∀j:num. ∀v:(num → num).",
				Hypotheses: []string{
					"finite(E)",
				},
				Conclusion: "«col»(E, «inc»(j, v)) = «col»(E, v) + COND(j ∈ E, &1, &0)",
			},
				func(a *Argument, E *Expr[Set[Nat]], j *Expr[Nat], v *Arrow[Nat, Nat], finite Fact) {
					point := a.Have(
						"incrementing j adds its indicator",
						"∀i:num. i ∈ E ⇒ &«inc»(j, v, i) = &v(i) + COND(i = j, &1, &0)",
						Derive(func(b *Argument) {
							b.FixAs[Nat]("i")
							b.Assume()
							b.Show(
								"only the selected coordinate changes",
								ByArith())
						}))
					a.Show(
						"the indicator contributes exactly when j belongs to the set",
						By(
							finite,
							point,
							real_sum.Congruence.At(
								E,
								a.TermAs[Fun[Nat, Real]]("λi:num. &«inc»(j, v, i)"),
								a.TermAs[Fun[Nat, Real]]("λi:num. &v(i) + COND(i = j, &1, &0)")),
							real_sum.Add.At(
								a.TermAs[Fun[Nat, Real]]("λi:num. &v(i)"),
								a.TermAs[Fun[Nat, Real]]("λi:num. COND(i = j, &1, &0)"),
								E),
							real_sum.Delta),
					)
				})
			deletion := ctx.Lemma(Statement{
				Binders: "∀E:set(num). ∀j:num. ∀v:(num → num).",
				Hypotheses: []string{
					"finite(E)",
				},
				Conclusion: "«col»(delete(E, j), v) ≤ «col»(E, v)",
			},
				func(a *Argument, E *Expr[Set[Nat]], j *Expr[Nat], v *Arrow[Nat, Nat], finite Fact) {
					onDifference := a.Have(
						"the omitted summands are nonnegative",
						"∀i:num. i ∈ E ∖ delete(E, j) ⇒ &0 ≤ &v(i)",
						ByArith())
					a.Show(
						"deleting a row can only lower the sum",
						BySets(
							finite,
							onDifference,
							real_sum.Subset.At(
								a.TermAs[Set[Nat]]("delete(E, j)"), E, a.TermAs[Fun[Nat, Real]]("λi:num. &v(i)"))))
				})

			mix := ctx.Lemma(Statement{
				Binders: "∀t p q x y U V R:real.",
				Hypotheses: []string{
					"&0 ≤ p",
					"&0 ≤ q",
					"p + q = &1",
					"R = p * U + q * V",
					"t + x ≤ U",
					"t + y ≤ V",
				},
				Conclusion: "t + (p * x + q * y) ≤ R",
			},
				func(a *Argument, t, p, q, x, y, U, V, R *Expr[Real], weights Fact) {
					a.Show(
						"a convex combination preserves the common offset",
						ByArith(weights))
				})
			translate := ctx.Lemma(Statement{
				Binders: "∀x y t L:real.",
				Hypotheses: []string{
					"x ≤ y",
					"t + y ≤ L",
				},
				Conclusion: "t + x ≤ L",
			},
				func(a *Argument, x, y, t, L *Expr[Real], bounds Fact) {
					a.Show(
						"weaken the lower bound under translation",
						ByArith(bounds))
				})

			combine := ctx.Lemma(Statement{
				Binders: "∀n k M a b:num. ∀x y z t L R U V W:real.",
				Hypotheses: []string{
					"0 < n",
					"0 < M",
					"M ≤ a",
					"M ≤ b",
					"z ≤ &k",
					"x ≤ z",
					"y ≤ z",
					"&2 * z = &1 + x + y",
					"L = «p»(a) * U + «q»(a) * R",
					"R = «p»(b) * V + «q»(b) * W",
					"t + &M * x / (&n + &k) ≤ U",
					"t + &1 + &(M - 1) * y / (&n + &k) ≤ V",
					"t + &1 + &(M - 1) * z / (&n + &k) ≤ W",
				},
				Conclusion: "t + &M * z / (&n + &k) ≤ L",
			},
				func(
					arg *Argument,
					n, k, M, a, b *Expr[Nat],
					x, y, z, t, L, R, U, V, W *Expr[Real],
					parts, minimum, left, right, cap, leftDrop, rightDrop, recursion, leftMean, rightMean, zeroLeft, zeroRight, both Fact,
				) {
					predecessor := arg.Have(
						"the minimum total admits a predecessor",
						"M - 1 + 1 = M",
						ByArith(minimum))
					sizes := arg.Have(
						"the size bounds survive conversion to reals",
						"&1 ≤ &n ∧ &1 ≤ &M ∧ &M ≤ &a ∧ &M ≤ &b ∧ &0 ≤ &k ∧ &(M - 1) = &M - &1",
						ByArith(minimum, parts, left, right, predecessor))
					weights := arg.Have(
						"the zero and positive probabilities partition each row",
						"∀u:num. M ≤ u ⇒ &0 ≤ «p»(u) ∧ &0 ≤ «q»(u) ∧ «p»(u) + «q»(u) = &1",
						Derive(func(c *Argument) {
							c.FixAs[Nat]("u")
							large := c.Assume()
							c.Show(
								"the common denominator is positive and the numerators add to it",
								ByArith(minimum, parts, large))
						}))
					comparison := arg.Have(
						"the scalar recurrence bounds the cost of both zero branches",
						"&M * z / (&n + &k) ≤ "+
							"«p»(a) * (&M * x / (&n + &k)) + «q»(a) * (&1 + (&M - &1) * («p»(b) * y + «q»(b) * z) / (&n + &k))",
						By(
							recursion,
							leftDrop,
							rightDrop,
							cap,
							sizes,
							CompositionMinStep.At(
								arg.TermAs[Real]("&n"),
								arg.TermAs[Real]("&M"),
								arg.TermAs[Real]("&a"),
								arg.TermAs[Real]("&b"),
								arg.TermAs[Real]("&k"),
								x,
								y,
								z)),
					)
					rightBound := arg.Have(
						"condition on the right row after a positive left part",
						"t + &1 + («p»(b) * (&(M - 1) * y / (&n + &k)) + «q»(b) * (&(M - 1) * z / (&n + &k))) ≤ R",
						By(
							weights.At(b),
							right,
							rightMean,
							zeroRight,
							both,
							At(mix,
								arg.TermAs[Real]("t + &1"),
								arg.TermAs[Real]("«p»(b)"),
								arg.TermAs[Real]("«q»(b)"),
								arg.TermAs[Real]("&(M - 1) * y / (&n + &k)"),
								arg.TermAs[Real]("&(M - 1) * z / (&n + &k)"),
								V,
								W,
								R)),
					)
					factored := arg.Have(
						"both branches on the right share the reduced minimum total",
						"t + (&1 + (&M - &1) * («p»(b) * y + «q»(b) * z) / (&n + &k)) ≤ R",
						ByArith(rightBound, sizes))
					combined := arg.Have(
						"restore the zero branch of the left row",
						"t + "+
							"(«p»(a) * (&M * x / (&n + &k)) + "+
							"    «q»(a) * (&1 + (&M - &1) * («p»(b) * y + «q»(b) * z) / (&n + &k))) ≤ "+
							"L",
						By(
							weights.At(a),
							left,
							leftMean,
							factored,
							zeroLeft,
							At(mix,
								t,
								arg.TermAs[Real]("«p»(a)"),
								arg.TermAs[Real]("«q»(a)"),
								arg.TermAs[Real]("&M * x / (&n + &k)"),
								arg.TermAs[Real]("&1 + (&M - &1) * («p»(b) * y + «q»(b) * z) / (&n + &k)"),
								U,
								R,
								L)),
					)
					arg.Show(
						"apply the scalar comparison with the same offset",
						By(combined, comparison, translate))
				})

			peel := ctx.Lemma(Statement{
				Binders: "∀n i:num. ∀E J:set(num). ∀m:(num → num). ∀g:((num → num) → real).",
				Hypotheses: []string{
					"0 < n",
					"finite(J)",
					"i ∉ J",
					"E = insert(i, J)",
					"0 < m(i)",
				},
				Conclusion: "«columnMean»(E, m, g) = " +
					"«p»(m(i)) * «columnMean»(J, m, g) + «q»(m(i)) * «columnMean»(E, «down»(i, m), «shift»(i, g))",
			},
				func(
					a *Argument,
					n, i *Expr[Nat],
					E, J *Expr[Set[Nat]],
					m *Arrow[Nat, Nat],
					g *Arrow[Fun[Nat, Nat], Real],
					peelable Fact) {
					a.Show(
						"condition on the first part of row i",
						By(peelable, CompositionProductPeel.At(n, i, J, m, g)))
				})
			neighbors := ctx.Lemma(Statement{
				Binders: "∀k r s u v:num.",
				Hypotheses: []string{
					"r = u + 1",
					"s = v + 1",
					"s ≤ k",
				},
				Conclusion: "«waitMin»(r, s) ≤ &k ∧ " +
					"«waitMin»(u, s) ≤ «waitMin»(r, s) ∧ " +
					"«waitMin»(r, v) ≤ «waitMin»(r, s) ∧ " +
					"&2 * «waitMin»(r, s) = &1 + «waitMin»(u, s) + «waitMin»(r, v)",
			},
				func(a *Argument, k, r, s, u, v *Expr[Nat], sizes Fact) {
					cap := a.Have(
						"the smaller sum is bounded by the right count",
						"«waitMin»(r, s) ≤ &k",
						ByArith(sizes, ExponentialMinSumBounds.At(r, s)))
					a.Show(
						"read both neighboring values and the recurrence at their common corner",
						By(
							cap,
							sizes,
							ExponentialMinSumBounds.At(u, s),
							ExponentialMinSumBounds.At(r, v),
							ExponentialMinSumRecurrence.At(u, v)))
				})

			bounded := ctx.Lemma(Statement{
				Binders: "∀d n k M:num. ∀A B:set(num). ∀m:(num → num). ∀g:((num → num) → real). ∀t:real.",
				Hypotheses: []string{
					"M + card(A) < d",
					"0 < n",
					"finite(A)",
					"finite(B)",
					"disjoint(A, B)",
					"card(B) ≤ k",
					"∀i:num. i ∈ A ∪ B ⇒ M ≤ m(i)",
					"∀v:(num → num). ∀u:real. u ≤ «col»(A, v) ∧ u ≤ «col»(B, v) ⇒ t + &card(B) + u ≤ g(v)",
				},
				Conclusion: "t + &M * «waitMin»(card(A), card(B)) / (&n + &k) ≤ «columnMean»(A ∪ B, m, g)",
			},
				func(a *Argument) {
					a.Induct("d")
					a.Base(
						"no table has size below zero",
						func(a *Argument) {
							a.FixAs[Nat]("n")
							a.FixAs[Nat]("k")
							a.FixAs[Nat]("M")
							a.FixAs[Set[Nat]]("A")
							a.FixAs[Set[Nat]]("B")
							a.FixAs[Fun[Nat, Nat]]("m")
							a.FixAs[Fun[Fun[Nat, Nat], Real]]("g")
							a.FixAs[Real]("t")
							a.Show(
								"the minimum total and left count are nonnegative",
								ByArith(a.Assume()))
						})
					a.Step(
						"decrease the minimum total or the number of left rows",
						func(a *Argument, smaller Fact) {
							n := a.FixAs[Nat]("n")
							k := a.FixAs[Nat]("k")
							M := a.FixAs[Nat]("M")
							A := a.FixAs[Set[Nat]]("A")
							B := a.FixAs[Set[Nat]]("B")
							m := a.FixAs[Fun[Nat, Nat]]("m")
							g := a.FixAs[Fun[Fun[Nat, Nat], Real]]("g")
							t := a.FixAs[Real]("t")
							data := a.Conjuncts(
								a.Assume(),
								"size bound",
								"positive number of parts",
								"finite left set",
								"finite right set",
								"disjoint sides",
								"right count bound",
								"row totals",
								"common lower bounds")
							size, positive, finiteA, finiteB, disjoint := data[0], data[1], data[2], data[3], data[4]
							rightCount, totals, majorant := data[5], data[6], data[7]
							r, s := a.TermAs[Nat]("card(A)"), a.TermAs[Nat]("card(B)")
							a.Cases(a.Term("M = 0 ∨ card(A) = 0 ∨ card(B) = 0"))
							a.When(
								"zero minimum or an empty side",
								func(a *Argument, boundary Fact) {
									nonnegative := a.Have(
										"every column sum is nonnegative",
										"∀E:set(num). ∀v:(num → num). &0 ≤ «col»(E, v)",
										Derive(func(b *Argument) {
											b.FixAs[Set[Nat]]("E")
											b.FixAs[Fun[Nat, Nat]]("v")
											entries := b.Have(
												"all entries are counts",
												"∀i:num. i ∈ E ⇒ &0 ≤ &v(i)",
												ByArith())
											b.Show(
												"sum the entries",
												By(entries, real_sum.Nonneg))
										}))
									floor := a.Have(
										"zero is a common lower bound",
										"∀v:(num → num). t ≤ g(v)",
										Derive(func(b *Argument) {
											v := b.FixAs[Fun[Nat, Nat]]("v")
											b.Show(
												"drop the nonnegative right count",
												ByArith(nonnegative.At(A, v), nonnegative.At(B, v), majorant.At(v, b.TermAs[Real]("&0"))))
										}))
									mean := a.Have(
										"the pointwise floor passes to the average",
										"t ≤ «columnMean»(A ∪ B, m, g)",
										By(
											finiteA,
											finiteB,
											positive,
											floor,
											finite_set.FiniteUnionImp,
											At(averageFloor, n, a.TermAs[Set[Nat]]("A ∪ B"), m, g, t)))
									vanishes := a.Have(
										"the correction vanishes on the boundary",
										"&M * «waitMin»(card(A), card(B)) = &0",
										Derive(func(b *Argument) {
											b.Cases(b.Term("M = 0"))
											b.When(
												"the multiplier is zero",
												func(b *Argument, zero Fact) {
													b.Show(
														"the product vanishes",
														ByArith(zero))
												})
											b.Otherwise(
												"one of the two counts vanishes",
												func(b *Argument, nonzero Fact) {
													axis := b.Have(
														"the waiting time vanishes on both axes",
														"«waitMin»(card(A), card(B)) = &0",
														By(nonzero, boundary, ExponentialMinSumBounds.At(r, s)))
													b.Show(
														"the waiting time factor vanishes",
														ByArith(axis))
												})
										}))
									a.Show(
										"only the floor remains",
										ByArith(vanishes, mean))
								})
							a.Otherwise(
								"inspect one row on each nonempty side",
								func(a *Argument, interior Fact) {
									i, left := a.ObtainAs[Nat](
										"choose the left row",
										"∃i:num. i ∈ A",
										By(Normalized, interior, cardinality.CardNonzeroHasPoint.At(A)))
									j, right := a.ObtainAs[Nat](
										"choose the right row",
										"∃j:num. j ∈ B",
										By(Normalized, interior, cardinality.CardNonzeroHasPoint.At(B)))
									minimum := a.Have(
										"the common minimum is positive",
										"0 < M",
										ByArith(interior))
									large := a.Have(
										"both selected totals reach the minimum",
										"M ≤ m(i) ∧ M ≤ m(j)",
										BySets(left, right, totals.At(i), totals.At(j)))
									finiteRest := a.Have(
										"both remaining row sets are finite",
										"finite(delete(A, i)) ∧ finite(delete(B, j))",
										By(finiteA, finiteB, finite_set.FiniteDeleteImp))
									counts := a.Have(
										"removing either selected row lowers its count by one",
										"card(A) = card(delete(A, i)) + 1 ∧ card(B) = card(delete(B, j)) + 1",
										ByArith(
											interior,
											left,
											right,
											finiteA,
											finiteB,
											cardinality.CardDelete.At(A, i),
											cardinality.CardDelete.At(B, j)))
									apart := a.Have(
										"the selected rows lie on opposite sides",
										"i ∉ B ∧ j ∉ A ∧ i ≠ j",
										BySets(disjoint, left, right))
									decreases := a.Have(
										"the three smaller problems meet the induction and count bounds",
										"M + card(delete(A, i)) < d ∧ M - 1 + card(A) < d ∧ card(delete(B, j)) ≤ k",
										ByArith(size, minimum, counts, rightCount))
									separate := a.Have(
										"deletion preserves disjointness",
										"disjoint(delete(A, i), B) ∧ disjoint(A, delete(B, j))",
										BySets(disjoint))

									leftZero := a.Have(
										"a zero left part removes its row without changing the minimum total",
										"t + &M * «waitMin»(card(delete(A, i)), card(B)) / (&n + &k) ≤ "+
											"«columnMean»(delete(A, i) ∪ B, m, g)",
										Derive(func(b *Argument) {
											remaining := b.Have(
												"the old minimum still applies",
												"∀h:num. h ∈ delete(A, i) ∪ B ⇒ M ≤ m(h)",
												BySets(totals))
											lower := b.Have(
												"any lower bound on the reduced columns works for the original ones",
												"∀v:(num → num). ∀u:real. u ≤ «col»(delete(A, i), v) ∧ u ≤ «col»(B, v) ⇒ t + &card(B) + u ≤ g(v)",
												Derive(func(c *Argument) {
													v := c.FixAs[Fun[Nat, Nat]]("v")
													u := c.FixAs[Real]("u")
													common := c.Assume()
													c.Show(
														"restoring a left row only increases the left sum",
														ByArith(common, finiteA, At(deletion, A, i, v), majorant.At(v, u)))
												}))
											b.Show(
												"use the smaller left count",
												By(
													decreases,
													positive,
													finiteRest,
													finiteB,
													separate,
													rightCount,
													remaining,
													lower,
													smaller.At(n, k, M, b.TermAs[Set[Nat]]("delete(A, i)"), B, m, g, t)))
										}))

									reduced := a.TermAs[Nat]("M - 1")
									raised := a.TermAs[Real]("t + &1")
									afterLeft := a.TermAs[Fun[Nat, Nat]]("«down»(i, m)")
									shiftLeft := a.TermAs[Fun[Fun[Nat, Nat], Real]]("«shift»(i, g)")
									rightZero := a.Have(
										"a positive left part and a zero right part save one unit of right count",
										"t + &1 + &(M - 1) * «waitMin»(card(A), card(delete(B, j))) / (&n + &k) ≤ "+
											"«columnMean»(A ∪ delete(B, j), «down»(i, m), «shift»(i, g))",
										Derive(func(b *Argument) {
											remaining := b.Have(
												"each remaining total falls by at most one",
												"∀h:num. h ∈ A ∪ delete(B, j) ⇒ M - 1 ≤ «down»(i, m, h)",
												Derive(func(c *Argument) {
													c.FixAs[Nat]("h")
													inside := c.Assume()
													old := c.Have(
														"the row was present before deletion",
														"M ≤ m(h)",
														BySets(totals, inside))
													c.Show(
														"only the distinguished left total decreases",
														ByArith(old))
												}))
											lower := b.Have(
												"the saved right count pays for increasing the offset",
												Statement{
													Binders:    "∀v:(num → num). ∀u:real.",
													Hypotheses: []string{"u ≤ «col»(A, v)", "u ≤ «col»(delete(B, j), v)"},
													Conclusion: "t + &1 + &card(delete(B, j)) + u ≤ «shift»(i, g, v)",
												},
												Derive(func(c *Argument) {
													v := c.FixAs[Fun[Nat, Nat]]("v")
													u := c.FixAs[Real]("u")
													common := c.Assume()
													c.Show(
														"restore the left unit and the missing right row",
														ByArith(
															common,
															finiteA,
															finiteB,
															left,
															apart,
															counts,
															At(increment, A, i, v),
															At(increment, B, i, v),
															At(deletion, B, j, v),
															majorant.At(c.TermAs[Fun[Nat, Nat]]("«inc»(i, v)"), u)))
												}))
											b.Show(
												"use the smaller minimum and right count",
												By(
													decreases,
													positive,
													finiteRest,
													finiteA,
													separate,
													remaining,
													lower,
													smaller.At(n, k, reduced, A, b.TermAs[Set[Nat]]("delete(B, j)"), afterLeft, shiftLeft, raised)))
										}))

									afterBoth := a.TermAs[Fun[Nat, Nat]]("«down»(j, «down»(i, m))")
									shiftBoth := a.TermAs[Fun[Fun[Nat, Nat], Real]]("«shift»(j, «shift»(i, g))")
									bothPositive := a.Have(
										"two positive parts supply one unit to both columns",
										"t + &1 + &(M - 1) * «waitMin»(card(A), card(B)) / (&n + &k) ≤ "+
											"«columnMean»(A ∪ B, «down»(j, «down»(i, m)), «shift»(j, «shift»(i, g)))",
										Derive(func(b *Argument) {
											remaining := b.Have(
												"distinctness prevents a double decrement",
												"∀h:num. h ∈ A ∪ B ⇒ M - 1 ≤ «down»(j, «down»(i, m), h)",
												Derive(func(c *Argument) {
													h := c.FixAs[Nat]("h")
													inside := c.Assume()
													c.Show(
														"each row loses at most one",
														ByArith(inside, totals.At(h), apart))
												}))
											lower := b.Have(
												"the common lower bound rises by one",
												Statement{
													Binders:    "∀v:(num → num). ∀u:real.",
													Hypotheses: []string{"u ≤ «col»(A, v)", "u ≤ «col»(B, v)"},
													Conclusion: "t + &1 + &card(B) + u ≤ «shift»(j, «shift»(i, g), v)",
												},
												Derive(func(c *Argument) {
													v := c.FixAs[Fun[Nat, Nat]]("v")
													c.FixAs[Real]("u")
													common := c.Assume()
													w := c.TermAs[Fun[Nat, Nat]]("«inc»(j, v)")
													c.Show(
														"each side receives exactly its own restored unit",
														ByArith(
															common,
															finiteA,
															finiteB,
															left,
															right,
															apart,
															At(increment, A, j, v),
															At(increment, A, i, w),
															At(increment, B, j, v),
															At(increment, B, i, w),
															majorant.At(c.TermAs[Fun[Nat, Nat]]("«inc»(i, «inc»(j, v))"), c.TermAs[Real]("u + &1"))))
												}))
											b.Show(
												"use the smaller minimum with both row sets intact",
												By(
													decreases,
													positive,
													finiteA,
													finiteB,
													disjoint,
													rightCount,
													remaining,
													lower,
													smaller.At(n, k, reduced, A, B, afterBoth, shiftBoth, raised)))
										}))

									insertions := a.Have(
										"either selected row can be inserted last",
										"i ∉ delete(A, i) ∪ B ∧ "+
											"A ∪ B = insert(i, delete(A, i) ∪ B) ∧ "+
											"j ∉ A ∪ delete(B, j) ∧ "+
											"A ∪ B = insert(j, A ∪ delete(B, j))",
										BySets(left, right, apart))
									finiteUnions := a.Have(
										"the remaining tables use finitely many rows",
										"finite(delete(A, i) ∪ B) ∧ finite(A ∪ delete(B, j))",
										By(finiteA, finiteB, finiteRest, finite_set.FiniteUnionImp))
									unchanged := a.Have(
										"both totals are positive and the first peel preserves the right total",
										"0 < m(i) ∧ 0 < m(j) ∧ «down»(i, m, j) = m(j)",
										ByArith(large, minimum, apart))
									rows := a.TermAs[Set[Nat]]("A ∪ B")
									first := a.Have(
										"condition on the left first part",
										"«columnMean»(A ∪ B, m, g) = "+
											"«p»(m(i)) * «columnMean»(delete(A, i) ∪ B, m, g) + "+
											"«q»(m(i)) * «columnMean»(A ∪ B, «down»(i, m), «shift»(i, g))",
										By(
											positive,
											finiteUnions,
											unchanged,
											insertions,
											At(peel, n, i, rows, a.TermAs[Set[Nat]]("delete(A, i) ∪ B"), m, g)))
									second := a.Have(
										"on the positive branch condition on the right first part",
										"«columnMean»(A ∪ B, «down»(i, m), «shift»(i, g)) = "+
											"«p»(m(j)) * «columnMean»(A ∪ delete(B, j), «down»(i, m), «shift»(i, g)) + "+
											"«q»(m(j)) * «columnMean»(A ∪ B, «down»(j, «down»(i, m)), «shift»(j, «shift»(i, g)))",
										By(
											positive,
											finiteUnions,
											unchanged,
											insertions,
											At(peel, n, j, rows, a.TermAs[Set[Nat]]("A ∪ delete(B, j)"), afterLeft, shiftLeft)))
									originalMean := a.TermAs[Real]("«columnMean»(A ∪ B, m, g)")
									intermediateMean := a.TermAs[Real]("«columnMean»(A ∪ B, «down»(i, m), «shift»(i, g))")
									leftZeroMean := a.TermAs[Real]("«columnMean»(delete(A, i) ∪ B, m, g)")
									rightZeroMean := a.TermAs[Real]("«columnMean»(A ∪ delete(B, j), «down»(i, m), «shift»(i, g))")
									bothPositiveMean := a.TermAs[Real](
										"«columnMean»(A ∪ B, «down»(j, «down»(i, m)), «shift»(j, «shift»(i, g)))")
									a.Show(
										"combine the three conditional bounds with the waiting time recurrence",
										By(
											minimum,
											positive,
											rightCount,
											first,
											second,
											leftZero,
											bothPositive,
											rightZero,
											large,
											counts,
											At(neighbors, k, r, s, a.TermAs[Nat]("card(delete(A, i))"), a.TermAs[Nat]("card(delete(B, j))")),
											At(
												combine,
												n,
												k,
												M,
												a.TermAs[Nat]("m(i)"),
												a.TermAs[Nat]("m(j)"),
												a.TermAs[Real]("«waitMin»(card(delete(A, i)), card(B))"),
												a.TermAs[Real]("«waitMin»(card(A), card(delete(B, j)))"),
												a.TermAs[Real]("«waitMin»(card(A), card(B))"),
												t,
												originalMean,
												intermediateMean,
												leftZeroMean,
												rightZeroMean,
												bothPositiveMean)))
								})
						})
				})

			return ctx.Theorem(headline,
				func(
					a *Argument,
					n, k, M *Expr[Nat],
					A, B *Expr[Set[Nat]],
					m *Arrow[Nat, Nat],
					g *Arrow[Fun[Nat, Nat], Real],
					t *Expr[Real],
					positive, finiteA, finiteB, disjoint, rightCount, totals, majorant Fact) {
					lower := a.Have(
						"compare with any common lower bound after reserving the right count",
						"∀v:(num → num). ∀u:real. u ≤ «col»(A, v) ∧ u ≤ «col»(B, v) ⇒ t - &card(B) + &card(B) + u ≤ g(v)",
						Derive(func(b *Argument) {
							v := b.FixAs[Fun[Nat, Nat]]("v")
							u := b.FixAs[Real]("u")
							common := b.Assume()
							b.Show(
								"the minimum dominates every common lower bound",
								ByArith(
									common,
									majorant.At(v),
									real_sup_inf.LessEqMin.At(b.TermAs[Real]("«col»(A, v)"), b.TermAs[Real]("«col»(B, v)"), u)))
						}))
					size := a.Have(
						"take the strict successor of the induction measure",
						"M + card(A) < M + card(A) + 1",
						ByArith())
					estimate := a.Have(
						"apply the induction estimate with the reserved offset",
						"t - &card(B) + &M * «waitMin»(card(A), card(B)) / (&n + &k) ≤ «columnMean»(A ∪ B, m, g)",
						By(
							finiteA,
							finiteB,
							lower,
							totals,
							positive,
							size,
							rightCount,
							disjoint,
							At(bounded, a.TermAs[Nat]("M + card(A) + 1"), n, k, M, A, B, m, g, a.TermAs[Real]("t - &card(B)"))))
					a.Show(
						"subtract the right count from the waiting time estimate",
						ByArith(estimate))
				})
		}),
})}
