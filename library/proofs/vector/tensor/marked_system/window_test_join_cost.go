package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowZeroCostAddition passes additivity on a large set of indices to the
// costs. At one prime above two the same system realizes all three limits.
var WindowZeroCostAddition = windowZeroCostAdditionThm{family.Add(registry.ProofEntry{
	Name: "WindowZeroCostAddition",
	Key:  "prop_416ae8db998c467",
	Build: family.Sections(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀T U W:window_test.",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"window_test_on(K, Θ, T)",
			"window_test_on(K, Θ, U)",
			"window_test_on(K, Θ, W)",
			"∀p:num. ∀P:set(complex). ∀t:(num → real). ∀Z:(num → window_system(num)). " +
				"    adelic_comparison(H) ∧ " +
				"    tensor_price_homogeneous(H) ∧ " +
				"    nf_host(K) ∧ " +
				"    nat_prime(p) ∧ " +
				"    P ∈ nf_above(K, p) ∧ " +
				"    rescaled_limit_system(H, p, t, V, Z) ∧ " +
				"    rescaled_scale(V, t, &0) ∧ " +
				"    window_system_induces(K, P, rescaled_system(V, Z)) ⇒ " +
				"    {z:prod(num, num) | " +
				"        window_test_values(V, Z, W, z) = " +
				"        window_test_values(V, Z, T, z) + window_test_values(V, Z, U, z)} ∈ " +
				"    rescaled_system(V, Z).filter",
		},
		Conclusion: "C(W) = C(T) + C(U)",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			fourMeet := ctx.Lemma(Statement{
				Binders: "∀L:set(set(D)). ∀A B C E:set(D).",
				Hypotheses: []string{
					"ultra_on(L)",
					"A ∈ L",
					"B ∈ L",
					"C ∈ L",
					"E ∈ L",
				},
				Conclusion: "A ∩ B ∩ C ∩ E ≠ ∅",
			},
				func(a *Argument, L *Expr[Set[Set[D]]], A, B, C, E *Expr[Set[D]], large Fact) {
					a.Do(
						By(large, ultrafilter.UltraOnDef.At(L)),
					)
				})
			addLimits := ctx.Lemma(Statement{
				Binders: "∀L:set(set(D)). ∀f g h:(D → real). ∀a b c:real.",
				Hypotheses: []string{
					"ultra_on(L)",
					"ultra_equal(L, f, λi:D. a)",
					"ultra_equal(L, g, λi:D. b)",
					"ultra_equal(L, h, λi:D. c)",
					"{i:D | h(i) = f(i) + g(i)} ∈ L",
				},
				Conclusion: "c = a + b",
			},
				func(arg *Argument, L *Expr[Set[Set[D]]], f, g, h *Arrow[D, Real], a, b, c *Expr[Real],
					proper, first, second, total, pointwise Fact) {
					close := arg.Have(
						"Three errors of size less than e give a discrepancy less than three e",
						"∀e:real. &0 < e ⇒ |c - (a + b)| < &3 * e",
						Derive(func(d *Argument) {
							d.FixAs[Real]("e")
							positive := d.Assume()
							nearF := d.Have(
								"The first value is close to a on a large set",
								"{i:D | |f(i) - a| < e} ∈ L",
								By(positive, first, probe_limit.UltraEqualDef.At(L, f, d.TermAs[Fun[D, Real]]("λi:D. a"))))
							nearG := d.Have(
								"The second value is close to b on a large set",
								"{i:D | |g(i) - b| < e} ∈ L",
								By(positive, second, probe_limit.UltraEqualDef.At(L, g, d.TermAs[Fun[D, Real]]("λi:D. b"))))
							nearH := d.Have(
								"The total is close to c on a large set",
								"{i:D | |h(i) - c| < e} ∈ L",
								By(positive, total, probe_limit.UltraEqualDef.At(L, h, d.TermAs[Fun[D, Real]]("λi:D. c"))))
							meet := d.Have(
								"All four sets meet",
								"{i:D | |f(i) - a| < e} ∩ "+
									"{i:D | |g(i) - b| < e} ∩ "+
									"{i:D | |h(i) - c| < e} ∩ "+
									"{i:D | h(i) = f(i) + g(i)} ≠ "+
									"∅",
								By(
									proper,
									nearF,
									nearG,
									nearH,
									pointwise,
									At(
										fourMeet,
										L,
										d.TermAs[Set[D]]("{i:D | |f(i) - a| < e}"),
										d.TermAs[Set[D]]("{i:D | |g(i) - b| < e}"),
										d.TermAs[Set[D]]("{i:D | |h(i) - c| < e}"),
										d.TermAs[Set[D]]("{i:D | h(i) = f(i) + g(i)}"))))
							_, near := d.ObtainAs[D](
								"Choose a common index",
								"∃i:D. h(i) = f(i) + g(i) ∧ |f(i) - a| < e ∧ |g(i) - b| < e ∧ |h(i) - c| < e",
								BySets(meet))
							d.Show(
								"At this index the values cancel",
								ByArith(positive, near))
						}))
					arg.Show(
						"A quarter of a positive discrepancy would be too small",
						ByArith(close.At(arg.TermAs[Real]("|c - (a + b)| / &4"))))
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
					K *Expr[FieldOps[Complex]],
					Θ *Expr[Set[Real]],
					V *Expr[Set[Set[Nat]]],
					C *Arrow[WindowTest, Real],
					T, U, W *Expr[WindowTest],

					cost, first, second, total, pointwise Fact) {
					conditions := a.Conjuncts(
						a.Unfolded(cost, window_product_formula.WindowZeroCostDef),
						"Adelic comparison",
						"Homogeneity",
						"The host field",
						"Realization at every prime",
						"Scaling",
						"Geometric approximation")
					two := a.TermAs[Nat]("2")
					P, above := a.ObtainAs[Set[Complex]](
						"Choose a prime above two",
						"∃P:set(complex). P ∈ nf_above(K, 2)",
						BySets(conditions[2], nat_prime.PrimeTwo, number_field_places.PrimesAboveNonempty.At(K, two)))
					t, Z, system := a.Obtain2As[Fun[Nat, Real], Fun[Nat, WindowSystem[Nat]]](
						"Take one system realizing the costs of all tests",
						"∃t:(num → real). ∃Z:(num → window_system(num)). "+
							"    rescaled_limit_system(H, 2, t, V, Z) ∧ "+
							"    rescaled_scale(V, t, &0) ∧ "+
							"    window_system_induces(K, P₀, rescaled_system(V, Z)) ∧ "+
							"    (∀T:window_test. "+
							"        window_test_on(K, Θ, T) ⇒ "+
							"        ultra_equal(rescaled_system(V, Z).filter, "+
							"            window_test_values(V, Z, T), "+
							"            λz:prod(num, num). C(T)))",

						By(conditions[3].At(two, P), above, nat_prime.PrimeTwo))
					add := a.Have(
						"The values add on a large set in this system",
						"{z:prod(num, num) | "+
							"    window_test_values(V, Z₀, W, z) = "+
							"    window_test_values(V, Z₀, T, z) + window_test_values(V, Z₀, U, z)} ∈ "+
							"rescaled_system(V, Z₀).filter",
						By(
							pointwise.At(two, P, t, Z),
							conditions[0],
							conditions[1],
							conditions[2],
							above,
							system,
							nat_prime.PrimeTwo))
					proper := a.Have(
						"The rescaled system has an ultrafilter",
						"ultra_on(rescaled_system(V, Z₀).filter)",
						By(
							system,
							tensor_window.RescaledSystemOn.At(H, two, t, V, Z),
							tensor_window.WindowSystemOnDef.At(
								H, two, a.TermAs[WindowSystem[Prod[Nat, Nat]]]("rescaled_system(V, Z₀)"))))
					limits := a.Conjuncts(
						system,
						"A rescaled limit system",
						"Its scale is zero",
						"It induces the chosen prime",
						"Its limits give the costs")[3]
					a.Show(
						"The three costs inherit the equality",
						By(
							proper,
							add,
							first,
							second,
							total,
							limits.At(T),
							limits.At(U),
							limits.At(W),
							At(
								ctx.AtTypeVars(addLimits, TypeBinder.BindD[Prod[Nat, Nat]]()),
								a.TermAs[Set[Set[Prod[Nat, Nat]]]]("rescaled_system(V, Z₀).filter"),
								a.TermAs[Fun[Prod[Nat, Nat], Real]]("window_test_values(V, Z₀, T)"),
								a.TermAs[Fun[Prod[Nat, Nat], Real]]("window_test_values(V, Z₀, U)"),
								a.TermAs[Fun[Prod[Nat, Nat], Real]]("window_test_values(V, Z₀, W)"),
								a.TermAs[Real]("C(T)"),
								a.TermAs[Real]("C(U)"),
								a.TermAs[Real]("C(W)"))),
					)
				})
		}),
})}

// WindowTestJoinReadings puts both lists of readings in test order.
// Swapping the windows of T with the masks of U preserves the probes
// and restricts each argument to its own variables.
var WindowTestJoinReadings = windowTestJoinReadingsThm{family.Add(registry.ProofEntry{
	Name: "WindowTestJoinReadings",
	Key:  "prop_5b29fcac569ad159",
	Build: family.Sections(Statement{
		Binders: "∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀T U:window_test. " +
			"∀z:prod(num, D). " +
			"∀σ:(num → num).",
		Hypotheses: []string{
			"∀j:num. j < T.masks ⇒ T.mask_leg(j) < T.legs",
			"∀j:num. j < T.windows ⇒ T.window_leg(j) < T.legs",
			"σ = " +
				"λi:num. " +
				"    COND(i < T.masks, " +
				"        i, " +
				"        COND(i < T.masks + T.windows, " +
				"            i + U.masks, " +
				"            COND(i < T.masks + T.windows + U.masks, i - T.windows, i)))",
		},
		Conclusion: "(∀i:num. " +
			"    i < T.masks + T.windows + U.masks + U.windows ⇒ " +
			"    σ(i) < T.masks + T.windows + U.masks + U.windows) ∧ " +
			"injective_on({i:num | i < T.masks + T.windows + U.masks + U.windows}, σ) ∧ " +
			"((∀i:num. " +
			"        i < T.masks + T.windows ⇒ " +
			"        window_test_probe(V, Z, window_test_join(T, U), z, σ(i)) = " +
			"        window_test_probe(V, Z, T, z, i) ∧ " +
			"        (∀x:(num → num). " +
			"            window_test_argument(V, Z, window_test_join(T, U), z, σ(i), x) = " +
			"            window_test_argument(V, Z, T, z, i, λr:num. COND(r < T.arity, x(r), 0)))) ∧ " +
			"    (∀i:num. " +
			"        i < U.masks + U.windows ⇒ " +
			"        window_test_probe(V, Z, window_test_join(T, U), z, σ(T.masks + T.windows + i)) = " +
			"        window_test_probe(V, Z, U, z, i) ∧ " +
			"        (∀x:(num → num). " +
			"            window_test_argument(V, " +
			"                Z, " +
			"                window_test_join(T, U), " +
			"                z, " +
			"                σ(T.masks + T.windows + i), " +
			"                x) = " +
			"            window_test_argument(V, Z, U, z, i, λr:num. x(T.arity + r)))))",
	},
		func(ctx *Script, headline string) *GoalStackNode {
			exchange := ctx.Lemma(Statement{
				Binders: "∀a b c d:num. ∀σ:(num → num).",
				Hypotheses: []string{
					"σ = λi:num. COND(i < a, i, COND(i < a + b, i + c, COND(i < a + b + c, i - b, i)))",
				},
				Conclusion: "(∀i:num. i < a + b + c + d ⇒ σ(i) < a + b + c + d) ∧ " +
					"injective_on({i:num | i < a + b + c + d}, σ)",
			},

				func(arg *Argument, a, b, c, d *Expr[Nat], σ *Arrow[Nat, Nat], rule Fact) {
					arg.Do(rule.Rw(), SplitConj(
						Case(
							"The translated middle blocks stay in the range",
							Derive(func(p *Argument) {
								p.FixAs[Nat]("i")
								bound := p.Assume()
								p.Show(
									"Each branch fits in the total length",
									ByArith(bound))
							})),
						Case(
							"The four image intervals are disjoint",
							Unfold(functions.InjectiveOnDef),
							Derive(func(p *Argument) {
								p.FixAs[Nat]("x")
								p.FixAs[Nat]("y")
								same := p.Assume()
								p.Show(
									"Equal outputs belong to one block and have equal offsets",
									ByArith(same))
							}))))
				})
			return ctx.Theorem(headline, func(
				a *Argument,
				V *Expr[Set[Set[Nat]]],
				Z *Arrow[Nat, WindowSystem[D]],
				T, U *Expr[WindowTest],
				z *Expr[Prod[Nat, D]],
				σ *Arrow[Nat, Nat],
				masks, windows, rule Fact,
			) {
				a.Show(
					"Exchange the two inner blocks and read the tests separately",
					SplitConj(
						Case(
							"The exchange is injective and stays within the list",
							By(
								rule,
								At(
									exchange,
									a.TermAs[Nat]("T.masks"),
									a.TermAs[Nat]("T.windows"),
									a.TermAs[Nat]("U.masks"),
									a.TermAs[Nat]("U.windows"),
									σ))),
						Case(
							"The probes and their inputs agree",
							SplitConj(
								Case(
									"The first test uses the prefix of each assignment",
									Derive(func(p *Argument) {
										i := p.FixAs[Nat]("i")
										bound := p.Assume()
										p.Cases(p.TermAs[Bool]("i < T.masks"))
										p.When(
											"Masks of T retain their indices",
											func(b *Argument, mask Fact) {
												loc := b.Have(
													"The mask and its leg are in their first blocks",
													"i < T.masks + U.masks ∧ T.mask_leg(i) < T.legs",
													ByArith(mask, masks.At(i)))
												b.Conjuncts(
													loc,
													"A mask in the join",
													"A leg of T")
												b.Show(
													"The mask reads the same tap",
													rule.Rw(),
													Simp(
														Fwd(WindowTestJoinDef),
														Fwd(window_product_formula.WindowTestProbeDef),
														Fwd(window_product_formula.WindowTestArgumentDef),
														Fwd(window_product_formula.WindowTestMaskDef)),
													TrivialNormalized())
											})
										p.Otherwise(
											"Windows of T move past the masks of U",
											func(b *Argument, window Fact) {
												loc := b.Have(
													"Removing the new mask prefix recovers the old window index",
													"¬(i + U.masks < T.masks + U.masks) ∧ "+
														"i + U.masks - (T.masks + U.masks) = i - T.masks ∧ "+
														"i - T.masks < T.windows ∧ "+
														"T.window_leg(i - T.masks) < T.legs",
													ByArith(window, bound, windows.At(b.TermAs[Nat]("i - T.masks"))))
												offsets := b.Conjuncts(
													loc,
													"A window in the join",
													"The window index in T",
													"A window of T",
													"A leg of T")
												b.Show(
													"Both the profile and the residue use the original data",
													rule.Rw(),
													Simp(
														Fwd(WindowTestJoinDef),
														Fwd(window_product_formula.WindowTestProbeDef),
														Fwd(window_product_formula.WindowTestArgumentDef),
														Fwd(window_product_formula.WindowTestProfileDef),
														Fwd(window_product_formula.WindowTestRectangleDef),
														Fwd(offsets[1])),
													TrivialNormalized())
											})
									})),
								Case(
									"The second test uses the suffix of each assignment",
									Derive(func(p *Argument) {
										p.FixAs[Nat]("i")
										p.Assume()
										p.Cases(p.TermAs[Bool]("i < U.masks"))
										p.When(
											"The masks of U move before the windows of T",
											func(b *Argument, reading Fact) {
												loc := b.Have(
													"Subtract the lengths of the preceding blocks",
													"σ(T.masks + T.windows + i) = T.masks + i ∧ "+
														"(T.masks + i < T.masks + U.masks) ∧ "+
														"¬(T.masks + (i) < T.masks) ∧ "+
														"T.masks + (i) - T.masks = i ∧ "+
														"¬(T.legs + U.mask_leg(i) < T.legs) ∧ "+
														"T.legs + U.mask_leg(i) - T.legs = U.mask_leg(i)",
													rule.Rw(),
													ByArith(reading))
												offsets := b.Conjuncts(
													loc,
													"Position in the join",
													"The reading is a mask",
													"The reading belongs to U",
													"Index in U",
													"A leg of U",
													"Leg index in U")
												b.Show(
													"The mask reads the original data from U",
													Simp(
														Fwd(WindowTestJoinDef),
														Fwd(window_product_formula.WindowTestProbeDef),
														Fwd(window_product_formula.WindowTestArgumentDef),
														Fwd(window_product_formula.WindowTestMaskDef),
														Fwd(offsets[0]),
														Fwd(offsets[5]),
														Fwd(offsets[3])),
													TrivialNormalized())
											})
										p.Otherwise(
											"Windows of U stay in the last block",
											func(b *Argument, reading Fact) {
												loc := b.Have(
													"Subtract the lengths of the preceding blocks",
													"σ(T.masks + T.windows + i) = T.masks + T.windows + i ∧ "+
														"¬(T.masks + T.windows + i < T.masks + U.masks) ∧ "+
														"T.masks + T.windows + i - (T.masks + U.masks) = T.windows + (i - U.masks) ∧ "+
														"¬(T.windows + (i - U.masks) < T.windows) ∧ "+
														"T.windows + (i - U.masks) - T.windows = i - U.masks ∧ "+
														"¬(T.legs + U.window_leg(i - U.masks) < T.legs) ∧ "+
														"T.legs + U.window_leg(i - U.masks) - T.legs = U.window_leg(i - U.masks)",
													rule.Rw(),
													ByArith(reading))
												offsets := b.Conjuncts(
													loc,
													"Position in the join",
													"The reading is a window",
													"Position after the mask prefix",
													"The reading belongs to U",
													"Index in U",
													"A leg of U",
													"Leg index in U")
												b.Show(
													"The window reads the original data from U",
													Simp(
														Fwd(WindowTestJoinDef),
														Fwd(window_product_formula.WindowTestProbeDef),
														Fwd(window_product_formula.WindowTestArgumentDef),
														Fwd(window_product_formula.WindowTestProfileDef),
														Fwd(window_product_formula.WindowTestRectangleDef),
														Fwd(offsets[0]),
														Fwd(offsets[6]),
														Fwd(offsets[4]),
														Fwd(offsets[2])),
													TrivialNormalized())
											})

									})),
							)),
					))
			})
		}),
})}
