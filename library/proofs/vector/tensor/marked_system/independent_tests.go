package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_product"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTestJoinCost adds the two body values and the costs of their
// independent readings at a common index, then passes to the three limits.
var WindowTestJoinCost = windowTestJoinCostThm{family.Add(registry.ProofEntry{
	Name: "WindowTestJoinCost",
	Key:  "prop_84e337c5b74a2bc7",
	Reading: "The join of two admissible tests is admissible and costs the sum of their costs. " +
		"Each reading depends only on the variables of its own test. Exchanging the middle blocks " +
		"of readings puts both lists of masks before the windows without changing the joint cost.",
	Build: family.Sections(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀T U:window_test.",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"window_test_on(K, Θ, T)",
			"window_test_on(K, Θ, U)",
		},
		Conclusion: "window_test_on(K, Θ, window_test_join(T, U)) ∧ " +
			"C(window_test_join(T, U)) = C(T) + C(U)",
	},

		func(ctx *Script, headline string) *GoalStackNode {
			common := ctx.Lemma(Statement{
				Binders: "∀L:set(set(D)). ∀A B C E S:set(D).",
				Hypotheses: []string{
					"ultra_on(L)",
					"A ∈ L",
					"B ∈ L",
					"C ∈ L",
					"E ∈ L",
					"∀z:D. z ∈ A ∧ z ∈ B ∧ z ∈ C ∧ z ∈ E ⇒ z ∈ S",
				},
				Conclusion: "S ∈ L",
			}, func(
				a *Argument,
				L *Expr[Set[Set[D]]],
				A, B, C, E, S *Expr[Set[D]],
				proper, first, second, third, fourth, implication Fact,
			) {
				inclusion := a.Have(
					"The common indices satisfy the conclusion",
					"A ∩ B ∩ C ∩ E ⊆ S",
					BySets(implication))
				a.Show(
					"The ultrafilter is closed under finite intersections and enlargement",
					By(proper, first, second, third, fourth, inclusion, ultrafilter.UltraOnDef.At(L)))
			})

			inSystem := ctx.Lemma(Statement{
				Binders: "∀H:(site_tensor(complex, num → real) → real). " +
					"∀K:field_ops(complex). " +
					"∀Θ:set(real). " +
					"∀V:set(set(num)). " +
					"∀T U:window_test.",
				Hypotheses: []string{
					"window_test_on(K, Θ, T)",
					"window_test_on(K, Θ, U)",
					"window_test_on(K, Θ, window_test_join(T, U))",
				},
				Conclusion: "∀p:num. ∀P:set(complex). ∀t:(num → real). ∀Z:(num → window_system(num)). " +
					"    adelic_comparison(H) ∧ " +
					"    tensor_price_homogeneous(H) ∧ " +
					"    nf_host(K) ∧ " +
					"    nat_prime(p) ∧ " +
					"    P ∈ nf_above(K, p) ∧ " +
					"    rescaled_limit_system(H, p, t, V, Z) ∧ " +
					"    rescaled_scale(V, t, &0) ∧ " +
					"    window_system_induces(K, P, rescaled_system(V, Z)) ⇒ " +
					"    {z:prod(num, num) | " +
					"        window_test_values(V, Z, window_test_join(T, U), z) = " +
					"        window_test_values(V, Z, T, z) + window_test_values(V, Z, U, z)} ∈ " +
					"    rescaled_system(V, Z).filter",
				Abbrev: Abbrev{
					{Name: "field", Text: "window_field(rescaled_system(V, Z), z)"},
					{Name: "valuation", Text: "window_valuation(rescaled_system(V, Z), z)"},
					{Name: "price", Text: "window_price(rescaled_system(V, Z), z)"},
					{Name: "body", Text: "λR:window_test. window_test_body(«field», R)"},
					{Name: "length", Text: "λR:window_test. R.masks + R.windows"},
					{Name: "probes", Text: "λR:window_test. window_test_probe(V, Z, R, z)"},
					{Name: "arguments", Text: "λR:window_test. window_test_argument(V, Z, R, z)"},
					{Name: "groups", Text: "λR:window_test. λj:num. " +
						"    COND(j < R.masks, R.mask_group(j), window_group(rescaled_system(V, Z), z))"},
					{Name: "sectors", Text: "λR:window_test. λj:num. " +
						"    COND(j < R.masks, R.mask_type(j), R.window_type(j - R.masks))"},
					{Name: "valid", Text: "λR:window_test. " +
						"    {w:prod(num, num) | " +
						"        ∀j:num. " +
						"            j < R.masks + R.windows ⇒ " +
						"            probe_on(window_field(rescaled_system(V, Z), w), " +
						"                window_valuation(rescaled_system(V, Z), w), " +
						"                COND(j < R.masks, R.mask_group(j), window_group(rescaled_system(V, Z), w)), " +
						"                COND(j < R.masks, R.mask_type(j), R.window_type(j - R.masks)), " +
						"                window_test_probe(V, Z, R, w, j)) ∧ " +
						"            probe_argument(window_test_body(window_field(rescaled_system(V, Z), w), R), " +
						"                COND(j < R.masks, R.mask_group(j), window_group(rescaled_system(V, Z), w)), " +
						"                COND(j < R.masks, R.mask_type(j), R.window_type(j - R.masks)), " +
						"                window_test_argument(V, Z, R, w, j))}"},
					{Name: "functionals", Text: "{w:prod(num, num) | " +
						"    tensor_functional(window_field(rescaled_system(V, Z), w), " +
						"        window_valuation(rescaled_system(V, Z), w), " +
						"        window_price(rescaled_system(V, Z), w))}"},
					{Name: "additive", Text: "{w:prod(num, num) | " +
						"    window_test_values(V, Z, window_test_join(T, U), w) = " +
						"    window_test_values(V, Z, T, w) + window_test_values(V, Z, U, w)}"},
					{Name: "base", Text: "λR:window_test. cone_value(«field», «price», «body»(R))"},
					{Name: "cost", Text: "λR:window_test. " +
						"    probe_list_cost(«field», «price», «body»(R), «probes»(R), «arguments»(R), «length»(R))"},
				},
			}, func(
				a *Argument,
				H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
				K *Expr[FieldOps[Complex]],
				Θ *Expr[Set[Real]],
				V *Expr[Set[Set[Nat]]],
				T, U *Expr[WindowTest],
				first, second, joined, _, _, host Fact,
			) {
				p := a.FixAs[Nat]("p")
				a.FixAs[Set[Complex]]("P")
				t := a.FixAs[Fun[Nat, Real]]("t")
				Z := a.FixAs[Fun[Nat, WindowSystem[Nat]]]("Z")
				system := a.Assume()
				S := a.TermAs[WindowSystem[Prod[Nat, Nat]]]("rescaled_system(V, Z)")
				W := a.TermAs[WindowTest]("window_test_join(T, U)")
				on := a.Have(
					"Rescaling gives a window system",
					"window_system_on(H, p, rescaled_system(V, Z))",
					By(system, tensor_window.RescaledSystemOn.At(H, p, t, V, Z)))
				limit := a.Have(
					"Read it as a limit of probes",
					"probe_limit_system(rescaled_system(V, Z).filter, "+
						"    window_field(rescaled_system(V, Z)), "+
						"    window_valuation(rescaled_system(V, Z)), "+
						"    window_price(rescaled_system(V, Z)))",
					By(on, tensor_window.WindowSystemLimit.At(H, p, S)))
				proper := a.Have(
					"The price is a tensor functional on a large set",
					"ultra_on(rescaled_system(V, Z).filter) ∧ «functionals» ∈ rescaled_system(V, Z).filter",
					By(
						limit,
						probe_limit.ProbeLimitSystemDef.At(
							a.TermAs[Set[Set[Prod[Nat, Nat]]]]("rescaled_system(V, Z).filter"),
							a.TermAs[Fun[Prod[Nat, Nat], FieldOps[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]]](
								"window_field(rescaled_system(V, Z))"),
							a.TermAs[Fun2[Prod[Nat, Nat], Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]], Real]](
								"window_valuation(rescaled_system(V, Z))"),
							a.TermAs[Fun2[Prod[Nat, Nat], SiteTensor[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]], Fun[Nat, Real]], Real]](
								"window_price(rescaled_system(V, Z))"))))
				pointwise := a.Have(
					"Compare the three values at a common good index",
					Statement{
						Binders: "∀z:prod(num, num).",
						Hypotheses: []string{
							"z ∈ «functionals»",
							"z ∈ «valid»(T)",
							"z ∈ «valid»(U)",
							"z ∈ «valid»(window_test_join(T, U))",
						},
						Conclusion: "z ∈ «additive»",
					},
					Derive(func(b *Argument) {
						z := b.FixAs[Prod[Nat, Nat]]("z")
						parts := b.Conjuncts(
							b.Assume(),
							"A tensor functional",
							"The readings of T",
							"The readings of U",
							"The readings of the join")
						functional, firstValid, secondValid, joinedValid := parts[0], parts[1], parts[2], parts[3]
						F := b.TermAs[FieldOps[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]](
							"«field»")
						ν := b.TermAs[Fun[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]], Real]](
							"«valuation»")
						price := b.TermAs[Fun[SiteTensor[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]], Fun[Nat, Real]], Real]](
							"«price»")
						left := b.TermAs[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]](
							"«body»(T)")
						right := b.TermAs[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]](
							"«body»(U)")
						both := b.TermAs[ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]](
							"«body»(window_test_join(T, U))")
						scalar := b.Have(
							"The local scalars form a field",
							"field_on(«field»)",
							By(
								functional,
								tensor_functional.TensorFunctionalValuation.At(F, ν, price),
								ultrametric_log_abs.UltrametricLogAbs.At(F, ν)))
						leftOn := b.Have(
							"The first body is a context",
							"cone_context_on(«field», «valuation», «body»(T))",
							By(scalar, first, WindowTestBodyOn.At(F, ν, K, Θ, T)))
						rightOn := b.Have(
							"The second body is a context",
							"cone_context_on(«field», «valuation», «body»(U))",
							By(scalar, second, WindowTestBodyOn.At(F, ν, K, Θ, U)))
						product := b.Have(
							"The assignments in each factor are nonempty, so the joined body is the product",
							"«body»(window_test_join(T, U)) = cone_product(«field», «body»(T), «body»(U))",
							By(
								scalar,
								field.RingOn.At(F),
								leftOn,
								rightOn,
								cone_context.ConeAssignmentsFinite.At(F, ν, left),
								cone_context.ConeAssignmentsFinite.At(F, ν, right),
								WindowTestJoinBody.At(F, T, U)))
						bases := b.Have(
							"Cone values add on the two bodies",
							"«base»(window_test_join(T, U)) = «base»(T) + «base»(U)",
							product.Rw(),
							By(functional, leftOn, rightOn, cone_product.ConeValueProduct.At(F, ν, price, left, right)))
						readings := b.Have(
							"The costs of the readings add independently",
							"«cost»(window_test_join(T, U)) = «cost»(T) + «cost»(U)",
							Derive(func(c *Argument) {
								indices := c.Have(
									"The first test reads only its own legs",
									"(∀j:num. j < T.masks ⇒ T.mask_leg(j) < T.legs) ∧ "+
										"(∀j:num. j < T.windows ⇒ T.window_leg(j) < T.legs)",
									By(first, window_product_formula.WindowTestOnDef.At(K, Θ, T)))
								σ, rule := c.LetAs[Fun[Nat, Nat]](
									"σ",
									"λi:num. "+
										"    COND(i < T.masks, "+
										"        i, "+
										"        COND(i < T.masks + T.windows, "+
										"            i + U.masks, "+
										"            COND(i < T.masks + T.windows + U.masks, i - T.windows, i)))")
								order := c.Have(
									"The exchange orders the probes by test and restricts each reading to its own variables",
									"((∀i:num. "+
										"        i < T.masks + T.windows + U.masks + U.windows ⇒ "+
										"        σ(i) < T.masks + T.windows + U.masks + U.windows) ∧ "+
										"    injective_on({i:num | i < T.masks + T.windows + U.masks + U.windows}, σ)) ∧ "+
										"((∀i:num. "+
										"        i < «length»(T) ⇒ "+
										"        «probes»(window_test_join(T, U), σ(i)) = «probes»(T, i) ∧ "+
										"        (∀x:(num → num). "+
										"            «arguments»(window_test_join(T, U), σ(i), x) = "+
										"            «arguments»(T, i, cone_assignment_pull(«body»(T).arity, λr:num. r, x)))) ∧ "+
										"    (∀i:num. "+
										"        i < «length»(U) ⇒ "+
										"        «probes»(window_test_join(T, U), σ(«length»(T) + i)) = «probes»(U, i) ∧ "+
										"        (∀x:(num → num). "+
										"            «arguments»(window_test_join(T, U), σ(«length»(T) + i), x) = "+
										"            «arguments»(U, i, λr:num. x(«body»(T).arity + r)))))",
									Simp(Fwd(cone_context.ConeAssignmentPullDef), Fwd(window_product_formula.WindowTestBodyDef)),
									By(rule, indices, WindowTestJoinReadings.At(V, Z, T, U, z, σ)))
								total := c.Have(
									"Count both blocks of masks and both blocks of windows",
									"«length»(window_test_join(T, U)) = T.masks + T.windows + U.masks + U.windows",
									Simp(Fwd(WindowTestJoinDef)),
									ByArith())
								length := c.Have(
									"Group the lengths by test",
									"«length»(window_test_join(T, U)) = «length»(T) + «length»(U)",
									ByArith(total))
								permutation := c.Have(
									"The exchange permutes the joined list",
									"(∀i:num. i < «length»(window_test_join(T, U)) ⇒ σ(i) < «length»(window_test_join(T, U))) ∧ "+
										"injective_on({i:num | i < «length»(window_test_join(T, U))}, σ)",
									total.Rw(),
									By(order))
								c.Show(
									"Apply the product rule to the two lists",
									By(
										functional,
										leftOn,
										rightOn,
										product,
										length,
										firstValid,
										secondValid,
										joinedValid,
										permutation,
										order,
										At(probe_lattice.ProbeListProductCost,
											F,
											ν,
											price,
											left,
											right,
											both,
											c.TermAs[Fun[Nat, cone_probe.ConeProbe[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]]](
												"«probes»(T)"),
											c.TermAs[Fun[Nat, cone_probe.ConeProbe[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]]](
												"«probes»(U)"),
											c.TermAs[Fun[Nat, cone_probe.ConeProbe[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]]](
												"«probes»(window_test_join(T, U))"),
											c.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«arguments»(T)"),
											c.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«arguments»(U)"),
											c.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«arguments»(window_test_join(T, U))"),
											c.TermAs[Fun[Nat, GroupOps[Nat]]]("«groups»(T)"),
											c.TermAs[Fun[Nat, GroupOps[Nat]]]("«groups»(U)"),
											c.TermAs[Fun[Nat, GroupOps[Nat]]]("«groups»(window_test_join(T, U))"),
											c.TermAs[Fun[Nat, Prod[Real, Real]]]("«sectors»(T)"),
											c.TermAs[Fun[Nat, Prod[Real, Real]]]("«sectors»(U)"),
											c.TermAs[Fun[Nat, Prod[Real, Real]]]("«sectors»(window_test_join(T, U))"),
											c.TermAs[Nat]("«length»(T)"),
											c.TermAs[Nat]("«length»(U)"),
											c.TermAs[Nat]("«length»(window_test_join(T, U))"),
											σ)))
							}))
						b.Show(
							"Add the body and reading contributions",
							ByArith(bases, readings, window_product_formula.WindowTestValuesDef))
					}))
				a.Show(
					"Intersect the functional set and the three sets of valid readings",
					By(
						pointwise,
						proper,
						system,
						host,
						first,
						second,
						joined,
						WindowTestReadingsOn.At(H, p, t, V, Z, K, Θ, T),
						WindowTestReadingsOn.At(H, p, t, V, Z, K, Θ, U),
						WindowTestReadingsOn.At(H, p, t, V, Z, K, Θ, W),
						At(
							ctx.AtTypeVars(common, TypeBinder.BindD[Prod[Nat, Nat]]()),
							a.TermAs[Set[Set[Prod[Nat, Nat]]]]("rescaled_system(V, Z).filter"),
							a.TermAs[Set[Prod[Nat, Nat]]]("«functionals»"),
							a.TermAs[Set[Prod[Nat, Nat]]]("«valid»(T)"),
							a.TermAs[Set[Prod[Nat, Nat]]]("«valid»(U)"),
							a.TermAs[Set[Prod[Nat, Nat]]]("«valid»(window_test_join(T, U))"),
							a.TermAs[Set[Prod[Nat, Nat]]]("«additive»"))))
			})
			return ctx.Theorem(headline, func(
				a *Argument,
				H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
				K *Expr[FieldOps[Complex]],
				Θ *Expr[Set[Real]],
				V *Expr[Set[Set[Nat]]],
				C *Arrow[WindowTest, Real],
				T, U *Expr[WindowTest],
				cost, first, second Fact,
			) {
				W := a.TermAs[WindowTest]("window_test_join(T, U)")
				joined := a.Have(
					"Joining preserves admissibility",
					"window_test_on(K, Θ, window_test_join(T, U))",
					By(first, second, WindowTestJoinOn.At(K, Θ, T, U)))
				a.Show(
					"The common system passes the sum of values to the costs",
					SplitConj(Case(
						"The join is admissible",
						By(joined)), Case(
						"The costs add",
						By(
							cost,
							first,
							second,
							joined,
							At(inSystem, H, K, Θ, V, T, U),
							WindowZeroCostAddition.At(H, K, Θ, V, C, T, U, W)))))
			})
		}),
})}
