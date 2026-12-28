package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowMaskIncrement bounds the increase from a zero-height mask by the
// cost of the single probe. The two tests have the same body and the
// zero-height probe contributes a nonnegative cost.
var WindowMaskIncrement = windowMaskIncrementThm{family.Add(registry.ProofEntry{
	Name: "WindowMaskIncrement",
	Key:  "prop_2fd9f39b2c9a12cf",
	Build: family.Sections(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(num)). " +
			"∀C:(window_test → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀T:window_test.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"∀W:window_test. " +
				"    window_test_on(K, Θ, W) ⇒ " +
				"    ultra_equal(«U», window_test_values(V, Z, W), λz:prod(num, num). C(W))",
			"window_test_on(K, Θ, T)",
			"T.masks = 1",
			"T.windows = 0",
		},
		Conclusion: "ultra_below(«U», λz:prod(num, num). C(T) - C(«lower»), «cost»)",
		Abbrev: Abbrev{
			{Name: "U", Text: "rescaled_system(V, Z).filter"},
			{Name: "field", Text: "window_field(rescaled_system(V, Z))"},
			{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
			{Name: "valuation", Text: "window_valuation(rescaled_system(V, Z))"},
			{Name: "lower", Text: "window_test_move(T, T.site, λj:num. &0, T.top)"},
			{Name: "body", Text: "λz:prod(num, num). window_test_body(«field»(z), T)"},
			{Name: "base", Text: "λz:prod(num, num). cone_value(«field»(z), «price»(z), «body»(z))"},
			{Name: "mask", Text: "window_test_mask(V, Z, T, 0)"},
			{Name: "tap", Text: "T.tapped(T.mask_leg(0))"},
			{Name: "cost", Text: "λz:prod(num, num). " +
				"    probe_cost(«field»(z), «price»(z), «body»(z), «mask»(z), «tap»)"},
			{Name: "probes", Text: "λz:prod(num, num). window_test_probe(V, Z, T, z)"},
			{Name: "arguments", Text: "λz:prod(num, num). window_test_argument(V, Z, T, z)"},
			{Name: "functional", Text: "λz:prod(num, num). " +
				"    tensor_functional(«field»(z), «valuation»(z), «price»(z))"},
			{Name: "context", Text: "λz:prod(num, num). " +
				"    cone_context_on(«field»(z), «valuation»(z), «body»(z))"},
			{Name: "probe", Text: "λz:prod(num, num). " +
				"    probe_on(«field»(z), «valuation»(z), T.mask_group(0), T.mask_type(0), «mask»(z))"},
			{Name: "argument", Text: "λz:prod(num, num). " +
				"    probe_argument(«body»(z), T.mask_group(0), T.mask_type(0), «tap»)"},
			{Name: "domain", Text: "{z:prod(num, num) | «context»(z) ∧ «probe»(z) ∧ «argument»(z)}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		type index = Prod[Nat, Nat]
		type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
		compare := ctx.Lemma(Statement{
			Binders: "∀U:set(set(D)). ∀f g x q:(D → real). ∀a b:real.",
			Hypotheses: []string{
				"ultra_on(U)",
				"ultra_equal(U, f, λz:D. a)",
				"ultra_equal(U, g, λz:D. b)",
				"{z:D | f(z) = x(z) + q(z)} ∈ U",
				"{z:D | x(z) ≤ g(z)} ∈ U",
			},
			Conclusion: "ultra_below(U, λz:D. a - b, q)",
			Abbrev: Abbrev{
				{Name: "close", Text: "λu:(D → real). λc:real. {z:D | |u(z) - c| < e / &2}"},
				{Name: "approximations", Text: "{z:D | |f(z) - a| < e / &2 ∧ |g(z) - b| < e / &2}"},
			},
		},
			Opening(Chain(
				Unfold(probe_limit.UltraEqualDef),
				Unfold(probe_limit.UltraBelowDef)), func(
				arg *Argument,
				U *Expr[Set[Set[D]]],
				f, g, x, q *Arrow[D, Real],
				a, b *Expr[Real],
				ultra, first, second, exact, bound Fact,
			) {
				arg.FixAs[Real]("e")
				positive := arg.Assume()
				half := arg.TermAs[Real]("e / &2")
				near := arg.Have(
					"Approximate each limit within half the tolerance on one large set",
					"«approximations» ∈ U",
					ByArith(
						positive,
						ultra,
						first.At(half),
						second.At(half),
						ultrafilter.UltraLargeOfTwo.At(
							U,
							arg.TermAs[Set[D]]("«close»(f, a)"),
							arg.TermAs[Set[D]]("«close»(g, b)"),
							arg.TermAs[Set[D]]("«approximations»"))))
				subtract := arg.Have(
					"Subtract the approximations and cancel the common lower bound",
					Statement{
						Binders: "∀z:D.",
						Hypotheses: []string{
							"|f(z) - a| < e / &2",
							"|g(z) - b| < e / &2",
							"f(z) = x(z) + q(z)",
							"x(z) ≤ g(z)",
						},
						Conclusion: "a - b < q(z) + e",
					},
					ByArith())
				arg.Show(
					"The estimate holds wherever the approximations and the two comparisons do",
					By(
						ultra,
						near,
						exact,
						bound,
						subtract,
						ultrafilter.UltraLargeOfThree.At(
							U,
							arg.TermAs[Set[D]]("«approximations»"),
							arg.TermAs[Set[D]]("{z:D | f(z) = x(z) + q(z)}"),
							arg.TermAs[Set[D]]("{z:D | x(z) ≤ g(z)}"),
							arg.TermAs[Set[D]]("{z:D | a - b < q(z) + e}"))))
			}))
		singleMask := ctx.Lemma(Statement{
			Binders: "∀V:set(set(num)). ∀Z:(num → window_system(num)). ∀T:window_test. ∀z:prod(num, num).",
			Hypotheses: []string{
				"T.masks = 1",
				"T.windows = 0",
				"«functional»(z)",
				"«context»(z)",
				"«probe»(z)",
				"«argument»(z)",
			},
			Conclusion: "window_test_values(V, Z, T, z) = «base»(z) + «cost»(z) ∧ " +
				"«base»(z) ≤ window_test_values(V, Z, T, z)",
		},
			func(
				a *Argument,
				V *Expr[Set[Set[Nat]]],
				Z *Arrow[Nat, WindowSystem[Nat]],
				T *Expr[WindowTest],
				z *Expr[Prod[Nat, Nat]],
				masks, windows, functional, context, probe, argument Fact,
			) {
				only := a.Have(
					"The only index is zero and belongs to the mask block",
					"∀i:num. i < 1 ⇒ i = 0 ∧ i < T.masks",
					ByArith(masks))
				entry := a.Have(
					"The list reads the mask at its tapped leg",
					"∀i:num. i < 1 ⇒ «probes»(z, i) = «mask»(z) ∧ «arguments»(z, i) = «tap»",
					Simp(
						Fwd(window_product_formula.WindowTestProbeDef),
						Fwd(window_product_formula.WindowTestArgumentDef)),
					By(Normalized, only))
				length := a.Have(
					"There is just one reading",
					"T.masks + T.windows = 1",
					ByArith(masks, windows))
				K := a.TermAs[FieldOps[scalar]]("«field»(z)")
				ν := a.TermAs[Fun[scalar, Real]]("«valuation»(z)")
				p := a.TermAs[Fun[SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»(z)")
				X := a.TermAs[GroupOps[Nat]]("T.mask_group(0)")
				I := a.TermAs[Prod[Real, Real]]("T.mask_type(0)")
				body := a.TermAs[ConeContext[scalar]]("«body»(z)")
				mask := a.TermAs[ConeProbe[scalar]]("«mask»(z)")
				tap := a.TermAs[Fun[Fun[Nat, Nat], Nat]]("«tap»")
				cost := a.Have(
					"Replace the single entry by the constant list with the same mask and tap",
					"probe_list_cost(«field»(z), «price»(z), «body»(z), «probes»(z), «arguments»(z), 1) = «cost»(z)",
					By(
						entry,
						context,
						functional,
						argument,
						probe,
						probe_lattice.ProbeListCostCongruence.At(
							K,
							p,
							body,
							a.TermAs[Fun[Nat, ConeProbe[scalar]]]("«probes»(z)"),
							a.TermAs[Fun[Nat, ConeProbe[scalar]]]("λj:num. «mask»(z)"),
							a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("«arguments»(z)"),
							a.TermAs[Fun2[Nat, Fun[Nat, Nat], Nat]]("λj:num. «tap»"),
							a.TermAs[Nat]("1")),
						probe_lattice.ProbeListCostOne.At(K, ν, p, X, I, body, mask, tap)))
				a.Show(
					"The test adds the nonnegative mask cost to the value of its body",
					Simp(Fwd(window_product_formula.WindowTestValuesDef)),
					length.Rw(),
					cost.Rw(),
					ByArith(
						context,
						functional,
						argument,
						probe,
						probe_lattice.ProbeCostNonneg.At(K, ν, p, X, I, body, mask, tap)))
			})
		largeSets := ctx.Lemma(Statement{
			Binders: "∀H:(site_tensor(complex, num → real) → real). " +
				"∀p:num. " +
				"∀t:(num → real). " +
				"∀V:set(set(num)). " +
				"∀Z:(num → window_system(num)). " +
				"∀K:field_ops(complex). " +
				"∀Θ:set(real). " +
				"∀T:window_test.",
			Hypotheses: []string{
				"rescaled_limit_system(H, p, t, V, Z)",
				"probe_limit_system(«U», «field», «valuation», «price»)",
				"window_test_on(K, Θ, T)",
				"T.masks = 1",
				"T.windows = 0",
			},
			Conclusion: "{z:prod(num, num) | window_test_values(V, Z, T, z) = «base»(z) + «cost»(z)} ∈ «U» ∧ " +
				"{z:prod(num, num) | «base»(z) ≤ window_test_values(V, Z, T, z)} ∈ «U»",
		},
			func(
				a *Argument,
				H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
				p *Expr[Nat],
				t *Arrow[Nat, Real],
				V *Expr[Set[Set[Nat]]],
				Z *Arrow[Nat, WindowSystem[Nat]],
				K *Expr[FieldOps[Complex]],
				Θ *Expr[Set[Real]],
				T *Expr[WindowTest],
				system, limits, test, masks, windows Fact,
			) {
				U := a.TermAs[Set[Set[index]]]("«U»")
				functional := a.Have(
					"The prices are tensor functionals on a large set",
					"ultra_on(«U») ∧ {z:prod(num, num) | «functional»(z)} ∈ «U»",
					By(
						limits,
						probe_limit.ProbeLimitSystemDef.At(
							U,
							a.TermAs[Fun[index, FieldOps[scalar]]]("«field»"),
							a.TermAs[Fun2[index, scalar, Real]]("«valuation»"),
							a.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»"))))
				present := a.Have(
					"The first mask is present",
					"0 < T.masks",
					ByArith(masks))
				valid := a.Have(
					"The body is a limit context and the mask has an admissible argument",
					"probe_limit_context(«U», «field», «valuation», «body») ∧ "+
						"probe_limit_on(«U», "+
						"    «field», "+
						"    «valuation», "+
						"    λz:prod(num, num). T.mask_group(0), "+
						"    λz:prod(num, num). T.mask_type(0), "+
						"    «mask») ∧ "+
						"probe_limit_argument(«U», "+
						"    «body», "+
						"    λz:prod(num, num). T.mask_group(0), "+
						"    λz:prod(num, num). T.mask_type(0), "+
						"    λz:prod(num, num). «tap»)",
					By(
						system,
						test,
						present,
						window_product_formula.WindowTestBodyLimitContext.At(H, p, t, V, Z, K, Θ, T),
						window_product_formula.WindowTestMaskReadingOn.At(H, p, t, V, Z, K, Θ, T, a.TermAs[Nat]("0"))))
				domains := a.Simplified(
					valid,
					Fwd(probe_limit.ProbeLimitContextDef),
					Fwd(probe_limit.ProbeLimitOnDef),
					Fwd(probe_limit.ProbeLimitArgumentDef))
				domain := a.Have(
					"The body is a context and the mask a probe with an admissible argument on one large set",
					"«domain» ∈ «U»",
					By(
						functional,
						domains,
						ultrafilter.UltraLargeOfThree.At(
							U,
							a.TermAs[Set[index]]("{z:prod(num, num) | «context»(z)}"),
							a.TermAs[Set[index]]("{z:prod(num, num) | «probe»(z)}"),
							a.TermAs[Set[index]]("{z:prod(num, num) | «argument»(z)}"),
							a.TermAs[Set[index]]("«domain»"))))
				functionals := a.TermAs[Set[index]]("{z:prod(num, num) | «functional»(z)}")
				admissible := a.TermAs[Set[index]]("«domain»")
				a.Show(
					"Where the prices are functionals and the data "+
						"admissible, the single mask formula gives both estimates",
					By(
						functional,
						domain,
						masks,
						windows,
						At(singleMask, V, Z, T),
						ultrafilter.UltraLargeOfTwo.At(
							U,
							functionals,
							admissible,
							a.TermAs[Set[index]](
								"{z:prod(num, num) | window_test_values(V, Z, T, z) = «base»(z) + «cost»(z)}")),
						ultrafilter.UltraLargeOfTwo.At(
							U,
							functionals,
							admissible,
							a.TermAs[Set[index]](
								"{z:prod(num, num) | «base»(z) ≤ window_test_values(V, Z, T, z)}"))))
			})
		return ctx.Theorem(headline,
			func(
				a *Argument,
				H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
				p *Expr[Nat],
				t *Arrow[Nat, Real],
				V *Expr[Set[Set[Nat]]],
				Z *Arrow[Nat, WindowSystem[Nat]],
				C *Arrow[WindowTest, Real],
				K *Expr[FieldOps[Complex]],
				Θ *Expr[Set[Real]],
				T *Expr[WindowTest],
				system, realize, test, masks, windows Fact,
			) {
				hostBody := a.Have(
					"Changing the mask height leaves the host body unchanged",
					"window_test_body(K, «lower») = window_test_body(K, T)",
					Simp(
						Fwd(window_product_formula.WindowTestBodyDef),
						Fwd(window_product_formula.WindowTestMoveFields)),
					Basic())
				rectangles := a.Have(
					"The window rectangles depend only on the sectors and bands",
					"∀j:num. window_test_rectangle(«lower», j) = window_test_rectangle(T, j)",
					Simp(
						Fwd(window_product_formula.WindowTestRectangleDef),
						Fwd(window_product_formula.WindowTestMoveFields)),
					Basic())
				admissible := a.Have(
					"All admissibility conditions are independent of the mask height",
					"window_test_on(K, Θ, «lower»)",
					Derive(func(b *Argument) {
						b.Do(Simp(
							Fwd(window_product_formula.WindowTestOnDef),
							Fwd(hostBody),
							Fwd(rectangles),
							Fwd(window_product_formula.WindowTestMoveFields)))
						conditions := b.Simplified(test, Fwd(window_product_formula.WindowTestOnDef))
						b.Show(
							"Use the conditions for the original test",
							By(conditions))
					}))
				shape := a.Have(
					"The lowered test still reads just one mask",
					"«lower».masks = 1 ∧ «lower».windows = 0",
					Simp(Fwd(window_product_formula.WindowTestMoveFields)),
					By(masks, windows))
				sameBody := a.Have(
					"The two tests also share their bodies over the rescaled fields",
					"∀z:prod(num, num). window_test_body(«field»(z), «lower») = «body»(z)",
					Simp(
						Fwd(window_product_formula.WindowTestBodyDef),
						Fwd(window_product_formula.WindowTestMoveFields)),
					Basic())
				limits := a.Have(
					"The rescaled system carries a limit system of probes",
					"probe_limit_system(«U», «field», «valuation», «price»)",
					By(system, tensor_window.RescaledSystemLimit.At(H, p, t, V, Z)))
				exact := a.Have(
					"The original test adds exactly its mask cost",
					"{z:prod(num, num) | window_test_values(V, Z, T, z) = «base»(z) + «cost»(z)} ∈ «U»",
					By(system, limits, test, masks, windows, At(largeSets, H, p, t, V, Z, K, Θ, T)))
				lower := a.TermAs[WindowTest]("«lower»")
				bound := a.Have(
					"The lowered test costs at least the common body value",
					"{z:prod(num, num) | «base»(z) ≤ window_test_values(V, Z, «lower», z)} ∈ «U»",
					Simp(Rev(sameBody)),
					By(system, limits, admissible, shape, At(largeSets, H, p, t, V, Z, K, Θ, lower)))
				U := a.TermAs[Set[Set[index]]]("«U»")
				a.Show(
					"Realize both tests in the same system and subtract their limits",
					By(
						limits,
						exact,
						bound,
						test,
						admissible,
						realize.At(T),
						realize.At(lower),
						probe_limit.ProbeLimitSystemDef.At(
							U,
							a.TermAs[Fun[index, FieldOps[scalar]]]("«field»"),
							a.TermAs[Fun2[index, scalar, Real]]("«valuation»"),
							a.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»")),
						At(
							ctx.AtTypeVars(compare, TypeBinder.BindD[index]()),
							U,
							a.TermAs[Fun[index, Real]]("window_test_values(V, Z, T)"),
							a.TermAs[Fun[index, Real]]("window_test_values(V, Z, «lower»)"),
							a.TermAs[Fun[index, Real]]("«base»"),
							a.TermAs[Fun[index, Real]]("«cost»"),
							a.TermAs[Real]("C(T)"),
							a.TermAs[Real]("C(«lower»)"))))
			})
	}),
})}
