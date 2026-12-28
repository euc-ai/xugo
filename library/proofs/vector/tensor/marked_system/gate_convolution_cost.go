package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// GateConvolutionCost bounds the cost of reading a convolution gate on two
// fresh letters from below. A single mask measures the convolution increment.
// Removing the extra product leg can only increase the mask cost, which the
// gate reading covers.
var GateConvolutionCost = gateConvolutionCostThm{family.Add(registry.ProofEntry{
	Name: "GateConvolutionCost",
	Key:  "prop_9329c8456744722a",
	Build: family.Sections(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(num)). " +
			"∀C:(window_test → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀X:(num → group_ops(num)). " +
			"∀S:(num → prod(real, real)). " +
			"∀Y:group_ops(num). " +
			"∀b:(num → num → num). " +
			"∀J:prod(real, real). " +
			"∀h:real. " +
			"∀F:field_ops(num). " +
			"∀N:num. " +
			"∀χ₁ χ₂ ψ:(num → num → num). " +
			"∀I₁ I₂:prod(real, real). " +
			"∀σ:real.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, t, V, Z)",
			"window_zero_cost(H, K, Θ, V, C)",
			"∀T:window_test. " +
				"    window_test_on(K, Θ, T) ⇒ " +
				"    ultra_equal(«U», window_test_values(V, Z, T), λz:prod(num, num). C(T))",
			"∀a:num. " +
				"    a < 2 ⇒ " +
				"    abelian_group_on(X(a)) ∧ " +
				"    finite(«letters»(a)) ∧ " +
				"    fst(S(a)) < snd(S(a)) ∧ " +
				"    fst(S(a)) ∈ Θ ∧ " +
				"    snd(S(a)) ∈ Θ",
			"abelian_group_on(Y)",
			"finite(Y.carrier)",
			"gate_biadditive(X(0), X(1), Y, b)",
			"sector_between(S(0), J, S(1))",
			"fst(J) ∈ Θ",
			"snd(J) ∈ Θ",
			"&0 ≤ h",
			"field_on(F)",
			"finite(F.carrier)",
			"0 < N",
			"vector_coding(F, N, X(0), χ₁)",
			"vector_coding(F, N, X(1), χ₂)",
			"vector_coding(F, 2 * N, Y, ψ)",
			"∀a c:num. " +
				"    a ∈ «letters»(0) ∧ c ∈ «letters»(1) ⇒ " +
				"    b(a, c) ∈ Y.carrier ∧ ψ(b(a, c)) = field_convolution(F, N, χ₁(a), χ₂(c))",
			"&0 < σ",
			"σ ≤ &1 / &2",
			"σ ≤ gate_share(S(0), S(1), J)",
			"σ ≤ gate_share(S(1), S(0), J)",
			"sector_within(I₁, S(0))",
			"sector_within(I₂, S(1))",
			"fst(I₁) < snd(I₁)",
			"snd(I₁) - fst(I₁) = snd(I₂) - fst(I₂)",
			"∀ξ ζ:(num → real). " +
				"    ξ ∈ momentum_cone(I₁) ∧ ζ ∈ momentum_cone(I₂) ∧ ξ(1) = ζ(1) ⇒ " +
				"    (λi:num. ξ(i) + ζ(i)) ∈ momentum_cone(J)",
		},
		Conclusion: "ultra_below(«U», λz:prod(num, num). «bound», «cost»)",
		Abbrev: Abbrev{
			{Name: "U", Text: "rescaled_system(V, Z).filter"},
			{Name: "field", Text: "window_field(rescaled_system(V, Z))"},
			{Name: "valuation", Text: "window_valuation(rescaled_system(V, Z))"},
			{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
			{Name: "letters", Text: "λa:num. X(a).carrier"},
			{Name: "groups", Text: "λa:num. λz:prod(num, num). X(a)"},
			{Name: "inputs", Text: "λa:num. λz:prod(num, num). λy:(num → num). y(a)"},
			{Name: "product", Text: "λy:(num → num). b(y(0), y(1))"},
			{Name: "hull", Text: "sector_hull(S(0), S(1))"},
			{Name: "fresh", Text: "λz:prod(num, num). fresh_context(«field»(z), 2, «letters», S)"},
			{Name: "gate", Text: "term_gate(λz:prod(num, num). b, " +
				"    λz:prod(num, num). Y, " +
				"    J, " +
				"    term_leaf(0), " +
				"    term_leaf(1))"},
			{Name: "probe", Text: "λz:prod(num, num). probe_tap(«field»(z), Y, J, depth_site(h))"},
			{Name: "bound", Text: "h * " +
				"(log(&card(F.carrier)) - log((&1 - σ) / σ)) * " +
				"min(sector_width(I₁, {depth_site(&1)}), sector_width(I₂, {depth_site(&1)})) * " +
				"(&2 * &N - real_sqrt(&2 * &N))"},
			{Name: "cost", Text: "term_list_cost(«U», " +
				"    «field», " +
				"    «valuation», " +
				"    «price», " +
				"    «fresh», " +
				"    «groups», " +
				"    S, " +
				"    «inputs», " +
				"    λj:num. «gate», " +
				"    λz:prod(num, num). λj:num. «probe»(z), " +
				"    1)"},
			{Name: "lower", Text: "λW:window_test. window_test_move(W, W.site, λj:num. &0, W.top)"},
			{Name: "mask", Text: "λW:window_test. window_test_mask(V, Z, W, 0)"},
			{Name: "tapped", Text: "λz:prod(num, num). " +
				"    cone_tap(«field»(z), «fresh»(z), «product», depth_site(&0))"},
			{Name: "before", Text: "λW:window_test. λz:prod(num, num). " +
				"    probe_cost(«field»(z), «price»(z), «fresh»(z), «mask»(W, z), «product»)"},
			{Name: "after", Text: "λW:window_test. λz:prod(num, num). " +
				"    probe_cost(«field»(z), «price»(z), «tapped»(z), «mask»(W, z), «product»)"},
			{Name: "actual", Text: "λW:window_test. λz:prod(num, num). " +
				"    probe_cost(«field»(z), " +
				"        «price»(z), " +
				"        window_test_body(«field»(z), W), " +
				"        «mask»(W, z), " +
				"        W.tapped(W.mask_leg(0)))"},
			{Name: "valid", Text: "λz:prod(num, num). " +
				"    tensor_functional(«field»(z), «valuation»(z), «price»(z))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			type index = Prod[Nat, Nat]
			type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
			unchanged := ctx.Lemma("∀T:window_test. "+
				"    window_test_move(T, T.site, T.mask_top, T.top) = T", func(a *Argument) {
				a.Do(ByInduction(window_product_formula.WindowTestData.Induct,
					Case(
						"The move copies every field of the record",
						Simp(Fwd(window_product_formula.WindowTestMoveDef)),
						Basic())))
			})
			transfer := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). ∀x y:real. ∀f g:(D → real).",
				Hypotheses: []string{
					"ultra_on(U)",
					"x ≤ y",
					"ultra_below(U, λi:D. y, f)",
					"{i:D | f(i) = g(i)} ∈ U",
				},
				Conclusion: "ultra_below(U, λi:D. x, g)",
			}, Opening(Simp(Fwd(probe_limit.UltraBelowDef)), func(
				a *Argument,
				U *Expr[Set[Set[D]]],
				x, y *Expr[Real],
				f, g *Arrow[D, Real],
				ultra, order, bound, agree Fact,
			) {
				e := a.FixAs[Real]("e")
				positive := a.Assume()
				pointwise := a.Have(
					"Lower the constant and replace the upper bound wherever the two functions agree",
					"∀i:D. y < f(i) + e ∧ f(i) = g(i) ⇒ x < g(i) + e",
					ByArith(order))
				a.Show(
					"The comparison set contains every common point of two large sets",
					By(
						ultra,
						bound.At(e),
						positive,
						agree,
						pointwise,
						ultrafilter.UltraLargeOfTwo.At(
							U,
							a.TermAs[Set[D]]("{i:D | y < f(i) + e}"),
							a.TermAs[Set[D]]("{i:D | f(i) = g(i)}"),
							a.TermAs[Set[D]]("{i:D | x < g(i) + e}"))))
			}))
			return ctx.Theorem(headline, func(
				a *Argument,
				H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
				p *Expr[Nat],
				t *Arrow[Nat, Real],
				V *Expr[Set[Set[Nat]]],
				Z *Arrow[Nat, WindowSystem[Nat]],
				C *Arrow[WindowTest, Real],
				K *Expr[FieldOps[Complex]],
				Θ *Expr[Set[Real]],
				X *Arrow[Nat, GroupOps[Nat]],
				S *Arrow[Nat, Prod[Real, Real]],
				Y *Expr[GroupOps[Nat]],
				b *Arrow2[Nat, Nat, Nat],
				J *Expr[Prod[Real, Real]],
				h *Expr[Real],
				F *Expr[FieldOps[Nat]],
				N *Expr[Nat],
				χ_1, χ_2, ψ *Arrow2[Nat, Nat, Nat],
				I_1, I_2 *Expr[Prod[Real, Real]],
				σ *Expr[Real],
				system, zeroCost, realize, inputs, abelian, finite, gate, between Fact,
				left, right, height, fieldOn, fieldFinite, dimension Fact,
				first, second, output, multiply, positive, small Fact,
				shareLeft, shareRight, insideLeft, insideRight, width, equalWidth, momenta Fact,
			) {
				zero, one, two := a.TermAs[Nat]("0"), a.TermAs[Nat]("1"), a.TermAs[Nat]("2")
				closure := a.Have(
					"The gate maps each pair of input letters into Y",
					"∀x y:num. x ∈ «letters»(0) ∧ y ∈ «letters»(1) ⇒ b(x, y) ∈ Y.carrier",
					By(gate, term_circuit.GateBiadditiveDef.At(X.Apply(zero), X.Apply(one), Y, b)))
				T, window := a.UnpackAs[WindowTest](
					GroupPremises(
						inputs,
						abelian,
						finite,
						closure,
						between,
						left,
						right,
						FreshGateTest.At[scalar](K, Θ, X, S, Y, b, J, h)),
					"T")
				parts := a.Conjuncts(
					window,
					"The test is admissible",
					"It has two inputs",
					"The alphabets are the carriers",
					"The sectors are the given sectors",
					"It has three legs",
					"The first leg reads the first letter",
					"The second leg reads the second letter",
					"The third leg reads the product",
					"All legs are at the origin",
					"The mask is unique",
					"There are no window probes",
					"The mask reads the third leg",
					"Its group is the output group",
					"Its sector is the hull",
					"It reads across J",
					"Its height is h",
					"The body adds the product leg to the fresh context")
				test, arity, letters, sectors, legs := parts[0], parts[1], parts[2], parts[3], parts[4]
				tapLeft, tapRight, product, sites := parts[5], parts[6], parts[7], parts[8]
				masks, windows, leg, group, hull, across, top, body :=
					parts[9], parts[10], parts[11], parts[12], parts[13], parts[14], parts[15], parts[16]
				active := a.Have(
					"Both inputs and the product leg are active",
					"0 < 2 ∧ 1 < 2 ∧ 2 < 3",
					ByArith())
				increment := a.Have(
					"The convolution lower bound holds for the mask increment",
					"«bound» ≤ C(T) - C(«lower»(T))",
					Derive(func(d *Argument) {
						d.Cases(d.TermAs[Bool]("&0 < h"))
						d.When(
							"A positive mask detects the convolution",
							func(r *Argument, raised Fact) {
								within := r.Have(
									"The hull contains both input sectors",
									"sector_within(S(0), «hull») ∧ sector_within(S(1), «hull»)",
									Simp(Fwd(plane_sector.SectorWithinDef), Fwd(term_circuit.SectorHullDef)),
									Simp(Fwd(pairs.Fst), Fwd(pairs.Snd)),
									By(real_sup_inf.MinLowerBound, real_sup_inf.MaxUpperBound))
								convolution := r.Have(
									"On every assignment the third leg codes the convolution",
									Statement{
										Binders:    "∀y:(num → num).",
										Hypotheses: []string{"y ∈ cone_assignments(window_test_body(K, T))"},
										Conclusion: "T.tapped(2, y) ∈ T.mask_group(0).carrier ∧ " +
											"ψ(T.tapped(2, y)) = field_convolution(F, N, χ₁(y(0)), χ₂(y(1)))",
									},
									Derive(func(s *Argument) {
										s.FixAs[Fun[Nat, Nat]]("y")
										s.Do(Simp(
											Fwd(cone_context.ConeAssignmentsDef),
											Fwd(window_product_formula.WindowTestBodyDef),
											Fwd(arity),
											Fwd(letters),
											Fwd(product),
											Fwd(group)))
										members := s.Have(
											"Every input word supplies two group elements",
											Statement{
												Hypotheses: []string{"y ∈ indexed_functions({i:num | i < 2}, λi:num. 0, «letters»)"},
												Conclusion: "y(0) ∈ «letters»(0) ∧ y(1) ∈ «letters»(1)",
											},
											Derive(func(u *Argument) {
												u.Show(
													"Read both active coordinates",
													ByIndex(u.Assume(), active))
											}))
										s.Show(
											"Apply the coding identity to these letters",
											By(members, multiply.At(s.TermAs[Nat]("y(0)"), s.TermAs[Nat]("y(1)"))))
									}))
								geometry := r.Have(
									"The mask and the two input sectors have the required shares and momentum inclusion",
									"sector_between(T.sector(0), T.mask_across(0), T.sector(1)) ∧ "+
										"sector_within(T.sector(0), T.mask_type(0)) ∧ "+
										"sector_within(T.sector(1), T.mask_type(0)) ∧ "+
										"σ ≤ gate_share(T.sector(0), T.sector(1), T.mask_across(0)) ∧ "+
										"σ ≤ gate_share(T.sector(1), T.sector(0), T.mask_across(0)) ∧ "+
										"sector_within(I₁, T.sector(0)) ∧ "+
										"sector_within(I₂, T.sector(1)) ∧ "+
										"fst(I₁) < snd(I₁) ∧ "+
										"snd(I₁) - fst(I₁) = snd(I₂) - fst(I₂) ∧ "+
										"(∀ξ ζ:(num → real). "+
										"    ξ ∈ momentum_cone(I₁) ∧ ζ ∈ momentum_cone(I₂) ∧ ξ(1) = ζ(1) ⇒ "+
										"    (λi:num. ξ(i) + ζ(i)) ∈ momentum_cone(T.mask_across(0)))",
									Simp(Fwd(sectors), Fwd(across), Fwd(hull)),
									By(between, within, shareLeft, shareRight, insideLeft, insideRight, width, equalWidth, momenta))
								coding := r.Have(
									"The two alphabets and the mask agree with the chosen codes and height",
									"T.alphabet(0) = «letters»(0) ∧ "+
										"T.alphabet(1) = «letters»(1) ∧ "+
										"T.mask_top(0) = h ∧ "+
										"vector_coding(F, 2 * N, T.mask_group(0), ψ)",
									Simp(Fwd(letters), Fwd(top), Fwd(group)),
									By(output))
								r.Show(
									"Apply convolution saturation at this height",
									By(
										zeroCost,
										fieldOn,
										fieldFinite,
										dimension,
										positive,
										small,
										raised,
										test,
										arity,
										geometry,
										first,
										second,
										coding,
										legs,
										tapLeft,
										tapRight,
										sites,
										masks,
										windows,
										leg,
										convolution,
										GateConvolutionSaturation.At(
											H, K, Θ, V, C, F, N, X.Apply(zero), X.Apply(one), χ_1, χ_2, ψ, T, I_1, I_2, σ, h)))
							})
						d.Otherwise(
							"At height zero both sides vanish",
							func(r *Argument, flat Fact) {
								atZero := r.Have(
									"The mask is already at height zero",
									"T.mask_top = (λj:num. &0)",
									Simp(Fwd(top)),
									ByArith(height, flat))
								r.Show(
									"Lowering the mask leaves the test unchanged",
									Simp(Rev(atZero), Fwd(unchanged)),
									ByArith(height, flat))
							})
					}))

				U := a.TermAs[Set[Set[index]]]("«U»")
				fields := a.TermAs[Fun[index, FieldOps[scalar]]]("«field»")
				valuation := a.TermAs[Fun2[index, scalar, Real]]("«valuation»")
				price := a.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»")
				limits := a.Have(
					"Rescaling gives a limit system of probes",
					"probe_limit_system(«U», «field», «valuation», «price»)",
					By(system, tensor_window.RescaledSystemLimit.At(H, p, t, V, Z)))
				large := a.Have(
					"The prices are tensor functionals on a large set",
					"ultra_on(«U») ∧ {z:prod(num, num) | «valid»(z)} ∈ «U»",
					By(limits, probe_limit.ProbeLimitSystemDef.At(U, fields, valuation, price)))
				comparison := a.Have(
					"The mask cost bounds the increment in the limit",
					"ultra_below(«U», λz:prod(num, num). C(T) - C(«lower»(T)), «actual»(T))",
					By(system, realize, test, masks, windows, WindowMaskIncrement.At(H, p, t, V, Z, C, K, Θ, T)))
				same := a.Have(
					"At a tensor functional the test body is the fresh context with its product leg",
					"∀z:prod(num, num). «valid»(z) ⇒ «actual»(T, z) = «after»(T, z)",
					Derive(func(d *Argument) {
						d.FixAs[index]("z")
						functional := d.Assume()
						ring := field.RingOn.Read(
							ultrametric_log_abs.LogAbsField.Read(tensor_functional.TensorFunctionalValuation.Read(functional)))
						d.Show(
							"Read the product at the masked leg and identify the body over this ring",
							Simp(Fwd(leg), Fwd(product)),
							By(body.At(d.TermAs[FieldOps[scalar]]("«field»(z)")), ring))
					}))
				agree := a.Have(
					"The agreement set contains the large functional domain",
					"{z:prod(num, num) | «actual»(T, z) = «after»(T, z)} ∈ «U»",
					By(large, same, ultrafilter.UltraOnDef, set_basic.SubsetDef))
				constant := a.TermAs[Fun[index, Real]]("λz:prod(num, num). «bound»")
				after, before := a.TermAs[Fun[index, Real]]("«after»(T)"), a.TermAs[Fun[index, Real]]("«before»(T)")
				lower := a.Have(
					"The lower bound passes to the mask on the tapped context",
					"ultra_below(«U», λz:prod(num, num). «bound», «after»(T))",
					By(
						large,
						increment,
						comparison,
						agree,
						At(
							ctx.AtTypeVars(transfer, TypeBinder.BindD[index]()),
							U,
							a.TermAs[Real]("«bound»"),
							a.TermAs[Real]("C(T) - C(«lower»(T))"),
							a.TermAs[Fun[index, Real]]("«actual»(T)"),
							after)))

				present := a.Have(
					"The mask at index zero is present",
					"0 < T.masks",
					ByArith(masks))
				origin := a.Have(
					"The product leg is at the origin",
					"T.site(2) = λi:num. &0",
					By(active, sites.At(two)))
				ceiling := a.Have(
					"The height is at least the depth of the origin",
					"max(&0, h) = h",
					Simp(Fwd(real_sup_inf.RealMaxDef)),
					By(height))
				reading := a.Have(
					"The mask restricts to a tap on its intervening sector",
					"probe_limit_across(«U», "+
						"    «field», "+
						"    «valuation», "+
						"    «price», "+
						"    λz:prod(num, num). T.mask_group(0), "+
						"    T.mask_type(0), "+
						"    T.mask_across(0), "+
						"    depth_site(T.site(T.mask_leg(0), 1)), "+
						"    λz:prod(num, num). "+
						"        probe_tap(«field»(z), "+
						"            T.mask_group(0), "+
						"            T.mask_across(0), "+
						"            depth_site(max(T.site(T.mask_leg(0), 1), T.mask_top(0)))), "+
						"    «mask»(T))",
					By(
						system,
						test,
						present,
						window_product_formula.WindowTestMaskAcross.At(H, p, t, V, Z, K, Θ, T, zero)))
				restricted := a.Simplified(
					reading,
					Fwd(group),
					Fwd(hull),
					Fwd(across),
					Fwd(leg),
					Fwd(origin),
					Fwd(top),
					Fwd(ceiling))
				target := a.TermAs[Fun[index, GroupOps[Nat]]]("λz:prod(num, num). Y")
				mask := a.TermAs[Fun[index, ConeProbe[scalar]]]("«mask»(T)")
				admissible := a.Have(
					"The mask is a probe on the hull",
					"probe_limit_on(«U», "+
						"    «field», "+
						"    «valuation», "+
						"    λz:prod(num, num). Y, "+
						"    λz:prod(num, num). «hull», "+
						"    «mask»(T))",
					By(
						restricted,
						probe_limit.ProbeLimitAcrossDef.At(
							U,
							fields,
							valuation,
							price,
							target,
							a.TermAs[Prod[Real, Real]]("«hull»"),
							J,
							a.TermAs[Fun[Nat, Real]]("depth_site(&0)"),
							a.TermAs[Fun[index, ConeProbe[scalar]]]("«probe»"),
							mask)))
				data := a.Have(
					"Each active input has a finite abelian group and positive sector width",
					"∀a:num. a < 2 ⇒ abelian_group_on(X(a)) ∧ finite(«letters»(a)) ∧ fst(S(a)) < snd(S(a))",
					By(inputs))
				supply := a.Have(
					"The fresh letters supply their product and adding its leg cannot increase the mask cost",
					"probe_limit_tempered(«U», "+
						"    «field», "+
						"    «valuation», "+
						"    «price», "+
						"    «fresh», "+
						"    λz:prod(num, num). Y, "+
						"    «hull», "+
						"    λz:prod(num, num). «product») ∧ "+
						"probe_limit_supplied(«U», "+
						"    «field», "+
						"    «valuation», "+
						"    «price», "+
						"    «fresh», "+
						"    λz:prod(num, num). probe_tap(«field»(z), Y, «hull», depth_site(&0)), "+
						"    λz:prod(num, num). «product») ∧ "+
						"ultra_below(«U», «after»(T), «before»(T))",
					By(
						limits,
						data,
						abelian,
						finite,
						closure,
						admissible,
						FreshProductMask.At(U, fields, valuation, price, X, S, Y, b, mask)))
				taps := a.Have(
					"The fresh context has tempered coordinate readings",
					"probe_limit_context(«U», «field», «valuation», «fresh») ∧ "+
						"(∀m:num. "+
						"    m < 2 ⇒ "+
						"    probe_limit_tempered(«U», "+
						"        «field», "+
						"        «valuation», "+
						"        «price», "+
						"        «fresh», "+
						"        «groups»(m), "+
						"        S(m), "+
						"        «inputs»(m)))",
					By(limits, data, FreshInputTaps.At(U, fields, valuation, price, two, X, S)))
				full := a.Have(
					"The entire index set is large",
					"𝕌 ∈ «U»",
					BySets(large, ultrafilter.UltraOnDef.At(U)))
				formed := a.Have(
					"The two active leaves support the biadditive gate",
					"term_formed(«U», «groups», S, {m:num | m < 2}, «gate»)",
					Simp(
						Fwd(term_circuit.TermGroupDef),
						Fwd(term_circuit.TermSectorDef),
						Fwd(term_circuit.TermFormedDef)),
					BySets(full, active, data.At(zero), data.At(one), between, abelian, finite, gate))
				upper := a.Have(
					"The gate reading covers the mask in the fresh context",
					"ultra_below(«U», «before»(T), «cost»)",
					By(
						limits,
						taps,
						formed,
						supply,
						restricted,
						GateMaskCost.At(
							U,
							fields,
							valuation,
							price,
							a.TermAs[Fun[index, ConeContext[scalar]]]("«fresh»"),
							a.TermAs[Fun2[Nat, index, GroupOps[Nat]]]("«groups»"),
							S,
							a.TermAs[Fun3[Nat, index, Fun[Nat, Nat], Nat]]("«inputs»"),
							a.TermAs[Fun3[index, Nat, Nat, Nat]]("λz:prod(num, num). b"),
							target,
							J,
							h,
							mask)))
				fresh := a.Have(
					"Removing the extra product leg preserves the lower bound",
					"ultra_below(«U», λz:prod(num, num). «bound», «before»(T))",
					By(large, lower, supply, probe_limit.UltraBelowTransitive.At(U, constant, after, before)))
				a.Show(
					"Compare the lower bound with the cost of the gate reading",
					By(
						large,
						fresh,
						upper,
						probe_limit.UltraBelowTransitive.At(U, constant, before, a.TermAs[Fun[index, Real]]("«cost»"))))
			})
		}),
})}
