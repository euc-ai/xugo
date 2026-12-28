package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPacketTapCost expresses the net cost of a single unmarked packet as
// the increment from tapping its output on the frame, in batch and root
// sector units. The pile restricts assignments to the frame variables,
// where the assignments are already padded by zero.
var RawPacketTapCost = rawPacketTapCostThm{family.Add(registry.ProofEntry{
	Name: "RawPacketTapCost",
	Key:  "prop_2f12a312c237188a",
	Build: family.Sections(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀f:((num → complex) → num). " +
			"∀h:real.",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"window_test_on(K, Θ, «frame»)",
			"«frame».masks = 0",
			"«frame».windows = 0",
			"B.markers = 0",
		},
		Conclusion: "window_test_on(K, Θ, «direct») ∧ " +
			"«direct».masks = 0 ∧ " +
			"«direct».windows = 0 ∧ " +
			"window_test_on(K, Θ, «reading») ∧ " +
			"C(«reading») = C(«direct») ∧ " +
			"packet_net_cost(C, " +
			"    K, " +
			"    Θ, " +
			"    x, " +
			"    G, " +
			"    δ, " +
			"    μ, " +
			"    1, " +
			"    λα:num. B, " +
			"    1, " +
			"    λj:num. λy:(num → num → complex). f(y(0)), " +
			"    λj:num. h) = " +
			"(C(«direct») - C(«frame»)) / " +
			"(&calibration_batch(G) * sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)}))",
		Abbrev: Abbrev{
			{Name: "tap", Text: "window_test_taps(T, 1, λj:num. f, λj:num. h)"},
			{Name: "frame", Text: "packet_frame(K, Θ, x, G, δ, μ, B)"},
			{Name: "output", Text: "packet_output(K, Θ, x, G, δ, μ, B)"},
			{Name: "label", Text: "λy:(num → num). f(«output»(y))"},
			{Name: "marked", Text: "packet_test(K, Θ, x, G, δ, μ, B, calibration_marker_top(G))"},
			{Name: "padding", Text: "λy:(num → num). λi:num. COND(i < window_test_arity(«frame»), y(i), 0)"},
			{Name: "reading", Text: "packet_reading(K, " +
				"    Θ, " +
				"    x, " +
				"    G, " +
				"    δ, " +
				"    μ, " +
				"    1, " +
				"    λα:num. B, " +
				"    calibration_marker_top(G), " +
				"    1, " +
				"    λj:num. λy:(num → num → complex). f(y(0)), " +
				"    λj:num. h)"},
			{Name: "direct", Text: "window_test_taps(«frame», 1, λj:num. «label», λj:num. h)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			padded := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(complex). ∀T:window_test. ∀y:(num → num).",
				Hypotheses: []string{
					"y ∈ cone_assignments(window_test_body(K, T))",
				},
				Conclusion: "(λi:num. COND(i < T.arity, y(i), 0)) = y",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[Complex]],
					T *Expr[WindowTest],
					y *Arrow[Nat, Nat],
					assignment Fact,
				) {
					a.Show(
						"An assignment is zero outside the test variables",
						BySets(a.Simplified(
							assignment,
							Fwd(cone_context.ConeAssignmentsDef),
							Fwd(window_product_formula.WindowTestBodyDef),
							Fwd(indexed_functions.IndexedFunctionsDef))))
				})

			sameCost := ctx.Lemma(Statement{
				Binders: "∀H:(site_tensor(complex, num → real) → real). " +
					"∀K:field_ops(complex). " +
					"∀Θ:set(real). " +
					"∀V:set(set(num)). " +
					"∀C:(window_test → real). " +
					"∀T U:window_test.",
				Hypotheses: []string{
					"window_zero_cost(H, K, Θ, V, C)",
					"window_test_on(K, Θ, T)",
					"T.masks = 0",
					"T.windows = 0",
					"U.arity = T.arity",
					"U.alphabet = T.alphabet",
					"U.sector = T.sector",
					"U.legs = T.legs",
					"U.site = T.site",
					"U.masks = 0",
					"U.windows = 0",
					"∀j:num. ∀y:(num → num). " +
						"    j < T.legs ∧ y ∈ cone_assignments(window_test_body(K, U)) ⇒ U.tapped(j, y) = T.tapped(j, y)",
				},
				Conclusion: "window_test_on(K, Θ, U) ∧ C(U) = C(T)",
			},
				func(
					a *Argument,
					H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
					K *Expr[FieldOps[Complex]],
					Θ *Expr[Set[Real]],
					V *Expr[Set[Set[Nat]]],
					C *Arrow[WindowTest, Real],
					T, U *Expr[WindowTest],
					zero, test, noMasks, noWindows, arity, alphabet, sector, legs, site, emptyMasks, emptyWindows, taps Fact) {
					id := a.TermAs[Fun[Nat, Nat]]("λi:num. i")
					permutes := a.Have(
						"The identity permutes each index set",
						"∀n:num. "+
							"    injective_on({i:num | i < n}, λi:num. i) ∧ "+
							"    image(λi:num. i, {i:num | i < n}) = {i:num | i < n}",
						Simp(Fwd(functions.InjectiveOnDef)),
						BySets())
					labels := a.Have(
						"Restricting to the variables of T leaves each label unchanged",
						Statement{
							Binders:    "∀j:num. ∀y:(num → num).",
							Hypotheses: []string{"j < T.legs", "y ∈ cone_assignments(window_test_body(K, U))"},
							Conclusion: "U.tapped(j, y) = T.tapped(j, λi:num. COND(i < T.arity, y(i), 0))",
						},
						Derive(func(b *Argument) {
							j := b.FixAs[Nat]("j")
							y := b.FixAs[Fun[Nat, Nat]]("y")
							inside := b.Assume()
							restricted := b.Have(
								"The assignment is already padded",
								"(λi:num. COND(i < U.arity, y(i), 0)) = y",
								By(inside, At(padded, K, U, y)))
							b.Show(
								"The two labels agree on this assignment",
								arity.RwRev(),
								restricted.Rw(),
								By(inside, taps.At(j, y)))
						}))
					empty := a.Have(
						"There are no mask or window indices",
						"∀j:num. ¬(j < T.masks) ∧ ¬(j < T.windows)",
						ByArith(noMasks, noWindows))
					a.Show(
						"Identify the two tests by the identity on variables, legs and readings",
						By(
							zero,
							test,
							noMasks,
							emptyMasks,
							noWindows,
							emptyWindows,
							alphabet,
							site,
							sector,
							arity,
							legs,
							labels,
							empty,
							permutes,
							window_product_formula.WindowTestRenumbering.At(H, K, Θ, V, C, T, U, id, id, id, id)))
				})

			tapOn := ctx.Lemma(Statement{
				Binders: "∀K:field_ops(complex). ∀Θ:set(real). ∀T:window_test. ∀f:((num → num) → num). ∀h:real.",
				Hypotheses: []string{
					"window_test_on(K, Θ, T)",
					"T.masks = 0",
					"T.windows = 0",
				},
				Conclusion: "window_test_on(K, Θ, «tap») ∧ «tap».masks = 0 ∧ «tap».windows = 0",
			},
				func(
					a *Argument,
					K *Expr[FieldOps[Complex]],
					Θ *Expr[Set[Real]],
					T *Expr[WindowTest],
					f *Arrow[Fun[Nat, Nat], Nat],
					h *Expr[Real],
					test, noMasks, noWindows Fact) {
					initial := a.Have(
						"The original legs form an initial segment",
						"∀j:num. j < T.legs ⇒ j < T.legs + 1",
						ByArith())
					conditions := testConditions(a, test)
					a.Show(
						"Adding one tap preserves admissibility and creates no readings",
						SplitConjAll(
							Case(
								"The expanded test is admissible",
								Unfold(window_product_formula.WindowTestOnDef),
								SplitConjAll(
									Case(
										"The variables are unchanged",
										Simp(Fwd(WindowTestTapsDef)),
										By(conditions[0])),
									Case(
										"The new leg lies on the vertical",
										Simp(Fwd(WindowTestTapsDef)),
										By(conditions[1], plane_sector.DepthSiteInPlane.At(h))),
									Case(
										"The original legs still distinguish assignments",
										Simp(
											Fwd(WindowTestTapsDef),
											Fwd(cone_context.ConeAssignmentsDef),
											Fwd(window_product_formula.WindowTestBodyDef)),
										Derive(func(b *Argument) {
											separates := b.Simplified(
												conditions[2],
												Fwd(cone_context.ConeAssignmentsDef),
												Fwd(window_product_formula.WindowTestBodyDef))
											x := b.FixAs[Fun[Nat, Nat]]("x")
											y := b.FixAs[Fun[Nat, Nat]]("y")
											pair := b.Conjuncts(
												b.Assume(),
												"The first assignment",
												"The second assignment",
												"Their expanded lists of labels agree")
											agree := b.Have(
												"Restrict the agreement to the original legs",
												"∀j:num. j < T.legs ⇒ T.tapped(j, x) = T.tapped(j, y)",
												By(initial, pair[2]))
											b.Show(
												"Separation in T gives equality",
												By(agree, pair[0], pair[1], separates.At(x, y)))
										})),
									Case(
										"There is no mask to check",
										Simp(Fwd(WindowTestTapsDef)),
										noMasks.Rw(),
										Simp(Fwd(nat_order.LessThanZeroClause)),
										Basic()),
									Case(
										"There is no window to check",
										Simp(Fwd(WindowTestTapsDef)),
										noWindows.Rw(),
										Simp(Fwd(nat_order.LessThanZeroClause)),
										Basic()))),
							Case(
								"The mask count stays zero",
								Simp(Fwd(WindowTestTapsDef)),
								By(noMasks)),
							Case(
								"The window count stays zero",
								Simp(Fwd(WindowTestTapsDef)),
								By(noWindows))))
				})

			singleton := ctx.Lemma("∀T:window_test. window_test_pile(1, λi:num. T) = T",
				func(a *Argument, T *Expr[WindowTest]) {
					a.Do(
						Simp(
							Fwd(window_product_formula.WindowTestData.Ext),
							Fwd(nat_arith.OneIsSucZero),
							Fwd(WindowTestPileDef),
							Fwd(WindowTestJoinDef),
							Fwd(nat_arith.AddLeftZeroClause),
							Fwd(nat_order.LessThanZeroClause)),
						Simp(Fwd(nat_monus.Sub)),
						Basic(),
					)
				})
			reading := ctx.Lemma("∀K:field_ops(complex). "+
				"∀Θ:set(real). "+
				"∀x:real. "+
				"∀G:num. "+
				"∀δ:complex. "+
				"∀μ:(num → num → num → complex). "+
				"∀B:tree_packet. "+
				"∀f:((num → complex) → num). "+
				"∀h:real. "+
				"    «reading» = "+
				"    window_test_taps(«marked», 1, λj:num. λy:(num → num). «label»(«padding»(y)), λj:num. h)",
				func(
					a *Argument,
					K *Expr[FieldOps[Complex]],
					Θ *Expr[Set[Real]],
					x *Expr[Real],
					G *Expr[Nat],
					δ *Expr[Complex],
					μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
					B *Expr[TreePacket],
					f *Arrow[Fun[Nat, Complex], Nat],
					h *Expr[Real],
				) {
					a.Do(
						Simp(
							Fwd(PacketReadingDef),
							Fwd(PacketPileDef),
							Fwd(singleton),
							Fwd(PileOutputDef),
							Fwd(WindowTestPileDef),
							Fwd(nat_arith.AddLeftZeroClause)),
						Simp(Fwd(nat_arith.OneIsSucZero), Fwd(nat_order.ZeroLessThanSuc)),
						Basic(),
					)
				})
			return ctx.Theorem(headline,
				func(
					a *Argument,
					H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
					K *Expr[FieldOps[Complex]],
					Θ *Expr[Set[Real]],
					V *Expr[Set[Set[Nat]]],
					C *Arrow[WindowTest, Real],
					x *Expr[Real],
					G *Expr[Nat],
					δ *Expr[Complex],
					μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
					B *Expr[TreePacket],
					f *Arrow[Fun[Nat, Complex], Nat],
					h *Expr[Real],
					zero, frameOn, noMasks, noWindows, unmarked Fact) {
					frame := a.TermAs[WindowTest]("«frame»")
					direct := a.TermAs[WindowTest]("«direct»")
					packet := a.TermAs[WindowTest]("«reading»")
					label := a.TermAs[Fun[Fun[Nat, Nat], Nat]]("«label»")
					valid := a.Have(
						"Tap the output directly on the frame",
						"window_test_on(K, Θ, «direct») ∧ «direct».masks = 0 ∧ «direct».windows = 0",
						By(frameOn, noMasks, noWindows, At(tapOn, K, Θ, frame, label, h)))
					fields := a.Have(
						"With no markers the packet has the same variables and sites and no readings",
						"«reading».arity = «direct».arity ∧ "+
							"«reading».alphabet = «direct».alphabet ∧ "+
							"«reading».sector = «direct».sector ∧ "+
							"«reading».legs = «direct».legs ∧ "+
							"«reading».site = «direct».site ∧ "+
							"«reading».masks = 0 ∧ "+
							"«reading».windows = 0",
						Simp(Fwd(reading), Fwd(WindowTestTapsDef), Fwd(PacketTestDef)),
						ByArith(unmarked))
					taps := a.Have(
						"The packet and the frame with its new tap have the same labels",
						Statement{
							Binders:    "∀j:num. ∀y:(num → num).",
							Hypotheses: []string{"j < «direct».legs", "y ∈ cone_assignments(window_test_body(K, «reading»))"},
							Conclusion: "«reading».tapped(j, y) = «direct».tapped(j, y)",
						},
						Derive(func(b *Argument) {
							b.FixAs[Nat]("j")
							y := b.FixAs[Fun[Nat, Nat]]("y")
							inside := b.Assume()
							arity := b.Have(
								"The packet uses exactly the frame variables",
								"«reading».arity = «frame».arity",
								Simp(Fwd(reading), Fwd(WindowTestTapsDef), Fwd(PacketTestDef)),
								Basic())
							restrict := b.Have(
								"The pile restriction fixes this assignment",
								"«padding»(y) = y",
								arity.RwRev(),
								By(inside, At(padded, K, packet, y)))
							b.Do(Simp(Fwd(reading), Fwd(WindowTestTapsDef), Fwd(PacketTestDef)))
							b.Cases(b.TermAs[Bool]("j < «frame».legs"))
							b.When(
								"An original leg reads the frame label",
								func(c *Argument, old Fact) { c.Do(By(old)) })
							b.Otherwise(
								"The last leg reads the output of the same assignment",
								func(c *Argument, last Fact) { c.Do(By(last, restrict)) })
						}))
					equal := a.Have(
						"The packet reading costs as much as the directly tapped frame",
						"window_test_on(K, Θ, «reading») ∧ C(«reading») = C(«direct»)",
						By(zero, valid, fields, taps, At(sameCost, H, K, Θ, V, C, direct, packet)))
					capacity := a.Have(
						"There are no marker capacities to deduct",
						"packet_capacity(x, G, B) = &0",
						Simp(Fwd(PacketCapacityDef)),
						unmarked.Rw(),
						Simp(Fwd(real_sum.BelowClauses)),
						Basic())
					a.Show(
						"Subtract the frame cost and divide by the batch size and root mass",
						Simp(Fwd(PacketNetCostDef), Fwd(singleton), Rev(real_sum.ConstBelow)),
						ByArith(valid, equal, capacity))
				})
		}),
})}

// orderedWindowLimits passes comparison on a large set to the two limiting costs.
func orderedWindowLimits(ctx *Script) *GoalStackNode {
	return ctx.Lemma(Statement{
		Binders: "∀U:set(set(D)). ∀S:set(D). ∀f g:(D → real). ∀a b:real.",
		Hypotheses: []string{
			"ultra_on(U)",
			"S ∈ U",
			"ultra_equal(U, f, λi:D. a)",
			"ultra_equal(U, g, λi:D. b)",
			"∀i:D. i ∈ S ⇒ f(i) ≤ g(i)",
		},
		Conclusion: "a ≤ b",
	},
		func(
			arg *Argument,
			U *Expr[Set[Set[D]]],
			S *Expr[Set[D]],
			f, g *Arrow[D, Real],
			a, b *Expr[Real],
			proper, large, first, second, order Fact) {
			close := arg.Have(
				"The two approximation errors bound the excess",
				"∀e:real. &0 < e ⇒ a - b < &2 * e",
				Derive(func(c *Argument) {
					c.FixAs[Real]("e")
					positive := c.Assume()
					left := c.Have(
						"The first value is near its limit on a large set",
						"{i:D | |f(i) - a| < e} ∈ U",
						By(positive, first, probe_limit.UltraEqualDef.At(U, f, c.TermAs[Fun[D, Real]]("λi:D. a"))))
					right := c.Have(
						"The second value is near its limit on a large set",
						"{i:D | |g(i) - b| < e} ∈ U",
						By(positive, second, probe_limit.UltraEqualDef.At(U, g, c.TermAs[Fun[D, Real]]("λi:D. b"))))
					i, near := c.ObtainAs[D](
						"Some index in S gives both approximations: three large sets share an index",
						"∃i:D. i ∈ S ∧ |f(i) - a| < e ∧ |g(i) - b| < e",
						By(
							proper,
							large,
							left,
							right,
							ultrafilter.UltraCommonIndex.At(
								U,
								S,
								c.TermAs[Set[D]]("{i:D | |f(i) - a| < e}"),
								c.TermAs[Set[D]]("{i:D | |g(i) - b| < e}"))))
					c.Show(
						"Compare the two values there",
						ByArith(near, order.At(i)))
				}))
			arg.Show(
				"Half of a positive excess would contradict this bound",
				ByArith(close.At(arg.TermAs[Real]("(a - b) / &2"))))
		})

}

// RawPacketLiteralDominates bounds the net cost of any label of a single
// unmarked output by the cost of its literal code at the same depth. On
// each assignment the code recovers the output. Compare the tapped
// bodies in a common system before passing to the two limiting costs.
var RawPacketLiteralDominates = rawPacketLiteralDominatesThm{family.Add(registry.ProofEntry{
	Name: "RawPacketLiteralDominates",
	Key:  "prop_ccec2b68e21df9e8",
	Build: family.Sections(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀f:((num → complex) → num). " +
			"∀h:real.",
		Hypotheses: []string{
			"window_zero_cost(H, E, Θ, V, C)",
			"window_test_on(E, Θ, «frame»)",
			"«frame».masks = 0",
			"«frame».windows = 0",
			"∀y:(num → num). y ∈ «assignments» ⇒ «output»(y) ∈ batch_vectors(E, calibration_batch(G))",
			"B.markers = 0",
			"&0 < «mass»",
		},
		Conclusion: "«charge»(f) ≤ «charge»(«literal»)",
		Abbrev: Abbrev{
			{Name: "domain", Text: "cone_assignments(window_test_body(E, T))"},
			{Name: "tap", Text: "λu:((num → num) → num). window_test_taps(T, 1, λj:num. u, λj:num. h)"},
			{Name: "points", Text: "{i:D | tensor_functional(K(i), ν(i), p(i))}"},
			{Name: "value", Text: "λu:((num → num) → num). λi:D. " +
				"    cone_value(K(i), p(i), window_test_body(K(i), «tap»(u)))"},
			{Name: "system", Text: "λZ:(num → window_system(num)). rescaled_system(V, Z)"},
			{Name: "baseValue", Text: "λZ:(num → window_system(num)). λW:window_test. λz:prod(num, num). " +
				"    cone_value(window_field(«system»(Z), z), " +
				"        window_price(«system»(Z), z), " +
				"        window_test_body(window_field(«system»(Z), z), W))"},
			{Name: "frame", Text: "packet_frame(E, Θ, x, G, δ, μ, B)"},
			{Name: "output", Text: "packet_output(E, Θ, x, G, δ, μ, B)"},
			{Name: "literal", Text: "literal_code(E, calibration_batch(G))"},
			{Name: "charge", Text: "λu:((num → complex) → num). " +
				"    packet_net_cost(C, " +
				"        E, " +
				"        Θ, " +
				"        x, " +
				"        G, " +
				"        δ, " +
				"        μ, " +
				"        1, " +
				"        λα:num. B, " +
				"        1, " +
				"        λj:num. λy:(num → num → complex). u(y(0)), " +
				"        λj:num. h)"},
			{Name: "mass", Text: "&calibration_batch(G) * " +
				"sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)})"},
			{Name: "outputTest", Text: "λu:((num → complex) → num). " +
				"    window_test_taps(«frame», 1, λj:num. λy:(num → num). u(«output»(y)), λj:num. h)"},
			{Name: "assignments", Text: "cone_assignments(window_test_body(E, «frame»))"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			orderedLimits := orderedWindowLimits(ctx)

			inSystem := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). " +
					"∀K:(D → field_ops(A)). " +
					"∀ν:(D → A → real). " +
					"∀p:(D → site_tensor(A, num → real) → real). " +
					"∀E:field_ops(complex). " +
					"∀Θ:set(real). " +
					"∀T:window_test. " +
					"∀f g:((num → num) → num). " +
					"∀h a b:real.",
				Hypotheses: []string{
					"probe_limit_system(U, K, ν, p)",
					"window_test_on(E, Θ, T)",
					"∀x y:(num → num). x ∈ «domain» ∧ y ∈ «domain» ∧ g(x) = g(y) ⇒ f(x) = f(y)",
					"ultra_equal(U, «value»(f), λi:D. a)",
					"ultra_equal(U, «value»(g), λi:D. b)",
				},
				Conclusion: "a ≤ b",
			},
				func(
					arg *Argument,
					U *Expr[Set[Set[D]]],
					K *Arrow[D, FieldOps[A]],
					ν *Arrow2[D, A, Real],
					p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
					E *Expr[FieldOps[Complex]],
					Θ *Expr[Set[Real]],
					T *Expr[WindowTest],
					f, g *Arrow[Fun[Nat, Nat], Nat],
					h, a, b *Expr[Real],
					system, test, determines, first, second Fact) {
					large := arg.Have(
						"The prices are tensor functionals on a large set",
						"ultra_on(U) ∧ «points» ∈ U",
						By(system, probe_limit.ProbeLimitSystemDef.At(U, K, ν, p)))
					pointwise := arg.Have(
						"Compare the two bodies at each of these indices",
						"∀i:D. i ∈ «points» ⇒ «value»(f, i) ≤ «value»(g, i)",
						Derive(func(c *Argument) {
							i := c.FixAs[D]("i")
							functional := c.Assume()
							scalar := K.Apply(i)
							valuation := c.TermAs[Fun[A, Real]]("ν(i)")
							price := c.TermAs[Fun[SiteTensor[A, Fun[Nat, Real]], Real]]("p(i)")
							field := c.Have(
								"The coefficients at this index lie in a field",
								"field_on(K(i))",
								By(
									functional,
									tensor_functional.TensorFunctionalValuation.At(scalar, valuation, price),
									ultrametric_log_abs.UltrametricLogAbs.At(scalar, valuation)))
							assignments := c.Have(
								"The assignments are independent of the scalar field",
								"cone_assignments(window_test_body(K(i), T)) = «domain»",
								Simp(Fwd(cone_context.ConeAssignmentsDef), Fwd(window_product_formula.WindowTestBodyDef)),
								Basic())
							c.Show(
								"The determining relation gives the order of tap values",
								By(
									functional,
									field,
									test,
									assignments,
									determines,
									WindowTestBodyOn.At(scalar, valuation, E, Θ, T),
									WindowTapOrder.At(scalar, valuation, price, T, f, g, h)))
						}))
					arg.Show(
						"Pass the comparison to the limits",
						By(
							large,
							first,
							second,
							pointwise,
							At(
								orderedLimits,
								U,
								arg.TermAs[Set[D]]("«points»"),
								arg.TermAs[Fun[D, Real]]("«value»(f)"),
								arg.TermAs[Fun[D, Real]]("«value»(g)"),
								a,
								b)))
				})

			costOrder := ctx.Lemma(Statement{
				Binders: "∀H:(site_tensor(complex, num → real) → real). " +
					"∀E:field_ops(complex). " +
					"∀Θ:set(real). " +
					"∀V:set(set(num)). " +
					"∀C:(window_test → real). " +
					"∀T:window_test. " +
					"∀f g:((num → num) → num). " +
					"∀h:real.",
				Hypotheses: []string{
					"window_zero_cost(H, E, Θ, V, C)",
					"window_test_on(E, Θ, T)",
					"∀x y:(num → num). x ∈ «domain» ∧ y ∈ «domain» ∧ g(x) = g(y) ⇒ f(x) = f(y)",
					"window_test_on(E, Θ, «tap»(f))",
					"window_test_on(E, Θ, «tap»(g))",
					"T.masks = 0",
					"T.windows = 0",
				},
				Conclusion: "C(«tap»(f)) ≤ C(«tap»(g))",
			},
				func(
					a *Argument,
					H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
					E *Expr[FieldOps[Complex]],
					Θ *Expr[Set[Real]],
					V *Expr[Set[Set[Nat]]],
					C *Arrow[WindowTest, Real],
					T *Expr[WindowTest],
					f, g *Arrow[Fun[Nat, Nat], Nat],
					h *Expr[Real],
					zero, test, determines, first, second, noMasks, noWindows Fact) {
					_, Z, realized := a.Obtain2As[Fun[Nat, Real], Fun[Nat, WindowSystem[Nat]]](
						"Realize both costs in the same system",
						"∃t:(num → real). ∃Z:(num → window_system(num)). "+
							"    rescaled_limit_system(H, 2, t, V, Z) ∧ "+
							"    rescaled_scale(V, t, &0) ∧ "+
							"    probe_limit_system(«system»(Z).filter, "+
							"        window_field(«system»(Z)), "+
							"        window_valuation(«system»(Z)), "+
							"        window_price(«system»(Z))) ∧ "+
							"    (∀T:window_test. "+
							"        window_test_on(E, Θ, T) ⇒ "+
							"        ultra_equal(«system»(Z).filter, window_test_values(V, Z, T), λz:prod(num, num). C(T)))",
						By(zero, WindowZeroCostRealization.At(H, E, Θ, V, C)))
					limit := a.Have(
						"A test with one more tap still has no reading probes",
						Statement{
							Binders:    "∀u:((num → num) → num).",
							Hypotheses: []string{"window_test_on(E, Θ, «tap»(u))"},
							Conclusion: "ultra_equal(«system»(Z₀).filter, " +
								"    «baseValue»(Z₀, «tap»(u)), " +
								"    λz:prod(num, num). C(«tap»(u)))",
						},
						Derive(func(b *Argument) {
							b.FixAs[Fun[Fun[Nat, Nat], Nat]]("u")
							valid := b.Assume()
							empty := b.Have(
								"The lists of masks and windows are unchanged",
								"«tap»(u).masks = 0 ∧ «tap»(u).windows = 0",
								Simp(Fwd(WindowTestTapsDef)),
								By(noMasks, noWindows))
							b.Show(
								"Only the body value contributes to the limit",
								By(empty, realized, valid, WindowTestBareValue.At(V, Z, b.TermAs[WindowTest]("«tap»(u)"))))
						}))
					type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
					a.Show(
						"Compare the body values in this realization",
						By(
							realized,
							test,
							determines,
							first,
							second,
							limit.At(f),
							limit.At(g),
							At(ctx.AtTypeVars(
								inSystem,
								TypeBinder.BindA[scalar](),
								TypeBinder.BindD[Prod[Nat, Nat]]()),
								a.TermAs[Set[Set[Prod[Nat, Nat]]]]("«system»(Z₀).filter"),
								a.TermAs[Fun[Prod[Nat, Nat], FieldOps[scalar]]](
									"window_field(«system»(Z₀))"),
								a.TermAs[Fun2[Prod[Nat, Nat], scalar, Real]](
									"window_valuation(«system»(Z₀))"),
								a.TermAs[Fun2[Prod[Nat, Nat], SiteTensor[scalar, Fun[Nat, Real]], Real]](
									"window_price(«system»(Z₀))"),
								E,
								Θ,
								T,
								f,
								g,
								h,
								a.TermAs[Real]("C(«tap»(f))"),
								a.TermAs[Real]("C(«tap»(g))"))))
				})

			return ctx.Theorem(headline,
				func(
					a *Argument,
					H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
					E *Expr[FieldOps[Complex]],
					Θ *Expr[Set[Real]],
					V *Expr[Set[Set[Nat]]],
					C *Arrow[WindowTest, Real],
					x *Expr[Real],
					G *Expr[Nat],
					δ *Expr[Complex],
					μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
					B *Expr[TreePacket],
					f *Arrow[Fun[Nat, Complex], Nat],
					h *Expr[Real],
					zero, test, masks, windows, vectors, unmarked, positive Fact) {
					frame := a.TermAs[WindowTest]("«frame»")
					literal := a.TermAs[Fun[Fun[Nat, Complex], Nat]]("«literal»")
					host := a.Have(
						"The zero-scale cost is over a number field",
						"nf_host(E)",
						By(zero, window_product_formula.WindowZeroCostDef.At(H, E, Θ, V, C)))
					determines := a.Have(
						"The literal code recovers the output and hence its label",
						Statement{
							Binders: "∀y z:(num → num).",
							Hypotheses: []string{
								"y ∈ «assignments»",
								"z ∈ «assignments»",
								"«literal»(«output»(y)) = «literal»(«output»(z))",
							},
							Conclusion: "f(«output»(y)) = f(«output»(z))",
						},
						Derive(func(b *Argument) {
							b.FixAs[Fun[Nat, Nat]]("y")
							b.FixAs[Fun[Nat, Nat]]("z")
							same := b.Assume()
							b.Show(
								"Use injectivity on the two batch vectors",
								By(
									host,
									same,
									vectors,
									LiteralCodeInjective.At(
										E,
										b.TermAs[Nat]("calibration_batch(G)"),
										b.TermAs[Fun[Nat, Complex]]("«output»(y)"),
										b.TermAs[Fun[Nat, Complex]]("«output»(z)"))))
						}))
					normalized := a.Have(
						"Each label gives an admissible direct tap with the same background and scale",
						"∀u:((num → complex) → num). "+
							"    window_test_on(E, Θ, «outputTest»(u)) ∧ "+
							"    «charge»(u) = (C(«outputTest»(u)) - C(«frame»)) / «mass»",
						Derive(func(b *Argument) {
							u := b.FixAs[Fun[Fun[Nat, Complex], Nat]]("u")
							b.Show(
								"Remove the empty marker list",
								By(zero, test, masks, windows, unmarked, RawPacketTapCost.At(H, E, Θ, V, C, x, G, δ, μ, B, u, h)))
						}))
					ordered := a.Have(
						"On the frame the literal tap costs at least as much",
						"C(«outputTest»(f)) ≤ C(«outputTest»(«literal»))",
						By(
							zero,
							test,
							masks,
							windows,
							determines,
							normalized.At(f),
							normalized.At(literal),
							At(
								costOrder,
								H,
								E,
								Θ,
								V,
								C,
								frame,
								a.TermAs[Fun[Fun[Nat, Nat], Nat]]("λy:(num → num). f(«output»(y))"),
								a.TermAs[Fun[Fun[Nat, Nat], Nat]]("λy:(num → num). «literal»(«output»(y))"),
								h)))
					a.Show(
						"Subtract the common background and divide by the positive mass",
						ByArith(ordered, positive, normalized.At(f), normalized.At(literal)))
				})
		}),
})}
