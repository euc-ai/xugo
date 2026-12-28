package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPacketTapLimit realizes the normalized cost of a single output
// label in the same system as the shadow. The frame and its tap both
// have empty lists of reading probes.
var RawPacketTapLimit = rawPacketTapLimitThm{family.Add(registry.ProofEntry{
	Name: "RawPacketTapLimit",
	Key:  "prop_1e9a81b1b0c1ac79",
	Build: family.Sections(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀Z:(num → window_system(num)). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀f:((num → complex) → num). " +
			"∀h:real.",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"ultra_on(«U»)",
			"∀T:window_test. " +
				"    window_test_on(K, Θ, T) ⇒ " +
				"    ultra_equal(«U», window_test_values(V, Z, T), λz:prod(num, num). C(T))",
			"window_test_on(K, Θ, «frame»)",
			"«frame».masks = 0",
			"«frame».windows = 0",
			"B.markers = 0",
			"&0 < «mass»",
		},
		Conclusion: "ultra_equal(«U», " +
			"    λz:prod(num, num). «value»(«direct», z) - «value»(«frame», z), " +
			"    λz:prod(num, num). «mass» * «net»)",
		Abbrev: Abbrev{
			{Name: "U", Text: "rescaled_system(V, Z).filter"},
			{Name: "frame", Text: "packet_frame(K, Θ, x, G, δ, μ, B)"},
			{Name: "output", Text: "packet_output(K, Θ, x, G, δ, μ, B)"},
			{Name: "direct", Text: "window_test_taps(«frame», " +
				"    1, " +
				"    λj:num. λy:(num → num). f(«output»(y)), " +
				"    λj:num. h)"},
			{Name: "mass", Text: "&calibration_batch(G) * " +
				"sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)})"},
			{Name: "net", Text: "packet_net_cost(C, " +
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
				"    λj:num. h)"},
			{Name: "value", Text: "λT:window_test. λz:prod(num, num). " +
				"    cone_value(window_field(rescaled_system(V, Z), z), " +
				"        window_price(rescaled_system(V, Z), z), " +
				"        window_test_body(window_field(rescaled_system(V, Z), z), T))"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		difference := ctx.Lemma(Statement{
			Binders: "∀L:set(set(D)). ∀f g:(D → real). ∀a b c:real.",
			Hypotheses: []string{
				"ultra_on(L)",
				"ultra_equal(L, f, λi:D. a)",
				"ultra_equal(L, g, λi:D. b)",
				"a - b = c",
			},
			Conclusion: "ultra_equal(L, λi:D. f(i) - g(i), λi:D. c)",
		}, Opening(Unfold(probe_limit.UltraEqualDef), func(
			arg *Argument,
			L *Expr[Set[Set[D]]],
			f, g *Arrow[D, Real],
			a, b, c *Expr[Real],
			proper, first, last, gap Fact,
		) {
			arg.FixAs[Real]("e")
			pos := arg.Assume()
			half := arg.TermAs[Real]("e / &2")
			each := arg.Have(
				"Allow half the tolerance for each test",
				"{i:D | |f(i) - a| < e / &2} ∈ L ∧ {i:D | |g(i) - b| < e / &2} ∈ L",
				ByArith(pos, first.At(half), last.At(half)))
			subtract := arg.Have(
				"The two errors control the increment",
				"∀i:D. |f(i) - a| < e / &2 ∧ |g(i) - b| < e / &2 ⇒ |f(i) - g(i) - c| < e",
				ByArith(gap))
			inside := arg.Have(
				"Use a common set for the two limits",
				"{i:D | |f(i) - a| < e / &2} ∩ {i:D | |g(i) - b| < e / &2} ⊆ {i:D | |f(i) - g(i) - c| < e}",
				BySets(subtract))
			arg.Show(
				"Pass to the larger set",
				By(proper, each, inside, ultrafilter.UltraOnDef.At(L)))
		}))
		return ctx.Theorem(headline, func(
			a *Argument,
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			C *Arrow[WindowTest, Real],
			Z *Arrow[Nat, WindowSystem[Nat]],
			x *Expr[Real],
			G *Expr[Nat],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			B *Expr[TreePacket],
			f *Arrow[Fun[Nat, Complex], Nat],
			h *Expr[Real],
			cost, ultra, limits, frame, masks, windows, empty, positive Fact,
		) {
			T := a.TermAs[WindowTest]("«frame»")
			D := a.TermAs[WindowTest]("«direct»")
			reading := a.Have(
				"The unmarked packet adds only the output tap",
				"window_test_on(K, Θ, «direct») ∧ "+
					"«direct».masks = 0 ∧ "+
					"«direct».windows = 0 ∧ "+
					"«net» = (C(«direct») - C(«frame»)) / «mass»",
				By(cost, frame, masks, windows, empty, RawPacketTapCost.At(H, K, Θ, V, C, x, G, δ, μ, B, f, h)))
			gap := a.Have(
				"Restore the mass of the root sector and the batch size",
				"C(«direct») - C(«frame») = «mass» * «net»",
				ByArith(reading, positive))
			earlier := a.Have(
				"The frame has only its body value",
				"ultra_equal(«U», «value»(«frame»), λz:prod(num, num). C(«frame»))",
				By(frame, masks, windows, limits.At(T), WindowTestBareValue.At(V, Z, T)))
			later := a.Have(
				"The same holds after adding the output tap",
				"ultra_equal(«U», «value»(«direct»), λz:prod(num, num). C(«direct»))",
				By(reading, limits.At(D), WindowTestBareValue.At(V, Z, D)))
			a.Show(
				"Subtract the two limits in the single realizing system",
				By(
					ultra,
					later,
					earlier,
					gap,
					At(
						ctx.AtTypeVars(difference, TypeBinder.BindD[Prod[Nat, Nat]]()),
						a.TermAs[Set[Set[Prod[Nat, Nat]]]]("«U»"),
						a.TermAs[Fun[Prod[Nat, Nat], Real]]("«value»(«direct»)"),
						a.TermAs[Fun[Prod[Nat, Nat], Real]]("«value»(«frame»)"),
						a.TermAs[Real]("C(«direct»)"),
						a.TermAs[Real]("C(«frame»)"),
						a.TermAs[Real]("«mass» * «net»"))))
		})
	}),
})}

// WindowTestLimitContext — the body of an admissible window is a
// context at every index carrying a tensor functional.
var WindowTestLimitContext = windowTestLimitContextThm{family.Add(registry.ProofEntry{
	Name: "WindowTestLimitContext",
	Key:  "prop_4fd980159c5dee0e",
	Build: family.Theorem(Statement{
		Binders: "∀U:set(set(D)). " +
			"∀K:(D → field_ops(A)). " +
			"∀ν:(D → A → real). " +
			"∀p:(D → site_tensor(A, num → real) → real). " +
			"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀T:window_test.",
		Hypotheses: []string{
			"ultra_on(U)",
			"{i:D | tensor_functional(K(i), ν(i), p(i))} ∈ U",
			"window_test_on(E, Θ, T)",
		},
		Conclusion: "probe_limit_context(U, K, ν, λi:D. window_test_body(K(i), T))",
	}, func(
		a *Argument,
		U *Expr[Set[Set[D]]],
		K *Arrow[D, FieldOps[A]],
		ν *Arrow2[D, A, Real],
		p *Arrow2[D, SiteTensor[A, Fun[Nat, Real]], Real],
		E *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		T *Expr[WindowTest],
		ultra, functional, test Fact,
	) {
		laws := a.Conjuncts(
			a.Unfolded(ultra, ultrafilter.UltraOnDef),
			"The empty set is not large",
			"Large sets are closed under intersection",
			"Supersets of large sets are large",
			"The filter decides every set")
		domains := a.Have(
			"The field of each tensor functional supports the test body",
			"{i:D | tensor_functional(K(i), ν(i), p(i))} ⊆ "+
				"{i:D | cone_context_on(K(i), ν(i), window_test_body(K(i), T))}",
			BySets(
				test,
				tensor_functional.TensorFunctionalValuation,
				ultrametric_log_abs.LogAbsField,
				WindowTestBodyOn))
		a.Show(
			"This set of contexts contains a large set",
			Simp(Fwd(probe_limit.ProbeLimitContextDef)),
			By(laws[2], functional, domains))
	}),
})}

// RawPacketEvaluationTap computes the cost of reading an unmarked packet
// after any evaluation of its leaf coordinates at depth zero. Removing the
// evaluation leaves the direct tap, whose limiting charge is the root mass
// times the net cost.
var RawPacketEvaluationTap = rawPacketEvaluationTapThm{family.Add(registry.ProofEntry{
	Name: "RawPacketEvaluationTap",
	Key:  "prop_12cb7fafe0dd954",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀Z:(num → window_system(num)). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀f:((num → complex) → num). " +
			"∀h:real. " +
			"∀L:window_test. " +
			"∀P:(prod(num, num) → " +
			"        num → " +
			"        cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀g:(prod(num, num) → num → (num → num) → num). " +
			"∀n:num.",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"ultra_on(«U»)",
			"∀T:window_test. " +
				"    window_test_on(K, Θ, T) ⇒ " +
				"    ultra_equal(«U», window_test_values(V, Z, T), λz:prod(num, num). C(T))",
			"packet_shadow(K, Θ, x, G, δ, μ, B, «frame», «output»)",
			"B.markers = 0",
			"&0 < «mass»",
			"«valid» ∈ «U»",
			"window_test_on(K, Θ, L)",
			"L.arity = «m»",
			"L.alphabet = «frame».alphabet",
			"L.sector = «frame».sector",
			"L.legs = «m»",
			"L.tapped = «coordinates»",
			"L.site = λj:num. depth_site(&0)",
			"probe_limit_evaluation(«U», «F», «ν», «price», «body»(L), P, g, n)",
		},
		Conclusion: "ultra_equal(«U», «increment», «charge»)",
		Abbrev: Abbrev{
			{Name: "U", Text: "rescaled_system(V, Z).filter"},
			{Name: "F", Text: "window_field(rescaled_system(V, Z))"},
			{Name: "ν", Text: "window_valuation(rescaled_system(V, Z))"},
			{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
			{Name: "valid", Text: "{z:prod(num, num) | tensor_functional(«F»(z), «ν»(z), «price»(z))}"},
			{Name: "frame", Text: "packet_frame(K, Θ, x, G, δ, μ, B)"},
			{Name: "output", Text: "packet_output(K, Θ, x, G, δ, μ, B)"},
			{Name: "m", Text: "window_far_leaves(x) + 1"},
			{Name: "coordinates", Text: "λl:num. λy:(num → num). y(l)"},
			{Name: "read", Text: "λy:(num → num). f(«output»(y))"},
			{Name: "body", Text: "λT:window_test. λz:prod(num, num). window_test_body(«F»(z), T)"},
			{Name: "chain", Text: "λz:prod(num, num). probe_chain(«F»(z), «body»(L, z), P(z), g(z), n)"},
			{Name: "adjoin", Text: "λz:prod(num, num). " +
				"    cone_adjoin(«F»(z), «chain»(z), «frame», «m», «coordinates»)"},
			{Name: "recovered", Text: "λz:prod(num, num). λy:(num → num). " +
				"    «read»(λj:num. COND(j < «m», y(j), y(«chain»(z).arity + j - «m»)))"},
			{Name: "tap", Text: "λz:prod(num, num). " +
				"    cone_tap(«F»(z), «adjoin»(z), «recovered»(z), depth_site(h))"},
			{Name: "increment", Text: "λz:prod(num, num). " +
				"    cone_value(«F»(z), «price»(z), «tap»(z)) - cone_value(«F»(z), «price»(z), «adjoin»(z))"},
			{Name: "direct", Text: "window_test_taps(«frame», 1, λj:num. «read», λj:num. h)"},
			{Name: "value", Text: "λT:window_test. λz:prod(num, num). " +
				"    cone_value(«F»(z), «price»(z), «body»(T, z))"},
			{Name: "difference", Text: "λz:prod(num, num). «value»(«direct», z) - «value»(«frame», z)"},
			{Name: "mass", Text: "&calibration_batch(G) * " +
				"sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)})"},
			{Name: "net", Text: "packet_net_cost(C, " +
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
				"    λj:num. h)"},
			{Name: "charge", Text: "λz:prod(num, num). «mass» * «net»"},
		},
	},
		func(
			a *Argument,
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			C *Arrow[WindowTest, Real],
			Z *Arrow[Nat, WindowSystem[Nat]],
			x *Expr[Real],
			G *Expr[Nat],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			B *Expr[TreePacket],
			f *Arrow[Fun[Nat, Complex], Nat],
			h *Expr[Real],
			L *Expr[WindowTest],
			P *Arrow2[Prod[Nat, Nat], Nat, ConeProbe[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			g *Expr[Fun3[Prod[Nat, Nat], Nat, Fun[Nat, Nat], Nat]],
			n *Expr[Nat],
			cost, ultra, limits, shadow, empty, positive, valid Fact,
			leaf, arity, alphabet, sector, legs, taps, sites, evaluation Fact,
		) {
			frame := a.TermAs[WindowTest]("«frame»")
			packet := a.Conjuncts(
				a.Unfolded(shadow, PacketShadowDef),
				"The frame has no masks",
				"The frame has no windows",
				"The frame is an admissible test",
				"The variables include all leaves",
				"The legs include the output",
				"The leaf taps read their own coordinates at the origin",
				"The output leg starts at the origin",
				"The output has root type",
				"The output leg distinguishes the outputs",
				"The outputs are integral batch vectors",
				"The output satisfies the height bound",
				"Adjoining the frame realizes the shadow",
				"The adjoining cost is uniformly bounded")
			masks, windows, test := packet[0], packet[1], packet[2]
			variables, allLegs, leaves := packet[3], packet[4], packet[5]
			size := a.Have(
				"The nonempty list of leaves fits among the frame legs",
				"0 < «m» ∧ «m» ≤ «frame».legs",
				ByArith(allLegs))
			origin := a.Have(
				"Depth zero is the origin",
				"depth_site(&0) = λk:num. &0",
				Simp(Fwd(plane_sector.DepthSiteDef)),
				Basic())
			prefix := a.Have(
				"The first legs read exactly the leaf coordinates at depth zero",
				"∀l:num. l < «m» ⇒ «frame».tapped(l) = «coordinates»(l) ∧ «frame».site(l) = depth_site(&0)",
				Derive(func(b *Argument) {
					l := b.FixAs[Nat]("l")
					active := b.Assume()
					b.Show(
						"Each index precedes the output leg",
						ByArith(active, origin, leaves.At(l)))
				}))

			type index = Prod[Nat, Nat]
			type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
			U := a.TermAs[Set[Set[index]]]("«U»")
			F := a.TermAs[Fun[index, FieldOps[scalar]]]("«F»")
			ν := a.TermAs[Fun2[index, scalar, Real]]("«ν»")
			price := a.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»")
			contexts := a.Have(
				"The leaf and the frame both define contexts in the limit",
				"probe_limit_context(«U», «F», «ν», «body»(L)) ∧ "+
					"probe_limit_context(«U», «F», «ν», «body»(«frame»))",
				By(
					ultra,
					valid,
					leaf,
					test,
					WindowTestLimitContext.At(U, F, ν, price, K, Θ, L),
					WindowTestLimitContext.At(U, F, ν, price, K, Θ, frame)))

			m := a.TermAs[Nat]("«m»")
			read := a.TermAs[Fun[Fun[Nat, Nat], Nat]]("«read»")
			remove := a.Have(
				"Removing the leaf evaluation leaves the direct increment on the frame",
				"ultra_equal(«U», «increment», «difference»)",
				By(
					ultra,
					valid,
					contexts,
					size,
					variables,
					arity,
					alphabet,
					sector,
					legs,
					taps,
					sites,
					prefix,
					evaluation,
					WindowLeafEvaluationTap.At(U, F, ν, price, frame, L, m, P, g, n, read, h)))
			direct := a.Have(
				"The direct tap costs the net charge multiplied by the root mass",
				"ultra_equal(«U», «difference», «charge»)",
				By(
					cost,
					ultra,
					limits,
					test,
					masks,
					windows,
					empty,
					positive,
					RawPacketTapLimit.At(H, K, Θ, V, C, Z, x, G, δ, μ, B, f, h)))
			a.Show(
				"Compose the comparisons through the direct increment",
				By(
					ultra,
					remove,
					direct,
					probe_limit.UltraEqualTransitive.At(U,
						a.TermAs[Fun[index, Real]]("«increment»"),
						a.TermAs[Fun[index, Real]]("«difference»"),
						a.TermAs[Fun[index, Real]]("«charge»"))))
		}),
})}
