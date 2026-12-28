package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_functional"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPacketEvaluationProbeBound bounds any probe supplied by a tap of
// the recovered packet output after a leaf evaluation. The tap contributes
// the net cost and the change of frame contributes at most one calibration
// pitch, both measured in units of the root mass.
var RawPacketEvaluationProbeBound = rawPacketEvaluationProbeBoundThm{family.Add(registry.ProofEntry{
	Name: "RawPacketEvaluationProbeBound",
	Key:  "prop_8dd6ce1479129b3",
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
			"∀n p:num. " +
			"∀t:(num → real). " +
			"∀X:(prod(num, num) → group_ops(num)). " +
			"∀I:(prod(num, num) → prod(real, real)). " +
			"∀Q:(prod(num, num) → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀a:(prod(num, num) → (num → num) → num).",
		Hypotheses: []string{
			"window_zero_cost(H, K, Θ, V, C)",
			"rescaled_limit_system(H, p, t, V, Z)",
			"∀T:window_test. " +
				"    window_test_on(K, Θ, T) ⇒ " +
				"    ultra_equal(«U», window_test_values(V, Z, T), λz:prod(num, num). C(T))",
			"packet_shadow(K, Θ, x, G, δ, μ, B, «frame», «output»)",
			"B.markers = 0",
			"&0 < «mass»",
			"window_test_on(K, Θ, L)",
			"L.arity = «m»",
			"L.alphabet = «frame».alphabet",
			"L.sector = «frame».sector",
			"L.legs = «m»",
			"L.tapped = «coordinates»",
			"L.site = λj:num. depth_site(&0)",
			"probe_limit_evaluation(«U», «F», «ν», «price», «body»(L), P, g, n)",
			"probe_limit_on(«U», «F», «ν», X, I, Q)",
			"probe_limit_argument(«U», «chain», X, I, a)",
			"probe_limit_supplied(«U», «F», «ν», «price», «tap», Q, probe_limit_carry(«chain», «identity», a))",
		},
		Conclusion: "ultra_below(«U», " +
			"    λz:prod(num, num). probe_cost(«F»(z), «price»(z), «chain»(z), Q(z), a(z)), " +
			"    λz:prod(num, num). «mass» * («net» + calibration_pitch(G)))",
		Abbrev: Abbrev{
			{Name: "U", Text: "rescaled_system(V, Z).filter"},
			{Name: "F", Text: "window_field(rescaled_system(V, Z))"},
			{Name: "ν", Text: "window_valuation(rescaled_system(V, Z))"},
			{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
			{Name: "functionals", Text: "{z:prod(num, num) | tensor_functional(«F»(z), «ν»(z), «price»(z))}"},
			{Name: "valuations", Text: "{z:prod(num, num) | ultrametric_log_abs(«F»(z), «ν»(z))}"},
			{Name: "frame", Text: "packet_frame(K, Θ, x, G, δ, μ, B)"},
			{Name: "output", Text: "packet_output(K, Θ, x, G, δ, μ, B)"},
			{Name: "m", Text: "window_far_leaves(x) + 1"},
			{Name: "coordinates", Text: "λl:num. λy:(num → num). y(l)"},
			{Name: "body", Text: "λT:window_test. λz:prod(num, num). window_test_body(«F»(z), T)"},
			{Name: "chain", Text: "λz:prod(num, num). probe_chain(«F»(z), «body»(L, z), P(z), g(z), n)"},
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
			{Name: "identity", Text: "λz:prod(num, num). λj:num. j"},
			{Name: "attached", Text: "λz:prod(num, num). probe_attach(«F»(z), «chain»(z), Q(z), a(z))"},
			{Name: "adjoin", Text: "λE:(prod(num, num) → " +
				"        cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λz:prod(num, num). " +
				"    cone_adjoin(«F»(z), E(z), «frame», «m», «coordinates»)"},
			{Name: "recovered", Text: "λz:prod(num, num). λy:(num → num). " +
				"    f(«output»(λj:num. COND(j < «m», y(j), y(«chain»(z).arity + j - «m»))))"},
			{Name: "tap", Text: "λz:prod(num, num). " +
				"    cone_tap(«F»(z), «adjoin»(«chain», z), «recovered»(z), depth_site(h))"},
			{Name: "value", Text: "λE:(prod(num, num) → " +
				"        cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λz:prod(num, num). " +
				"    cone_value(«F»(z), «price»(z), E(z))"},
			{Name: "framed", Text: "λz:prod(num, num). " +
				"    «value»(«adjoin»(«attached»), z) - «value»(«adjoin»(«chain»), z)"},
			{Name: "bare", Text: "λz:prod(num, num). «value»(«attached», z) - «value»(«chain», z)"},
			{Name: "gain", Text: "λz:prod(num, num). «value»(«tap», z) - «value»(«adjoin»(«chain»), z)"},
		},
	},
		func(
			arg *Argument,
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
			n, p *Expr[Nat],
			t *Arrow[Nat, Real],
			X *Arrow[Prod[Nat, Nat], GroupOps[Nat]],
			I *Arrow[Prod[Nat, Nat], Prod[Real, Real]],
			Q *Arrow[Prod[Nat, Nat], ConeProbe[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			a *Arrow2[Prod[Nat, Nat], Fun[Nat, Nat], Nat],
			cost, rescaled, limits, shadow, unmarked, positive Fact,
			leaf, arity, alphabet, sector, legs, tapped, sites Fact,
			evaluation, probe, argument, supply Fact,
		) {
			S := arg.TermAs[WindowSystem[Prod[Nat, Nat]]]("rescaled_system(V, Z)")
			on := arg.Have(
				"Rescaling gives a window system",
				"window_system_on(H, p, rescaled_system(V, Z))",
				By(rescaled, tensor_window.RescaledSystemOn.At(H, p, t, V, Z)))
			system := arg.Have(
				"The window supplies a limit system for probes",
				"probe_limit_system(«U», «F», «ν», «price»)",
				By(on, tensor_window.WindowSystemLimit.At(H, p, S)))
			base := arg.Conjuncts(
				arg.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The filter is an ultrafilter",
				"A sequence tends to infinity along the filter",
				"The tensor functionals are defined on a large set")
			ultra, valid := base[0], base[2]
			filter := arg.Conjuncts(
				arg.Unfolded(ultra, ultrafilter.UltraOnDef),
				"The empty set is small",
				"Intersections of large sets are large",
				"Supersets of large sets are large",
				"For each set either it or its complement is large")
			upward := filter[2]
			steps := arg.Conjuncts(
				arg.Unfolded(evaluation, term_circuit.ProbeLimitEvaluationDef),
				"The evaluation forms a probe chain",
				"Each step is supplied by the preceding context")
			chainOn := steps[0]

			type index = Prod[Nat, Nat]
			type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
			U := arg.TermAs[Set[Set[index]]]("«U»")
			F := arg.TermAs[Fun[index, FieldOps[scalar]]]("«F»")
			ν := arg.TermAs[Fun2[index, scalar, Real]]("«ν»")
			price := arg.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»")
			frame := arg.TermAs[WindowTest]("«frame»")
			output := arg.TermAs[Fun2[Fun[Nat, Nat], Nat, Complex]]("«output»")
			m := arg.TermAs[Nat]("«m»")
			frameData := arg.Have(
				"The shadow gives an admissible frame with room for all the leaves",
				"window_test_on(K, Θ, «frame») ∧ «m» ≤ «frame».arity",
				By(shadow, PacketShadowDef.At(K, Θ, x, G, δ, μ, B, frame, output)))
			contexts := arg.Have(
				"The leaf test and the frame both define contexts in the limit",
				"probe_limit_context(«U», «F», «ν», «body»(L)) ∧ "+
					"probe_limit_context(«U», «F», «ν», «body»(«frame»))",
				By(
					ultra,
					valid,
					leaf,
					frameData,
					WindowTestLimitContext.At(U, F, ν, price, K, Θ, L),
					WindowTestLimitContext.At(U, F, ν, price, K, Θ, frame)))
			valuationOn := arg.Have(
				"Every tensor functional supplies an ultrametric valuation",
				"«functionals» ⊆ «valuations»",
				BySets(tensor_functional.TensorFunctionalValuation))
			valuations := arg.Have(
				"The valuations are valid on a large set",
				"«valuations» ∈ «U»",
				By(upward, valid, valuationOn))
			extensions := arg.Have(
				"The chain and the extra probe preserve the leaf coordinates and their alphabets",
				"probe_limit_extension(«U», «F», «ν», «body»(L), «chain», «identity») ∧ "+
					"probe_limit_extension(«U», «F», «ν», «body»(L), «attached», «identity») ∧ "+
					"probe_limit_context(«U», «F», «ν», «chain») ∧ "+
					"{z:prod(num, num) | "+
					"    «m» ≤ «chain»(z).arity ∧ "+
					"    (∀l:num. ∀y:(num → num). "+
					"        l < «m» ∧ y ∈ cone_assignments(«chain»(z)) ⇒ y(l) ∈ «frame».alphabet(l))} ∈ "+
					"«U»",
				By(
					ultra,
					valuations,
					contexts,
					arity,
					alphabet,
					chainOn,
					probe,
					argument,
					WindowLeafProbeExtensions.At(U, F, ν, L, frame, m, P, g, n, X, I, Q, a)))

			chain := arg.TermAs[Fun[index, ConeContext[scalar]]]("«chain»")
			attached := arg.TermAs[Fun[index, ConeContext[scalar]]]("«attached»")
			shadowError := arg.Have(
				"Adjoining the frame changes the probe increment by at most the mass times one pitch",
				"ultra_below(«U», "+
					"    λz:prod(num, num). |«framed»(z) - «bare»(z)|, "+
					"    λz:prod(num, num). «mass» * calibration_pitch(G))",
				By(
					shadow,
					rescaled,
					system,
					arity,
					alphabet,
					sector,
					legs,
					tapped,
					sites,
					extensions,
					RawLeafShadowCharge.At(H, K, Θ, V, Z, x, G, δ, μ, B, p, t, L, chain, attached)))
			gain := arg.Have(
				"Reading the recovered output after evaluation costs the mass times the net cost",
				"ultra_equal(«U», «gain», λz:prod(num, num). «mass» * «net»)",
				By(
					cost,
					ultra,
					limits,
					shadow,
					unmarked,
					positive,
					valid,
					leaf,
					arity,
					alphabet,
					sector,
					legs,
					tapped,
					sites,
					evaluation,
					RawPacketEvaluationTap.At(H, K, Θ, V, C, Z, x, G, δ, μ, B, f, h, L, P, g, n)))
			site := arg.Have(
				"The tap at height h lies in the plane at every index",
				"{z:prod(num, num) | depth_site(h) ∈ vec_plane} ∈ «U»",
				BySets(upward, valid, plane_sector.DepthSiteInPlane.At(h)))
			recovered := arg.TermAs[Fun2[index, Fun[Nat, Nat], Nat]]("«recovered»")
			depth := arg.TermAs[Fun2[index, Nat, Real]]("λz:prod(num, num). depth_site(h)")
			charge := arg.TermAs[Real]("«mass» * «net»")
			tolerance := arg.TermAs[Real]("«mass» * calibration_pitch(G)")
			arg.Show(
				"The supplied probe costs at most the tap charge plus the shadow error",
				Simp(Fwd(real_construction.LeftDistrib)),
				By(
					ultra,
					valid,
					extensions,
					contexts,
					frameData,
					probe,
					argument,
					site,
					supply,
					shadowError,
					gain,
					WindowLeafProbeBound.At(
						U, F, ν, price, chain, frame, m, X, I, Q, a, recovered, depth, charge, tolerance)))
		}),
})}
