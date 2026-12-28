package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPacketUpperInFrame bounds the net cost of any output label by the
// charge for raising all the leaf taps, divided by the root mass. A literal
// quotient separates the outputs, so the label is free on the raised frame.
var RawPacketUpperInFrame = rawPacketUpperInFrameThm{family.Add(registry.ProofEntry{
	Name: "RawPacketUpperInFrame",
	Key:  "prop_74fc2ae076917c71",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀F:set(num). " +
			"∀p d a₁ a₂:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀r:((num → complex) → num). " +
			"∀h R:real.",
		Hypotheses: []string{
			"window_zero_cost(H, E, Θ, V, C)",
			"digit_frame(E, x, G, F, p, d, a₁, a₂, δ)",
			"δ ∈ nf_integers(E).carrier",
			"B.markers = 0",
			"&0 ≤ h",
			"h ≤ calibration_marker_top(G)",
			"packet_shadow(E, Θ, x, G, δ, μ, B, «frame», «out»)",
			"&0 < «mass»",
			"sector_between(gate_child(calibration_pitch(G), «root», 0), " +
				"    «root», " +
				"    gate_child(calibration_pitch(G), «root», 1))",
			"∀e q:num. " +
				"    e < window_tree_depth(x) ∧ q < 2 ^ e ⇒ " +
				"    sector_between(far_sector(calibration_pitch(G), suc(e), 2 * q), " +
				"        far_sector(calibration_pitch(G), e, q), " +
				"        far_sector(calibration_pitch(G), suc(e), 2 * q + 1))",
			"«charge» ≤ «mass» * R",
		},
		Conclusion: "«net» ≤ R",
		Abbrev: Abbrev{
			{Name: "frame", Text: "packet_frame(E, Θ, x, G, δ, μ, B)"},
			{Name: "out", Text: "packet_output(E, Θ, x, G, δ, μ, B)"},
			{Name: "root", Text: "root_sector(calibration_pitch(G))"},
			{Name: "mass", Text: "&calibration_batch(G) * sector_width(«root», {depth_site(&1)})"},
			{Name: "m", Text: "window_far_leaves(x) + 1"},
			{Name: "leaf", Text: "leaf_sector(calibration_pitch(G), window_tree_depth(x))"},
			{Name: "charge", Text: "Σ_{l<«m»} h * " +
				"sector_width(«leaf»(l), {depth_site(&1)}) * " +
				"log(&card(B.letters(l)))"},
			{Name: "net", Text: "packet_net_cost(C, " +
				"    E, " +
				"    Θ, " +
				"    x, " +
				"    G, " +
				"    δ, " +
				"    μ, " +
				"    1, " +
				"    λα:num. B, " +
				"    1, " +
				"    λj:num. λy:(num → num → complex). r(y(0)), " +
				"    λj:num. h)"},
			{Name: "read", Text: "λy:(num → num). r(«out»(y))"},
			{Name: "raised", Text: "window_test_taps(«frame», «m», λl:num. λy:(num → num). y(l), λj:num. h)"},
			{Name: "direct", Text: "window_test_taps(«frame», 1, λj:num. «read», λj:num. h)"},
			{Name: "inputs", Text: "cone_assignments(window_test_body(E, «frame»))"},
			{Name: "U", Text: "rescaled_system(V, Z).filter"},
			{Name: "K", Text: "window_field(rescaled_system(V, Z))"},
			{Name: "ν", Text: "window_valuation(rescaled_system(V, Z))"},
			{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
			{Name: "D", Text: "λz:prod(num, num). window_test_body(«K»(z), «raised»)"},
			{Name: "value", Text: "λT:window_test. λz:prod(num, num). " +
				"    cone_value(«K»(z), «price»(z), window_test_body(«K»(z), T))"},
			{Name: "after", Text: "λz:prod(num, num). " +
				"    cone_value(«K»(z), «price»(z), cone_tap(«K»(z), «D»(z), «read», depth_site(h)))"},
			{Name: "valid", Text: "{z:prod(num, num) | tensor_functional(«K»(z), «ν»(z), «price»(z))}"},
			{Name: "contexts", Text: "{z:prod(num, num) | cone_context_on(«K»(z), «ν»(z), «D»(z))}"},
			{Name: "bounds", Text: "{z:prod(num, num) | " +
				"    «value»(«raised», z) ≤ «value»(«frame», z) + «mass» * R ∧ «value»(«direct», z) ≤ «after»(z)}"},
		},
	},
		func(
			a *Argument,
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			E *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			C *Arrow[WindowTest, Real],
			x *Expr[Real],
			G *Expr[Nat],
			F *Expr[Set[Nat]],
			p, d, a1, a2 *Expr[Nat],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			B *Expr[TreePacket],
			r *Arrow[Fun[Nat, Complex], Nat],
			h, R *Expr[Real],

			zero, digit, integer, empty, nonnegative, below, shadow, positive, gate, sectors, budget Fact,
		) {
			frame := a.TermAs[WindowTest]("«frame»")
			out := a.TermAs[Fun2[Fun[Nat, Nat], Nat, Complex]]("«out»")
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
			masks, windows, test, vectors := packet[0], packet[1], packet[2], packet[9]
			within, legs, leaves := packet[3], packet[4], packet[5]
			rootType, determines := packet[7], packet[8]
			initial := a.Have(
				"The frame has a leg for each leaf",
				"«m» ≤ «frame».legs",
				ByArith(legs))
			host := a.Have(
				"The field of the zero-scale cost is a number field",
				"nf_host(E)",
				By(zero, window_product_formula.WindowZeroCostDef.At(H, E, Θ, V, C)))
			finite := a.Have(
				"Only finitely many letters occur at each variable",
				"∀i:num. i < «frame».arity ⇒ finite(«frame».alphabet(i))",
				By(test, window_product_formula.WindowTestOnDef.At(E, Θ, frame)))
			X, φ, β, separated := a.Unpack3As[GroupOps[Nat], Fun[Fun[Nat, Int], Nat], Fun2[Nat, Nat, Nat]](
				GroupPremises(host, digit, integer, finite, vectors,
					FrameOutputQuotient.At(E, x, G, F, p, d, a1, a2, δ, frame, out)), "X", "φ", "β")
			quotient := a.Conjuncts(
				separated,
				"The map factors through a literal quotient",
				"The quotient preserves and reflects equality of outputs")
			separates := a.Have(
				"A quotient value recovers the packet output",
				Statement{
					Binders: "∀y z:(num → num).",
					Hypotheses: []string{
						"y ∈ «inputs»",
						"z ∈ «inputs»",
						"φ(batch_coordinates(E, «out»(y))) = φ(batch_coordinates(E, «out»(z)))",
					},
					Conclusion: "«out»(y) = «out»(z)",
				},
				By(quotient[1]))

			t, Z, realized := a.Unpack2As[Fun[Nat, Real], Fun[Nat, WindowSystem[Nat]]](
				GroupPremises(zero, WindowZeroCostRealization.At(H, E, Θ, V, C)), "t", "Z")
			realization := a.Conjuncts(
				realized,
				"The rescaled system at two",
				"The limiting scale is zero",
				"The rescaled system carries a probe limit",
				"Every admissible test realizes its prescribed cost")
			rescaled, system, limits := realization[0], realization[2], realization[3]
			indices := a.Conjuncts(
				a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The limit uses an ultrafilter",
				"The index admits an unbounded scale",
				"The tensor functionals occur on a large set")
			ultra, valid := indices[0], indices[2]
			type index = Prod[Nat, Nat]
			type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
			U := a.TermAs[Set[Set[index]]]("«U»")
			K := a.TermAs[Fun[index, FieldOps[scalar]]]("«K»")
			ν := a.TermAs[Fun2[index, scalar, Real]]("«ν»")
			price := a.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»")
			pointwise := a.Have(
				"At each tensor functional the raised frame is valid and both cost comparisons hold",
				Statement{
					Binders:    "∀z:prod(num, num).",
					Hypotheses: []string{"tensor_functional(«K»(z), «ν»(z), «price»(z))"},
					Conclusion: "cone_context_on(«K»(z), «ν»(z), «D»(z)) ∧ " +
						"«value»(«raised», z) ≤ «value»(«frame», z) + «mass» * R ∧ " +
						"«value»(«direct», z) ≤ «after»(z)",
				},
				Derive(func(b *Argument) {
					b.FixAs[index]("z")
					functional := b.Assume()
					raise := b.Conjuncts(
						GroupPremises(
							test, within, initial, leaves, functional, nonnegative,
							PacketFrameRaise.At(E, Θ, x, G, B, frame,
								b.TermAs[FieldOps[scalar]]("«K»(z)"),
								b.TermAs[Fun[scalar, Real]]("«ν»(z)"),
								b.TermAs[Fun[SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»(z)"),
								h)),
						"The raised frame is a cone context",
						"The sum of the leaf charges pays for raising the frame",
						"Tapping a label after raising dominates tapping it directly")
					b.Show(
						"Use the budget for the leaf charges and compare the two readings of the chosen label",
						ByArith(raise[0], raise[1], budget, raise[2].At(b.TermAs[Fun[Fun[Nat, Nat], Nat]]("«read»"))))
				}))
			inclusions := a.Have(
				"Both sets contain every index carrying a tensor functional",
				"«valid» ⊆ «contexts» ∧ «valid» ⊆ «bounds»",
				BySets(pointwise))
			upward := ultrafilter.UltraOnDef.At(U)
			context := a.Have(
				"The raised test gives a context in the probe limit",
				"probe_limit_context(«U», «K», «ν», «D»)",
				By(ultra, valid, inclusions, upward, probe_limit.ProbeLimitContextDef))
			bounds := a.Have(
				"The two comparisons hold on a common large set",
				"«bounds» ∈ «U»",
				By(ultra, valid, inclusions, upward))
			literal := a.Simplified(GroupPremises(shadow, rescaled, system, nonnegative, context,
				PacketRaisedShadow.At(E, Θ, x, G, δ, μ, B, frame, out, H, a.Ctx().Nat(2), t, V, Z, h)))
			free := a.Have(
				"The output label costs at most zero in the limit after raising",
				"ultra_below(«U», λz:prod(num, num). «after»(z) - «value»(«raised», z), λz:prod(num, num). &0)",
				By(
					within,
					leaves,
					rootType,
					determines,
					system,
					context,
					literal,
					quotient[0],
					separates,
					gate,
					sectors,
					below,
					PacketRaisedOutputFree.At(E, x, G, δ, μ, B, frame, out, U, K, ν, price, h, X, φ, β, r)))
			a.Show(
				"Compare the increments and divide by the positive root mass",
				By(
					zero,
					ultra,
					limits,
					test,
					masks,
					windows,
					empty,
					positive,
					bounds,
					free,
					RawPacketRaisedBound.At(
						H, E, Θ, V, C, Z, x, G, δ, μ, B, r, h, a.TermAs[WindowTest]("«raised»"), R)))
		}),
})}

// RawPacketUpperBound — one threshold works for every raw modulus and
// every label of the output. The shadow and the bound for raising the
// frame are uniform in the modulus, and the comparison on that frame
// uses no information about the label beyond its dependence on the output.
var RawPacketUpperBound = rawPacketUpperBoundThm{family.Add(registry.ProofEntry{
	Name: "RawPacketUpperBound",
	Key:  "prop_6e6724befa0c00c",
	Build: family.Theorem(Statement{
		Binders:    "∀E:field_ops(complex). ∀x:real.",
		Hypotheses: []string{"nf_galois(E)"},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀G:num. " +
			"∀F:set(num). " +
			"∀p d a₁ a₂ L:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀h:real. " +
			"∀r:((num → complex) → num). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, E, Θ, V, C) ∧ " +
			"    batch_ring_on(E, Θ, x, G, δ, μ) ∧ " +
			"    digit_frame(E, x, G, F, p, d, a₁, a₂, δ) ∧ " +
			"    tree_packet_on(E, x, G, B) ∧ " +
			"    packet_raw(E, x, G, p, d, L, μ, B) ∧ " +
			"    &0 ≤ h ∧ " +
			"    h ≤ calibration_marker_top(G) ⇒ " +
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
			"        λj:num. λy:(num → num → complex). r(y(0)), " +
			"        λj:num. h) ≤ " +
			"    &nf_degree(E) * raw_width(G, p, d, L) * h",
	}, func(a *Argument, E *Expr[FieldOps[Complex]], x *Expr[Real], galois Fact) {
		threshold, estimates := a.UnpackAs[Nat](
			GroupPremises(galois, RawPacketUpperThreshold.At(E, x)), "J")
		a.Take(threshold)
		H := a.FixAs[Fun[SiteTensor[Complex, Fun[Nat, Real]], Real]]("H")
		Θ := a.FixAs[Set[Real]]("Θ")
		V := a.FixAs[Set[Set[Nat]]]("V")
		C := a.FixAs[Fun[WindowTest, Real]]("C")
		G := a.FixAs[Nat]("G")
		F := a.FixAs[Set[Nat]]("F")
		p, d := a.FixAs[Nat]("p"), a.FixAs[Nat]("d")
		a1, a2 := a.FixAs[Nat]("a₁"), a.FixAs[Nat]("a₂")
		L := a.FixAs[Nat]("L")
		δ := a.FixAs[Complex]("δ")
		μ := a.FixAs[Fun3[Nat, Nat, Nat, Complex]]("μ")
		B := a.FixAs[TreePacket]("B")
		h := a.FixAs[Real]("h")
		r := a.FixAs[Fun[Fun[Nat, Complex], Nat]]("r")
		data := a.Conjuncts(
			a.Assume(),
			"The threshold is reached",
			"A zero-scale cost",
			"The batch ring",
			"The digit frame",
			"A packet on the tree",
			"Raw alphabets without markers",
			"Nonnegative reading depth",
			"The reading depth is within the shadow precision")
		large, cost, ring, digits := data[0], data[1], data[2], data[3]
		packet, raw, nonnegative, precision := data[4], data[5], data[6], data[7]
		shift := a.Have(
			"The shift is integral",
			"δ ∈ nf_integers(E).carrier",
			By(ring, BatchRingOnDef.At(E, Θ, x, G, δ, μ)))
		empty := a.Have(
			"There is no marker capacity to subtract",
			"B.markers = 0",
			By(raw, PacketRawDef.At(E, x, G, p, d, L, μ, B)))
		frame := GroupPremises(large, ring, packet, raw, nonnegative,
			estimates.At(G, Θ, δ, μ, B, p, d, L, h))
		target := a.TermAs[Real]("&nf_degree(E) * raw_width(G, p, d, L) * h")
		a.Show(
			"Charge the output tap to the total capacity of the leaf readings",
			By(
				cost,
				digits,
				shift,
				empty,
				nonnegative,
				precision,
				frame,
				RawPacketUpperInFrame.At(H, E, Θ, V, C, x, G, F, p, d, a1, a2, δ, μ, B, r, h, target)))
	}),
})}
