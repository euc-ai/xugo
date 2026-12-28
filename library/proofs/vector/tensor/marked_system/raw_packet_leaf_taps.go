package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/registry"
)

// RawPacketLeafTaps reads each decoded and transformed leaf in a finite
// additive image. The leg at depth zero taps every function of the leaf letter,
// so its additive image has the same tap and is tempered at that depth.
var RawPacketLeafTaps = rawPacketLeafTapsThm{family.Add(registry.ProofEntry{
	Name: "RawPacketLeafTaps",
	Key:  "prop_3e91e9a999f615be",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(num)). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀L:window_test. " +
			"∀X:group_ops(num). " +
			"∀φ:((num → int) → num). " +
			"∀l:num.",
		Hypotheses: []string{
			"packet_shadow(K, Θ, x, G, δ, μ, B, «F», packet_output(K, Θ, x, G, δ, μ, B))",
			"rescaled_limit_system(H, p, t, V, Z)",
			"L.arity = «m»",
			"L.sector = «F».sector",
			"L.legs = «m»",
			"L.tapped = «coordinates»",
			"L.site = λj:num. depth_site(&0)",
			"window_test_on(K, Θ, L)",
			"literal_additive(«d», X, φ)",
			"l ∈ {k:num | k ≤ window_far_leaves(x)}",
		},
		Conclusion: "probe_limit_tempered(«U», " +
			"    «field», " +
			"    «ν», " +
			"    «price», " +
			"    «body», " +
			"    «groups», " +
			"    «sector»(l), " +
			"    «reading»(l)) ∧ " +
			"probe_limit_supplied(«U», " +
			"    «field», " +
			"    «ν», " +
			"    «price», " +
			"    «body», " +
			"    λz:prod(num, num). probe_tap(«field»(z), X, «sector»(l), depth_site(&0)), " +
			"    «reading»(l))",
		Abbrev: Abbrev{
			{Name: "U", Text: "rescaled_system(V, Z).filter"},
			{Name: "field", Text: "window_field(rescaled_system(V, Z))"},
			{Name: "ν", Text: "window_valuation(rescaled_system(V, Z))"},
			{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
			{Name: "F", Text: "packet_frame(K, Θ, x, G, δ, μ, B)"},
			{Name: "m", Text: "window_far_leaves(x) + 1"},
			{Name: "coordinates", Text: "λk:num. λy:(num → num). y(k)"},
			{Name: "body", Text: "λz:prod(num, num). window_test_body(«field»(z), L)"},
			{Name: "d", Text: "calibration_batch(G) * nf_degree(K)"},
			{Name: "sector", Text: "leaf_sector(calibration_pitch(G), window_tree_depth(x))"},
			{Name: "groups", Text: "λz:prod(num, num). X"},
			{Name: "maps", Text: "λz:prod(num, num). φ"},
			{Name: "decode", Text: "λl a:num. " +
				"    batch_coordinates(K, batch_apply(calibration_batch(G), μ(l), B.decode(l, a)))"},
			{Name: "value", Text: "λl:num. λz:prod(num, num). λy:(num → num). «decode»(l, y(l))"},
			{Name: "reading", Text: "λk:num. λz:prod(num, num). λy:(num → num). φ(«value»(k, z, y))"},
		},
	},
		func(
			a *Argument,
			H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			Z *Arrow[Nat, WindowSystem[Nat]],
			x *Expr[Real],
			G *Expr[Nat],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			B *Expr[TreePacket],
			p *Expr[Nat],
			t *Arrow[Nat, Real],
			L *Expr[WindowTest],
			X *Expr[GroupOps[Nat]],
			φ *Arrow[Fun[Nat, Int], Nat],
			l *Expr[Nat],
			shadow, rescaled, arity, sector, legs, tapped, sites, test, additive, leaf Fact,
		) {
			type index = Prod[Nat, Nat]
			type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
			S := a.TermAs[WindowSystem[index]]("rescaled_system(V, Z)")
			U := a.TermAs[Set[Set[index]]]("«U»")
			field := a.TermAs[Fun[index, FieldOps[scalar]]]("«field»")
			ν := a.TermAs[Fun2[index, scalar, Real]]("«ν»")
			price := a.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]]("«price»")
			system := a.Have(
				"Rescaling provides a limit system for probes",
				"probe_limit_system(«U», «field», «ν», «price»)",
				By(
					rescaled,
					tensor_window.RescaledSystemOn.At(H, p, t, V, Z),
					tensor_window.WindowSystemLimit.At(H, p, S)))
			base := a.Conjuncts(
				a.Unfolded(system, probe_limit.ProbeLimitSystemDef),
				"The filter is an ultrafilter",
				"A sequence tends to infinity along it",
				"Tensor functionals exist on a large set")
			filter := a.Conjuncts(
				a.Unfolded(base[0], ultrafilter.UltraOnDef),
				"The empty set is small",
				"Intersections of large sets are large",
				"Supersets of large sets are large",
				"The filter decides every set")
			upward, valid := filter[2], base[2]
			context := a.Have(
				"The leaf test gives a context wherever the tensor functional is defined",
				"probe_limit_context(«U», «field», «ν», «body»)",
				By(base[0], valid, test, WindowTestLimitContext.At(U, field, ν, price, K, Θ, L)))

			d := a.TermAs[Nat]("«d»")
			finite := a.Have(
				"An additive image has values in a finite abelian group",
				"abelian_group_on(X) ∧ finite(X.carrier)",
				By(additive, term_circuit.LiteralAdditiveDef.At(d, X, φ)))
			constant := a.Have(
				"The constant map and group families satisfy these conditions on a large set",
				"{z:prod(num, num) | literal_additive(«d», X, φ)} ∈ «U» ∧ "+
					"{z:prod(num, num) | abelian_group_on(X) ∧ finite(X.carrier)} ∈ «U»",
				BySets(additive, finite, valid, upward))
			laws := a.Conjuncts(
				constant,
				"The maps are additive",
				"The groups are finite abelian")

			inRange := a.Have(
				"The leaf lies in the range of the frame",
				"l ≤ window_far_leaves(x)",
				BySets(leaf))
			active := a.Have(
				"The leaf indexes both a variable and a leg",
				"l < L.arity ∧ l < L.legs",
				ByArith(inRange, arity, legs))
			frame := a.TermAs[WindowTest]("«F»")
			output := a.TermAs[Fun2[Fun[Nat, Nat], Nat, Complex]]("packet_output(K, Θ, x, G, δ, μ, B)")
			inherited := a.Have(
				"The test inherits the leaf sector from the packet frame",
				"L.sector(l) = «sector»(l)",
				By(shadow, inRange, sector, PacketShadowDef.At(K, Θ, x, G, δ, μ, B, frame, output)))
			leg := a.Have(
				"The corresponding leg reads this variable at depth zero",
				"L.tapped(l) = «coordinates»(l) ∧ L.site(l) = depth_site(&0)",
				Simp(Fwd(tapped), Fwd(sites)),
				Basic())
			zero := a.TermAs[Real]("&0")
			decode := a.TermAs[Fun2[Nat, Nat, Int]]("«decode»(l)")
			reading := a.Have(
				"Read the batch coordinates after applying the leaf transformation",
				"literal_tapped(«U», «field», «ν», «price», «body», «d», «sector»(l), «value»(l), &0)",
				By(
					system,
					context,
					active,
					inherited,
					leg,
					real_order_ring.LessEqRefl,
					WindowLiteralReading.At(U, field, ν, price, L, d, l, l, zero, zero, decode)))
			tap := a.Conjuncts(
				a.Unfolded(reading, term_circuit.LiteralTappedDef),
				"The sector has positive width",
				"Every additive image receives the tap")
			images := a.Simplified(tap[1], Fwd(term_circuit.LiteralImageDef))
			groups := a.TermAs[Fun[index, GroupOps[Nat]]]("«groups»")
			maps := a.TermAs[Fun2[index, Fun[Nat, Int], Nat]]("«maps»")
			a.Show(
				"The tap in the image at depth zero also witnesses tempering",
				Simp(Fwd(term_circuit.ProbeLimitTemperedDef)),
				By(tap[0], laws[1], laws[0], images.At(groups, maps)))
		}),
})}
