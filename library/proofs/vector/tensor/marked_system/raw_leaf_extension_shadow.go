package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_construction"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// RawLeafExtensionShadow realizes the packet output after adjoining its
// frame to an extension of the leaf test. The leaf prefix fits in every
// extended context, so padding the input leaves that prefix unchanged.
var RawLeafExtensionShadow = rawLeafExtensionShadowThm{family.Add(registry.ProofEntry{
	Name: "RawLeafExtensionShadow",
	Key:  "prop_474e8b1054aaebd",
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
			"∀C:(prod(num, num) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))).",
		Hypotheses: []string{
			"packet_shadow(K, Θ, x, G, δ, μ, B, «F», «w»)",
			"rescaled_limit_system(H, p, t, V, Z)",
			"L.arity = «m»",
			"L.alphabet = «F».alphabet",
			"L.sector = «F».sector",
			"L.legs = «m»",
			"L.tapped = «coordinates»",
			"L.site = λj:num. depth_site(&0)",
			"probe_limit_extension(«U», «field», «ν», «body», C, «identity»)",
			"∀z:prod(num, num). «m» ≤ C(z).arity",
		},
		Conclusion: "literal_shadow(«U», " +
			"    «field», " +
			"    «ν», " +
			"    «price», " +
			"    «adjoined»(«F»), " +
			"    batch_structure(K, calibration_batch(G), δ), " +
			"    «d», " +
			"    «sector», " +
			"    «transformed», " +
			"    «tree», " +
			"    (λz:prod(num, num). λy:(num → num). batch_coordinates(K, «w»(«output»(z, y)))), " +
			"    calibration_marker_top(G))",
		Abbrev: Abbrev{
			{Name: "U", Text: "rescaled_system(V, Z).filter"},
			{Name: "field", Text: "window_field(rescaled_system(V, Z))"},
			{Name: "ν", Text: "window_valuation(rescaled_system(V, Z))"},
			{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
			{Name: "F", Text: "packet_frame(K, Θ, x, G, δ, μ, B)"},
			{Name: "w", Text: "packet_output(K, Θ, x, G, δ, μ, B)"},
			{Name: "m", Text: "window_far_leaves(x) + 1"},
			{Name: "coordinates", Text: "λl:num. λy:(num → num). y(l)"},
			{Name: "body", Text: "λz:prod(num, num). window_test_body(«field»(z), L)"},
			{Name: "identity", Text: "λz:prod(num, num). λj:num. j"},
			{Name: "d", Text: "calibration_batch(G) * nf_degree(K)"},
			{Name: "sector", Text: "leaf_sector(calibration_pitch(G), window_tree_depth(x))"},
			{Name: "tree", Text: "tree_term(calibration_pitch(G), log(&G) ^ 5, window_tree_depth(x))"},
			{Name: "input", Text: "λz:prod(num, num). λy:(num → num). λl:num. COND(l < C(z).arity, y(l), 0)"},
			{Name: "transformed", Text: "λl:num. λz:prod(num, num). λy:(num → num). " +
				"    batch_coordinates(K, batch_apply(calibration_batch(G), μ(l), B.decode(l, «input»(z, y, l))))"},
			{Name: "output", Text: "λz:prod(num, num). λy:(num → num). λj:num. " +
				"    COND(j < «m», y(j), y(C(z).arity + j - «m»))"},
			{Name: "joined", Text: "λz:prod(num, num). λy:(num → num). λj:num. " +
				"    COND(j ≤ window_far_leaves(x), «input»(z, y, j), y(C(z).arity + j - «m»))"},
			{Name: "adjoined", Text: "λT:window_test. λz:prod(num, num). " +
				"    cone_adjoin(«field»(z), C(z), T, «m», «coordinates»)"},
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
			C *Arrow[Prod[Nat, Nat], ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			shadow, rescaled, arity, alphabet, sector, legs, tapped, sites, extension, room Fact,
		) {
			S := a.TermAs[WindowSystem[Prod[Nat, Nat]]]("rescaled_system(V, Z)")
			on := a.Have(
				"Rescaling gives a window system",
				"window_system_on(H, p, rescaled_system(V, Z))",
				By(rescaled, tensor_window.RescaledSystemOn.At(H, p, t, V, Z)))
			system := a.Have(
				"The window supplies a limit system for probes",
				"probe_limit_system(«U», «field», «ν», «price»)",
				By(on, tensor_window.WindowSystemLimit.At(H, p, S)))
			inputs := a.Simplified(GroupPremises(
				shadow,
				system,
				arity,
				alphabet,
				sector,
				legs,
				tapped,
				sites,
				extension,
				RawLeafExtensionInputs.At(K, Θ, V, Z, x, G, δ, μ, B, L, C)))
			unit := a.Have(
				"The frame is unchanged at unit scale",
				"window_test_scale(&1, «F») = «F»",
				Simp(
					Fwd(window_product_formula.WindowTestScaleDef),
					Fwd(window_product_formula.WindowTestMoveDef),
					Fwd(window_product_formula.WindowTestData.Ext)),
				ByArith())
			joined := a.Have(
				"All leaf indices lie below the padding cutoff, and "+
					"the remaining indices read the appended variables",
				"∀z:prod(num, num). ∀y:(num → num). «joined»(z, y) = «output»(z, y)",
				Funext(),
				ByArith(room))
			frame := a.TermAs[WindowTest]("«F»")
			output := a.TermAs[Fun2[Fun[Nat, Nat], Nat, Complex]]("«w»")
			read := a.TermAs[Fun3[Prod[Nat, Nat], Nat, Fun[Nat, Nat], Nat]]("λz:prod(num, num). «coordinates»")
			adjoined := a.Have(
				"Adjoin the frame at unit scale using the decoded taps of the extension",
				"literal_shadow(«U», "+
					"    «field», "+
					"    «ν», "+
					"    «price», "+
					"    «adjoined»(window_test_scale(&1, «F»)), "+
					"    batch_structure(K, calibration_batch(G), δ), "+
					"    «d», "+
					"    «sector», "+
					"    «transformed», "+
					"    «tree», "+
					"    (λz:prod(num, num). λy:(num → num). batch_coordinates(K, «w»(«joined»(z, y)))), "+
					"    &1 * calibration_marker_top(G))",
				By(
					shadow,
					rescaled,
					inputs,
					real_order_ring.ZeroLessThanOne,
					PacketShadowAdjoin.At(
						K, Θ, x, G, δ, μ, B, frame, output, H, p, t, V, Z, C, read, a.TermAs[Real]("&1"))))
			a.Show(
				"Recover the packet output with its original marker height",
				By(a.Simplified(adjoined, Fwd(unit), Fwd(joined), Fwd(real_construction.MulLeftId))))
		}),
})}
