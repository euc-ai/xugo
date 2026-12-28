package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/registry"
)

// RawShadowCharge bounds the change in a reading when the same frame is
// adjoined to both contexts. Their leaf recoveries may differ, since the
// shadow places both increments in one interval of the prescribed width.
var RawShadowCharge = rawShadowChargeThm{family.Add(registry.ProofEntry{
	Name: "RawShadowCharge",
	Key:  "prop_cbd3c79ea88d4003",
	Build: family.Sections(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀P:tree_packet. " +
			"∀F:window_test. " +
			"∀w:((num → num) → num → complex). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀t:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(num)). " +
			"∀C D:(prod(num, num) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀f g:(prod(num, num) → num → (num → num) → num).",
		Hypotheses: []string{
			"packet_shadow(E, Θ, x, G, δ, μ, P, F, w)",
			"rescaled_limit_system(H, p, t, V, Z)",
			"window_context(rescaled_system(V, Z), C)",
			"«tapped»(C, f)",
			"window_context(rescaled_system(V, Z), D)",
			"«tapped»(D, g)",
		},
		Conclusion: "ultra_below(«U», " +
			"    λz:prod(num, num). " +
			"        |«framed»(D, g, z) - «framed»(C, f, z) - («value»(D, z) - «value»(C, z))|, " +
			"    λz:prod(num, num). «charge»)",
		Abbrev: Abbrev{
			{Name: "U", Text: "rescaled_system(V, Z).filter"},
			{Name: "K", Text: "window_field(rescaled_system(V, Z))"},
			{Name: "price", Text: "window_price(rescaled_system(V, Z))"},
			{Name: "tapped", Text: "λT:(prod(num, num) → " +
				"        cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λh:(prod(num, num) → num → (num → num) → num). " +
				"∀l:num. " +
				"    l ≤ window_far_leaves(x) ⇒ " +
				"    {z:prod(num, num) | " +
				"        ∀y:(num → num). y ∈ cone_assignments(T(z)) ⇒ h(z, l, y) ∈ P.letters(l)} ∈ " +
				"    «U» ∧ " +
				"    literal_tapped(«U», " +
				"        «K», " +
				"        window_valuation(rescaled_system(V, Z)), " +
				"        «price», " +
				"        T, " +
				"        calibration_batch(G) * nf_degree(E), " +
				"        leaf_sector(calibration_pitch(G), window_tree_depth(x), l), " +
				"        λz:prod(num, num). λy:(num → num). batch_coordinates(E, P.decode(l, h(z, l, y))), " +
				"        &0)"},
			{Name: "value", Text: "λT:(prod(num, num) → " +
				"        cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λz:prod(num, num). " +
				"    cone_value(«K»(z), «price»(z), T(z))"},
			{Name: "framed", Text: "λT:(prod(num, num) → " +
				"        cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λh:(prod(num, num) → num → (num → num) → num). " +
				"λz:prod(num, num). " +
				"    cone_value(«K»(z), «price»(z), cone_adjoin(«K»(z), T(z), F, window_far_leaves(x) + 1, h(z)))"},
			{Name: "charge", Text: "&calibration_batch(G) * " +
				"sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)}) * " +
				"calibration_pitch(G)"},
			{Name: "increment", Text: "λT:(prod(num, num) → " +
				"        cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λh:(prod(num, num) → num → (num → num) → num). " +
				"λz:prod(num, num). " +
				"    «framed»(T, h, z) - «value»(T, z)"},
		},
	},
		func(ctx *Script, headline string) *GoalStackNode {
			commonInterval := ctx.Lemma(Statement{
				Binders: "∀U:set(set(D)). ∀A B X Y σ:(D → real). ∀d:real.",
				Hypotheses: []string{
					"ultra_on(U)",
					"ultra_below(U, σ, λi:D. X(i) - A(i))",
					"ultra_below(U, λi:D. X(i) - A(i), λi:D. σ(i) + d)",
					"ultra_below(U, σ, λi:D. Y(i) - B(i))",
					"ultra_below(U, λi:D. Y(i) - B(i), λi:D. σ(i) + d)",
				},
				Conclusion: "ultra_below(U, λi:D. |Y(i) - X(i) - (B(i) - A(i))|, λi:D. d)",
				Abbrev: Abbrev{
					{Name: "lower", Text: "λf g:(D → real). λe:real. {i:D | σ(i) < g(i) - f(i) + e / &2}"},
					{Name: "upper", Text: "λf g:(D → real). λe:real. {i:D | g(i) - f(i) < σ(i) + d + e / &2}"},
					{Name: "within", Text: "λe:real. {i:D | |Y(i) - X(i) - (B(i) - A(i))| < d + e}"},
				},
			},
				Opening(Unfold(probe_limit.UltraBelowDef), func(
					a *Argument,
					U *Expr[Set[Set[D]]],
					A, B, X, Y, σ *Arrow[D, Real],
					d *Expr[Real],
					filter, lowerX, upperX, lowerY, upperY Fact,
				) {
					a.FixAs[Real]("e")
					positive := a.Assume()
					half := a.TermAs[Real]("e / &2")
					bounds := a.Have(
						"Allow half the tolerance at each end of the common interval",
						"«lower»(A, X, e) ∈ U ∧ «upper»(A, X, e) ∈ U ∧ «lower»(B, Y, e) ∈ U ∧ «upper»(B, Y, e) ∈ U",
						ByArith(positive, lowerX.At(half), upperX.At(half), lowerY.At(half), upperY.At(half)))
					cancel := a.Have(
						"Subtract either lower bound from the opposite upper bound to cancel σ",
						Statement{Binders: "∀i:D.", Hypotheses: []string{
							"i ∈ «lower»(A, X, e)",
							"i ∈ «upper»(A, X, e)",
							"i ∈ «lower»(B, Y, e)",
							"i ∈ «upper»(B, Y, e)",
						}, Conclusion: "i ∈ «within»(e)"},
						ByArith())
					inclusion := a.Have(
						"The four bounds hold together only where the reading changes by less than d + e",
						"«lower»(A, X, e) ∩ «upper»(A, X, e) ∩ «lower»(B, Y, e) ∩ «upper»(B, Y, e) ⊆ «within»(e)",
						BySets(cancel))
					a.Show(
						"Intersect the four large sets and pass to the comparison set",
						By(filter, bounds, inclusion, ultrafilter.UltraOnDef.At(U)))
				}))

			return ctx.Theorem(headline,
				func(
					a *Argument,
					E *Expr[FieldOps[Complex]],
					Θ *Expr[Set[Real]],
					x *Expr[Real],
					G *Expr[Nat],
					δ *Expr[Complex],
					μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
					P *Expr[TreePacket],
					F *Expr[WindowTest],
					w *Arrow2[Fun[Nat, Nat], Nat, Complex],
					H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
					p *Expr[Nat],
					t *Arrow[Nat, Real],
					V *Expr[Set[Set[Nat]]],
					Z *Arrow[Nat, WindowSystem[Nat]],
					C, D *Arrow[Prod[Nat, Nat], ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
					f, g *Expr[Fun3[Prod[Nat, Nat], Nat, Fun[Nat, Nat], Nat]],
					shadow, system, first, firstTaps, second, secondTaps Fact,
				) {
					σ, band := a.ObtainAs[Fun[Prod[Nat, Nat], Real]](
						"The shadow supplies one lower endpoint for every admissible recovery",
						"∃σ:(prod(num, num) → real). "+
							"∀T:(prod(num, num) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))). "+
							"∀h:(prod(num, num) → num → (num → num) → num). "+
							"    window_context(rescaled_system(V, Z), T) ∧ «tapped»(T, h) ⇒ "+
							"    ultra_below(«U», σ, «increment»(T, h)) ∧ "+
							"    ultra_below(«U», «increment»(T, h), λz:prod(num, num). σ(z) + «charge»)",
						By(shadow, system, PacketShadowDef))
					S := a.TermAs[WindowSystem[Prod[Nat, Nat]]]("rescaled_system(V, Z)")
					filter := a.Have(
						"The rescaled window carries an ultrafilter",
						"ultra_on(«U»)",
						By(
							system,
							tensor_window.RescaledSystemOn.At(H, p, t, V, Z),
							tensor_window.WindowSystemOnDef.At(H, p, S)))
					a.Show(
						"Compare the two increments using the same lower endpoint and width",
						By(
							filter,
							first,
							firstTaps,
							band.At(C, f),
							second,
							secondTaps,
							band.At(D, g),
							At(ctx.AtTypeVars(commonInterval, TypeBinder.BindD[Prod[Nat, Nat]]()),
								a.TermAs[Set[Set[Prod[Nat, Nat]]]]("«U»"),
								a.TermAs[Fun[Prod[Nat, Nat], Real]]("«value»(C)"),
								a.TermAs[Fun[Prod[Nat, Nat], Real]]("«value»(D)"),
								a.TermAs[Fun[Prod[Nat, Nat], Real]]("«framed»(C, f)"),
								a.TermAs[Fun[Prod[Nat, Nat], Real]]("«framed»(D, g)"),
								σ, a.TermAs[Real]("«charge»"))))
				})
		}),
})}

// RawLeafExtensionInputs gives the context and decoded taps of a leaf
// test after an extension along the identity. Each coordinate keeps its
// packet alphabet and the matching leg still reads it at depth zero.
var RawLeafExtensionInputs = rawLeafExtensionInputsThm{family.Add(registry.ProofEntry{
	Name: "RawLeafExtensionInputs",
	Key:  "prop_ecdebfa55ce4cc00",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(num)). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀B:tree_packet. " +
			"∀L:window_test. " +
			"∀T:(prod(num, num) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))).",
		Hypotheses: []string{
			"packet_shadow(K, Θ, x, G, δ, μ, B, «F», «w»)",
			"probe_limit_system(«U», «field», «ν», «price»)",
			"L.arity = «m»",
			"L.alphabet = «F».alphabet",
			"L.sector = «F».sector",
			"L.legs = «m»",
			"L.tapped = «coordinates»",
			"L.site = λj:num. depth_site(&0)",
			"probe_limit_extension(«U», «field», «ν», «body», T, «identity»)",
		},
		Conclusion: "window_context(rescaled_system(V, Z), T) ∧ " +
			"(∀l:num. " +
			"    l ≤ window_far_leaves(x) ⇒ " +
			"    {z:prod(num, num) | ∀y:(num → num). y ∈ cone_assignments(T(z)) ⇒ y(l) ∈ B.letters(l)} ∈ " +
			"    «U» ∧ " +
			"    literal_tapped(«U», " +
			"        «field», " +
			"        «ν», " +
			"        «price», " +
			"        T, " +
			"        «d», " +
			"        «sector»(l), " +
			"        λz:prod(num, num). λy:(num → num). batch_coordinates(K, B.decode(l, y(l))), " +
			"        &0))",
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
		},
	},
		func(a *Argument,
			K *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			Z *Arrow[Nat, WindowSystem[Nat]],
			x *Expr[Real],
			G *Expr[Nat],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			B *Expr[TreePacket],
			L *Expr[WindowTest],
			T *Arrow[Prod[Nat, Nat], ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			shadow, system Fact,
			arity, alphabet, sector, legs, tapped, sites Fact,
			extension Fact,
		) {
			type index = Prod[Nat, Nat]
			type scalar = Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]
			U := a.TermAs[Set[Set[index]]]("«U»")
			field := a.TermAs[Fun[index, FieldOps[scalar]]](
				"«field»")
			ν := a.TermAs[Fun2[index, scalar, Real]](
				"«ν»")
			price := a.TermAs[Fun2[index, SiteTensor[scalar, Fun[Nat, Real]], Real]](
				"«price»")
			body := a.TermAs[Fun[index, ConeContext[scalar]]](
				"«body»")
			inclusion := a.TermAs[Fun2[index, Nat, Nat]]("«identity»")
			S := a.TermAs[WindowSystem[index]]("rescaled_system(V, Z)")
			d := a.TermAs[Nat]("«d»")
			zero := a.TermAs[Real]("&0")
			leaves := Derive(func(b *Argument) {
				l := b.FixAs[Nat]()
				leaf := b.Assume()
				active := b.Have(
					"Each leaf indexes both a variable and a leg",
					"l < L.arity ∧ l < L.legs",
					ByArith(leaf, arity, legs))
				data := b.Have(
					"The test inherits the packet alphabet and the leaf sector from the frame",
					"L.alphabet(l) = B.letters(l) ∧ L.sector(l) = «sector»(l)",
					By(shadow, leaf, alphabet, sector, PacketShadowDef))
				leg := b.Have(
					"The matching leg reads this coordinate at depth zero",
					"L.tapped(l) = «coordinates»(l) ∧ L.site(l) = depth_site(&0)",
					Simp(Fwd(tapped), Fwd(sites)),
					Basic())
				fields := b.Conjuncts(
					data,
					"The window alphabet equals the packet alphabet",
					"The sector is the leaf sector")
				decode := b.TermAs[Fun2[Nat, Nat, Int]]("λa:num. batch_coordinates(K, B.decode(l, a))")
				b.Show(
					"Preserve the letter constraint and the tap of its batch coordinates",
					Simp(Rev(fields[0]), Rev(fields[1])),
					By(
						system,
						extension,
						active,
						leg,
						real_order_ring.LessEqRefl,
						WindowLeafExtensionReading.At(U, field, ν, price, L, T, d, l, l, zero, zero, decode)))
			})
			a.Show(
				"Read the target context and its leaf data",
				SplitConj(
					Case(
						"The extension carries the context to the target",
						By(
							system,
							extension,
							probe_limit.ProbeLimitSystemDef.At(U, field, ν, price),
							probe_limit.ProbeLimitExtensionTarget.At(U, field, ν, body, T, inclusion),
							tensor_window.WindowContextDef.At(S, T))),
					Case(
						"Each leaf retains its decoded reading",
						leaves)))
		}),
})}

// RawLeafShadowCharge bounds the change in a reading when the packet
// frame is adjoined to two extensions of one leaf test. The identity
// inclusions preserve each letter and its decoded tap at depth zero.
var RawLeafShadowCharge = rawLeafShadowChargeThm{family.Add(registry.ProofEntry{
	Name: "RawLeafShadowCharge",
	Key:  "prop_b01a1849fc566bc3",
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
			"∀C D:(prod(num, num) → cone_context(set(prod((num → num) → complex, (num → num) → complex)))).",
		Hypotheses: []string{
			"packet_shadow(K, Θ, x, G, δ, μ, B, «F», «w»)",
			"rescaled_limit_system(H, p, t, V, Z)",
			"probe_limit_system(«U», «field», «ν», «price»)",
			"L.arity = «m»",
			"L.alphabet = «F».alphabet",
			"L.sector = «F».sector",
			"L.legs = «m»",
			"L.tapped = «coordinates»",
			"L.site = λj:num. depth_site(&0)",
			"«extends»(C)",
			"«extends»(D)",
		},
		Conclusion: "ultra_below(«U», " +
			"    λz:prod(num, num). |«framed»(D, z) - «framed»(C, z) - («value»(D, z) - «value»(C, z))|, " +
			"    λz:prod(num, num). " +
			"        &calibration_batch(G) * " +
			"        sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)}) * " +
			"        calibration_pitch(G))",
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
			{Name: "extends", Text: "λT:(prod(num, num) → " +
				"        cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"    probe_limit_extension(«U», «field», «ν», «body», T, «identity»)"},
			{Name: "value", Text: "λT:(prod(num, num) → " +
				"        cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λz:prod(num, num). " +
				"    cone_value(«field»(z), «price»(z), T(z))"},
			{Name: "framed", Text: "λT:(prod(num, num) → " +
				"        cone_context(set(prod((num → num) → complex, (num → num) → complex)))). " +
				"λz:prod(num, num). " +
				"    cone_value(«field»(z), «price»(z), cone_adjoin(«field»(z), T(z), «F», «m», «coordinates»))"},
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
			C, D *Arrow[Prod[Nat, Nat], ConeContext[Set[Prod[Fun[Fun[Nat, Nat], Complex], Fun[Fun[Nat, Nat], Complex]]]]],
			shadow, rescaled, system Fact,
			arity, alphabet, sector, legs, tapped, sites Fact,
			firstExtension, secondExtension Fact,
		) {
			type index = Prod[Nat, Nat]

			first := a.Simplified(GroupPremises(
				shadow,
				system,
				arity,
				alphabet,
				sector,
				legs,
				tapped,
				sites,
				firstExtension,
				RawLeafExtensionInputs.At(K, Θ, V, Z, x, G, δ, μ, B, L, C)))
			second := a.Simplified(GroupPremises(
				shadow,
				system,
				arity,
				alphabet,
				sector,
				legs,
				tapped,
				sites,
				secondExtension,
				RawLeafExtensionInputs.At(K, Θ, V, Z, x, G, δ, μ, B, L, D)))
			F := a.TermAs[WindowTest]("«F»")
			output := a.TermAs[Fun2[Fun[Nat, Nat], Nat, Complex]]("«w»")
			recover := a.TermAs[Fun3[index, Nat, Fun[Nat, Nat], Nat]](
				"λz:prod(num, num). «coordinates»")
			a.Show(
				"Compare the two increments using coordinate recovery in both contexts",
				By(
					shadow,
					rescaled,
					first,
					second,
					RawShadowCharge.At(K, Θ, x, G, δ, μ, B, F, output, H, p, t, V, Z, C, D, recover, recover)))
		}),
})}
