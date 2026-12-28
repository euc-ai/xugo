// pile_shape.go — the shape of a table of taps and of a pile
// of packets: taps of one test at two families of depths are one move apart,
// and the fields of a table of taps are those of its test but for the legs
// the taps add; a pile of tests without masks has no mask, so a pile of
// packets has none, and the windows of a pile of packets read legs of the
// pile.

package marked_system

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// WindowTestTapsMoved — the taps of a test at the depths a are the taps at
// any other depths b moved to the sites of the former: the legs of the test
// keep their sites, the tap j stands at the depth a(j), and the mask tops and
// window tops are those of the test. Both sides are one record with the same
// fields.
var WindowTestTapsMoved = windowTestTapsMovedThm{family.Add(registry.ProofEntry{
	Name: "WindowTestTapsMoved",
	Key:  "prop_76e2a8716d785cab",
	Build: family.Theorem("∀T:window_test. ∀k:num. ∀f:(num → (num → num) → num). ∀a b:(num → real). "+
		"    window_test_taps(T, k, f, a) = "+
		"    window_test_move(window_test_taps(T, k, f, b), "+
		"        λj:num. COND(j < T.legs, T.site(j), depth_site(a(j - T.legs))), "+
		"        T.mask_top, "+
		"        T.top)",
		func(
			arg *Argument,
			T *Expr[WindowTest],
			k *Expr[Nat],
			f *Arrow2[Nat, Fun[Nat, Nat], Nat],
			a, b *Arrow[Nat, Real],
		) {
			arg.Show(
				"the depths of the taps enter the sites alone, and "+
					"the move sets the sites, the mask tops and the tops",
				Simp(Fwd(WindowTestTapsDef), Fwd(window_product_formula.WindowTestMoveDef)),
				Refl())
		}),
})}

// WindowTestTapsFields — the table of k taps on a test has k more legs, the
// tapped values and the sites of the test followed by those of the taps, and
// every other field of the test.
var WindowTestTapsFields = windowTestTapsFieldsThm{family.Add(registry.ProofEntry{
	Name: "WindowTestTapsFields",
	Key:  "prop_b5fd9479728b1bde",
	Build: family.Theorem(Statement{
		Binders: "∀T:window_test. ∀k:num. ∀f:(num → (num → num) → num). ∀a:(num → real).",
		Conclusion: "«taps».arity = T.arity ∧ " +
			"«taps».alphabet = T.alphabet ∧ " +
			"«taps».sector = T.sector ∧ " +
			"«taps».legs = T.legs + k ∧ " +
			"«taps».tapped = (λj:num. COND(j < T.legs, T.tapped(j), f(j - T.legs))) ∧ " +
			"«taps».site = (λj:num. COND(j < T.legs, T.site(j), depth_site(a(j - T.legs)))) ∧ " +
			"«taps».masks = T.masks ∧ " +
			"«taps».mask_leg = T.mask_leg ∧ " +
			"«taps».mask_group = T.mask_group ∧ " +
			"«taps».mask_type = T.mask_type ∧ " +
			"«taps».mask_across = T.mask_across ∧ " +
			"«taps».mask_top = T.mask_top ∧ " +
			"«taps».windows = T.windows ∧ " +
			"«taps».window_leg = T.window_leg ∧ " +
			"«taps».number = T.number ∧ " +
			"«taps».denominator = T.denominator ∧ " +
			"«taps».window_type = T.window_type ∧ " +
			"«taps».window_across = T.window_across ∧ " +
			"«taps».band = T.band ∧ " +
			"«taps».top = T.top",
		Abbrev: Abbrev{
			{Name: "taps", Text: "window_test_taps(T, k, f, a)"},
		},
	}, func(
		arg *Argument,
		T *Expr[WindowTest],
		k *Expr[Nat],
		f *Arrow2[Nat, Fun[Nat, Nat], Nat],
		a *Arrow[Nat, Real],
	) {
		arg.Show(
			"each field is read off the record the taps build",
			Simp(Fwd(WindowTestTapsDef)),
			Basic())
	}),
})}

// WindowTestPileMasks — a pile of tests without masks has no mask: the empty
// pile has none, and a join adds the masks of the two tests.
var WindowTestPileMasks = windowTestPileMasksThm{family.Add(registry.ProofEntry{
	Name: "WindowTestPileMasks",
	Key:  "prop_c33bd021749b6375",
	Build: family.Theorem(Statement{
		Binders:    "∀N:num. ∀f:(num → window_test).",
		Hypotheses: []string{"∀α:num. α < N ⇒ f(α).masks = 0"},
		Conclusion: "window_test_pile(N, f).masks = 0",
	}, func(a *Argument, N *Expr[Nat], f *Arrow[Nat, WindowTest]) {
		a.Induct(N)
		a.Base(
			"the empty pile has no mask",
			func(b *Argument) {
				b.Show(
					"its record carries the count zero",
					Simp(Fwd(WindowTestPileDef), Fwd(window_product_formula.WindowTestMasksDef)),
					Basic())
			})
		a.Step(
			"the pile of one more test joins a test without masks to a pile without masks",
			func(b *Argument, previous Fact) {
				noMasks := b.Assume()
				earlier := b.Have(
					"the tests before the last have no mask",
					"∀α:num. α < N ⇒ f(α).masks = 0",
					ByArith(noMasks))
				b.Show(
					"the masks of a join are the masks of its two parts",
					Simp(
						Fwd(WindowTestPileDef),
						Fwd(WindowTestJoinDef),
						Fwd(window_product_formula.WindowTestMasksDef)),
					ByArith(previous, earlier, noMasks.At(N)))
			})
	}),
})}

// PacketPileMasks — a pile of packets has no mask: the test of a packet
// reads its markers as windows and declares no mask, and a pile of tests
// without masks has none.
var PacketPileMasks = packetPileMasksThm{family.Add(registry.ProofEntry{
	Name: "PacketPileMasks",
	Key:  "prop_499d801babf2515a",
	Build: family.Theorem("∀E:field_ops(complex). "+
		"∀Θ:set(real). "+
		"∀x:real. "+
		"∀G:num. "+
		"∀δ:complex. "+
		"∀μ:(num → num → num → complex). "+
		"∀N:num. "+
		"∀P:(num → tree_packet). "+
		"∀τ:real. "+
		"    packet_pile(E, Θ, x, G, δ, μ, N, P, τ).masks = 0",
		func(
			a *Argument,
			E *Expr[FieldOps[Complex]],
			Θ *Expr[Set[Real]],
			x *Expr[Real],
			G *Expr[Nat],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			N *Expr[Nat],
			P *Arrow[Nat, TreePacket],
			τ *Expr[Real],
		) {
			packets := a.Have(
				"the test of a packet has no mask",
				"∀α:num. packet_test(E, Θ, x, G, δ, μ, P(α), τ).masks = 0",
				Derive(func(b *Argument) {
					b.Fix("α")
					b.Show(
						"its record carries the count zero",
						Simp(Fwd(PacketTestDef), Fwd(window_product_formula.WindowTestMasksDef)),
						Refl())
				}))
			a.Show(
				"a pile of tests without masks has none",
				Simp(Fwd(PacketPileDef)),
				By(
					packets,
					At(
						WindowTestPileMasks,
						N,
						a.TermAs[Fun[Nat, WindowTest]]("λα:num. packet_test(E, Θ, x, G, δ, μ, P(α), τ)"))))
		}),
})}

// PacketPileWindowLegs — the windows of a pile of packets of the tree, each
// with a shadow frame, read legs of the pile.
var PacketPileWindowLegs = packetPileWindowLegsThm{family.Add(registry.ProofEntry{
	Name: "PacketPileWindowLegs",
	Key:  "prop_14c712217199c87e",
	Reading: "The markers of a pile of packets are read on legs of the pile: for every window m of " +
		"packet_pile(E, Θ, x, G, δ, μ, N, P, τ) the leg window_leg(m) it names is below the number of " +
		"legs of the pile, provided each packet P(α), α < N, is a packet of the tree with a shadow frame.",
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀N:num. " +
			"∀P:(num → tree_packet). " +
			"∀τ:real. " +
			"∀m:num.",
		Hypotheses: []string{
			"∀α:num. " +
				"    α < N ⇒ " +
				"    tree_packet_on(E, x, G, P(α)) ∧ " +
				"    (∃F:window_test. ∃w:((num → num) → num → complex). " +
				"        packet_shadow(E, Θ, x, G, δ, μ, P(α), F, w))",
			"m < packet_pile(E, Θ, x, G, δ, μ, N, P, τ).windows",
		},
		Conclusion: "packet_pile(E, Θ, x, G, δ, μ, N, P, τ).window_leg(m) < " +
			"packet_pile(E, Θ, x, G, δ, μ, N, P, τ).legs",
	},
		"By induction on N: the empty pile has no window, and the pile of N + 1 packets is the join of "+
			"the pile of N with the test of the packet N (PacketPileDef, WindowTestPileDef), whose windows "+
			"are those of the pile followed by those of the packet test with their legs shifted by the "+
			"legs of the pile, the legs adding up (WindowTestJoinDef). A window j of the test of the "+
			"packet reads the leaf P.leaf(div(j, calibration_batch(G))) of its marker (PacketTestDef), a "+
			"marker below P.markers since j < P.markers · calibration_batch(G), so a leaf at most "+
			"window_far_leaves(x) (TreePacketOnDef); the legs of the packet test are those of its frame, "+
			"the test the ε of PacketFrameDef chooses among the shadow frames the hypothesis provides, and "+
			"a shadow frame has at least window_far_leaves(x) + 2 legs (PacketShadowDef)."),
})}
