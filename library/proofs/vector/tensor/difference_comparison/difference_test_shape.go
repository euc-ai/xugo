// difference_test_shape.go — the shape of the difference tests and of the
// tests with windows on bands: the depths of the rows, the near row of a
// pair, what two tests at two raises and two families of tops share, where
// the taps stand, the windows and masks a test has from its pile of packets,
// and what a window on a band reads.

package difference_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/iterate/nat/nat_product"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_monus"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/marked_system"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/plane_sector"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_array"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// DifferenceDepthBounds — the depth of a row of an array of G positions with
// its first r positions differenced lies between the common depth a and
// a + G, whatever the numbers n of the letters: the depth is a plus the sum,
// over the positions, of the rise of the position at the digit of the row,
// and a rise is 0 or 1.
var DifferenceDepthBounds = differenceDepthBoundsThm{family.Add(registry.ProofEntry{
	Name: "DifferenceDepthBounds",
	Key:  "prop_dcd2f4cc3c72d90d",
	Build: family.Theorem("∀G:num. ∀n:(num → num). ∀a:real. ∀r j:num. "+
		"    a ≤ tensor_depth(G, n, a, difference_rise(r), j) ∧ "+
		"    tensor_depth(G, n, a, difference_rise(r), j) ≤ a + &G",
		func(arg *Argument, G *Expr[Nat], n *Arrow[Nat, Nat], a *Expr[Real], r, j *Expr[Nat]) {
			positions := arg.TermAs[Set[Nat]]("1 .. G")
			rises := arg.TermAs[Fun[Nat, Real]]("λq:num. difference_rise(r, q, word_digit(n, q, j))")
			one := arg.TermAs[Nat]("1")
			unit := arg.TermAs[Real]("&1")
			zeroOrOne := arg.Have(
				"a rise is 0 or 1",
				"∀q l:num. &0 ≤ difference_rise(r, q, l) ∧ difference_rise(r, q, l) ≤ &1",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("q")
					b.FixAs[Nat]("l")
					b.Show(
						"it is 1 on the difference row of a position up to r and 0 on every other row",
						Simp(Fwd(DifferenceRiseDef)),
						ByArith())
				}))
			sumNonneg := arg.Have(
				"so the sum of the rises over the positions is nonnegative",
				"&0 ≤ Σ_{q∈1 .. G} difference_rise(r, q, word_digit(n, q, j))",
				By(zeroOrOne, real_sum.Nonneg.At(positions, rises)))
			sumBound := arg.Have(
				"and at most the number of positions",
				"Σ_{q∈1 .. G} difference_rise(r, q, word_digit(n, q, j)) ≤ &card(1 .. G) * &1",
				By(num_segment.Finite.At(one, G), zeroOrOne, real_sum.Bound.At(positions, rises, unit)))
			sumG := arg.Simplified(sumBound, Fwd(num_segment.CardFromOne))
			arg.Show(
				"the depth is the common depth plus that sum",
				Simp(Fwd(tensor_array.TensorDepthDef)),
				ByArith(sumNonneg, sumG))
		}),
})}

// DifferenceTopTail — beyond the rows, the depths of the taps of two
// difference tests whose raises add up alike agree: a prefix tap and a residue
// tap read neither raise, and the difference of a pair reads their sum.
var DifferenceTopTail = differenceTopTailThm{family.Add(registry.ProofEntry{
	Name: "DifferenceTopTail",
	Key:  "prop_16ef32f4610ec65a",
	Build: family.Theorem(Statement{
		Binders: "∀G:num. ∀F:set(num). ∀g:num. ∀s:real. ∀β:(num → real). ∀t u t' u':real. ∀j:num.",
		Hypotheses: []string{
			"t + u = t' + u'",
			"tensor_words(G, λq:num. 2) ≤ j",
		},
		Conclusion: "difference_top(G, F, g, s, β, t, u, j) = difference_top(G, F, g, s, β, t', u', j)",
	}, func(
		a *Argument,
		G *Expr[Nat],
		F *Expr[Set[Nat]],
		g *Expr[Nat],
		s *Expr[Real],
		β *Arrow[Nat, Real],
		t, u, tPrime, uPrime *Expr[Real],
		j *Expr[Nat],
		sums, beyond Fact,
	) {
		a.Show(
			"past the rows the depth reads the raises through their sum alone",
			Simp(Fwd(DifferenceTopDef)),
			ByArith(sums, beyond))
	}),
})}

// DifferenceTestMoved — a difference test is the difference test at any other
// raises moved to its own sites: the legs of the pile keep their sites, the
// tap j stands at the depth difference_top gives it, and the mask tops and
// window tops are those of the other test. The two are one table of taps on
// the scaled pile at two families of depths, and a table at two families of
// depths is one move apart (marked_system.WindowTestTapsMoved); the legs of
// the scaled pile are those of the pile, and the other test has its sites
// below them, its mask tops and its tops.
var DifferenceTestMoved = differenceTestMovedThm{family.Add(registry.ProofEntry{
	Name: "DifferenceTestMoved",
	Key:  "prop_718ab7e2895d2b17",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀P:(num → tree_packet). " +
			"∀g L a:num. " +
			"∀s:real. " +
			"∀β:(num → real). " +
			"∀t u t' u':real.",
		Conclusion: "difference_test(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u) = " +
			"window_test_move(«twin», " +
			"    λj:num. " +
			"        COND(j < «ℓ», " +
			"            «twin».site(j), " +
			"            depth_site(difference_top(G, F, g, s, β, t, u, j - «ℓ»))), " +
			"    «twin».mask_top, " +
			"    «twin».top)",
		Abbrev: Abbrev{
			{Name: "twin", Text: "difference_test(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t', u')"},
			{
				Name: "pile",
				Text: "packet_pile(E, Θ, x, G, δ, μ, tensor_words(G, λq:num. 2), P, calibration_marker_top(G))",
			},
			{Name: "ℓ", Text: "«pile».legs"},
		},
	}, func(
		arg *Argument,
		E *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		x *Expr[Real],
		G *Expr[Nat],
		δ *Expr[Complex],
		μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
		F *Expr[Set[Nat]],
		P *Arrow[Nat, TreePacket],
		g, L, a *Expr[Nat],
		s *Expr[Real],
		β *Arrow[Nat, Real],
		t, u, tPrime, uPrime *Expr[Real],
	) {
		legs := arg.Have(
			"the scaled pile has the legs of the pile",
			"window_test_scale(s, «pile»).legs = «ℓ»",
			Simp(
				Fwd(window_product_formula.WindowTestScaleDef),
				Fwd(window_product_formula.WindowTestMoveDef),
				Fwd(window_product_formula.WindowTestLegsDef)),
			Refl())
		arg.Show(
			"both tests are tables of the same taps on the scaled pile, at two families of depths",
			Simp(Fwd(DifferenceTestDef), Fwd(DifferenceTableDef), Fwd(marked_system.WindowTestTapsFields)),
			By(legs, marked_system.WindowTestTapsMoved))
	}),
})}

// DifferenceBandTestMoved — a test with windows on bands is the test with the
// same bands and labels at any other raises and tops, moved to its own sites
// and tops: below the legs of the pile the sites are those of the other
// difference test, the tap j stands at the depth difference_top gives it, the
// mask tops are those of the other difference test, and so are the tops of
// its windows, an auxiliary window standing at the depth of the near row of
// its pair raised by its top. The two band tests read every other field off
// their difference tests, which are one move apart (DifferenceTestMoved).
var DifferenceBandTestMoved = differenceBandTestMovedThm{family.Add(registry.ProofEntry{
	Name: "DifferenceBandTestMoved",
	Key:  "prop_622caadbf422ae04",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀P:(num → tree_packet). " +
			"∀g L a:num. " +
			"∀s:real. " +
			"∀β:(num → real). " +
			"∀t u t' u':real. " +
			"∀J:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀I:(num → prod(real, real)). " +
			"∀z z':(num → real).",
		Conclusion: "difference_band_test(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u, J, e, I, z) = " +
			"window_test_move(«twin», " +
			"    λj:num. " +
			"        COND(j < «ℓ», " +
			"            «base».site(j), " +
			"            depth_site(difference_top(G, F, g, s, β, t, u, j - «ℓ»))), " +
			"    «base».mask_top, " +
			"    λm:num. λξ:(num → real). " +
			"        COND(m < «base».windows, " +
			"            «base».top(m, ξ), " +
			"            s * «depth»(difference_word(g, «pair»(m), 0)) + t + z(«band»(m))))",
		Abbrev: Abbrev{
			{
				Name: "twin",
				Text: "difference_band_test(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t', u', J, e, I, z')",
			},
			{Name: "base", Text: "difference_test(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t', u')"},
			{
				Name: "pile",
				Text: "packet_pile(E, Θ, x, G, δ, μ, tensor_words(G, λq:num. 2), P, calibration_marker_top(G))",
			},
			{Name: "ℓ", Text: "«pile».legs"},
			{Name: "depth", Text: "tensor_depth(G, λq:num. 2, calibration_depth(G), difference_rise(g - 1))"},
			{Name: "pair", Text: "λm:num. rem(div(m - «base».windows, calibration_batch(G)), 2 ^ (G - 1))"},
			{Name: "band", Text: "λm:num. div(m - «base».windows, calibration_batch(G) * 2 ^ (G - 1))"},
		},
	}, func(
		arg *Argument,
		E *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		x *Expr[Real],
		G *Expr[Nat],
		δ *Expr[Complex],
		μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
		F *Expr[Set[Nat]],
		P *Arrow[Nat, TreePacket],
		g, L, a *Expr[Nat],
		s *Expr[Real],
		β *Arrow[Nat, Real],
		t, u, tPrime, uPrime *Expr[Real],
		J *Expr[Nat],
		e *Arrow[Nat, Permutation[Complex]],
		I *Arrow[Nat, Prod[Real, Real]],
		z, zPrime *Arrow[Nat, Real],
	) {
		moved := arg.Have(
			"the difference test at (t, u) is the one at (t', u') moved to its sites",
			"difference_test(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u) = "+
				"window_test_move(«base», "+
				"    λj:num. "+
				"        COND(j < «ℓ», "+
				"            «base».site(j), "+
				"            depth_site(difference_top(G, F, g, s, β, t, u, j - «ℓ»))), "+
				"    «base».mask_top, "+
				"    «base».top)",
			Cite(DifferenceTestMoved, E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u, tPrime, uPrime))
		arg.Show(
			"every other field of a band test is read off its difference test, the bands and the labels",
			Simp(Fwd(DifferenceBandTestDef), Fwd(moved), Fwd(window_product_formula.WindowTestMoveDef)),
			Refl())
	}),
})}

// DifferenceBandTestMasks — a test with windows on bands has no mask: its
// masks are those of its difference test, which are those of the table of
// taps on the scaled pile, and the pile of packets has none
// (marked_system.PacketPileMasks); taps and a dilation add no mask.
var DifferenceBandTestMasks = differenceBandTestMasksThm{family.Add(registry.ProofEntry{
	Name: "DifferenceBandTestMasks",
	Key:  "prop_8aa70f4f097be783",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀P:(num → tree_packet). " +
			"∀g L a:num. " +
			"∀s:real. " +
			"∀β:(num → real). " +
			"∀t u:real. " +
			"∀J:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀I:(num → prod(real, real)). " +
			"∀z:(num → real).",
		Conclusion: "«test».masks = 0",
		Abbrev: Abbrev{
			{
				Name: "test",
				Text: "difference_band_test(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u, J, e, I, z)",
			},
		},
	}, func(
		arg *Argument,
		E *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		x *Expr[Real],
		G *Expr[Nat],
		δ *Expr[Complex],
		μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
		F *Expr[Set[Nat]],
		P *Arrow[Nat, TreePacket],
		g, L, a *Expr[Nat],
		s *Expr[Real],
		β *Arrow[Nat, Real],
		t, u *Expr[Real],
		J *Expr[Nat],
		e *Arrow[Nat, Permutation[Complex]],
		I *Arrow[Nat, Prod[Real, Real]],
		z *Arrow[Nat, Real],
	) {
		tapsMasks := arg.Have(
			"taps on a table add no mask",
			"∀T:window_test. ∀k:num. ∀f:(num → (num → num) → num). ∀h:(num → real). "+
				"    window_test_taps(T, k, f, h).masks = T.masks",
			Derive(func(b *Argument) {
				b.Fix("T")
				b.Fix("k")
				b.Fix("f")
				b.Fix("h")
				b.Show(
					"the taps keep the masks of the table",
					Simp(Fwd(marked_system.WindowTestTapsDef), Fwd(window_product_formula.WindowTestMasksDef)),
					Refl())
			}))
		scaleMasks := arg.Have(
			"a dilation adds no mask",
			"∀T:window_test. ∀r:real. window_test_scale(r, T).masks = T.masks",
			Derive(func(b *Argument) {
				b.Fix("T")
				b.Fix("r")
				b.Show(
					"a dilation, a move of the sites and the tops, keeps the masks",
					Simp(
						Fwd(window_product_formula.WindowTestScaleDef),
						Fwd(window_product_formula.WindowTestMoveDef),
						Fwd(window_product_formula.WindowTestMasksDef)),
					Refl())
			}))
		arg.Show(
			"the masks of the band test are those of its difference test, the pile's, and the pile has none",
			Simp(Fwd(DifferenceBandTestDef), Fwd(window_product_formula.WindowTestMasksDef)),
			Simp(Fwd(DifferenceTestDef), Fwd(DifferenceTableDef), Fwd(tapsMasks), Fwd(scaleMasks)),
			By(At(
				marked_system.PacketPileMasks,
				E, Θ, x, G, δ, μ,
				arg.TermAs[Nat]("tensor_words(G, λq:num. 2)"),
				P,
				arg.TermAs[Real]("calibration_marker_top(G)"))))
	}),
})}

// DifferenceTestWindows — the windows of a difference test are the windows of
// its pile of packets, each reading the leg the pile's window reads: the test
// is a table of taps on the scaled pile, and taps and a dilation keep the
// windows and the legs they read.
var DifferenceTestWindows = differenceTestWindowsThm{family.Add(registry.ProofEntry{
	Name: "DifferenceTestWindows",
	Key:  "prop_8ef553e66566f53c",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀P:(num → tree_packet). " +
			"∀g L a:num. " +
			"∀s:real. " +
			"∀β:(num → real). " +
			"∀t u:real.",
		Conclusion: "«test».windows = «pile».windows ∧ " +
			"(∀m:num. «test».window_leg(m) = «pile».window_leg(m))",
		Abbrev: Abbrev{
			{Name: "test", Text: "difference_test(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u)"},
			{
				Name: "pile",
				Text: "packet_pile(E, Θ, x, G, δ, μ, tensor_words(G, λq:num. 2), P, calibration_marker_top(G))",
			},
		},
	}, func(
		arg *Argument,
		E *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		x *Expr[Real],
		G *Expr[Nat],
		δ *Expr[Complex],
		μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
		F *Expr[Set[Nat]],
		P *Arrow[Nat, TreePacket],
		g, L, a *Expr[Nat],
		s *Expr[Real],
		β *Arrow[Nat, Real],
		t, u *Expr[Real],
	) {
		tapsWindows := arg.Have(
			"taps on a table keep its windows",
			"∀T:window_test. ∀k:num. ∀f:(num → (num → num) → num). ∀h:(num → real). "+
				"    window_test_taps(T, k, f, h).windows = T.windows",
			Derive(func(b *Argument) {
				b.Fix("T")
				b.Fix("k")
				b.Fix("f")
				b.Fix("h")
				b.Show(
					"the taps add legs, not windows",
					Simp(Fwd(marked_system.WindowTestTapsDef), Fwd(window_product_formula.WindowTestWindowsDef)),
					Refl())
			}))
		tapsLegs := arg.Have(
			"taps on a table keep the legs its windows read",
			"∀T:window_test. ∀k:num. ∀f:(num → (num → num) → num). ∀h:(num → real). "+
				"    window_test_taps(T, k, f, h).window_leg = T.window_leg",
			Derive(func(b *Argument) {
				b.Fix("T")
				b.Fix("k")
				b.Fix("f")
				b.Fix("h")
				b.Show(
					"the windows keep their legs",
					Simp(Fwd(marked_system.WindowTestTapsDef), Fwd(window_product_formula.WindowTestWindowLegDef)),
					Refl())
			}))
		scaleWindows := arg.Have(
			"a dilation keeps the windows",
			"∀T:window_test. ∀r:real. window_test_scale(r, T).windows = T.windows",
			Derive(func(b *Argument) {
				b.Fix("T")
				b.Fix("r")
				b.Show(
					"a dilation, a move of the sites and the tops, keeps the count of the windows",
					Simp(
						Fwd(window_product_formula.WindowTestScaleDef),
						Fwd(window_product_formula.WindowTestMoveDef),
						Fwd(window_product_formula.WindowTestWindowsDef)),
					Refl())
			}))
		scaleLegs := arg.Have(
			"a dilation keeps the legs its windows read",
			"∀T:window_test. ∀r:real. window_test_scale(r, T).window_leg = T.window_leg",
			Derive(func(b *Argument) {
				b.Fix("T")
				b.Fix("r")
				b.Show(
					"a dilation, a move of the sites and the tops, keeps the legs the windows read",
					Simp(
						Fwd(window_product_formula.WindowTestScaleDef),
						Fwd(window_product_formula.WindowTestMoveDef),
						Fwd(window_product_formula.WindowTestWindowLegDef)),
					Refl())
			}))
		arg.Show(
			"the difference test is a table of taps on the scaled pile",
			Simp(
				Fwd(DifferenceTestDef),
				Fwd(DifferenceTableDef),
				Fwd(tapsWindows),
				Fwd(tapsLegs),
				Fwd(scaleWindows),
				Fwd(scaleLegs)),
			Basic())
	}),
})}

// DifferenceBandTestMarkerLeg — on a marker window, a window of its
// difference test, a band test reads the leg the difference test reads: the
// windows of the difference test are the markers of the packets, and the band
// windows are added after them.
var DifferenceBandTestMarkerLeg = differenceBandTestMarkerLegThm{family.Add(registry.ProofEntry{
	Name: "DifferenceBandTestMarkerLeg",
	Key:  "prop_cf19d136a506f203",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀P:(num → tree_packet). " +
			"∀g L a:num. " +
			"∀s:real. " +
			"∀β:(num → real). " +
			"∀t u:real. " +
			"∀J:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀I:(num → prod(real, real)). " +
			"∀z:(num → real). " +
			"∀m:num.",
		Hypotheses: []string{"m < «base».windows"},
		Conclusion: "«test».window_leg(m) = «base».window_leg(m)",
		Abbrev: Abbrev{
			{Name: "base", Text: "difference_test(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u)"},
			{
				Name: "test",
				Text: "difference_band_test(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u, J, e, I, z)",
			},
		},
	}, func(
		arg *Argument,
		E *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		x *Expr[Real],
		G *Expr[Nat],
		δ *Expr[Complex],
		μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
		F *Expr[Set[Nat]],
		P *Arrow[Nat, TreePacket],
		g, L, a *Expr[Nat],
		s *Expr[Real],
		β *Arrow[Nat, Real],
		t, u *Expr[Real],
		J *Expr[Nat],
		e *Arrow[Nat, Permutation[Complex]],
		I *Arrow[Nat, Prod[Real, Real]],
		z *Arrow[Nat, Real],
		m *Expr[Nat],
		marker Fact,
	) {
		arg.Show(
			"below the count of the difference test's windows the band test reads its window legs",
			Simp(Fwd(DifferenceBandTestDef), Fwd(window_product_formula.WindowTestWindowLegDef)),
			By(marker))
	}),
})}

// DifferenceBandTestSitesTops — a test with windows on bands has the sites
// and the mask tops of its difference test and, on the windows of the
// difference test, its tops: it is the record of the difference test with
// the band windows added after those windows.
var DifferenceBandTestSitesTops = differenceBandTestSitesTopsThm{family.Add(registry.ProofEntry{
	Name: "DifferenceBandTestSitesTops",
	Key:  "prop_37122142ff287c12",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀P:(num → tree_packet). " +
			"∀g L a:num. " +
			"∀s:real. " +
			"∀β:(num → real). " +
			"∀t u:real. " +
			"∀J:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀I:(num → prod(real, real)). " +
			"∀z:(num → real).",
		Conclusion: "«test».site = «base».site ∧ " +
			"«test».mask_top = «base».mask_top ∧ " +
			"(∀m:num. ∀ξ:(num → real). m < «base».windows ⇒ «test».top(m, ξ) = «base».top(m, ξ))",
		Abbrev: Abbrev{
			{Name: "test", Text: "difference_band_test(E, " +
				"    Θ, " +
				"    x, " +
				"    G, " +
				"    δ, " +
				"    μ, " +
				"    F, " +
				"    P, " +
				"    g, " +
				"    L, " +
				"    a, " +
				"    s, " +
				"    β, " +
				"    t, " +
				"    u, " +
				"    J, " +
				"    e, " +
				"    I, " +
				"    z)"},
			{Name: "base", Text: "difference_test(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u)"},
		},
	}, func(
		arg *Argument,
		E *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		x *Expr[Real],
		G *Expr[Nat],
		δ *Expr[Complex],
		μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
		F *Expr[Set[Nat]],
		P *Arrow[Nat, TreePacket],
		g, L, a *Expr[Nat],
		s *Expr[Real],
		β *Arrow[Nat, Real],
		t, u *Expr[Real],
		J *Expr[Nat],
		e *Arrow[Nat, Permutation[Complex]],
		I *Arrow[Nat, Prod[Real, Real]],
		z *Arrow[Nat, Real],
	) {
		sites := arg.Have(
			"the band test has the sites of its difference test",
			"«test».site = «base».site",
			Simp(Fwd(DifferenceBandTestDef)),
			Refl())
		maskTops := arg.Have(
			"and its mask tops",
			"«test».mask_top = «base».mask_top",
			Simp(Fwd(DifferenceBandTestDef)),
			Refl())
		tops := arg.Have(
			"a window of the difference test keeps its top, the band windows coming after it",
			"∀m:num. ∀ξ:(num → real). m < «base».windows ⇒ «test».top(m, ξ) = «base».top(m, ξ)",
			Derive(func(b *Argument) {
				b.Fix("m")
				b.Fix("ξ")
				marker := b.Assume()
				b.Show(
					"below the count of the difference test's windows the band test reads its tops",
					Simp(Fwd(DifferenceBandTestDef)),
					By(marker))
			}))
		arg.Show(
			"the sites, the mask tops and the tops on the windows of the difference test",
			By(sites, maskTops, tops))
	}),
})}

// DifferenceBandTestTapSite — beyond the legs of the pile a test with windows
// on bands taps at the depths of difference_top: with ℓ the number of the
// legs of the pile, a leg j from ℓ on is the tap j − ℓ, at the depth
// difference_top gives it, and where it is a row, at the tensor depth of the
// row dilated by s and raised by t. The band test has the sites of its
// difference test (DifferenceBandTestSitesTops), the table of taps on the
// scaled pile at those depths, and the scaled pile has the legs of the pile.
var DifferenceBandTestTapSite = differenceBandTestTapSiteThm{family.Add(registry.ProofEntry{
	Name: "DifferenceBandTestTapSite",
	Key:  "prop_7d846b473d19db9c",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀P:(num → tree_packet). " +
			"∀g L a:num. " +
			"∀s:real. " +
			"∀β:(num → real). " +
			"∀t u:real. " +
			"∀J:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀I:(num → prod(real, real)). " +
			"∀z:(num → real). " +
			"∀j:num.",
		Hypotheses: []string{"«ℓ» ≤ j"},
		Conclusion: "«test».site(j) = depth_site(difference_top(G, F, g, s, β, t, u, j - «ℓ»)) ∧ " +
			"(j < «ℓ» + tensor_words(G, λq:num. 2) ⇒ «test».site(j) = depth_site(s * «depth»(j - «ℓ») + t))",
		Abbrev: Abbrev{
			{Name: "test", Text: "difference_band_test(E, " +
				"    Θ, " +
				"    x, " +
				"    G, " +
				"    δ, " +
				"    μ, " +
				"    F, " +
				"    P, " +
				"    g, " +
				"    L, " +
				"    a, " +
				"    s, " +
				"    β, " +
				"    t, " +
				"    u, " +
				"    J, " +
				"    e, " +
				"    I, " +
				"    z)"},
			{Name: "ℓ", Text: "window_test_legs( " +
				"    packet_pile(E, Θ, x, G, δ, μ, tensor_words(G, λq:num. 2), P, calibration_marker_top(G)))"},
			{Name: "depth", Text: "tensor_depth(G, λq:num. 2, calibration_depth(G), difference_rise(g - 1))"},
		},
	}, func(
		arg *Argument,
		E *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		x *Expr[Real],
		G *Expr[Nat],
		δ *Expr[Complex],
		μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
		F *Expr[Set[Nat]],
		P *Arrow[Nat, TreePacket],
		g, L, a *Expr[Nat],
		s *Expr[Real],
		β *Arrow[Nat, Real],
		t, u *Expr[Real],
		J *Expr[Nat],
		e *Arrow[Nat, Permutation[Complex]],
		I *Arrow[Nat, Prod[Real, Real]],
		z *Arrow[Nat, Real],
		j *Expr[Nat],
		beyond Fact,
	) {
		overBase := arg.Conjuncts(
			At(DifferenceBandTestSitesTops, E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u, J, e, I, z),
			"the band test has the sites of its difference test",
			"its mask tops",
			"and, on the windows of the difference test, its tops")
		notBelow := arg.Have(
			"the leg is none of the pile's",
			"¬(j < «ℓ»)",
			ByArith(beyond))
		tap := arg.Have(
			"the leg is the tap j − ℓ of the table of taps on "+
				"the scaled pile, at the depth difference_top gives it",
			"«test».site(j) = depth_site(difference_top(G, F, g, s, β, t, u, j - «ℓ»))",
			Simp(
				Fwd(overBase[0]),
				Fwd(DifferenceTestDef),
				Fwd(DifferenceTableDef),
				Fwd(marked_system.WindowTestTapsFields),
				Fwd(window_product_formula.WindowTestScaleDef),
				Fwd(window_product_formula.WindowTestMoveDef)),
			By(notBelow))
		arg.Show(
			"the site of the tap, and of a row among the taps",
			SplitConj(
				Case(
					"the tap stands at the depth difference_top gives it",
					By(tap)),
				Case(
					"a row stands at its tensor depth dilated by s and raised by t",
					Derive(func(b *Argument) {
						row := b.Assume()
						inRange := b.Have(
							"the number of the row is below the number of words",
							"j - «ℓ» < tensor_words(G, λq:num. 2)",
							ByArith(beyond, row))
						rowDepth := b.Have(
							"the depth of a row is its tensor depth dilated by s, plus the raise t",
							"difference_top(G, F, g, s, β, t, u, j - «ℓ») = s * «depth»(j - «ℓ») + t",
							Simp(Fwd(DifferenceTopDef)),
							By(inRange))
						b.Show(
							"the tap stands at that depth",
							By(tap, rowDepth))
					}))))
	}),
})}

// DifferenceBandTestRaises — two tests with windows on the same bands, with
// the same labels, at any raises and tops agree in every field but the sites
// and the tops of the windows: one is the other moved
// (DifferenceBandTestMoved), a move keeps every field but the sites, the mask
// tops and the tops, and the mask tops it sets are those of the other's
// difference test, which the other has (DifferenceBandTestSitesTops).
var DifferenceBandTestRaises = differenceBandTestRaisesThm{family.Add(registry.ProofEntry{
	Name: "DifferenceBandTestRaises",
	Key:  "prop_68c4ddfb940cff84",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀P:(num → tree_packet). " +
			"∀g L a:num. " +
			"∀s:real. " +
			"∀β:(num → real). " +
			"∀t u t' u':real. " +
			"∀J:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀I:(num → prod(real, real)). " +
			"∀z z':(num → real).",
		Conclusion: "«test».arity = «twin».arity ∧ " +
			"«test».alphabet = «twin».alphabet ∧ " +
			"«test».sector = «twin».sector ∧ " +
			"«test».legs = «twin».legs ∧ " +
			"«test».tapped = «twin».tapped ∧ " +
			"«test».masks = «twin».masks ∧ " +
			"«test».mask_leg = «twin».mask_leg ∧ " +
			"«test».mask_group = «twin».mask_group ∧ " +
			"«test».mask_type = «twin».mask_type ∧ " +
			"«test».mask_across = «twin».mask_across ∧ " +
			"«test».mask_top = «twin».mask_top ∧ " +
			"«test».windows = «twin».windows ∧ " +
			"«test».window_leg = «twin».window_leg ∧ " +
			"«test».number = «twin».number ∧ " +
			"«test».denominator = «twin».denominator ∧ " +
			"«test».window_type = «twin».window_type ∧ " +
			"«test».window_across = «twin».window_across ∧ " +
			"«test».band = «twin».band",
		Abbrev: Abbrev{
			{Name: "test", Text: "difference_band_test(E, " +
				"    Θ, " +
				"    x, " +
				"    G, " +
				"    δ, " +
				"    μ, " +
				"    F, " +
				"    P, " +
				"    g, " +
				"    L, " +
				"    a, " +
				"    s, " +
				"    β, " +
				"    t, " +
				"    u, " +
				"    J, " +
				"    e, " +
				"    I, " +
				"    z)"},
			{Name: "twin", Text: "difference_band_test(E, " +
				"    Θ, " +
				"    x, " +
				"    G, " +
				"    δ, " +
				"    μ, " +
				"    F, " +
				"    P, " +
				"    g, " +
				"    L, " +
				"    a, " +
				"    s, " +
				"    β, " +
				"    t', " +
				"    u', " +
				"    J, " +
				"    e, " +
				"    I, " +
				"    z')"},
		},
	}, func(
		arg *Argument,
		E *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		x *Expr[Real],
		G *Expr[Nat],
		δ *Expr[Complex],
		μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
		F *Expr[Set[Nat]],
		P *Arrow[Nat, TreePacket],
		g, L, a *Expr[Nat],
		s *Expr[Real],
		β *Arrow[Nat, Real],
		t, u, tPrime, uPrime *Expr[Real],
		J *Expr[Nat],
		e *Arrow[Nat, Permutation[Complex]],
		I *Arrow[Nat, Prod[Real, Real]],
		z, zPrime *Arrow[Nat, Real],
	) {
		moved := arg.Simplified(At(
			DifferenceBandTestMoved,
			E,
			Θ,
			x,
			G,
			δ,
			μ,
			F,
			P,
			g,
			L,
			a,
			s,
			β,
			t,
			u,
			tPrime,
			uPrime,
			J,
			e,
			I,
			z,
			zPrime))
		twinOverBase := arg.Conjuncts(
			At(
				DifferenceBandTestSitesTops,
				E,
				Θ,
				x,
				G,
				δ,
				μ,
				F,
				P,
				g,
				L,
				a,
				s,
				β,
				tPrime,
				uPrime,
				J,
				e,
				I,
				zPrime),
			"the twin has the sites of its difference test",
			"its mask tops",
			"and, on the windows of the difference test, its tops")
		arg.Show(
			"a move keeps every field but the sites and the tops, and the mask tops it sets are the twin's own",
			Simp(Fwd(moved), Fwd(window_product_formula.WindowTestMoveDef), Fwd(twinOverBase[1])),
			Basic())
	}),
})}

// DifferenceBandTestRaisesPile — two tests with windows on the same bands,
// with the same labels, at any raises and tops have the legs of the pile at
// the same sites and the windows of their difference tests, as many in both,
// at the same tops: one is the other moved (DifferenceBandTestMoved), the
// move leaves those sites and tops as the other's difference test has them,
// and the other has them from its difference test
// (DifferenceBandTestSitesTops); both difference tests have the windows of
// the pile (DifferenceTestWindows).
var DifferenceBandTestRaisesPile = differenceBandTestRaisesPileThm{family.Add(registry.ProofEntry{
	Name: "DifferenceBandTestRaisesPile",
	Key:  "prop_6bdff7afd38d1184",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀P:(num → tree_packet). " +
			"∀g L a:num. " +
			"∀s:real. " +
			"∀β:(num → real). " +
			"∀t u t' u':real. " +
			"∀J:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀I:(num → prod(real, real)). " +
			"∀z z':(num → real).",
		Conclusion: "(∀j:num. j < «ℓ» ⇒ «test».site(j) = «twin».site(j)) ∧ " +
			"«base».windows = «twin base».windows ∧ " +
			"(∀m:num. ∀ξ:(num → real). m < «twin base».windows ⇒ «test».top(m, ξ) = «twin».top(m, ξ))",
		Abbrev: Abbrev{
			{Name: "test", Text: "difference_band_test(E, " +
				"    Θ, " +
				"    x, " +
				"    G, " +
				"    δ, " +
				"    μ, " +
				"    F, " +
				"    P, " +
				"    g, " +
				"    L, " +
				"    a, " +
				"    s, " +
				"    β, " +
				"    t, " +
				"    u, " +
				"    J, " +
				"    e, " +
				"    I, " +
				"    z)"},
			{Name: "twin", Text: "difference_band_test(E, " +
				"    Θ, " +
				"    x, " +
				"    G, " +
				"    δ, " +
				"    μ, " +
				"    F, " +
				"    P, " +
				"    g, " +
				"    L, " +
				"    a, " +
				"    s, " +
				"    β, " +
				"    t', " +
				"    u', " +
				"    J, " +
				"    e, " +
				"    I, " +
				"    z')"},
			{Name: "base", Text: "difference_test(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u)"},
			{Name: "twin base", Text: "difference_test(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t', u')"},
			{Name: "ℓ", Text: "window_test_legs( " +
				"    packet_pile(E, Θ, x, G, δ, μ, tensor_words(G, λq:num. 2), P, calibration_marker_top(G)))"},
		},
	}, func(
		arg *Argument,
		E *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		x *Expr[Real],
		G *Expr[Nat],
		δ *Expr[Complex],
		μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
		F *Expr[Set[Nat]],
		P *Arrow[Nat, TreePacket],
		g, L, a *Expr[Nat],
		s *Expr[Real],
		β *Arrow[Nat, Real],
		t, u, tPrime, uPrime *Expr[Real],
		J *Expr[Nat],
		e *Arrow[Nat, Permutation[Complex]],
		I *Arrow[Nat, Prod[Real, Real]],
		z, zPrime *Arrow[Nat, Real],
	) {
		moved := arg.Simplified(At(
			DifferenceBandTestMoved,
			E,
			Θ,
			x,
			G,
			δ,
			μ,
			F,
			P,
			g,
			L,
			a,
			s,
			β,
			t,
			u,
			tPrime,
			uPrime,
			J,
			e,
			I,
			z,
			zPrime))
		twinOverBase := arg.Conjuncts(
			At(
				DifferenceBandTestSitesTops,
				E,
				Θ,
				x,
				G,
				δ,
				μ,
				F,
				P,
				g,
				L,
				a,
				s,
				β,
				tPrime,
				uPrime,
				J,
				e,
				I,
				zPrime),
			"the twin has the sites of its difference test",
			"its mask tops",
			"and, on the windows of the difference test, its tops")
		siteBelow := arg.Have(
			"the legs of the pile stand at the same sites in the two tests",
			"∀j:num. j < «ℓ» ⇒ «test».site(j) = «twin».site(j)",
			Derive(func(b *Argument) {
				b.Fix("j")
				below := b.Assume()
				b.Show(
					"the move leaves the leg at its site in the twin's difference test, the twin's own site",
					Simp(Fwd(moved), Fwd(window_product_formula.WindowTestMoveDef), Fwd(twinOverBase[0])),
					By(below))
			}))
		baseWindows := arg.Have(
			"the two difference tests have the windows of the pile",
			"«base».windows = «twin base».windows",
			By(
				At(DifferenceTestWindows, E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u),
				At(DifferenceTestWindows, E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, tPrime, uPrime)))
		topsBelow := arg.Have(
			"the windows of the difference tests stand at the same tops in the two tests",
			"∀m:num. ∀ξ:(num → real). m < «twin base».windows ⇒ «test».top(m, ξ) = «twin».top(m, ξ)",
			Derive(func(b *Argument) {
				m := b.FixAs[Nat]("m")
				ξ := b.FixAs[Fun[Nat, Real]]("ξ")
				marker := b.Assume()
				b.Show(
					"the move leaves the window at its top in the twin's difference test, the twin's own top",
					Simp(Fwd(moved), Fwd(window_product_formula.WindowTestMoveDef)),
					By(marker, twinOverBase[2].At(m, ξ)))
			}))
		arg.Show(
			"the two tests agree in the sites of the pile's legs and the tops of its windows, as many in both",
			By(siteBelow, baseWindows, topsBelow))
	}),
})}

// DifferenceBandTestSiteTail — beyond the rows, two tests with windows on the
// same bands whose raises add up alike have the same sites: each taps at the
// depth difference_top gives it (DifferenceBandTestTapSite), and past the rows
// the depths read the raises through their sum alone (DifferenceTopTail).
var DifferenceBandTestSiteTail = differenceBandTestSiteTailThm{family.Add(registry.ProofEntry{
	Name: "DifferenceBandTestSiteTail",
	Key:  "prop_5dea74c9880a5007",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀P:(num → tree_packet). " +
			"∀g L a:num. " +
			"∀s:real. " +
			"∀β:(num → real). " +
			"∀t u t' u':real. " +
			"∀J:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀I:(num → prod(real, real)). " +
			"∀z z':(num → real). " +
			"∀j:num.",
		Hypotheses: []string{
			"t + u = t' + u'",
			"«ℓ» + tensor_words(G, λq:num. 2) ≤ j",
		},
		Conclusion: "«test».site(j) = «twin».site(j)",
		Abbrev: Abbrev{
			{Name: "test", Text: "difference_band_test(E, " +
				"    Θ, " +
				"    x, " +
				"    G, " +
				"    δ, " +
				"    μ, " +
				"    F, " +
				"    P, " +
				"    g, " +
				"    L, " +
				"    a, " +
				"    s, " +
				"    β, " +
				"    t, " +
				"    u, " +
				"    J, " +
				"    e, " +
				"    I, " +
				"    z)"},
			{Name: "twin", Text: "difference_band_test(E, " +
				"    Θ, " +
				"    x, " +
				"    G, " +
				"    δ, " +
				"    μ, " +
				"    F, " +
				"    P, " +
				"    g, " +
				"    L, " +
				"    a, " +
				"    s, " +
				"    β, " +
				"    t', " +
				"    u', " +
				"    J, " +
				"    e, " +
				"    I, " +
				"    z')"},
			{Name: "ℓ", Text: "window_test_legs( " +
				"    packet_pile(E, Θ, x, G, δ, μ, tensor_words(G, λq:num. 2), P, calibration_marker_top(G)))"},
		},
	}, func(
		arg *Argument,
		E *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		x *Expr[Real],
		G *Expr[Nat],
		δ *Expr[Complex],
		μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
		F *Expr[Set[Nat]],
		P *Arrow[Nat, TreePacket],
		g, L, a *Expr[Nat],
		s *Expr[Real],
		β *Arrow[Nat, Real],
		t, u, tPrime, uPrime *Expr[Real],
		J *Expr[Nat],
		e *Arrow[Nat, Permutation[Complex]],
		I *Arrow[Nat, Prod[Real, Real]],
		z, zPrime *Arrow[Nat, Real],
		j *Expr[Nat],
		sums, beyond Fact,
	) {
		past := arg.Have(
			"the leg is a tap past the rows",
			"«ℓ» ≤ j ∧ tensor_words(G, λq:num. 2) ≤ j - «ℓ»",
			ByArith(beyond))
		arg.Show(
			"each test taps at the depth difference_top gives it, and past the rows the two depths agree",
			By(
				At(DifferenceBandTestTapSite, E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u, J, e, I, z, j),
				At(
					DifferenceBandTestTapSite,
					E,
					Θ,
					x,
					G,
					δ,
					μ,
					F,
					P,
					g,
					L,
					a,
					s,
					β,
					tPrime,
					uPrime,
					J,
					e,
					I,
					zPrime,
					j),
				past,
				sums,
				At(DifferenceTopTail, G, F, g, s, β, t, u, tPrime, uPrime, arg.TermAs[Nat]("j - «ℓ»"))))
	}),
})}

// DifferenceBandTestBodies — over any field, the bodies of two tests with
// windows on the same bands, with the same labels, at any raises and tops
// have the same variables: a body has the arity, the alphabets and the
// sectors of its test, and the two tests agree in those
// (DifferenceBandTestRaises).
var DifferenceBandTestBodies = differenceBandTestBodiesThm{family.Add(registry.ProofEntry{
	Name: "DifferenceBandTestBodies",
	Key:  "prop_b78f3b9d8039cec8",
	Build: family.Theorem(Statement{
		Binders: "∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀P:(num → tree_packet). " +
			"∀g L a:num. " +
			"∀s:real. " +
			"∀β:(num → real). " +
			"∀t u t' u':real. " +
			"∀J:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀I:(num → prod(real, real)). " +
			"∀z z':(num → real). " +
			"∀K:field_ops(A).",
		Conclusion: "cone_same_variables(window_test_body(K, «test»), window_test_body(K, «twin»))",
		Abbrev: Abbrev{
			{Name: "test", Text: "difference_band_test(E, " +
				"    Θ, " +
				"    x, " +
				"    G, " +
				"    δ, " +
				"    μ, " +
				"    F, " +
				"    P, " +
				"    g, " +
				"    L, " +
				"    a, " +
				"    s, " +
				"    β, " +
				"    t, " +
				"    u, " +
				"    J, " +
				"    e, " +
				"    I, " +
				"    z)"},
			{Name: "twin", Text: "difference_band_test(E, " +
				"    Θ, " +
				"    x, " +
				"    G, " +
				"    δ, " +
				"    μ, " +
				"    F, " +
				"    P, " +
				"    g, " +
				"    L, " +
				"    a, " +
				"    s, " +
				"    β, " +
				"    t', " +
				"    u', " +
				"    J, " +
				"    e, " +
				"    I, " +
				"    z')"},
		},
	}, func(
		arg *Argument,
		E *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		x *Expr[Real],
		G *Expr[Nat],
		δ *Expr[Complex],
		μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
		F *Expr[Set[Nat]],
		P *Arrow[Nat, TreePacket],
		g, L, a *Expr[Nat],
		s *Expr[Real],
		β *Arrow[Nat, Real],
		t, u, tPrime, uPrime *Expr[Real],
		J *Expr[Nat],
		e *Arrow[Nat, Permutation[Complex]],
		I *Arrow[Nat, Prod[Real, Real]],
		z, zPrime *Arrow[Nat, Real],
		K *Expr[FieldOps[A]],
	) {
		variables := arg.Have(
			"the body of a test has the arity, the alphabets and the sectors of the test",
			"∀T:window_test. "+
				"    window_test_body(K, T).arity = T.arity ∧ "+
				"    window_test_body(K, T).alphabet = T.alphabet ∧ "+
				"    window_test_body(K, T).sector = T.sector",
			Derive(func(b *Argument) {
				b.Fix("T")
				b.Show(
					"the body is built on the variables of its test",
					Simp(Fwd(window_product_formula.WindowTestBodyDef)),
					Basic())
			}))
		fields := arg.Simplified(At(
			DifferenceBandTestRaises,
			E,
			Θ,
			x,
			G,
			δ,
			μ,
			F,
			P,
			g,
			L,
			a,
			s,
			β,
			t,
			u,
			tPrime,
			uPrime,
			J,
			e,
			I,
			z,
			zPrime))
		arg.Show(
			"the two tests have one arity and the same alphabets and sectors, and so have their bodies",
			Simp(Fwd(cone_context.ConeSameVariablesDef), Fwd(variables), Fwd(fields)),
			Basic())
	}),
})}

// DifferenceWordBelow — the near row of a pair is one of the words: for a
// pair α below 2^(G − 1) of a two-letter array of G positions and any g, the
// row difference_word(g, α, 0) is below the number of the words. The row
// keeps the remainder of α by 2^(g − 1) and moves its quotient from the
// multiples of 2^(g − 1) to those of 2^g, at most twice as far, so it is at
// most twice the pair.
var DifferenceWordBelow = differenceWordBelowThm{family.Add(registry.ProofEntry{
	Name: "DifferenceWordBelow",
	Key:  "prop_7e9a966a5006aecf",
	Build: family.Theorem(Statement{
		Binders: "∀G g α:num.",
		Hypotheses: []string{
			"α < 2 ^ (G - 1)",
		},
		Conclusion: "difference_word(g, α, 0) < tensor_words(G, λq:num. 2)",
	}, func(a *Argument, G, g, α *Expr[Nat], pair Fact) {
		two := a.TermAs[Nat]("2")
		one := a.TermAs[Nat]("1")
		half := a.TermAs[Nat]("2 ^ (g - 1)")
		words := a.Have(
			"the words of an array of two letters at G positions number 2^G",
			"tensor_words(G, λq:num. 2) = 2 ^ G",
			Simp(Fwd(tensor_array.TensorWordsDef)),
			By(
				nat_product.NatProductConst.At(a.TermAs[Set[Nat]]("1 .. G"), two),
				num_segment.CardFromOne.At(G),
				num_segment.Finite))
		doubling := a.Have(
			"a power of two past the zeroth is twice the power before it",
			"∀n:num. n ≠ 0 ⇒ 2 ^ n = 2 * 2 ^ (n - 1)",
			Derive(func(b *Argument) {
				b.FixAs[Nat]("n")
				positive := b.Assume()
				successor := b.Have(
					"n is the successor of the exponent before it",
					"n - 1 + 1 = n",
					ByArith(positive))
				b.Show(
					"and the power at a successor is twice the power before it",
					By(
						successor,
						nat_arith.PowAdd.At(two, b.TermAs[Nat]("n - 1"), one),
						nat_arith.PowOne.At(two),
						nat_arith.MulSym.At(b.TermAs[Nat]("2 ^ (n - 1)"), two)))
			}))
		division := a.Have(
			"the pair divides by 2^(g − 1) with a remainder below it",
			"α = div(α, 2 ^ (g - 1)) * 2 ^ (g - 1) + rem(α, 2 ^ (g - 1)) ∧ rem(α, 2 ^ (g - 1)) < 2 ^ (g - 1)",
			By(nat_arith.PowTwoNonzero.At(a.TermAs[Nat]("g - 1")), nat_div_mod.Division.At(α, half)))
		twice := a.Have(
			"the row is at most twice the pair",
			"difference_word(g, α, 0) ≤ 2 * α",
			Derive(func(b *Argument) {
				b.Do(Simp(Fwd(DifferenceWordDef)))
				positive := b.Unless(
					b.TermAs[Bool]("g = 0"),
					"at g = 0 both powers are 1 and the row is the pair",
					Given(func(c *Argument, zero Fact) {
						c.Show(
							"the row is the remainder plus the quotient, the pair itself",
							ByArith(zero, division))
					}))
				b.Show(
					"past g = 0 the power 2^g is twice 2^(g − 1), so the quotient is doubled",
					ByArith(positive, division, doubling.At(g)))
			}))
		some := a.Unless(
			a.TermAs[Bool]("G = 0"),
			"with no position the one pair is 0 and its row is 0, below the one word",
			Given(func(b *Argument, none Fact) {
				b.Show(
					"below 2^(0 − 1) = 1 the pair is 0, and the words number 2^0 = 1",
					ByArith(pair, none, twice, words))
			}))
		a.Show(
			"with a position, twice a pair below 2^(G − 1) is below 2^G, the number of the words",
			ByArith(pair, twice, words, some, doubling.At(G)))
	}),
})}

// JetBandWindowReading — what an auxiliary window of a band test reads in a
// rescaled limit system. A band test has no mask, so its reading k is its
// window k. From the count of the windows of its difference test on, the
// record of the test gives the window k a band i, a pair and a coordinate of
// the batch, whether or not k is still below the count of the windows of the
// band test, and there: the window is of the type of the sector of the root;
// its floor is the height of the tap of the near row of the pair, the depth
// of the row dilated by s and raised by t; its profile is the rectangle
// raised by z(i) over that floor on the momenta of the root sector whose
// radius lies in the interval I(i), z(i) being nonnegative, so its probe is
// the window probe of that rectangle; and its argument at an assignment is
// the residue of the coordinate, mapped by the label e(i), of the vector
// that the letter of the near row stands for at the outputs of the packets.
// The leg the window names is the tap of the near row, a row of the array,
// which the test places at that height, and the denominator of the window is
// one, of rescaled valuation zero, so on the rectangle the profile is the
// top.
var JetBandWindowReading = jetBandWindowReadingThm{family.Add(registry.ProofEntry{
	Name: "JetBandWindowReading",
	Key:  "prop_66cb63bca662e70f",
	Build: family.Theorem(Statement{
		Binders: "∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:num. " +
			"∀ϑ:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
			"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀P:(num → tree_packet). " +
			"∀g L a:num. " +
			"∀s:real. " +
			"∀β:(num → real). " +
			"∀t u:real. " +
			"∀J:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀I:(num → prod(real, real)). " +
			"∀z:(num → real). " +
			"∀k:num.",
		Hypotheses: []string{
			"rescaled_limit_system(H, p, ϑ, V, Z)",
			"«base».windows ≤ k",
			"&0 ≤ z(«band»)",
		},
		Conclusion: "«test».window_type(k) = root_sector(calibration_pitch(G)) ∧ " +
			"«test».site(«test».window_leg(k), 1) = «floor» ∧ " +
			"window_test_profile(«test», k, rescaled_valuation(V, Z, «test».denominator(k))) = " +
			"window_rectangle(«floor», «floor» + z(«band»), «rect») ∧ " +
			"(λw:prod(num, D). window_test_probe(V, Z, «test», w, k)) = " +
			"window_probe(Z, " +
			"    root_sector(calibration_pitch(G)), " +
			"    «floor», " +
			"    window_rectangle(«floor», «floor» + z(«band»), «rect»)) ∧ " +
			"(∀w:prod(num, D). ∀y:(num → num). " +
			"    window_test_argument(V, Z, «test», w, k, y) = " +
			"    window_residue(rescaled_system(V, Z), " +
			"        w, " +
			"        window_constant(rescaled_system(V, Z), " +
			"            w, " +
			"            permutation_map(e(«band»), " +
			"                literal_vector(E, " +
			"                    calibration_batch(G), " +
			"                    tensor_letter(E, " +
			"                        G, " +
			"                        F, " +
			"                        λq:num. 2, " +
			"                        L, " +
			"                        difference_rows(g - 1), " +
			"                        «row», " +
			"                        «outputs»(y)), " +
			"                    «coordinate»)))))",
		Abbrev: Abbrev{
			{Name: "test", Text: "difference_band_test(E, " +
				"    Θ, " +
				"    x, " +
				"    G, " +
				"    δ, " +
				"    μ, " +
				"    F, " +
				"    P, " +
				"    g, " +
				"    L, " +
				"    a, " +
				"    s, " +
				"    β, " +
				"    t, " +
				"    u, " +
				"    J, " +
				"    e, " +
				"    I, " +
				"    z)"},
			{Name: "base", Text: "difference_test(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u)"},
			{Name: "pile", Text: "packet_pile(E, " +
				"    Θ, " +
				"    x, " +
				"    G, " +
				"    δ, " +
				"    μ, " +
				"    tensor_words(G, λq:num. 2), " +
				"    P, " +
				"    calibration_marker_top(G))"},
			{Name: "ℓ", Text: "«pile».legs"},
			{Name: "pair", Text: "rem(div(k - «base».windows, calibration_batch(G)), 2 ^ (G - 1))"},
			{Name: "band", Text: "div(k - «base».windows, calibration_batch(G) * 2 ^ (G - 1))"},
			{Name: "coordinate", Text: "rem(k - «base».windows, calibration_batch(G))"},
			{Name: "row", Text: "difference_word(g, «pair», 0)"},
			{Name: "floor", Text: "s * " +
				"tensor_depth(G, λq:num. 2, calibration_depth(G), difference_rise(g - 1), «row») + " +
				"t"},
			{Name: "rect", Text: "{ξ:num → real | " +
				"    ξ ∈ momentum_cone(root_sector(calibration_pitch(G))) ∧ " +
				"    fst(I(«band»)) ≤ ξ(1) ∧ " +
				"    ξ(1) ≤ snd(I(«band»))}"},
			{Name: "outputs", Text: "λy:(num → num). λν:num. " +
				"    COND(ν < tensor_words(G, λq:num. 2), " +
				"        pile_output(E, Θ, x, G, δ, μ, P, ν, y), " +
				"        λi:num. complex_of_real(&0))"},
		},
	}, func(
		arg *Argument,
		H *Arrow[SiteTensor[Complex, Fun[Nat, Real]], Real],
		p *Expr[Nat],
		ϑ *Arrow[Nat, Real],
		V *Expr[Set[Set[Nat]]],
		Z *Arrow[Nat, WindowSystem[D]],
		E *Expr[FieldOps[Complex]],
		Θ *Expr[Set[Real]],
		x *Expr[Real],
		G *Expr[Nat],
		δ *Expr[Complex],
		μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
		F *Expr[Set[Nat]],
		P *Arrow[Nat, TreePacket],
		g, L, a *Expr[Nat],
		s *Expr[Real],
		β *Arrow[Nat, Real],
		t, u *Expr[Real],
		J *Expr[Nat],
		e *Arrow[Nat, Permutation[Complex]],
		I *Arrow[Nat, Prod[Real, Real]],
		z *Arrow[Nat, Real],
		k *Expr[Nat],
		system, past, nonneg Fact,
	) {
		noMask := arg.Have(
			"a band test has no mask, so its reading k is its window k",
			"«test».masks = 0",
			By(DifferenceBandTestMasks.At(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u, J, e, I, z)))
		auxiliary := arg.Have(
			"the window k is none of the windows of the difference test",
			"¬(k < «base».windows)",
			ByArith(past))
		windowType := arg.Have(
			"so it is of the type of the sector of the root",
			"«test».window_type(k) = root_sector(calibration_pitch(G))",
			Simp(Fwd(DifferenceBandTestDef)),
			By(auxiliary))
		across := arg.Have(
			"it is read across that sector",
			"«test».window_across(k) = root_sector(calibration_pitch(G))",
			Simp(Fwd(DifferenceBandTestDef)),
			By(auxiliary))
		interval := arg.Have(
			"on the interval I(i) of its band i",
			"«test».band(k) = I(«band»)",
			Simp(Fwd(DifferenceBandTestDef)),
			By(auxiliary))
		denominator := arg.Have(
			"with the denominator one",
			"«test».denominator(k) = complex_of_real(&1)",
			Simp(Fwd(DifferenceBandTestDef)),
			By(auxiliary))
		top := arg.Have(
			"its top is the height of the tap of the near row of its pair raised by z(i)",
			"∀ξ:(num → real). «test».top(k, ξ) = «floor» + z(«band»)",
			StripQuant(),
			Simp(Fwd(DifferenceBandTestDef)),
			By(auxiliary))
		leg := arg.Have(
			"and the leg it names is the tap of the near row of its pair, counted after the legs of the pile",
			"«test».window_leg(k) = «ℓ» + «row»",
			Simp(Fwd(DifferenceBandTestDef)),
			By(auxiliary))
		pairBelow := arg.Have(
			"the pair of the window is one of the 2^(G − 1) pairs",
			"«pair» < 2 ^ (G - 1)",
			By(
				nat_div_mod.Division.At(
					arg.TermAs[Nat]("div(k - «base».windows, calibration_batch(G))"),
					arg.TermAs[Nat]("2 ^ (G - 1)")),
				nat_arith.PowTwoNonzero.At(arg.TermAs[Nat]("G - 1"))))
		wordBelow := arg.Have(
			"so its near row is one of the words of the array",
			"«row» < tensor_words(G, λq:num. 2)",
			By(pairBelow, DifferenceWordBelow.At(G, g, arg.TermAs[Nat]("«pair»"))))
		floor := arg.Have(
			"so the floor of the window, the height of the leg it names, is the "+
				"height of that tap: the depth of the row dilated by s and raised by t",
			"«test».site(«test».window_leg(k), 1) = «floor»",
			Simp(Fwd(leg)),
			ByArith(
				wordBelow,
				DifferenceBandTestTapSite.At(
					E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u, J, e, I, z,
					arg.TermAs[Nat]("«ℓ» + «row»")),
				plane_sector.DepthSiteDef))
		valuationOfOne := arg.Have(
			"the rescaled valuation of one is zero",
			"rescaled_valuation(V, Z, complex_of_real(&1)) = &0",
			By(system, At(window_product_formula.RescaledValuationOne, H, p, ϑ, V, Z)))
		profile := arg.Have(
			"so its profile is the rectangle raised by z(i) over the floor on the momenta of radius in I(i)",
			"window_test_profile(«test», k, rescaled_valuation(V, Z, «test».denominator(k))) = "+
				"window_rectangle(«floor», «floor» + z(«band»), «rect»)",
			Derive(func(b *Argument) {
				b.Do(Funext())
				b.FixAs[Fun[Nat, Real]]("η")
				b.Show(
					"at a momentum η of the rectangle the greater of the floor and the top "+
						"is the top, z(i) being nonnegative and the correction 0 / η(1) zero",
					Simp(
						Fwd(denominator),
						Fwd(valuationOfOne),
						Fwd(window_product_formula.WindowTestProfileDef),
						Fwd(window_product_formula.WindowTestRectangleDef),
						Fwd(across),
						Fwd(interval),
						Fwd(top),
						Fwd(floor),
						Fwd(tensor_window.WindowRectangleDef)),
					ByArith(nonneg))
			}))
		number := arg.Have(
			"the number of the window at a letter is the coordinate of "+
				"the vector the letter stands for, mapped by the label e(i)",
			"∀c:num. "+
				"    «test».number(k, c) = "+
				"    permutation_map(e(«band»), literal_vector(E, calibration_batch(G), c, «coordinate»))",
			StripQuant(),
			Simp(Fwd(DifferenceBandTestDef)),
			By(auxiliary))
		taps := arg.Have(
			"the band test taps what the difference test taps",
			"«test».tapped = «base».tapped",
			Simp(Fwd(DifferenceBandTestDef)),
			Refl())
		rowTap := arg.Have(
			"and the tap of the near row is the letter of the row at the outputs of the packets",
			"∀y:(num → num). "+
				"    «base».tapped(«ℓ» + «row», y) = difference_letter(E, G, F, g, L, a, «row», «outputs»(y))",
			StripQuant(),
			Simp(
				Fwd(DifferenceTestDef),
				Fwd(DifferenceTableDef),
				Fwd(marked_system.WindowTestTapsDef),
				Fwd(window_product_formula.WindowTestScaleDef),
				Fwd(window_product_formula.WindowTestMoveDef)),
			ByArith())
		letter := arg.Have(
			"the letter of a row is the tensor letter of the matrices with the positions before g differenced",
			"∀v:(num → num → complex). "+
				"    difference_letter(E, G, F, g, L, a, «row», v) = "+
				"    tensor_letter(E, G, F, λq:num. 2, L, difference_rows(g - 1), «row», v)",
			StripQuant(),
			Simp(Fwd(DifferenceLetterDef)),
			ByArith(wordBelow))
		arg.Show(
			"the window reads the rectangle, across the root sector, on "+
				"the residue of the mapped coordinate of the near row's vector",
			SplitConjAll(
				Case(
					"its type is the sector of the root",
					By(windowType)),
				Case(
					"its floor is the height of the tap of the near row",
					By(floor)),
				Case(
					"its profile is the rectangle raised by z(i) over the floor",
					By(profile)),
				Case(
					"with no mask before it, its probe is the window probe of that type, floor and profile",
					Simp(
						Fwd(window_product_formula.WindowTestProbeDef),
						Fwd(noMask),
						Fwd(nat_order.LessThanZeroClause),
						Fwd(nat_monus.Sub),
						Fwd(windowType),
						Fwd(floor),
						Fwd(profile)),
					BySets()),
				Case(
					"its argument is the residue of the number of the "+
						"window at the letter its leg taps, the near row's",
					StripQuant(),
					Simp(
						Fwd(window_product_formula.WindowTestArgumentDef),
						Fwd(noMask),
						Fwd(nat_order.LessThanZeroClause),
						Fwd(nat_monus.Sub),
						Fwd(number),
						Fwd(taps),
						Fwd(leg),
						Fwd(rowTap),
						Fwd(letter)),
					Refl())))
	}),
})}

// DifferenceOutputVector — at every large calibration integer, the output c
// of the pair α of a two-letter array built through the stage g, at an
// assignment whose values on the variables of a band test of the array lie in
// the alphabets of the test, is a vector of a batch of integers of the host,
// and it reads the assignment on the variables of the test alone. The packet
// of each word has a shadow frame whose output is a batch vector at every
// assignment of the frame; the variables of the test are those of the pile
// of the frames, the block of a word being its frame's variables, so the
// output of the word at the assignment is the packet's output at the block;
// the output of the pair is the sum over the words of the packet outputs
// weighted by the entries of the difference matrices, which are 0, 1 and −1,
// and the integers of the host are closed under these sums.
var DifferenceOutputVector = differenceOutputVectorThm{family.Add(registry.ProofEntry{
	Name: "DifferenceOutputVector",
	Key:  "prop_fac87574d11be650",
	Reading: "At an assignment y whose values on the variables of the band test lie in the " +
		"alphabets of the test, the output c of the pair α is a vector of a batch of integers of the " +
		"host; and every assignment that agrees with y on the variables of the test has the same " +
		"output, a fact that reads none of the hypotheses. The first makes the letter of a row decode " +
		"to the output it encodes, the literal code telling the vectors of a batch apart; the second " +
		"lets an assignment of the read body of the test, which has the seeds of the readings after " +
		"the variables of the test, be read on those variables alone. double_window_on(𝒲) gives that " +
		"the host is a Galois number field, for the threshold of the shadow frames, and nothing else; " +
		"the array gives that the packets are packets of the tree over a batch ring. The test enters " +
		"through its variables, the same for every L, a, s, β, t, u, J, e, I and z, and nothing is " +
		"asked of g, α or c: a row past the last word has coefficients 0 and ±1 as well.",
	Deps: []registry.EntryLike{
		marked_system.PacketShadowExists,
		number_field_places.IntegersCommRing,
		number_field_places.HostComplexArithmetic,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{
			"double_window_on(𝒲)",
		},
		Conclusion: "∃G₀:num. " +
			"∀Θ:set(real). " +
			"∀G p d a₁ a₂:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀g:num. " +
			"∀B P:(num → tree_packet). " +
			"∀L a:num. " +
			"∀s:real. " +
			"∀β:(num → real). " +
			"∀t u:real. " +
			"∀J:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀I:(num → prod(real, real)). " +
			"∀z:(num → real). " +
			"∀α c:num. " +
			"∀y:(num → num). " +
			"    G₀ ≤ G ∧ " +
			"    difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ " +
			"    (∀i:num. " +
			"        i < " +
			"        window_test_arity(difference_band_test(𝒲.host, " +
			"                Θ, " +
			"                𝒲.offset, " +
			"                G, " +
			"                δ, " +
			"                μ, " +
			"                F, " +
			"                P, " +
			"                g, " +
			"                L, " +
			"                a, " +
			"                s, " +
			"                β, " +
			"                t, " +
			"                u, " +
			"                J, " +
			"                e, " +
			"                I, " +
			"                z)) ⇒ " +
			"        y(i) ∈ " +
			"        window_test_alphabet(difference_band_test(𝒲.host, " +
			"                Θ, " +
			"                𝒲.offset, " +
			"                G, " +
			"                δ, " +
			"                μ, " +
			"                F, " +
			"                P, " +
			"                g, " +
			"                L, " +
			"                a, " +
			"                s, " +
			"                β, " +
			"                t, " +
			"                u, " +
			"                J, " +
			"                e, " +
			"                I, " +
			"                z), " +
			"            i)) ⇒ " +
			"    (λi:num. difference_output(𝒲.host, Θ, 𝒲.offset, G, δ, μ, P, g, α, c, y, i)) ∈ " +
			"    batch_vectors(𝒲.host, calibration_batch(G)) ∧ " +
			"    (∀y':(num → num). " +
			"        (∀i:num. " +
			"            i < " +
			"            window_test_arity(difference_band_test(𝒲.host, " +
			"                    Θ, " +
			"                    𝒲.offset, " +
			"                    G, " +
			"                    δ, " +
			"                    μ, " +
			"                    F, " +
			"                    P, " +
			"                    g, " +
			"                    L, " +
			"                    a, " +
			"                    s, " +
			"                    β, " +
			"                    t, " +
			"                    u, " +
			"                    J, " +
			"                    e, " +
			"                    I, " +
			"                    z)) ⇒ " +
			"            y'(i) = y(i)) ⇒ " +
			"        ∀i:num. " +
			"            difference_output(𝒲.host, Θ, 𝒲.offset, G, δ, μ, P, g, α, c, y', i) = " +
			"            difference_output(𝒲.host, Θ, 𝒲.offset, G, δ, μ, P, g, α, c, y, i))",
	},
		"double_window_on(𝒲) is read for the threshold alone: it makes the host a Galois number field "+
			"(DoubleWindowOnDef), which PacketShadowExists asks before its threshold at (𝒲.host, 𝒲.offset) "+
			"can be taken, and G₀ is that threshold. The array is a tensor array (DifferenceArrayOnDef, "+
			"TensorArrayOnDef): its batch ring is on and every packet P(ν), ν below the number of words, "+
			"is a packet of the tree, so for G ≥ G₀ each P(ν) has a shadow frame with an output "+
			"(PacketShadowExists), the chosen frame packet_frame(P(ν)) has one (PacketFrameDef), and "+
			"packet_output(P(ν)) is one (PacketOutputDef): at every assignment of the body of the frame "+
			"its value is a batch vector (PacketShadowDef). The band test has the variables of the "+
			"difference test (DifferenceBandTestDef), whose table is the taps over the dilated pile of the "+
			"packet tests (DifferenceTestDef, DifferenceTableDef, PacketPileDef); the taps and the "+
			"dilation keep the variables (WindowTestTapsDef, WindowTestScaleDef, WindowTestMoveDef), and a "+
			"packet test has the variables of its frame (PacketTestDef), so the pile of the packet tests "+
			"has the block starts and the alphabets of the pile of the frames (WindowTestPileDef, "+
			"WindowTestJoinDef): the block of the word ν starts at the arity of the pile of the ν frames "+
			"before it, with the alphabets of the frame of ν. So the part of y on the block is an "+
			"assignment of the frame and pile_output(ν, y) is the packet's output there (PileOutputDef), a "+
			"batch vector; it reads y on the block alone, and the blocks lie below the arity of the test, "+
			"which is the second conclusion, with no hypothesis read. The output of the pair is the tensor "+
			"row difference_word(g, α, c) of the matrices difference_rows(g − 1) (DifferenceOutputDef, "+
			"TensorRowDef): at each coordinate the sum over the words of the coefficient of the row at the "+
			"word times the word's output there, and the coefficient is a product of entries 0, 1 and −1 "+
			"(TensorCoefficientDef, DifferenceRowsDef), so 0, 1 or −1, for a row out of range as well. The "+
			"integers of the host are a ring under the operations of ℂ (IntegersCommRing, "+
			"HostComplexArithmetic), closed under these signed sums, so the sum is an integer of the host "+
			"at a coordinate below the batch and zero from the batch on (BatchVectorsDef)."),
})}
