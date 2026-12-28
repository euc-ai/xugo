// zero_scale_rows.go — at scale zero the read body of the test with the band
// windows at their tops supplies the legs and the readings of the test with
// the rows raised and the band windows at their floors, with the three
// statements it stands on.

package difference_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/topology/borel_space"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/marked_system"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_array"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_supply"
	"github.com/euc-ai/xugo/library/registry"
)

// ZeroScaleRowsSupplied — in a rescaled limit system of scale zero inducing a
// prime above Q, the read body of the topped test supplies every leg and every
// reading of the raised test. The raised test is the band test at the raises r
// and w − r with the tops zero, the topped test the band test at the raises 0
// and w with the tops z on its bands, and the read body of a test is its body
// with all its readings attached. The two tests have no mask and agree in
// every field but the sites and the tops (DifferenceBandTestRaises), in the
// sites of the legs below the rows and beyond them and in the tops of the
// marker windows (DifferenceBandTestRaisesPile, DifferenceBandTestSiteTail).
// So a leg of the raised test that is not a row, and a marker window of it,
// is a leg or a window of the topped test, which the read body of the topped
// test supplies itself (WindowTestLegsSupplied, WindowTestReadingsSupplied),
// an admissible argument of the body of one test being one of the body of the
// other (WindowTestSameVariablesLimitArgument); the rows, raised by r, and
// the band windows, at their floors, are supplied by the two cards
// ZeroScaleRowTapsSupplied and ZeroScaleFloorWindowsSupplied.
var ZeroScaleRowsSupplied = zeroScaleRowsSuppliedThm{family.Add(registry.ProofEntry{
	Name: "ZeroScaleRowsSupplied",
	Key:  "prop_caeaed52c909cbf6",
	Reading: "The raised test is the band test at the raises r and w − r with the tops zero, the " +
		"topped test the band test at the raises 0 and w with the tops z, and the read body of a test " +
		"is its body with all its readings attached. The first clause gives each leg j of the raised " +
		"test a sector E(j) and groups X(x, j), finite abelian for the indices x of a large set, with " +
		"the letter of the leg an admissible argument of the body of the raised test and its tap at " +
		"the site of the leg supplied; a band test has no mask, so the readings of the second clause " +
		"are the windows of the raised test, its marker windows and then its band windows. The " +
		"hypotheses are those of ZeroScaleRowTapsSupplied and ZeroScaleFloorWindowsSupplied, which " +
		"supply the rows and the band windows: the separation, the covering, the tops z(k) ≥ r and r " +
		"≤ w enter through them. With J = 0 no bands cover and the statement is vacuous. At r = 0 the " +
		"two tests tap every leg at the same site and differ in the tops of the band windows alone; " +
		"at r = w the raised test taps the difference of each pair at the depth of its rows. The " +
		"position is g ≥ 1, where the words pair: at g = 0 they pair at no position.",
	Build: family.Theorem(Statement{
		Binders:    "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{"nf_galois(𝒲.host)"},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀G p d a₁ a₂:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀g:num. " +
			"∀B P:(num → tree_packet). " +
			"∀L a J:num. " +
			"∀σ:permutation(complex). " +
			"∀I:(num → prod(real, real)). " +
			"∀z:(num → real). " +
			"∀Q:num. " +
			"∀c r w:real. " +
			"∀W:set(complex). " +
			"∀t:(num → real). " +
			"∀Z:(num → window_system(num)). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ " +
			"    1 ≤ g ∧ " +
			"    σ ∈ nf_group(𝒲.host).carrier ∧ " +
			"    nf_split(𝒲.host, Q) ∧ " +
			"    difference_output_separated(𝒲.host, Θ, 𝒲.offset, G, δ, μ, P, g, Q) ∧ " +
			"    (∀k:num. k < J ⇒ &0 < fst(I(k)) ∧ fst(I(k)) < snd(I(k)) ∧ r ≤ z(k)) ∧ " +
			"    difference_bands_cover(J, I, Q) ∧ " +
			"    &0 < c ∧ " +
			"    &0 ≤ r ∧ " +
			"    r ≤ w ∧ " +
			"    W ∈ nf_above(𝒲.host, Q) ∧ " +
			"    rescaled_limit_system(H, Q, t, V, Z) ∧ " +
			"    rescaled_scale(V, t, &0) ∧ " +
			"    window_system_induces(𝒲.host, W, rescaled_system(V, Z)) ⇒ " +
			"    ∃X:(prod(num, num) → num → group_ops(num)). ∃E:(num → prod(real, real)). " +
			"        (∀j:num. " +
			"            j < " +
			"            difference_band_test(𝒲.host, " +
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
			"                c, " +
			"                λn:num. c, " +
			"                r, " +
			"                w - r, " +
			"                J, " +
			"                λk:num. σ, " +
			"                I, " +
			"                λk:num. &0).legs ⇒ " +
			"            fst(E(j)) < snd(E(j)) ∧ " +
			"            {x:prod(num, num) | abelian_group_on(X(x, j)) ∧ finite(X(x, j).carrier)} ∈ " +
			"            rescaled_system(V, Z).filter ∧ " +
			"            probe_limit_argument(rescaled_system(V, Z).filter, " +
			"                λx:prod(num, num). " +
			"                    window_test_body(window_field(rescaled_system(V, Z), x), " +
			"                        difference_band_test(𝒲.host, " +
			"                            Θ, " +
			"                            𝒲.offset, " +
			"                            G, " +
			"                            δ, " +
			"                            μ, " +
			"                            F, " +
			"                            P, " +
			"                            g, " +
			"                            L, " +
			"                            a, " +
			"                            c, " +
			"                            λn:num. c, " +
			"                            r, " +
			"                            w - r, " +
			"                            J, " +
			"                            λk:num. σ, " +
			"                            I, " +
			"                            λk:num. &0)), " +
			"                λx:prod(num, num). X(x, j), " +
			"                λx:prod(num, num). E(j), " +
			"                λx:prod(num, num). " +
			"                    difference_band_test(𝒲.host, " +
			"                        Θ, " +
			"                        𝒲.offset, " +
			"                        G, " +
			"                        δ, " +
			"                        μ, " +
			"                        F, " +
			"                        P, " +
			"                        g, " +
			"                        L, " +
			"                        a, " +
			"                        c, " +
			"                        λn:num. c, " +
			"                        r, " +
			"                        w - r, " +
			"                        J, " +
			"                        λk:num. σ, " +
			"                        I, " +
			"                        λk:num. &0).tapped(j)) ∧ " +
			"            window_supplied(rescaled_system(V, Z), " +
			"                window_test_read_body(V, " +
			"                    Z, " +
			"                    difference_band_test(𝒲.host, " +
			"                        Θ, " +
			"                        𝒲.offset, " +
			"                        G, " +
			"                        δ, " +
			"                        μ, " +
			"                        F, " +
			"                        P, " +
			"                        g, " +
			"                        L, " +
			"                        a, " +
			"                        c, " +
			"                        λn:num. c, " +
			"                        &0, " +
			"                        w, " +
			"                        J, " +
			"                        λk:num. σ, " +
			"                        I, " +
			"                        z)), " +
			"                λx:prod(num, num). " +
			"                    probe_tap(window_field(rescaled_system(V, Z), x), " +
			"                        X(x, j), " +
			"                        E(j), " +
			"                        difference_band_test(𝒲.host, " +
			"                            Θ, " +
			"                            𝒲.offset, " +
			"                            G, " +
			"                            δ, " +
			"                            μ, " +
			"                            F, " +
			"                            P, " +
			"                            g, " +
			"                            L, " +
			"                            a, " +
			"                            c, " +
			"                            λn:num. c, " +
			"                            r, " +
			"                            w - r, " +
			"                            J, " +
			"                            λk:num. σ, " +
			"                            I, " +
			"                            λk:num. &0).site(j)), " +
			"                λx:prod(num, num). λy:(num → num). " +
			"                    difference_band_test(𝒲.host, " +
			"                        Θ, " +
			"                        𝒲.offset, " +
			"                        G, " +
			"                        δ, " +
			"                        μ, " +
			"                        F, " +
			"                        P, " +
			"                        g, " +
			"                        L, " +
			"                        a, " +
			"                        c, " +
			"                        λn:num. c, " +
			"                        r, " +
			"                        w - r, " +
			"                        J, " +
			"                        λk:num. σ, " +
			"                        I, " +
			"                        λk:num. &0).tapped(j, " +
			"                        cone_assignment_pull(difference_band_test(𝒲.host, " +
			"                                Θ, " +
			"                                𝒲.offset, " +
			"                                G, " +
			"                                δ, " +
			"                                μ, " +
			"                                F, " +
			"                                P, " +
			"                                g, " +
			"                                L, " +
			"                                a, " +
			"                                c, " +
			"                                λn:num. c, " +
			"                                r, " +
			"                                w - r, " +
			"                                J, " +
			"                                λk:num. σ, " +
			"                                I, " +
			"                                λk:num. &0).arity, " +
			"                            λv:num. v, " +
			"                            y)))) ∧ " +
			"        (∀m:num. " +
			"            m < " +
			"            difference_band_test(𝒲.host, " +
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
			"                c, " +
			"                λn:num. c, " +
			"                r, " +
			"                w - r, " +
			"                J, " +
			"                λk:num. σ, " +
			"                I, " +
			"                λk:num. &0).masks + " +
			"            difference_band_test(𝒲.host, " +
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
			"                c, " +
			"                λn:num. c, " +
			"                r, " +
			"                w - r, " +
			"                J, " +
			"                λk:num. σ, " +
			"                I, " +
			"                λk:num. &0).windows ⇒ " +
			"            window_supplied(rescaled_system(V, Z), " +
			"                window_test_read_body(V, " +
			"                    Z, " +
			"                    difference_band_test(𝒲.host, " +
			"                        Θ, " +
			"                        𝒲.offset, " +
			"                        G, " +
			"                        δ, " +
			"                        μ, " +
			"                        F, " +
			"                        P, " +
			"                        g, " +
			"                        L, " +
			"                        a, " +
			"                        c, " +
			"                        λn:num. c, " +
			"                        &0, " +
			"                        w, " +
			"                        J, " +
			"                        λk:num. σ, " +
			"                        I, " +
			"                        z)), " +
			"                λx:prod(num, num). " +
			"                    window_test_probe(V, " +
			"                        Z, " +
			"                        difference_band_test(𝒲.host, " +
			"                            Θ, " +
			"                            𝒲.offset, " +
			"                            G, " +
			"                            δ, " +
			"                            μ, " +
			"                            F, " +
			"                            P, " +
			"                            g, " +
			"                            L, " +
			"                            a, " +
			"                            c, " +
			"                            λn:num. c, " +
			"                            r, " +
			"                            w - r, " +
			"                            J, " +
			"                            λk:num. σ, " +
			"                            I, " +
			"                            λk:num. &0), " +
			"                        x, " +
			"                        m), " +
			"                λx:prod(num, num). λy:(num → num). " +
			"                    window_test_argument(V, " +
			"                        Z, " +
			"                        difference_band_test(𝒲.host, " +
			"                            Θ, " +
			"                            𝒲.offset, " +
			"                            G, " +
			"                            δ, " +
			"                            μ, " +
			"                            F, " +
			"                            P, " +
			"                            g, " +
			"                            L, " +
			"                            a, " +
			"                            c, " +
			"                            λn:num. c, " +
			"                            r, " +
			"                            w - r, " +
			"                            J, " +
			"                            λk:num. σ, " +
			"                            I, " +
			"                            λk:num. &0), " +
			"                        x, " +
			"                        m, " +
			"                        cone_assignment_pull(difference_band_test(𝒲.host, " +
			"                                Θ, " +
			"                                𝒲.offset, " +
			"                                G, " +
			"                                δ, " +
			"                                μ, " +
			"                                F, " +
			"                                P, " +
			"                                g, " +
			"                                L, " +
			"                                a, " +
			"                                c, " +
			"                                λn:num. c, " +
			"                                r, " +
			"                                w - r, " +
			"                                J, " +
			"                                λk:num. σ, " +
			"                                I, " +
			"                                λk:num. &0).arity, " +
			"                            λv:num. v, " +
			"                            y))))",
	}, func(arg *Argument, 𝒲 *Expr[DoubleWindow], F *Expr[Set[Nat]], galois Fact) {
		host := arg.TermAs[FieldOps[Complex]]("𝒲.host")
		offset := arg.TermAs[Real]("𝒲.offset")
		_, marked := arg.Unpack(GroupPremises(galois, DifferenceBandTestOn.At(𝒲, F)), "M")
		_, rows := arg.Unpack(GroupPremises(galois, At(ZeroScaleRowTapsSupplied, 𝒲, F)), "N")
		_, floors := arg.Unpack(GroupPremises(galois, At(ZeroScaleFloorWindowsSupplied, 𝒲, F)), "K")
		_, shadows := arg.Unpack(
			GroupPremises(galois, marked_system.PacketShadowExists.At(host, offset)), "S")
		hostField := arg.Have(
			"the host is a number field",
			"nf_host(𝒲.host)",
			By(galois, number_field_places.NfGaloisDef))
		arg.Take(arg.TermAs[Nat]("M + N + K + S"))
		arg.Show(
			"past the four bounds the read body of the topped test "+
				"supplies every leg and every reading of the raised test",
			Derive(func(b *Argument) {
				H := b.Fix("H")
				Θ := b.Fix("Θ")
				V := b.Fix("V")
				C := b.Fix("C")
				G := b.Fix("G")
				p := b.Fix("p")
				d := b.Fix("d")
				a1 := b.Fix("a₁")
				a2 := b.Fix("a₂")
				δ := b.Fix("δ")
				μ := b.Fix("μ")
				R := b.Fix("R")
				T := b.Fix("T")
				Λ := b.Fix("Λ")
				Y := b.Fix("Y")
				g := b.Fix("g")
				B := b.Fix("B")
				P := b.Fix("P")
				L := b.Fix("L")
				a := b.Fix("a")
				J := b.Fix("J")
				σ := b.Fix("σ")
				I := b.Fix("I")
				z := b.Fix("z")
				Q := b.Fix("Q")
				c := b.Fix("c")
				r := b.Fix("r")
				w := b.Fix("w")
				W := b.Fix("W")
				t := b.Fix("t")
				Z := b.Fix("Z")
				assumed := b.Assume()
				given := b.Conjuncts(
					assumed,
					"G is past the four bounds",
					"C is the cost at scale zero",
					"the difference array is laid",
					"the position is at least one",
					"σ is an automorphism of the host",
					"Q splits completely in the host",
					"the near outputs are separated at Q",
					"each band has positive ends, the lower below the upper, and a top at least r",
					"the bands cover the circle of Q",
					"the dilation is positive",
					"r is not negative",
					"r is at most w",
					"W lies above Q",
					"the system is a rescaled limit system at Q",
					"of scale zero",
					"which induces W")
				size, laid, group, bands, limitSystem := given[0], given[2], given[4], given[7], given[13]
				bounds := b.Have(
					"G is past each bound",
					"M ≤ G ∧ N ≤ G ∧ K ≤ G ∧ S ≤ G",
					ByArith(size))
				// The raises of the residues are the dilation c at every prefix prime and every band
				// carries the label σ. The raised test has the raises r and w − r and its band windows
				// at their floors, the topped test the raises 0 and w.
				residueRaises := b.Term("λn:num. c")
				colour := b.Term("λk:num. σ")
				floorTops := b.Term("λk:num. &0")
				zero := b.Term("&0")
				differenceRaise := b.Term("w - r")
				// The witnesses of the cites: the parameters of the array, the binders of the two
				// cards in their order, the arguments the two tests share, and the raises, the bands
				// and the tops of the raised test, of the topped test and of the two together.
				arrayParams := []TermLike{G, p, d, a1, a2, δ, μ, R, T, Λ, Y, g, B, P}
				cardParams := append(
					append([]TermLike{H, Θ, V, C}, arrayParams...), L, a, J, σ, I, z, Q, c, r, w, W, t, Z)
				testParams := []TermLike{host, Θ, offset, G, δ, μ, F, P, g, L, a, c, residueRaises}
				raisedParams := []TermLike{r, differenceRaise, J, colour, I, floorTops}
				toppedParams := []TermLike{zero, w, J, colour, I, z}
				bothParams := []TermLike{r, differenceRaise, zero, w, J, colour, I, floorTops, z}
				// The raised test T₁ and the topped test T₂, their difference tests B₁ and B₂, and
				// the number ℓ of the legs of the pile: every fact below is read in these names.
				T1, raised := b.LetAs[WindowTest](
					"T₁",
					"difference_band_test(𝒲.host, "+
						"    Θ, "+
						"    𝒲.offset, "+
						"    G, "+
						"    δ, "+
						"    μ, "+
						"    F, "+
						"    P, "+
						"    g, "+
						"    L, "+
						"    a, "+
						"    c, "+
						"    λn:num. c, "+
						"    r, "+
						"    w - r, "+
						"    J, "+
						"    λk:num. σ, "+
						"    I, "+
						"    λk:num. &0)")
				T2, topped := b.LetAs[WindowTest](
					"T₂",
					"difference_band_test(𝒲.host, "+
						"    Θ, "+
						"    𝒲.offset, "+
						"    G, "+
						"    δ, "+
						"    μ, "+
						"    F, "+
						"    P, "+
						"    g, "+
						"    L, "+
						"    a, "+
						"    c, "+
						"    λn:num. c, "+
						"    &0, "+
						"    w, "+
						"    J, "+
						"    λk:num. σ, "+
						"    I, "+
						"    z)")
				_, raisedBase := b.LetAs[WindowTest](
					"B₁",
					"difference_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, g, L, a, c, λn:num. c, r, w - r)")
				_, toppedBase := b.LetAs[WindowTest](
					"B₂",
					"difference_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, g, L, a, c, λn:num. c, &0, w)")
				_, pileLegs := b.LetAs[Nat](
					"ℓ",
					"window_test_legs(packet_pile(𝒲.host, "+
						"        Θ, "+
						"        𝒲.offset, "+
						"        G, "+
						"        δ, "+
						"        μ, "+
						"        tensor_words(G, λq:num. 2), "+
						"        P, "+
						"        calibration_marker_top(G)))")
				// DifferenceBandTestOn speaks of the table of the taps at given depths as well, which
				// is not read here: any depths serve.
				anyDepths := b.Term("λj:num. &0")
				toppedMarker := b.Have(
					"the topped test is a marker test",
					"window_marker_test_on(𝒲.host, Θ, T₂)",
					By(
						marked.At(Θ).At(arrayParams...).At(L, a, c, anyDepths, residueRaises, zero, w, J, colour, I, z),
						bounds,
						laid,
						group,
						bands,
						topped))
				_, _, rowTaps := b.Unpack2(
					b.Simplified(GroupPremises(bounds, assumed, rows.At(cardParams...)), Rev(topped), Rev(pileLegs)),
					"X₁",
					"E₁")
				floorWindows := b.Simplified(
					GroupPremises(bounds, assumed, floors.At(cardParams...)),
					Rev(raised),
					Rev(topped),
					Rev(raisedBase))
				toppedTest := b.Have(
					"and so a window test",
					"window_test_on(𝒲.host, Θ, T₂)",
					By(toppedMarker, window_product_formula.WindowMarkerTestOnDef))
				system := b.Have(
					"the filter of the system carries a probe limit of its fields",
					"probe_limit_system(rescaled_system(V, Z).filter, "+
						"    window_field(rescaled_system(V, Z)), "+
						"    window_valuation(rescaled_system(V, Z)), "+
						"    window_price(rescaled_system(V, Z)))",
					By(limitSystem, tensor_window.RescaledSystemOn, tensor_window.WindowSystemLimit))
				ultra := b.Have(
					"the filter of the system is an ultrafilter",
					"ultra_on(rescaled_system(V, Z).filter)",
					By(system, probe_limit.ProbeLimitSystemDef))
				toppedContext := b.Have(
					"the body of the topped test is a context in the limit",
					"probe_limit_context(rescaled_system(V, Z).filter, "+
						"    window_field(rescaled_system(V, Z)), "+
						"    window_valuation(rescaled_system(V, Z)), "+
						"    λx:prod(num, num). window_test_body(window_field(rescaled_system(V, Z), x), T₂))",
					By(limitSystem, toppedTest, window_product_formula.WindowTestBodyLimitContext))
				toppedReadings := b.Have(
					"the readings of the topped test are probes of the limit with admissible arguments",
					Statement{
						Binders:    "∀m:num.",
						Hypotheses: []string{"m < T₂.masks + T₂.windows"},
						Conclusion: "probe_limit_on(rescaled_system(V, Z).filter, " +
							"    window_field(rescaled_system(V, Z)), " +
							"    window_valuation(rescaled_system(V, Z)), " +
							"    λx:prod(num, num). " +
							"        COND(m < T₂.masks, T₂.mask_group(m), window_group(rescaled_system(V, Z), x)), " +
							"    λx:prod(num, num). COND(m < T₂.masks, T₂.mask_type(m), T₂.window_type(m - T₂.masks)), " +
							"    λx:prod(num, num). window_test_probe(V, Z, T₂, x, m)) ∧ " +
							"probe_limit_argument(rescaled_system(V, Z).filter, " +
							"    λx:prod(num, num). window_test_body(window_field(rescaled_system(V, Z), x), T₂), " +
							"    λx:prod(num, num). " +
							"        COND(m < T₂.masks, T₂.mask_group(m), window_group(rescaled_system(V, Z), x)), " +
							"    λx:prod(num, num). COND(m < T₂.masks, T₂.mask_type(m), T₂.window_type(m - T₂.masks)), " +
							"    λx:prod(num, num). window_test_argument(V, Z, T₂, x, m))",
					},
					By(limitSystem, hostField, toppedTest, window_product_formula.WindowTestReadingsOn))
				groups := b.Term(
					"λx:prod(num, num). λm:num. " +
						"    COND(m < T₂.masks, T₂.mask_group(m), window_group(rescaled_system(V, Z), x))")
				types := b.Term("λm:num. COND(m < T₂.masks, T₂.mask_type(m), T₂.window_type(m - T₂.masks))")
				// The system, the topped test and the groups and types of its readings, as the laws
				// of what its read body supplies bind them.
				readingParams := []TermLike{V, Z, T2, groups, types}
				// Each leg of the topped test carries, at every index, a finite abelian group on the
				// values it takes, and one sector type.
				toppedShape := b.Conjuncts(
					b.Unfolded(toppedTest, window_product_formula.WindowTestOnDef),
					"the variables have finite nonempty alphabets and sectors of positive length",
					"the legs stand in the plane",
					"the taps tell the assignments apart",
					"the masks are read on legs of the test",
					"the windows are read on legs of the test")
				toppedLetters := b.Have(
					"in particular the variables of the topped test have finite nonempty alphabets",
					"∀i:num. i < T₂.arity ⇒ finite(T₂.alphabet(i)) ∧ T₂.alphabet(i) ≠ ∅",
					By(toppedShape[0]))
				_, _, legGroups := b.Unpack2(
					GroupPremises(
						limitSystem,
						toppedLetters,
						At(window_product_formula.WindowTestLegGroups, H, Q, t, V, Z, T2)),
					"X₂",
					"E₂")
				toppedMasks := b.Simplified(
					At(DifferenceBandTestMasks, testParams...).At(toppedParams...),
					Rev(topped))
				raisedMasks := b.Simplified(
					At(DifferenceBandTestMasks, testParams...).At(raisedParams...),
					Rev(raised))
				fields := b.Simplified(
					At(DifferenceBandTestRaises, testParams...).At(bothParams...),
					Rev(raised),
					Rev(topped))
				pile := b.Conjuncts(
					b.Simplified(
						At(DifferenceBandTestRaisesPile, testParams...).At(bothParams...),
						Rev(raised),
						Rev(topped),
						Rev(raisedBase),
						Rev(toppedBase),
						Rev(pileLegs)),
					"the legs of the pile stand at the same sites in the two tests",
					"the two difference tests have as many windows",
					"the marker windows stand at the same tops in the two tests")
				siteBelow, baseWindows, topsBelow := pile[0], pile[1], pile[2]
				sums := b.Have(
					"the raises of the two tests add up alike",
					"r + (w - r) = &0 + w",
					ByArith())
				sameVariables := b.Have(
					"the raised test has the variables of the topped test",
					"window_test_same_variables(T₂, T₁)",
					Simp(Fwd(window_product_formula.WindowTestSameVariablesDef), Fwd(fields)),
					Basic())
				// An admissible argument of the bodies of the topped test is one of the bodies of
				// the raised test: the law at the filter and the fields of the system.
				carried := At(
					window_product_formula.WindowTestSameVariablesLimitArgument,
					b.Term("rescaled_system(V, Z).filter"),
					b.Term("window_field(rescaled_system(V, Z))"),
					T2,
					T1)
				arrayParts := b.Conjuncts(
					b.Unfolded(b.Unfolded(laid, DifferenceArrayOnDef), tensor_array.TensorArrayOnDef),
					"the batch ring",
					"the digit frame",
					"the calibrated periods",
					"the filler partition",
					"the band placement",
					"the gap is at least 4G",
					"the stage is at most G",
					"the tensor alphabet",
					"the multipliers",
					"the raw packets are tree packets",
					"the packets of the words are tree packets, built through the stage")
				batchRing, builtPackets := arrayParts[0], arrayParts[10]
				packets := b.Have(
					"every packet of the array is a tree packet with a shadow frame",
					Statement{
						Binders:    "∀α:num.",
						Hypotheses: []string{"α < tensor_words(G, λq:num. 2)"},
						Conclusion: "tree_packet_on(𝒲.host, 𝒲.offset, G, P(α)) ∧ " +
							"(∃Φ:window_test. ∃ω:((num → num) → num → complex). " +
							"    packet_shadow(𝒲.host, Θ, 𝒲.offset, G, δ, μ, P(α), Φ, ω))",
					},
					Derive(func(e *Argument) {
						α := e.FixAs[Nat]("α")
						word := e.Assume()
						e.Show(
							"the array makes the packet a tree packet, and past the bound it has a shadow frame",
							By(
								batchRing,
								builtPackets.At(α),
								word,
								shadows.At(G, Θ, δ, μ, e.TermAs[TreePacket]("P(α)")),
								bounds))
					}))
				legBelow := b.Have(
					"a marker window of the topped test reads a leg of the pile",
					"∀m:num. m < B₂.windows ⇒ T₂.window_leg(m) < ℓ",
					Derive(func(e *Argument) {
						m := e.FixAs[Nat]("m")
						marker := e.Assume()
						pileWindows := e.Conjuncts(
							e.Simplified(At(DifferenceTestWindows, testParams...).At(zero, w), Rev(toppedBase)),
							"the difference test has the windows of the pile",
							"each reading the leg the pile's window reads")
						pileWindow := e.Have(
							"so the window is a window of the pile",
							"m < "+
								"packet_pile(𝒲.host, "+
								"    Θ, "+
								"    𝒲.offset, "+
								"    G, "+
								"    δ, "+
								"    μ, "+
								"    tensor_words(G, λq:num. 2), "+
								"    P, "+
								"    calibration_marker_top(G)).windows",
							By(marker, pileWindows[0]))
						words := e.TermAs[Nat]("tensor_words(G, λq:num. 2)")
						markerTop := e.TermAs[Real]("calibration_marker_top(G)")
						pileLeg := e.Have(
							"the window of the pile reads a leg of the pile",
							"packet_pile(𝒲.host, "+
								"    Θ, "+
								"    𝒲.offset, "+
								"    G, "+
								"    δ, "+
								"    μ, "+
								"    tensor_words(G, λq:num. 2), "+
								"    P, "+
								"    calibration_marker_top(G)).window_leg(m) < "+
								"packet_pile(𝒲.host, "+
								"    Θ, "+
								"    𝒲.offset, "+
								"    G, "+
								"    δ, "+
								"    μ, "+
								"    tensor_words(G, λq:num. 2), "+
								"    P, "+
								"    calibration_marker_top(G)).legs",
							By(
								packets,
								pileWindow,
								At(marked_system.PacketPileWindowLegs, host, Θ, offset, G, δ, μ, words, P, markerTop, m)))
						bandLeg := e.Simplified(
							At(DifferenceBandTestMarkerLeg, testParams...).At(toppedParams...).At(m),
							Rev(topped),
							Rev(toppedBase))
						e.Show(
							"the band test reads the leg its difference test reads there, a leg of the pile",
							By(bandLeg, marker, pileWindows[1].At(m), pileLeg, pileLegs))
					}))
				// On a row the group and the sector of the row taps; on every other leg those of the
				// leg of the topped test.
				b.Take(b.Term(
					"λx:prod(num, num). λj:num. " +
						"    COND(ℓ ≤ j ∧ j < ℓ + tensor_words(G, λq:num. 2), X₁(x, j - ℓ), X₂(x, j))"))
				b.Take(b.Term("λj:num. COND(ℓ ≤ j ∧ j < ℓ + tensor_words(G, λq:num. 2), E₁(j - ℓ), E₂(j))"))
				b.Show(
					"the read body of the topped test supplies the legs of the raised test and its readings",
					SplitConj(
						Case(
							"each leg of the raised test: a finite abelian group across a "+
								"sector, its tap supplied by the read body of the topped test",
							Derive(func(e *Argument) {
								j := e.FixAs[Nat]("j")
								leg := e.Assume()
								e.Cases(e.TermAs[Bool]("ℓ ≤ j ∧ j < ℓ + tensor_words(G, λq:num. 2)"))
								e.When(
									"a row of a pair, raised by r: the band windows of the topped test supply its tap",
									func(f *Argument, row Fact) {
										rowNumber := f.Have(
											"the row's number is below the number of words",
											"j - ℓ < tensor_words(G, λq:num. 2)",
											ByArith(row))
										legOfRow := f.Have(
											"and the leg is the row's",
											"ℓ + (j - ℓ) = j",
											ByArith(row))
										groupRow := f.Have(
											"on a row the chosen group is the group of the rows",
											"∀x:prod(num, num). "+
												"    COND(ℓ ≤ j ∧ j < ℓ + tensor_words(G, λq:num. 2), X₁(x, j - ℓ), X₂(x, j)) = X₁(x, j - ℓ)",
											By(row))
										sectorRow := f.Have(
											"and the chosen sector is the sector of the rows",
											"COND(ℓ ≤ j ∧ j < ℓ + tensor_words(G, λq:num. 2), E₁(j - ℓ), E₂(j)) = E₁(j - ℓ)",
											By(row))
										siteOfRow := f.Simplified(
											At(DifferenceBandTestTapSite, testParams...).At(raisedParams...).At(j),
											Rev(raised),
											Rev(pileLegs))
										supplied := f.Conjuncts(
											f.Simplified(GroupPremises(rowNumber, rowTaps.At(f.TermAs[Nat]("j - ℓ")))),
											"the sector of the rows is proper",
											"the groups of the rows are finite abelian on a large set",
											"the letter of the row is an admissible argument of the body of the topped test",
											"and its tap at the raised depth is supplied")
										argument := f.Have(
											"the letter of the row is an admissible argument of the body of the raised test",
											"probe_limit_argument(rescaled_system(V, Z).filter, "+
												"    λx:prod(num, num). window_test_body(window_field(rescaled_system(V, Z), x), T₁), "+
												"    λx:prod(num, num). X₁(x, j - ℓ), "+
												"    λx:prod(num, num). E₁(j - ℓ), "+
												"    λx:prod(num, num). T₁.tapped(j))",
											By(
												supplied[2],
												legOfRow,
												fields,
												ultra,
												sameVariables,
												carried.At(
													f.Term("λx:prod(num, num). X₁(x, j - ℓ)"),
													f.Term("λx:prod(num, num). E₁(j - ℓ)"),
													f.Term("λx:prod(num, num). T₁.tapped(j)"))))
										tap := f.Have(
											"and its tap at the site of the raised test, the raised depth, is supplied",
											"window_supplied(rescaled_system(V, Z), "+
												"    window_test_read_body(V, Z, T₂), "+
												"    λx:prod(num, num). "+
												"        probe_tap(window_field(rescaled_system(V, Z), x), X₁(x, j - ℓ), E₁(j - ℓ), T₁.site(j)), "+
												"    λx:prod(num, num). λy:(num → num). "+
												"        T₁.tapped(j, cone_assignment_pull(T₁.arity, λv:num. v, y)))",
											By(supplied[3], legOfRow, siteOfRow, row, fields))
										f.Show(
											"the chosen group and sector are those of the row, which "+
												"has the sector, the groups, the argument and the supply",
											Simp(Fwd(groupRow), Fwd(sectorRow)),
											By(supplied[0], supplied[1], argument, tap))
									})
								e.Otherwise(
									"a leg the topped test taps itself, at the same site",
									func(f *Argument, other Fact) {
										groupOther := f.Have(
											"off the rows the chosen group is the group of the leg",
											"∀x:prod(num, num). "+
												"    COND(ℓ ≤ j ∧ j < ℓ + tensor_words(G, λq:num. 2), X₁(x, j - ℓ), X₂(x, j)) = X₂(x, j)",
											By(other))
										sectorOther := f.Have(
											"and the chosen sector is the sector of the leg",
											"COND(ℓ ≤ j ∧ j < ℓ + tensor_words(G, λq:num. 2), E₁(j - ℓ), E₂(j)) = E₂(j)",
											By(other))
										legGroup := f.Term("λx:prod(num, num). X₂(x, j)")
										legOfTopped := f.Have(
											"the leg is a leg of the topped test",
											"j < T₂.legs",
											By(Normalized, leg, fields))
										sides := f.Have(
											"the leg lies below the rows or beyond them",
											"j < ℓ ∨ ℓ + tensor_words(G, λq:num. 2) ≤ j",
											ByArith(other))
										siteBeyond := f.Simplified(
											At(DifferenceBandTestSiteTail, testParams...).At(bothParams...).At(j),
											Rev(raised),
											Rev(topped),
											Rev(pileLegs))
										sameSite := f.Have(
											"on either side the two tests tap it at the same site",
											"T₁.site(j) = T₂.site(j)",
											By(sides, siteBelow.At(j), siteBeyond, sums))
										selfSupplied := f.Have(
											"the read body of the topped test supplies the tap of its own leg",
											"window_supplied(rescaled_system(V, Z), "+
												"    window_test_read_body(V, Z, T₂), "+
												"    λx:prod(num, num). "+
												"        probe_tap(window_field(rescaled_system(V, Z), x), X₂(x, j), E₂(j), T₂.site(j)), "+
												"    λx:prod(num, num). λy:(num → num). "+
												"        T₂.tapped(j, cone_assignment_pull(T₂.arity, λv:num. v, y)))",
											Simp(Fwd(tensor_window.WindowSuppliedDef)),
											By(
												system,
												toppedContext,
												toppedReadings,
												legOfTopped,
												legGroups.At(j),
												At(window_product_formula.WindowTestLegsSupplied, readingParams...).At(
													legGroup, f.Term("E₂(j)"), j)))
										grouped := f.Have(
											"the groups of the leg are finite abelian on a large set",
											"{x:prod(num, num) | abelian_group_on(X₂(x, j)) ∧ finite(X₂(x, j).carrier)} ∈ "+
												"rescaled_system(V, Z).filter",
											Derive(func(u *Argument) {
												inside := u.Have(
													"the indices where the group is the group of the leg's values are among them",
													"{x:prod(num, num) | "+
														"    abelian_group_on(X₂(x, j)) ∧ "+
														"    finite(X₂(x, j).carrier) ∧ "+
														"    X₂(x, j).carrier = "+
														"    {T₂.tapped(j, y) | "+
														"        y:(num → num) | "+
														"        y ∈ cone_assignments(window_test_body(window_field(rescaled_system(V, Z), x), T₂))}} ⊆ "+
														"{x:prod(num, num) | abelian_group_on(X₂(x, j)) ∧ finite(X₂(x, j).carrier)}",
													BySets())
												u.Show(
													"and those are a large set",
													By(legGroups.At(j), inside, ultra, ultrafilter.UltraOnDef))
											}))
										argument := f.Have(
											"the letter of the leg is an admissible argument of the body of the raised test",
											"probe_limit_argument(rescaled_system(V, Z).filter, "+
												"    λx:prod(num, num). window_test_body(window_field(rescaled_system(V, Z), x), T₁), "+
												"    λx:prod(num, num). X₂(x, j), "+
												"    λx:prod(num, num). E₂(j), "+
												"    λx:prod(num, num). T₁.tapped(j))",
											By(
												legGroups.At(j),
												fields,
												ultra,
												sameVariables,
												carried.At(
													legGroup,
													f.Term("λx:prod(num, num). E₂(j)"),
													f.Term("λx:prod(num, num). T₁.tapped(j)"))))
										tap := f.Have(
											"and its tap at the site of the raised test is supplied, the sites agreeing",
											"window_supplied(rescaled_system(V, Z), "+
												"    window_test_read_body(V, Z, T₂), "+
												"    λx:prod(num, num). "+
												"        probe_tap(window_field(rescaled_system(V, Z), x), X₂(x, j), E₂(j), T₁.site(j)), "+
												"    λx:prod(num, num). λy:(num → num). "+
												"        T₁.tapped(j, cone_assignment_pull(T₁.arity, λv:num. v, y)))",
											By(selfSupplied, sameSite, fields))
										f.Show(
											"the chosen group and sector are those of the leg, which "+
												"has the sector, the groups, the argument and the supply",
											Simp(Fwd(groupOther), Fwd(sectorOther)),
											By(legGroups.At(j), grouped, argument, tap))
									})
							})),
						Case(
							"every reading of the raised test is supplied by the read body of the topped test",
							Derive(func(e *Argument) {
								m := e.FixAs[Nat]("m")
								reading := e.Assume()
								e.Cases(e.TermAs[Bool]("T₁.masks + B₁.windows ≤ m"))
								e.When(
									"a band window, standing at its floor: the band windows of the topped test supply it",
									func(f *Argument, pastMarkers Fact) {
										f.Show(
											"the read body of the topped test supplies every band window of the raised test",
											By(floorWindows.At(m), pastMarkers, reading))
									})
								e.Otherwise(
									"a marker window, which the topped test reads as well",
									func(f *Argument, marker Fact) {
										markerWindow := f.Have(
											"the window is a window of the difference test",
											"m < B₂.windows",
											ByArith(marker, raisedMasks, baseWindows))
										maskIndex := f.Have(
											"with no mask the reading m is the window m",
											"m - T₁.masks = m ∧ m - T₂.masks = m ∧ ¬(m < T₁.masks) ∧ ¬(m < T₂.masks)",
											ByArith(raisedMasks, toppedMasks))
										legOfPile := f.Have(
											"its leg is a leg of the pile",
											"T₂.window_leg(m) < ℓ",
											By(legBelow.At(m), markerWindow))
										siteOfLeg := f.Have(
											"so both tests tap that leg at one site",
											"T₁.site(T₂.window_leg(m)) = T₂.site(T₂.window_leg(m))",
											By(siteBelow.At(f.TermAs[Nat]("T₂.window_leg(m)")), legOfPile))
										profilePointwise := f.Have(
											"at every momentum the profiles of the window agree, with any correction",
											"∀v:real. ∀ξ:(num → real). window_test_profile(T₁, m, v, ξ) = window_test_profile(T₂, m, v, ξ)",
											Derive(func(u *Argument) {
												u.Fix("v")
												ξ := u.FixAs[Fun[Nat, Real]]("ξ")
												u.Show(
													"the rectangle, the floor and the top of the window agree",
													Simp(
														Fwd(window_product_formula.WindowTestProfileDef),
														Fwd(window_product_formula.WindowTestRectangleDef)),
													By(fields, siteOfLeg, topsBelow.At(m, ξ), markerWindow))
											}))
										profiles := f.Have(
											"so the profiles agree",
											"∀v:real. window_test_profile(T₁, m, v) = window_test_profile(T₂, m, v)",
											Derive(func(u *Argument) {
												v := u.FixAs[Real]("v")
												u.Show(
													"at every momentum",
													Funext(),
													By(profilePointwise.At(v)))
											}))
										probes := f.Have(
											"the probes of the window agree",
											"(λx:prod(num, num). window_test_probe(V, Z, T₁, x, m)) = "+
												"(λx:prod(num, num). window_test_probe(V, Z, T₂, x, m))",
											Funext(),
											StripQuant(),
											Simp(Fwd(window_product_formula.WindowTestProbeDef)),
											By(fields, maskIndex, siteOfLeg, profiles))
										arguments := f.Have(
											"and so do its arguments, read on the variables of the body",
											"(λx:prod(num, num). λy:(num → num). "+
												"    window_test_argument(V, Z, T₁, x, m, cone_assignment_pull(T₁.arity, λv:num. v, y))) = "+
												"(λx:prod(num, num). λy:(num → num). "+
												"    window_test_argument(V, Z, T₂, x, m, cone_assignment_pull(T₂.arity, λv:num. v, y)))",
											Funext(),
											StripQuant(),
											Simp(Fwd(window_product_formula.WindowTestArgumentDef)),
											By(fields, maskIndex))
										readingOfTopped := f.Have(
											"the window is a reading of the topped test",
											"m < T₂.masks + T₂.windows",
											ByArith(reading, fields, raisedMasks, toppedMasks))
										f.Show(
											"a reading of the topped test is supplied by its own read body",
											probes.Rw(),
											arguments.Rw(),
											Simp(Fwd(tensor_window.WindowSuppliedDef)),
											By(
												system,
												toppedContext,
												toppedReadings,
												readingOfTopped,
												At(window_product_formula.WindowTestReadingsSupplied, readingParams...).At(m)))
									})
							}))))
			}))
	}),
})}

var ZeroScaleResidueTapsSupplied = zeroScaleResidueTapsSuppliedThm{family.Add(registry.ProofEntry{
	Name: "ZeroScaleResidueTapsSupplied",
	Key:  "prop_8786d5698bca46bb",
	Reading: "The topped test is the band test at the raises 0 and w with the tops z on the bands: " +
		"for each band k < J, pair α and coordinate i it has a band window on I(k), at the top z(k) " +
		"above its floor c · depth(α), the depth of the near row of the pair, read on the residue of " +
		"the conjugate by σ of the coordinate i of the near output of the pair. In a rescaled limit " +
		"system of scale zero that induces a prime above Q, the read body of the topped test, its body " +
		"with all its readings attached, supplies the tap of each of these residues across the root " +
		"sector at the height r above the floor. The tops z(k) ≥ r and the covering carry the height: " +
		"every band window reaches at least r above the floor, on bands that cover the circle of Q. The " +
		"separation makes the residues name the near outputs, and it is asked at every prime above Q " +
		"because the residue at the place of the conjugate by σ of a coordinate is the residue of the " +
		"coordinate at σ⁻¹ of the place; r ≤ w is the bound of the far rows in ZeroScaleRowTapsSupplied " +
		"and is not read here. With J = 0 no bands cover and the card is vacuous, as it is for an empty " +
		"batch; at r = 0 the height is the floor, where the body taps the near row itself.",
	Deps: []registry.EntryLike{
		window_product_formula.RescaledValuationOne,
		borel_space.ClosedBorel,
		tensor_window.MomentumWindowRectangle,
		DifferenceBandTestOn,
		probe_limit.ProbeLimitReadingsTogether,
		window_product_formula.WindowTestReadingsSupplied,
		window_product_formula.WindowTestReadingsOn,
		probe_lattice.ProbeListAttachExtension,
		cone_probe.ProbeArgumentExtension,
		marked_system.PacketShadowExists,
		window_supply.ResidueLabelLetters,
		window_supply.BandResidueTapSupplied,
	},
	Build: family.Card(Statement{
		Binders:    "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{"nf_galois(𝒲.host)"},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀G p d a₁ a₂:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀g:num. " +
			"∀B P:(num → tree_packet). " +
			"∀L a J:num. " +
			"∀σ:permutation(complex). " +
			"∀I:(num → prod(real, real)). " +
			"∀z:(num → real). " +
			"∀Q:num. " +
			"∀c r w:real. " +
			"∀W:set(complex). " +
			"∀t:(num → real). " +
			"∀Z:(num → window_system(num)). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ " +
			"    1 ≤ g ∧ " +
			"    σ ∈ nf_group(𝒲.host).carrier ∧ " +
			"    nf_split(𝒲.host, Q) ∧ " +
			"    difference_output_separated(𝒲.host, Θ, 𝒲.offset, G, δ, μ, P, g, Q) ∧ " +
			"    (∀k:num. k < J ⇒ &0 < fst(I(k)) ∧ fst(I(k)) < snd(I(k)) ∧ r ≤ z(k)) ∧ " +
			"    difference_bands_cover(J, I, Q) ∧ " +
			"    &0 < c ∧ " +
			"    &0 ≤ r ∧ " +
			"    r ≤ w ∧ " +
			"    W ∈ nf_above(𝒲.host, Q) ∧ " +
			"    rescaled_limit_system(H, Q, t, V, Z) ∧ " +
			"    rescaled_scale(V, t, &0) ∧ " +
			"    window_system_induces(𝒲.host, W, rescaled_system(V, Z)) ⇒ " +
			"    ∀α i:num. " +
			"        α < 2 ^ (G - 1) ∧ i < calibration_batch(G) ⇒ " +
			"        window_supplied(rescaled_system(V, Z), " +
			"            window_test_read_body(V, " +
			"                Z, " +
			"                difference_band_test(𝒲.host, " +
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
			"                    c, " +
			"                    λn:num. c, " +
			"                    &0, " +
			"                    w, " +
			"                    J, " +
			"                    λk:num. σ, " +
			"                    I, " +
			"                    z)), " +
			"            window_tap(rescaled_system(V, Z), " +
			"                root_sector(calibration_pitch(G)), " +
			"                depth_site(c * " +
			"                    tensor_depth(G, " +
			"                        λq:num. 2, " +
			"                        calibration_depth(G), " +
			"                        difference_rise(g - 1), " +
			"                        difference_word(g, α, 0)) + " +
			"                    r)), " +
			"            λx:prod(num, num). λy:(num → num). " +
			"                window_residue(rescaled_system(V, Z), " +
			"                    x, " +
			"                    window_constant(rescaled_system(V, Z), " +
			"                        x, " +
			"                        permutation_map(σ, " +
			"                            literal_vector(𝒲.host, " +
			"                                calibration_batch(G), " +
			"                                difference_band_test(𝒲.host, " +
			"                                    Θ, " +
			"                                    𝒲.offset, " +
			"                                    G, " +
			"                                    δ, " +
			"                                    μ, " +
			"                                    F, " +
			"                                    P, " +
			"                                    g, " +
			"                                    L, " +
			"                                    a, " +
			"                                    c, " +
			"                                    λn:num. c, " +
			"                                    &0, " +
			"                                    w, " +
			"                                    J, " +
			"                                    λk:num. σ, " +
			"                                    I, " +
			"                                    z).tapped(window_test_legs(packet_pile(𝒲.host, " +
			"                                            Θ, " +
			"                                            𝒲.offset, " +
			"                                            G, " +
			"                                            δ, " +
			"                                            μ, " +
			"                                            tensor_words(G, λq:num. 2), " +
			"                                            P, " +
			"                                            calibration_marker_top(G))) + " +
			"                                    difference_word(g, α, 0), " +
			"                                    cone_assignment_pull(difference_band_test(𝒲.host, " +
			"                                            Θ, " +
			"                                            𝒲.offset, " +
			"                                            G, " +
			"                                            δ, " +
			"                                            μ, " +
			"                                            F, " +
			"                                            P, " +
			"                                            g, " +
			"                                            L, " +
			"                                            a, " +
			"                                            c, " +
			"                                            λn:num. c, " +
			"                                            &0, " +
			"                                            w, " +
			"                                            J, " +
			"                                            λk:num. σ, " +
			"                                            I, " +
			"                                            z).arity, " +
			"                                        λv:num. v, " +
			"                                        y)), " +
			"                                i)))))",
	},
		"For the pair α, the coordinate i and the band k, the band window of the topped test names "+
			"the leg of the near row of α: its floor is the depth of that row, c · depth(α), and it is "+
			"read across the root sector, on the band I(k) at the top c · depth(α) + z(k), on the residue "+
			"in the ring of the index of σ applied to the coordinate i of the vector the letter of the "+
			"near row encodes (DifferenceBandTestDef, WindowTestProbeDef, WindowTestArgumentDef). Its "+
			"denominator is one, of rescaled valuation zero (RescaledValuationOne), and z(k) ≥ r ≥ 0, so "+
			"its profile is the rectangle of height c · depth(α) + z(k) on the rectangle of the window "+
			"(WindowTestProfileDef, WindowRectangleDef), a Borel subset of the cone between the positive "+
			"radii fst(I(k)) < snd(I(k)) (ClosedBorel), and MomentumWindowRectangle makes it a window. "+
			"The topped test is a marker test over the host (DifferenceBandTestOn). Its read body "+
			"(WindowTestReadBodyDef) is a context (ProbeLimitReadingsTogether) that supplies the window "+
			"(WindowTestReadingsSupplied, read as window_supplied by WindowSuppliedDef), and the residue, "+
			"read on the variables of the body, is an admissible value of it with values in the ring of "+
			"the index: it is one of the body (WindowTestReadingsOn), which the read body extends "+
			"(ProbeListAttachExtension, ProbeArgumentExtension). The bands cover the circle of Q "+
			"(DifferenceBandsCoverDef), so the union of the J rectangles holds a section of the dilation "+
			"by Q (DilationSectionDef). This step is stated and proved with the card, window_supply "+
			"having the section of one band alone (MomentumBandSection): bands of positive radii that "+
			"cover the circle of a number m ≥ 2 hold, in their union, a section of the dilation by m, the "+
			"momenta of the union none of whose lower dilates lies in it. The letter of the near row "+
			"encodes the near output of the pair (LiteralCodeDef, LiteralVectorDef, DifferenceLetterDef, "+
			"DifferenceOutputDef), a vector of a batch of integers of the host: each packet has a shadow "+
			"frame, whose output is such a vector (PacketShadowExists, PacketOutputDef), and the near "+
			"output combines the outputs of the packets with the coefficients 0, 1 and −1. The conjugates "+
			"by σ of the coordinates of the near outputs, of all the pairs at all the assignments, have "+
			"pairwise distinct residues at the place of the system, which induces W: two of them "+
			"congruent at the place come from coordinates congruent at σ⁻¹ of the place, a prime above Q "+
			"as well, the host being Galois, and the near outputs are separated at every prime above Q "+
			"(DifferenceOutputSeparatedDef). So these finitely many integers extend to a set of residue "+
			"labels of the field of Q elements at the place (ResidueLabelsDef: Q splits completely, so "+
			"the residue field has Q elements, and classes not yet taken complete the set), whose letters "+
			"ResidueLabelLetters gives on the iterated filter. The residue takes its values in those "+
			"letters, and BandResidueTapSupplied, at the prime Q with the exponent one, the floor c · "+
			"depth(α) and the height c · depth(α) + r, gives the tap; 0 < J comes from the covering."),
})}

var ZeroScaleRowTapsSupplied = zeroScaleRowTapsSuppliedThm{family.Add(registry.ProofEntry{
	Name: "ZeroScaleRowTapsSupplied",
	Key:  "prop_e7829a9fc590d9ce",
	Reading: "The topped test is the band test at the raises 0 and w with the tops z on the bands, " +
		"and its read body is its body with all its readings attached. In a rescaled limit system of " +
		"scale zero that induces a prime above Q the read body supplies the tap of the letter of every " +
		"row at the height r above the depth of the row: for each row ν there are a sector E(ν) and " +
		"groups X(x, ν), finite abelian for the indices x of a large set, such that the letter of the " +
		"row is an admissible argument of the body of the type E(ν) with values in X(x, ν), and its " +
		"tap in X(x, ν) across E(ν) at depth_site(c · depth(ν) + r) is supplied. The separation is " +
		"what recovers the letter of a near row from the residues of the conjugates of its " +
		"coordinates, whose taps are those of ZeroScaleResidueTapsSupplied. The bound r ≤ w is read " +
		"for the far rows alone: the letter of a far row is a function of the near letter and of the " +
		"letter of the difference of the pair, which the body taps at the height w above the depth of " +
		"the pair, and at r = w the site asked is the site of that tap, the vector between them zero. " +
		"At r = 0 the taps are the body's own, and with J = 0 no bands cover, so the card is vacuous.",
	Deps: []registry.EntryLike{
		window_product_formula.WindowTestLegGroups,
		abelian_torsion.FiniteSetAbelianGroup,
		ZeroScaleResidueTapsSupplied,
		window_supply.ResidueLabelLetters,
		probe_limit.ProbeLimitTapFunctionSupplied,
		window_product_formula.WindowTestLegsSupplied,
		DifferenceBandTestOn,
		marked_system.PacketShadowExists,
		cone_context.ConeTypeCompose,
		cone_probe.ProbeArgumentSameVariables,
	},
	Build: family.Card(Statement{
		Binders:    "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{"nf_galois(𝒲.host)"},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀G p d a₁ a₂:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀g:num. " +
			"∀B P:(num → tree_packet). " +
			"∀L a J:num. " +
			"∀σ:permutation(complex). " +
			"∀I:(num → prod(real, real)). " +
			"∀z:(num → real). " +
			"∀Q:num. " +
			"∀c r w:real. " +
			"∀W:set(complex). " +
			"∀t:(num → real). " +
			"∀Z:(num → window_system(num)). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ " +
			"    1 ≤ g ∧ " +
			"    σ ∈ nf_group(𝒲.host).carrier ∧ " +
			"    nf_split(𝒲.host, Q) ∧ " +
			"    difference_output_separated(𝒲.host, Θ, 𝒲.offset, G, δ, μ, P, g, Q) ∧ " +
			"    (∀k:num. k < J ⇒ &0 < fst(I(k)) ∧ fst(I(k)) < snd(I(k)) ∧ r ≤ z(k)) ∧ " +
			"    difference_bands_cover(J, I, Q) ∧ " +
			"    &0 < c ∧ " +
			"    &0 ≤ r ∧ " +
			"    r ≤ w ∧ " +
			"    W ∈ nf_above(𝒲.host, Q) ∧ " +
			"    rescaled_limit_system(H, Q, t, V, Z) ∧ " +
			"    rescaled_scale(V, t, &0) ∧ " +
			"    window_system_induces(𝒲.host, W, rescaled_system(V, Z)) ⇒ " +
			"    ∃X:(prod(num, num) → num → group_ops(num)). ∃E:(num → prod(real, real)). ∀ν:num. " +
			"        ν < tensor_words(G, λq:num. 2) ⇒ " +
			"        fst(E(ν)) < snd(E(ν)) ∧ " +
			"        {x:prod(num, num) | abelian_group_on(X(x, ν)) ∧ finite(X(x, ν).carrier)} ∈ " +
			"        rescaled_system(V, Z).filter ∧ " +
			"        probe_limit_argument(rescaled_system(V, Z).filter, " +
			"            λx:prod(num, num). " +
			"                window_test_body(window_field(rescaled_system(V, Z), x), " +
			"                    difference_band_test(𝒲.host, " +
			"                        Θ, " +
			"                        𝒲.offset, " +
			"                        G, " +
			"                        δ, " +
			"                        μ, " +
			"                        F, " +
			"                        P, " +
			"                        g, " +
			"                        L, " +
			"                        a, " +
			"                        c, " +
			"                        λn:num. c, " +
			"                        &0, " +
			"                        w, " +
			"                        J, " +
			"                        λk:num. σ, " +
			"                        I, " +
			"                        z)), " +
			"            λx:prod(num, num). X(x, ν), " +
			"            λx:prod(num, num). E(ν), " +
			"            λx:prod(num, num). " +
			"                difference_band_test(𝒲.host, " +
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
			"                    c, " +
			"                    λn:num. c, " +
			"                    &0, " +
			"                    w, " +
			"                    J, " +
			"                    λk:num. σ, " +
			"                    I, " +
			"                    z).tapped(window_test_legs(packet_pile(𝒲.host, " +
			"                            Θ, " +
			"                            𝒲.offset, " +
			"                            G, " +
			"                            δ, " +
			"                            μ, " +
			"                            tensor_words(G, λq:num. 2), " +
			"                            P, " +
			"                            calibration_marker_top(G))) + " +
			"                    ν)) ∧ " +
			"        window_supplied(rescaled_system(V, Z), " +
			"            window_test_read_body(V, " +
			"                Z, " +
			"                difference_band_test(𝒲.host, " +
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
			"                    c, " +
			"                    λn:num. c, " +
			"                    &0, " +
			"                    w, " +
			"                    J, " +
			"                    λk:num. σ, " +
			"                    I, " +
			"                    z)), " +
			"            λx:prod(num, num). " +
			"                probe_tap(window_field(rescaled_system(V, Z), x), " +
			"                    X(x, ν), " +
			"                    E(ν), " +
			"                    depth_site(c * " +
			"                        tensor_depth(G, " +
			"                            λq:num. 2, " +
			"                            calibration_depth(G), " +
			"                            difference_rise(g - 1), " +
			"                            ν) + " +
			"                        r)), " +
			"            λx:prod(num, num). λy:(num → num). " +
			"                difference_band_test(𝒲.host, " +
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
			"                    c, " +
			"                    λn:num. c, " +
			"                    &0, " +
			"                    w, " +
			"                    J, " +
			"                    λk:num. σ, " +
			"                    I, " +
			"                    z).tapped(window_test_legs(packet_pile(𝒲.host, " +
			"                            Θ, " +
			"                            𝒲.offset, " +
			"                            G, " +
			"                            δ, " +
			"                            μ, " +
			"                            tensor_words(G, λq:num. 2), " +
			"                            P, " +
			"                            calibration_marker_top(G))) + " +
			"                    ν, " +
			"                    cone_assignment_pull(difference_band_test(𝒲.host, " +
			"                            Θ, " +
			"                            𝒲.offset, " +
			"                            G, " +
			"                            δ, " +
			"                            μ, " +
			"                            F, " +
			"                            P, " +
			"                            g, " +
			"                            L, " +
			"                            a, " +
			"                            c, " +
			"                            λn:num. c, " +
			"                            &0, " +
			"                            w, " +
			"                            J, " +
			"                            λk:num. σ, " +
			"                            I, " +
			"                            z).arity, " +
			"                        λv:num. v, " +
			"                        y)))",
	},
		"Take E(ν) the root sector, root_sector(calibration_pitch(G)), and X(x, ν) a finite abelian "+
			"group on the values the leg of the row ν takes, the leg ℓ + ν of the topped test, ℓ the "+
			"number of the legs of the pile (WindowTestLegGroups, FiniteSetAbelianGroup). Every row is the "+
			"near row difference_word(g, α, 0) or the far row difference_word(g, α, 1) of one pair α "+
			"(DifferenceWordDef), and the two have one depth, depth(α), the rise at the position g being "+
			"zero (DifferenceRiseDef). By the note of ZeroScaleResidueTapsSupplied the letter of the near "+
			"row encodes the near output of α, the conjugates by σ of its coordinates lie in a set of "+
			"residue labels at the place of the system, and the read body of the topped test is a context "+
			"of which their residues, and every admissible argument of the body read on the variables of "+
			"the body, are admissible values. The taps of that card carry the residues in the ring of the "+
			"index, not at the place, and the passage is ResidueLabelLetters: distinct labels have "+
			"distinct residues in the ring of the index, on a large set of indices. So each coordinate is "+
			"a function of the residue of its conjugate, and the near letter a function of the "+
			"calibration_batch(G) residues whose taps at depth_site(c · depth(α) + r) across the root "+
			"sector the read body supplies. That supply is the supply in the limit at the field, the "+
			"valuation and the price of the rescaled system, of the tap in the residue group of the index "+
			"(WindowSuppliedDef, WindowTapDef); in that form ProbeLimitTapFunctionSupplied, at these "+
			"residues and the site itself, gives the tap of the near letter in X(x, ν). The far output is "+
			"the near output less the difference of the pair (DifferenceRowsDef: the rows "+
			"difference_word(g, α, 0) and difference_word(g, α, 1) of difference_rows(g − 1) and the row "+
			"difference_word(g, α, 0) of difference_rows(g)), and the topped test taps the letter of the "+
			"difference itself, on the leg of its tap number 2 · N + α, N the number of the words, at the "+
			"depth c · depth(α) + w (DifferenceLetterDef, DifferenceTopDef), a tap its read body supplies "+
			"(WindowTestLegsSupplied). So the far letter is a function of the near letter, tapped at the "+
			"site, and of the letter of the difference, tapped at or above it, r being at most w; the site "+
			"lies in the rear cone of the root sector from each, and ProbeLimitTapFunctionSupplied at "+
			"these two values gives the tap of the far letter. The letters are admissible arguments of the "+
			"type of the root sector, being functions of the outputs of the packets: the topped test is a "+
			"test over the host (DifferenceBandTestOn), which gives the type for the row a band window "+
			"names, a near row; the shadow frame of each packet gives it for the output of the packet "+
			"(PacketShadowExists, PacketShadowDef, PileOutputDef), and ConeTypeCompose for every function "+
			"of the outputs. The type passes from the body over the host to the body over the field of an "+
			"index, the two having the same variables, alphabets and sectors (ProbeArgumentSameVariables)."),
})}

var ZeroScaleFloorWindowsSupplied = zeroScaleFloorWindowsSuppliedThm{family.Add(registry.ProofEntry{
	Name: "ZeroScaleFloorWindowsSupplied",
	Key:  "prop_78690f2dae115405",
	Reading: "The topped test is the band test at the raises 0 and w with the tops z on the " +
		"bands, and the raised test the band test at the raises r and w − r with the tops zero: in " +
		"the raised test the rows stand r higher, the differences where they were, and every band " +
		"window has its top at its floor, c · depth(α) + r for a window of the pair α. In a rescaled " +
		"limit system of scale zero that induces a prime above Q, the read body of the topped test, " +
		"its body with all its readings attached, supplies every band window of the raised test, on " +
		"its value read on the variables of the body. The card ranges over the readings of the raised " +
		"test past its masks and its marker windows; it has no mask, so these are its band windows, " +
		"and there is none with J = 0 or an empty batch. The tops z(k) ≥ r, the covering and the " +
		"separation enter through ZeroScaleResidueTapsSupplied, which gives the tap at the floor of " +
		"the residue the window is read on; r ≤ w is not read. With J = 0 no bands cover, and at r = " +
		"0 the raised test is the topped test with its band windows lowered to their floors.",
	Deps: []registry.EntryLike{
		DifferenceBandTestMasks,
		window_product_formula.RescaledValuationOne,
		window_product_formula.WindowTestProfileWindow,
		DifferenceBandTestOn,
		DifferenceBandTestMoved,
		window_product_formula.WindowTestReadingsOn,
		cone_probe.ProbeArgumentSameVariables,
		ZeroScaleResidueTapsSupplied,
		probe_lattice.ProbeListAttachExtension,
		cone_probe.ProbeArgumentExtension,
		probe_limit.ProbeLimitReadingsTogether,
		window_supply.WindowFloorSupplied,
	},
	Build: family.Card(Statement{
		Binders:    "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{"nf_galois(𝒲.host)"},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀G p d a₁ a₂:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀g:num. " +
			"∀B P:(num → tree_packet). " +
			"∀L a J:num. " +
			"∀σ:permutation(complex). " +
			"∀I:(num → prod(real, real)). " +
			"∀z:(num → real). " +
			"∀Q:num. " +
			"∀c r w:real. " +
			"∀W:set(complex). " +
			"∀t:(num → real). " +
			"∀Z:(num → window_system(num)). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ " +
			"    1 ≤ g ∧ " +
			"    σ ∈ nf_group(𝒲.host).carrier ∧ " +
			"    nf_split(𝒲.host, Q) ∧ " +
			"    difference_output_separated(𝒲.host, Θ, 𝒲.offset, G, δ, μ, P, g, Q) ∧ " +
			"    (∀k:num. k < J ⇒ &0 < fst(I(k)) ∧ fst(I(k)) < snd(I(k)) ∧ r ≤ z(k)) ∧ " +
			"    difference_bands_cover(J, I, Q) ∧ " +
			"    &0 < c ∧ " +
			"    &0 ≤ r ∧ " +
			"    r ≤ w ∧ " +
			"    W ∈ nf_above(𝒲.host, Q) ∧ " +
			"    rescaled_limit_system(H, Q, t, V, Z) ∧ " +
			"    rescaled_scale(V, t, &0) ∧ " +
			"    window_system_induces(𝒲.host, W, rescaled_system(V, Z)) ⇒ " +
			"    ∀j:num. " +
			"        difference_band_test(𝒲.host, " +
			"            Θ, " +
			"            𝒲.offset, " +
			"            G, " +
			"            δ, " +
			"            μ, " +
			"            F, " +
			"            P, " +
			"            g, " +
			"            L, " +
			"            a, " +
			"            c, " +
			"            λn:num. c, " +
			"            r, " +
			"            w - r, " +
			"            J, " +
			"            λk:num. σ, " +
			"            I, " +
			"            λk:num. &0).masks + " +
			"        window_test_windows(difference_test(𝒲.host, " +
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
			"                c, " +
			"                λn:num. c, " +
			"                r, " +
			"                w - r)) ≤ " +
			"        j ∧ " +
			"        j < " +
			"        difference_band_test(𝒲.host, " +
			"            Θ, " +
			"            𝒲.offset, " +
			"            G, " +
			"            δ, " +
			"            μ, " +
			"            F, " +
			"            P, " +
			"            g, " +
			"            L, " +
			"            a, " +
			"            c, " +
			"            λn:num. c, " +
			"            r, " +
			"            w - r, " +
			"            J, " +
			"            λk:num. σ, " +
			"            I, " +
			"            λk:num. &0).masks + " +
			"        difference_band_test(𝒲.host, " +
			"            Θ, " +
			"            𝒲.offset, " +
			"            G, " +
			"            δ, " +
			"            μ, " +
			"            F, " +
			"            P, " +
			"            g, " +
			"            L, " +
			"            a, " +
			"            c, " +
			"            λn:num. c, " +
			"            r, " +
			"            w - r, " +
			"            J, " +
			"            λk:num. σ, " +
			"            I, " +
			"            λk:num. &0).windows ⇒ " +
			"        window_supplied(rescaled_system(V, Z), " +
			"            window_test_read_body(V, " +
			"                Z, " +
			"                difference_band_test(𝒲.host, " +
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
			"                    c, " +
			"                    λn:num. c, " +
			"                    &0, " +
			"                    w, " +
			"                    J, " +
			"                    λk:num. σ, " +
			"                    I, " +
			"                    z)), " +
			"            λx:prod(num, num). " +
			"                window_test_probe(V, " +
			"                    Z, " +
			"                    difference_band_test(𝒲.host, " +
			"                        Θ, " +
			"                        𝒲.offset, " +
			"                        G, " +
			"                        δ, " +
			"                        μ, " +
			"                        F, " +
			"                        P, " +
			"                        g, " +
			"                        L, " +
			"                        a, " +
			"                        c, " +
			"                        λn:num. c, " +
			"                        r, " +
			"                        w - r, " +
			"                        J, " +
			"                        λk:num. σ, " +
			"                        I, " +
			"                        λk:num. &0), " +
			"                    x, " +
			"                    j), " +
			"            λx:prod(num, num). λy:(num → num). " +
			"                window_test_argument(V, " +
			"                    Z, " +
			"                    difference_band_test(𝒲.host, " +
			"                        Θ, " +
			"                        𝒲.offset, " +
			"                        G, " +
			"                        δ, " +
			"                        μ, " +
			"                        F, " +
			"                        P, " +
			"                        g, " +
			"                        L, " +
			"                        a, " +
			"                        c, " +
			"                        λn:num. c, " +
			"                        r, " +
			"                        w - r, " +
			"                        J, " +
			"                        λk:num. σ, " +
			"                        I, " +
			"                        λk:num. &0), " +
			"                    x, " +
			"                    j, " +
			"                    cone_assignment_pull(difference_band_test(𝒲.host, " +
			"                            Θ, " +
			"                            𝒲.offset, " +
			"                            G, " +
			"                            δ, " +
			"                            μ, " +
			"                            F, " +
			"                            P, " +
			"                            g, " +
			"                            L, " +
			"                            a, " +
			"                            c, " +
			"                            λn:num. c, " +
			"                            r, " +
			"                            w - r, " +
			"                            J, " +
			"                            λk:num. σ, " +
			"                            I, " +
			"                            λk:num. &0).arity, " +
			"                        λv:num. v, " +
			"                        y)))",
	},
		"The raised test has no mask (DifferenceBandTestMasks), so the reading j of the card is the "+
			"window j, a band window. It names the leg of the near row of its pair α, at the depth c · "+
			"depth(α) + r, and its top is that floor, the tops being zero (DifferenceBandTestDef, "+
			"DifferenceTopDef). Its denominator is one, of rescaled valuation zero (RescaledValuationOne), "+
			"so its profile is at most the floor on the cone (WindowTestProfileDef), and the profile is a "+
			"momentum window at the floor on the root sector (WindowTestProfileWindow), the raised test "+
			"being a marker test over the host (DifferenceBandTestOn). Its argument is the residue in the "+
			"ring of the index of σ applied to the coordinate i of the vector the letter of that near row "+
			"encodes (WindowTestArgumentDef): with j counted from the first band window, α is its quotient "+
			"by calibration_batch(G), reduced modulo 2^(G − 1), and i its remainder. The raised test is the "+
			"topped test moved in its sites and tops (DifferenceBandTestMoved), so the two tap the same "+
			"letters and their bodies have the same variables, alphabets and sectors. The argument is an "+
			"admissible value of the body of the raised test (WindowTestReadingsOn at the raised test), so "+
			"of the body of the topped test (ProbeArgumentSameVariables), and so, read on the variables of "+
			"the body, of the read body of the topped test, a context, by the steps of the note of "+
			"ZeroScaleResidueTapsSupplied (ProbeListAttachExtension, ProbeArgumentExtension, "+
			"ProbeLimitReadingsTogether). Read so, it is the value whose tap at the floor that card supplies "+
			"at α and i, and WindowFloorSupplied, with the floor for its height, supplies the window."),
})}
