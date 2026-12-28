// zero_scale_recovery.go — the recovery at scale zero of the taps of the
// outputs of a two-letter array from windows of one colour on bands that cover
// the circle of a completely split prime: for every r with 0 ≤ r ≤ w that no
// top is below, the test with the rows of every pair raised by r and the band
// windows at their floors costs no more than the test with the band windows
// at their tops.

package difference_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// ZeroScaleValuesBelow — at every large calibration integer, in a rescaled
// limit system of scale zero that induces a prime above Q, the raised test and
// the topped test are window tests over the host, and the values of the raised
// test lie below those of the topped test along the filter of the system. The
// raised test is the band test at the raises r and w − r with the tops zero,
// the topped test the band test at the raises 0 and w with the tops z on its
// bands. Both are marker tests (DifferenceBandTestOn), and they have the same
// variables (DifferenceBandTestRaises). The body of the raised test is a
// context in the limit and its readings are probes of the limit with
// admissible arguments (WindowTestBodyLimitContext, WindowTestReadingsOn), and
// the read body of the topped test supplies every leg and every reading of the
// raised test (ZeroScaleRowsSupplied). A test so supplied by a window test
// with its variables has values below the other's
// (window_product_formula.WindowTestSuppliedBelow).
var ZeroScaleValuesBelow = zeroScaleValuesBelowThm{family.Add(registry.ProofEntry{
	Name: "ZeroScaleValuesBelow",
	Key:  "prop_d817dd51e8f76324",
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
			"    window_test_on(𝒲.host, " +
			"        Θ, " +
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
			"            λk:num. &0)) ∧ " +
			"    window_test_on(𝒲.host, " +
			"        Θ, " +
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
			"            &0, " +
			"            w, " +
			"            J, " +
			"            λk:num. σ, " +
			"            I, " +
			"            z)) ∧ " +
			"    ultra_below(rescaled_system(V, Z).filter, " +
			"        window_test_values(V, " +
			"            Z, " +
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
			"                λk:num. &0)), " +
			"        window_test_values(V, " +
			"            Z, " +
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
			"                &0, " +
			"                w, " +
			"                J, " +
			"                λk:num. σ, " +
			"                I, " +
			"                z)))",
	}, func(arg *Argument, 𝒲 *Expr[DoubleWindow], F *Expr[Set[Nat]], galois Fact) {
		host := arg.TermAs[FieldOps[Complex]]("𝒲.host")
		offset := arg.TermAs[Real]("𝒲.offset")
		_, marked := arg.Unpack(GroupPremises(galois, DifferenceBandTestOn.At(𝒲, F)), "M")
		_, rows := arg.Unpack(GroupPremises(galois, At(ZeroScaleRowsSupplied, 𝒲, F)), "N")
		arg.Take(arg.TermAs[Nat]("M + N"))
		arg.Show(
			"past both bounds the two tests are window tests and the "+
				"values of the raised test lie below those of the topped test",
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
					"G is past both bounds",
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
				size, zeroCost, laid, group, bands, limitSystem :=
					given[0], given[1], given[2], given[4], given[7], given[13]
				bounds := b.Have(
					"G is past each bound",
					"M ≤ G ∧ N ≤ G",
					ByArith(size))
				// The raises of the residues are the dilation c at every prefix prime and every band
				// carries the label σ. The raised test has the raises r and w − r and its band windows
				// at their floors, the topped test the raises 0 and w and its band windows at the tops z.
				residueRaises := b.Term("λn:num. c")
				colour := b.Term("λk:num. σ")
				floorTops := b.Term("λk:num. &0")
				zero := b.Term("&0")
				differenceRaise := b.Term("w - r")
				// The witnesses of the cites: the parameters of the array, the binders of
				// ZeroScaleRowsSupplied in their order, the arguments the two tests share, and the
				// raises, the bands and the tops of the two tests together.
				arrayParams := []TermLike{G, p, d, a1, a2, δ, μ, R, T, Λ, Y, g, B, P}
				rowParams := append(
					append([]TermLike{H, Θ, V, C}, arrayParams...), L, a, J, σ, I, z, Q, c, r, w, W, t, Z)
				testParams := []TermLike{host, Θ, offset, G, δ, μ, F, P, g, L, a, c, residueRaises}
				bothParams := []TermLike{r, differenceRaise, zero, w, J, colour, I, floorTops, z}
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
				// DifferenceBandTestOn speaks of the table of the taps at given depths as well, which
				// is not read here: any depths serve.
				anyDepths := b.Term("λj:num. &0")
				raisedMarker := b.Have(
					"the raised test is a marker test",
					"window_marker_test_on(𝒲.host, Θ, T₁)",
					By(
						marked.At(Θ).At(arrayParams...).At(
							L, a, c, anyDepths, residueRaises, r, differenceRaise, J, colour, I, floorTops),
						bounds,
						laid,
						group,
						bands,
						raised))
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
				raisedTest := b.Have(
					"so the raised test is a window test",
					"window_test_on(𝒲.host, Θ, T₁)",
					By(raisedMarker, window_product_formula.WindowMarkerTestOnDef))
				toppedTest := b.Have(
					"and the topped test is a window test",
					"window_test_on(𝒲.host, Θ, T₂)",
					By(toppedMarker, window_product_formula.WindowMarkerTestOnDef))
				X, E, supply := b.Unpack2(
					b.Simplified(
						GroupPremises(bounds, assumed, rows.At(rowParams...)),
						Rev(raised),
						Rev(topped),
						Fwd(tensor_window.WindowSuppliedDef)),
					"X",
					"E")
				supplied := b.Conjuncts(
					supply,
					"each leg of the raised test has groups and a sector with its letter "+
						"admissible, and the read body of the topped test supplies its tap",
					"and the read body of the topped test supplies each reading of the raised test")
				fields := b.Simplified(
					At(DifferenceBandTestRaises, testParams...).At(bothParams...),
					Rev(raised),
					Rev(topped))
				sameVariables := b.Have(
					"the topped test has the variables of the raised test",
					"window_test_same_variables(T₁, T₂)",
					Simp(Fwd(window_product_formula.WindowTestSameVariablesDef), Fwd(fields)),
					Basic())
				hostField := b.Have(
					"the host is a number field",
					"nf_host(𝒲.host)",
					By(zeroCost, window_product_formula.WindowZeroCostDef))
				raisedBody := b.Have(
					"the body of the raised test is a context in the limit",
					"probe_limit_context(rescaled_system(V, Z).filter, "+
						"    window_field(rescaled_system(V, Z)), "+
						"    window_valuation(rescaled_system(V, Z)), "+
						"    λx:prod(num, num). window_test_body(window_field(rescaled_system(V, Z), x), T₁))",
					By(limitSystem, raisedTest, window_product_formula.WindowTestBodyLimitContext))
				raisedReadings := b.Have(
					"the readings of the raised test are probes of the limit with admissible arguments",
					Statement{
						Binders:    "∀m:num.",
						Hypotheses: []string{"m < T₁.masks + T₁.windows"},
						Conclusion: "probe_limit_on(rescaled_system(V, Z).filter, " +
							"    window_field(rescaled_system(V, Z)), " +
							"    window_valuation(rescaled_system(V, Z)), " +
							"    λx:prod(num, num). " +
							"        COND(m < T₁.masks, T₁.mask_group(m), window_group(rescaled_system(V, Z), x)), " +
							"    λx:prod(num, num). COND(m < T₁.masks, T₁.mask_type(m), T₁.window_type(m - T₁.masks)), " +
							"    λx:prod(num, num). window_test_probe(V, Z, T₁, x, m)) ∧ " +
							"probe_limit_argument(rescaled_system(V, Z).filter, " +
							"    λx:prod(num, num). window_test_body(window_field(rescaled_system(V, Z), x), T₁), " +
							"    λx:prod(num, num). " +
							"        COND(m < T₁.masks, T₁.mask_group(m), window_group(rescaled_system(V, Z), x)), " +
							"    λx:prod(num, num). COND(m < T₁.masks, T₁.mask_type(m), T₁.window_type(m - T₁.masks)), " +
							"    λx:prod(num, num). window_test_argument(V, Z, T₁, x, m))",
					},
					By(limitSystem, hostField, raisedTest, window_product_formula.WindowTestReadingsOn))
				// The groups and the types on which the readings of the raised test are probes: a mask
				// on its own group, a window on the residue group of the index.
				groups := b.Term(
					"λx:prod(num, num). λm:num. " +
						"    COND(m < T₁.masks, T₁.mask_group(m), window_group(rescaled_system(V, Z), x))")
				types := b.Term("λm:num. COND(m < T₁.masks, T₁.mask_type(m), T₁.window_type(m - T₁.masks))")
				values := b.Have(
					"a test whose legs and readings the read body of a window "+
						"test with its variables supplies has values below the other's",
					"ultra_below(rescaled_system(V, Z).filter, "+
						"    window_test_values(V, Z, T₁), "+
						"    window_test_values(V, Z, T₂))",
					By(
						limitSystem,
						hostField,
						toppedTest,
						sameVariables,
						raisedBody,
						supplied[0],
						raisedReadings,
						supplied[1],
						At(
							window_product_formula.WindowTestSuppliedBelow,
							H, Q, t, V, Z, host, Θ, T1, T2, X, groups, E, types)))
				b.Show(
					"both are window tests, and the values of the raised test lie below those of the topped test",
					By(raisedTest, toppedTest, values))
			}))
	}),
})}

// ZeroScaleBandRecovery — at every large calibration integer the raised test
// costs no more than the topped test, for a cost at scale zero: the raised
// test is the band test at the raises r and w − r with the tops zero, the
// topped test the band test at the raises 0 and w with the tops z on its
// bands. Q is a prime number, so a prime W of the host lies above it
// (PrimesAboveNonempty), and at W the cost at scale zero has a rescaled limit
// system of scale zero that induces W, along whose filter the values of every
// window test tend to its cost. In that system the two tests are window tests
// and the values of the raised test lie below those of the topped test
// (ZeroScaleValuesBelow), and the limits of two functions that compare along
// an ultrafilter compare the same way (UltraLimitsBelow).
var ZeroScaleBandRecovery = zeroScaleBandRecoveryThm{family.Add(registry.ProofEntry{
	Name: "ZeroScaleBandRecovery",
	Key:  "prop_67741099e9a99b55",
	Reading: "At scale zero, windows of one colour that cover the circle of a completely split prime " +
		"recover the taps they stand on. Take the test with windows of the colour σ on J bands at the " +
		"dilation c > 0, the residues raised by c and the differences by w, and a prime Q that splits " +
		"completely in the host field, such that two values of coordinates of near outputs that are " +
		"congruent modulo a prime above Q are equal, and such that the logarithms of the bands cover the " +
		"line modulo log Q. If every top z(i) is at least r, with 0 ≤ r ≤ w, then the test with the two " +
		"rows of every pair raised by r, the differences kept at their depths and the windows at their " +
		"new floors costs at most the test with the tops z. The separation is asked of the values of all " +
		"the pairs and all the coordinates together and at every prime above Q, so it does not depend on " +
		"σ; the primes of SameColourBands are chosen outside a given finite set, which is how they avoid " +
		"the primes that do not separate these values. The far outputs are recovered as the near outputs " +
		"less the differences, which is why r ≤ w is asked and why the position g is at least 1. With r " +
		"= 0 the claim is that lowering windows to their floors does not raise the cost.",
	Build: family.Theorem(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
		},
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
			"    r ≤ w ⇒ " +
			"    C(difference_band_test(𝒲.host, " +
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
			"            λk:num. &0)) ≤ " +
			"    C(difference_band_test(𝒲.host, " +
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
			"            &0, " +
			"            w, " +
			"            J, " +
			"            λk:num. σ, " +
			"            I, " +
			"            z))",
	}, func(arg *Argument, 𝒲 *Expr[DoubleWindow], F *Expr[Set[Nat]], galois Fact) {
		bound, below := arg.Unpack(GroupPremises(galois, At(ZeroScaleValuesBelow, 𝒲, F)), "N")
		arg.Take(bound)
		arg.Show(
			"past the bound the raised test costs no more than the topped test",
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
				assumed := b.Assume()
				given := b.Conjuncts(
					assumed,
					"G is past the bound",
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
					"r is at most w")
				zeroCost, split := given[1], given[5]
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
				prime := b.Have(
					"Q is a prime",
					"nat_prime(Q)",
					By(split, number_field_places.NfSplitDef, number_field_places.NfUnramifiedDef))
				W, above := b.Obtain(
					"some prime of the host lies above Q",
					"∃W:set(complex). W ∈ nf_above(𝒲.host, Q)",
					BySets(galois, prime, number_field_places.PrimesAboveNonempty, number_field_places.NfGaloisDef))
				cost := b.Conjuncts(
					b.Unfolded(zeroCost, window_product_formula.WindowZeroCostDef),
					"H compares adelically",
					"and is homogeneous",
					"the host is a number field",
					"at every prime above a prime number a rescaled system of scale zero gives every test its cost",
					"the cost scales with the test",
					"and is read by sensors")
				t, Z, at := b.Unpack2(GroupPremises(prime, above, cost[3].At(Q, W)), "t", "Z")
				system := b.Conjuncts(
					at,
					"the system is a rescaled limit system at Q",
					"of scale zero",
					"which induces W",
					"and the values of each window test tend to its cost")
				limitSystem, scale, induces, costs := system[0], system[1], system[2], system[3]
				compared := b.Conjuncts(
					b.Simplified(
						GroupPremises(
							assumed,
							above,
							limitSystem,
							scale,
							induces,
							below.At(
								H, Θ, V, C, G, p, d, a1, a2, δ, μ, R, T, Λ, Y, g, B, P, L, a, J, σ, I, z, Q, c, r, w, W, t, Z)),
						Rev(raised),
						Rev(topped)),
					"in that system the raised test is a window test",
					"and so is the topped test",
					"and the values of the raised test lie below those of the topped test")
				raisedTest, toppedTest, values := compared[0], compared[1], compared[2]
				ultra := b.Have(
					"the filter of the system is an ultrafilter",
					"ultra_on(rescaled_system(V, Z).filter)",
					By(limitSystem, tensor_window.RescaledSystemOn, tensor_window.WindowSystemOnDef))
				raisedCost := b.Have(
					"the values of the raised test tend to its cost",
					"ultra_equal(rescaled_system(V, Z).filter, window_test_values(V, Z, T₁), λx:prod(num, num). C(T₁))",
					By(costs.At(T1), raisedTest))
				toppedCost := b.Have(
					"and those of the topped test to its cost",
					"ultra_equal(rescaled_system(V, Z).filter, window_test_values(V, Z, T₂), λx:prod(num, num). C(T₂))",
					By(costs.At(T2), toppedTest))
				b.Show(
					"the limits of two functions that compare along an ultrafilter compare the same way",
					By(
						ultra,
						raisedCost,
						toppedCost,
						values,
						At(
							probe_limit.UltraLimitsBelow,
							b.TermAs[Set[Set[Prod[Nat, Nat]]]]("rescaled_system(V, Z).filter"),
							b.TermAs[Fun[Prod[Nat, Nat], Real]]("window_test_values(V, Z, T₁)"),
							b.TermAs[Fun[Prod[Nat, Nat], Real]]("window_test_values(V, Z, T₂)"),
							b.TermAs[Real]("C(T₁)"),
							b.TermAs[Real]("C(T₂)"))))
			}))
	}),
})}
