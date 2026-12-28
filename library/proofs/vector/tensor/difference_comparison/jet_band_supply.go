// jet_band_supply.go — the supply of the auxiliary windows of a difference
// test by the two jets of the markers at a place: beyond some dilation, the
// test with its windows lowered to their floors has, in every system of the
// population of a prime above an unramified prime, at least the value of the
// test with the windows at tops at most the heights the jets supply.

package difference_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// JetBandSupply — at a place the jets of the markers pay for the auxiliary
// windows: at every large calibration integer and beyond some dilation, in
// every system of the population of a prime above an unramified prime, the
// test with its auxiliary windows at tops at most the heights the jets supply
// has at most the value of the test with those windows at their floors. The
// first test is the second with the tops of its auxiliary windows moved, the
// read body of the second supplies each auxiliary window of the first
// (JetBandWindowsSupplied), so the values of the first are below those of the
// second along the system (WindowTestLaterSuppliedBelow), and the comparison
// system makes each value the limit of the values along it.
var JetBandSupply = jetBandSupplyThm{family.Add(registry.ProofEntry{
	Name: "JetBandSupply",
	Key:  "prop_a7ba3d2c624c5d47",
	Reading: "At a place the two jets of the markers pay for the auxiliary windows. Take a " +
		"two-letter array paired at the position g ≥ 1, its test with windows of one colour σ on J " +
		"bands, dilated by ρ with the residues raised by ρ and the differences by one, and a prime W " +
		"of the host field above a prime q unramified in it, φ being the Frobenius element of W. Let " +
		"each top z(i) lie between 0 and 1 and be at most the height the jets supply through W: with " +
		"κ the scale of the stage, κ · log q over the upper end of the band when φ⁻¹σ is a label of " +
		"the leaf 0 and the band divided by q lies inside the near band at the scale κ, the number of " +
		"far leaves times that when φ⁻¹σ is a label of the far leaves and the band divided by q lies " +
		"inside the far band, and zero otherwise. Then at every large calibration integer and beyond " +
		"some dilation ρ₀, which depends on the array, the bands and the prime and not on the system, " +
		"the test has in every system of the population of W at most the value it has with the " +
		"windows lowered to their floors. A band that W does not meet has z(i) = 0 and says nothing. " +
		"The bound z(i) ≤ 1 is what the raise of the differences by one pays for: the far jet stands " +
		"on the far output of a pair and passes to its near output through the tap of their difference.",
	Build: family.Theorem(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{
			"double_window_on(𝒲)",
		},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀Ψ:(set(complex) → ((num → window_system(num)) → real) → real). " +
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
			"∀q:num. " +
			"∀W:set(complex). " +
			"∀φ:permutation(complex). " +
			"    G₀ ≤ G ∧ " +
			"    window_comparison(H, 𝒲.host, Θ, V, C, difference_scale(Y, g), Ω, Ψ) ∧ " +
			"    difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ " +
			"    1 ≤ g ∧ " +
			"    σ ∈ nf_group(𝒲.host).carrier ∧ " +
			"    nf_unramified(𝒲.host, q) ∧ " +
			"    W ∈ nf_above(𝒲.host, q) ∧ " +
			"    φ ∈ nf_group(𝒲.host).carrier ∧ " +
			"    (∀x:complex. " +
			"        x ∈ nf_integers(𝒲.host).carrier ⇒ " +
			"        permutation_map(φ, x) - monoid_pow(complex_mul, complex_of_real(&1), x, q) ∈ W) ∧ " +
			"    (∀i:num. " +
			"        i < J ⇒ " +
			"        &0 < fst(I(i)) ∧ " +
			"        fst(I(i)) < snd(I(i)) ∧ " +
			"        &0 ≤ z(i) ∧ " +
			"        z(i) ≤ &1 ∧ " +
			"        z(i) ≤ " +
			"        «height»(difference_scale(Y, g), " +
			"            q, " +
			"            permutation_inverse(φ) * σ, " +
			"            fst(I(i)), " +
			"            snd(I(i)))) ⇒ " +
			"    ∃ρ₀:real. ∀ρ:real. ∀Z:(num → window_system(num)). " +
			"        ρ₀ ≤ ρ ∧ Z ∈ Ω(W) ⇒ " +
			"        window_test_value(V, " +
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
			"                ρ, " +
			"                λn:num. ρ, " +
			"                &0, " +
			"                &1, " +
			"                J, " +
			"                λi:num. σ, " +
			"                I, " +
			"                z)) ≤ " +
			"        window_test_value(V, " +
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
			"                ρ, " +
			"                λn:num. ρ, " +
			"                &0, " +
			"                &1, " +
			"                J, " +
			"                λi:num. σ, " +
			"                I, " +
			"                λi:num. &0))",
		Abbrev: Abbrev{
			{Name: "height", Text: "λκ:real. λν:num. λγ:permutation(complex). λl:real. λu:real. " +
				"    COND(γ ∈ window_leaf_labels(𝒲, 0) ∧ u < κ * exp(𝒲.width) * &ν ∧ κ * &ν < l, " +
				"        κ * log(&ν) / u, " +
				"        &0) + " +
				"    COND(γ ∈ window_leaf_labels(𝒲, 1) ∧ " +
				"        u < κ * exp(𝒲.offset + 𝒲.width) * &ν ∧ " +
				"        κ * exp(𝒲.offset) * &ν < l, " +
				"        &window_far_leaves(𝒲.offset) * (κ * log(&ν) / u), " +
				"        &0)"},
			{Name: "base", Text: "difference_test(𝒲.host, " +
				"    Θ, " +
				"    𝒲.offset, " +
				"    G, " +
				"    δ, " +
				"    μ, " +
				"    F, " +
				"    P, " +
				"    g, " +
				"    L, " +
				"    a, " +
				"    ρ, " +
				"    λs:num. ρ, " +
				"    &0, " +
				"    &1)"},
			{Name: "tops", Text: "difference_band_test(𝒲.host, " +
				"    Θ, " +
				"    𝒲.offset, " +
				"    G, " +
				"    δ, " +
				"    μ, " +
				"    F, " +
				"    P, " +
				"    g, " +
				"    L, " +
				"    a, " +
				"    ρ, " +
				"    λs:num. ρ, " +
				"    &0, " +
				"    &1, " +
				"    J, " +
				"    λs:num. σ, " +
				"    I, " +
				"    z)"},
			{Name: "floors", Text: "difference_band_test(𝒲.host, " +
				"    Θ, " +
				"    𝒲.offset, " +
				"    G, " +
				"    δ, " +
				"    μ, " +
				"    F, " +
				"    P, " +
				"    g, " +
				"    L, " +
				"    a, " +
				"    ρ, " +
				"    λs:num. ρ, " +
				"    &0, " +
				"    &1, " +
				"    J, " +
				"    λs:num. σ, " +
				"    I, " +
				"    λs:num. &0)"},
		},
	}, func(
		arg *Argument,
		𝒲 *Expr[DoubleWindow],
		F *Expr[Set[Nat]],
		double Fact,
	) {
		host := arg.TermAs[FieldOps[Complex]]("𝒲.host")
		offset := arg.TermAs[Real]("𝒲.offset")
		window := arg.Conjuncts(
			arg.Unfolded(double, double_window.DoubleWindowOnDef),
			"the base and the host are a tower of Galois fields",
			"the Frobenius class is an element of the group of the base",
			"the width is positive",
			"the width is at most 1/10",
			"the offset exceeds the width")
		hostGalois := arg.Conjuncts(
			arg.Unfolded(window[0], number_field_places.NfGaloisTowerDef),
			"the base is Galois",
			"the host is Galois",
			"the base lies in the host")[1]
		_, bandsOn := arg.Unpack(GroupPremises(hostGalois, DifferenceBandTestOn.At(𝒲, F)), "G₁")
		_, windowsSupplied := arg.Unpack(GroupPremises(double, At(JetBandWindowsSupplied, 𝒲, F)), "G₂")
		arg.Take(arg.TermAs[Nat]("G₁ + G₂"))
		H := arg.Fix("H")
		Θ := arg.FixAs[Set[Real]]("Θ")
		V := arg.FixAs[Set[Set[Nat]]]("V")
		arg.FixAs[Fun[WindowTest, Real]]("C")
		arg.FixAs[Fun[Set[Complex], Set[Fun[Nat, WindowSystem[Nat]]]]]("Ω")
		arg.FixAs[Fun[Set[Complex], Fun[Fun[Fun[Nat, WindowSystem[Nat]], Real], Real]]]("Ψ")
		G := arg.FixAs[Nat]("G")
		p := arg.FixAs[Nat]("p")
		d := arg.FixAs[Nat]("d")
		a1 := arg.FixAs[Nat]("a₁")
		a2 := arg.FixAs[Nat]("a₂")
		δ := arg.FixAs[Complex]("δ")
		μ := arg.FixAs[Fun3[Nat, Nat, Nat, Complex]]("μ")
		R := arg.FixAs[Fun[Nat, Nat]]("R")
		T := arg.FixAs[FillerTable]("T")
		Λ := arg.FixAs[Real]("Λ")
		Y := arg.FixAs[BandPositions]("Y")
		g := arg.FixAs[Nat]("g")
		B := arg.FixAs[Fun[Nat, TreePacket]]("B")
		P := arg.FixAs[Fun[Nat, TreePacket]]("P")
		L := arg.FixAs[Nat]("L")
		a := arg.FixAs[Nat]("a")
		J := arg.FixAs[Nat]("J")
		σ := arg.FixAs[Permutation[Complex]]("σ")
		I := arg.FixAs[Fun[Nat, Prod[Real, Real]]]("I")
		z := arg.FixAs[Fun[Nat, Real]]("z")
		q := arg.FixAs[Nat]("q")
		W := arg.FixAs[Set[Complex]]("W")
		φ := arg.FixAs[Permutation[Complex]]("φ")
		parts := arg.Conjuncts(
			arg.Assume(),
			"G is past both thresholds",
			"the comparison system of the stage",
			"the array",
			"the array is paired at a position g ≥ 1",
			"the colour σ is an automorphism of the host",
			"q is unramified in the host",
			"W lies above q",
			"φ is an automorphism of the host",
			"φ raises every integer of the host to its q-th power modulo W",
			"the bands are positive and in order, with tops between zero, one and the heights the jets supply")
		past, comparison, array, position, colour, unramified, above, frobenius, congruence, bands :=
			parts[0], parts[1], parts[2], parts[3], parts[4], parts[5], parts[6], parts[7], parts[8], parts[9]
		pastBands := arg.Have(
			"G is past the threshold of the band tests",
			"G₁ ≤ G",
			ByArith(past))
		pastWindows := arg.Have(
			"and past that of the supply of their windows",
			"G₂ ≤ G",
			ByArith(past))
		_, later := arg.Unpack(
			GroupPremises(
				pastWindows, array, position, colour, unramified, frobenius, congruence, bands,
				windowsSupplied.At(
					H, Θ, V, G, p, d, a1, a2, δ, μ, R, T, Λ, Y, g, B, P, L, a, J, σ, I, z, q, W, φ)),
			"ρ₀")
		arg.Take(arg.TermAs[Real]("ρ₀"))
		ρ := arg.FixAs[Real]("ρ")
		Z := arg.FixAs[Fun[Nat, WindowSystem[Nat]]]("Z")
		member := arg.Conjuncts(
			arg.Assume(),
			"ρ is past ρ₀",
			"Z is a system of the population of W")
		pastDilation, inPopulation := member[0], member[1]
		prime := arg.Have(
			"q is prime",
			"nat_prime(q)",
			By(unramified, number_field_places.NfUnramifiedDef))
		hostOn := arg.Have(
			"the host is a number field",
			"nf_host(𝒲.host)",
			By(hostGalois, number_field_places.NfGaloisDef))
		colourBands := arg.Have(
			"the windows lie on bands at the colour σ",
			"∀m:num. m < J ⇒ σ ∈ nf_group(𝒲.host).carrier ∧ &0 < fst(I(m)) ∧ fst(I(m)) < snd(I(m))",
			By(bands, colour))
		// The raises of the two tests: the residues by ρ at every prefix prime, the pairs by zero and the
		// differences by one; every band carries the colour σ.
		residueRaise := arg.TermAs[Fun[Nat, Real]]("λs:num. ρ")
		pairRaise := arg.TermAs[Real]("&0")
		differenceRaise := arg.TermAs[Real]("&1")
		colours := arg.TermAs[Fun[Nat, Permutation[Complex]]]("λs:num. σ")
		zeroTops := arg.TermAs[Fun[Nat, Real]]("λs:num. &0")
		// DifferenceBandTestOn speaks of the table of the taps at given depths as well, which is not read
		// here: any depths serve.
		anyDepths := arg.TermAs[Fun[Nat, Real]]("λs:num. &0")
		rate := arg.TermAs[Fun[Nat, Real]]("λb:num. difference_scale(Y, g) / &b")
		atTops := arg.TermAs[WindowTest]("«tops»")
		atFloors := arg.TermAs[WindowTest]("«floors»")
		arrayParams := []TermLike{Θ, G, p, d, a1, a2, δ, μ, R, T, Λ, Y, g, B, P}
		testParams := []TermLike{
			host,
			Θ,
			offset,
			G,
			δ,
			μ,
			F,
			P,
			g,
			L,
			a,
			ρ,
			residueRaise,
			pairRaise,
			differenceRaise,
		}
		tests := arg.Have(
			"both tests are marker tests on the host, and so tests on it",
			"window_test_on(𝒲.host, Θ, «tops») ∧ window_test_on(𝒲.host, Θ, «floors»)",
			By(
				pastBands,
				array,
				colourBands,
				bandsOn.At(arrayParams...).At(
					L, a, ρ, anyDepths, residueRaise, pairRaise, differenceRaise, J, colours, I, z),
				bandsOn.At(arrayParams...).At(
					L, a, ρ, anyDepths, residueRaise, pairRaise, differenceRaise, J, colours, I, zeroTops),
				window_product_formula.WindowMarkerTestOnDef))
		atPrime := arg.Conjuncts(
			arg.Unfolded(comparison, window_product_formula.WindowComparisonDef),
			"at every prime of the host",
			"the product formula")[0].At(q, W)
		system := arg.Conjuncts(
			arg.Have(
				"Z is a rescaled limit system at q, at the scale of the stage, inducing W",
				"rescaled_limit_system(H, q, λb:num. difference_scale(Y, g) / &b, V, Z) ∧ "+
					"window_system_induces(𝒲.host, W, rescaled_system(V, Z))",
				By(atPrime, prime, above, inPopulation)),
			"Z is a rescaled limit system at q",
			"and induces W")
		limitSystem, induces := system[0], system[1]
		values := arg.Have(
			"the values of both tests are the limits of their values along the system",
			"ultra_equal(rescaled_system(V, Z).filter, "+
				"    window_test_values(V, Z, «tops»), "+
				"    λw:prod(num, num). window_test_value(V, Z, «tops»)) ∧ "+
				"ultra_equal(rescaled_system(V, Z).filter, "+
				"    window_test_values(V, Z, «floors»), "+
				"    λw:prod(num, num). window_test_value(V, Z, «floors»))",
			By(atPrime, prime, above, inPopulation, tests))
		moved := arg.Have(
			"the test at the tops z is the test at the floors with its tops moved",
			"«tops» = window_test_move(«floors», «floors».site, «floors».mask_top, «tops».top)",
			Simp(Fwd(DifferenceBandTestDef), Fwd(window_product_formula.WindowTestMoveDef)),
			Basic())
		below := arg.Have(
			"the values of the test at the tops z are below those of the test at the floors",
			"ultra_below(rescaled_system(V, Z).filter, "+
				"    window_test_values(V, Z, «tops»), "+
				"    window_test_values(V, Z, «floors»))",
			By(
				limitSystem,
				hostOn,
				tests,
				moved,
				At(DifferenceBandTestRaisesPile, testParams...).At(
					pairRaise, differenceRaise, J, colours, I, z, zeroTops),
				pastDilation,
				induces,
				later.At(ρ, Z),
				At(
					window_product_formula.WindowTestLaterSuppliedBelow,
					H,
					q,
					rate,
					V,
					Z,
					host,
					Θ,
					atTops,
					atFloors,
					arg.TermAs[Fun2[Nat, Fun[Nat, Real], Real]]("«tops».top"),
					arg.TermAs[Nat]("«base».windows"))))
		ultra := arg.Have(
			"the filter of the system is an ultrafilter",
			"ultra_on(rescaled_system(V, Z).filter)",
			By(
				limitSystem,
				tensor_window.RescaledSystemOn,
				tensor_window.WindowSystemLimit,
				probe_limit.ProbeLimitSystemDef))
		arg.Show(
			"so the value of the test at the tops z is at most its value at the floors",
			By(ultra, values, below, probe_limit.UltraLimitsBelow))
	}),
})}
