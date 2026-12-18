// cards.go — the cards of the chapter: the existence of a calibrated system,
// the replacement of a row tap by short rows and its cost at the extra
// places, the substitution inequality, the baseline difference, the
// archimedean account of the markers, the comparisons at part of the depth,
// the old markers at large primes and the mixed exchange at the small places.

package scalar_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/galois_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/short_row"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/nat_num/prime_distribution"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/arithmetic_jet"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/marked_system"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/momentum_profile"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/two_slot_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_supply"
	"github.com/euc-ai/xugo/library/registry"
)

var ScalarRowTestOn = scalarRowTestOnThm{family.Add(registry.ProofEntry{
	Name: "ScalarRowTestOn",
	Key:  "prop_9a5c4e554cbd56cd",
	Reading: "At every large calibration integer the test with short rows of a system of " +
		"packets is an admissible test over the coefficient field, for any labels of its group, " +
		"any bands of a positive ratio and any rows that the denominator clears; and at a prime " +
		"of the coefficient field at which no row has a pole every input of the test is integral, " +
		"so that the primes of the poles are the only extra places of the product formula.",
	Deps: []registry.EntryLike{
		marked_system.PacketSystemTestOn,
		marked_system.PacketShadowExists,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window.",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"&0 < 𝒲.width",
		},
		Conclusion: "∃G₀:num. " +
			"∀G:num. " +
			"∀Θ:set(real). " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀Y:packet_system. " +
			"∀L r N n D:num. " +
			"∀U t ϑ:real. " +
			"∀e:(num → permutation(complex)). " +
			"∀χ:(num → num → complex). " +
			"    G₀ ≤ G ∧ " +
			"    batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"    packet_system_on(𝒲, G, Y) ∧ " +
			"    (∀i:num. i < r ⇒ e(i) ∈ nf_group(𝒲.host).carrier) ∧ " +
			"    &0 < ϑ ∧ " +
			"    0 < D ∧ " +
			"    (∀i s:num. i < r ∧ s < N ⇒ complex_of_real(&D) * χ(i, s) ∈ nf_integers(𝒲.host).carrier) ⇒ " +
			"    window_test_on(𝒲.host, " +
			"        Θ, " +
			"        scalar_row_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, L, U, t, r, e, N, n, ϑ, χ, D)) ∧ " +
			"    (∀W:set(complex). ∀j:num. ∀y:(num → num). " +
			"        nf_prime(𝒲.host, W) ∧ " +
			"        W ∉ scalar_row_poles(𝒲.host, r, N, χ) ∧ " +
			"        j < " +
			"        window_test_windows(scalar_row_test(𝒲.host, " +
			"                Θ, " +
			"                𝒲.offset, " +
			"                G, " +
			"                δ, " +
			"                μ, " +
			"                F, " +
			"                Y, " +
			"                L, " +
			"                U, " +
			"                t, " +
			"                r, " +
			"                e, " +
			"                N, " +
			"                n, " +
			"                ϑ, " +
			"                χ, " +
			"                D)) ∧ " +
			"        y ∈ " +
			"        cone_assignments(window_test_body(𝒲.host, " +
			"                scalar_row_test(𝒲.host, " +
			"                    Θ, " +
			"                    𝒲.offset, " +
			"                    G, " +
			"                    δ, " +
			"                    μ, " +
			"                    F, " +
			"                    Y, " +
			"                    L, " +
			"                    U, " +
			"                    t, " +
			"                    r, " +
			"                    e, " +
			"                    N, " +
			"                    n, " +
			"                    ϑ, " +
			"                    χ, " +
			"                    D))) ⇒ " +
			"        window_test_input( " +
			"            scalar_row_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, L, U, t, r, e, N, n, ϑ, χ, D), " +
			"            j, " +
			"            y) ∈ " +
			"        tensor_valuation_ring(𝒲.host, W).carrier)",
	},
		"The body, the masks and the first windows are those of the pure test at the increment "+
			"zero, which is admissible and integral. A new window names the leg of the basal tap of a "+
			"primed output y, on the vertical; the letter tapped there is a function of the outputs "+
			"of the packets y, which depend on variables of the sector of the root alone, and it "+
			"stands for one vector of integers, the encoding being injective. So the numerators are "+
			"the cleared row times images of integers under an automorphism, the denominator is a "+
			"nonzero integer, the band has positive ends, the top is constant and the sector of the "+
			"root has its ends in the set of slopes. The input of a new window is its row times an "+
			"integer, which lies in the valuation ring of a prime where the row has no pole."),
})}

var ShortRowWindowSupply = shortRowWindowSupplyThm{family.Add(registry.ProofEntry{
	Name: "ShortRowWindowSupply",
	Key:  "prop_451c5415ebc05d7a",
	Reading: "At a place above a prime beyond the truncation, in a system of the " +
		"population at the scale of a system of packets, dilate the pure test and the test " +
		"with short rows by a factor z at most one for which the number of far leaves " +
		"times log p is at most z·p. Then the dilated test with short rows has at most the " +
		"value of the dilated pure test: the pure test supplies every window on a short " +
		"row, the pole of the row at the place being paid by the jets of the markers.",
	Deps: []registry.EntryLike{
		marked_system.MarkedLeavesSupply,
		marked_system.PacketSystemTestOn,
		marked_system.CalibrationScalesOrdered,
		arithmetic_jet.ArithmeticJetFrobenius,
		arithmetic_jet.ArithmeticJetScalars,
		arithmetic_jet.ArithmeticJetFloor,
		arithmetic_jet.ArithmeticJetFirstLayer,
		two_slot_probe.ArithmeticJetModulus,
		short_row.ShortRowPoleValue,
		short_row.ShortRowPoleBounds,
		momentum_profile.WindowScalarPull,
		momentum_profile.WindowFloorRule,
		window_product_formula.WindowTestScaleOn,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀k:num. ∀U t:real.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"∀p:num. nat_prime(p) ∧ k < p ⇒ nf_unramified(𝒲.host, p)",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"𝒲.width < 𝒲.offset",
			"&0 ≤ t",
			"t + &1 < U",
		},
		Conclusion: "∃G₀:num. " +
			"∀G:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀Ψ:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀Y:packet_system. " +
			"∀L p:num. " +
			"∀W:set(complex). " +
			"∀Z:(num → window_system(num)). " +
			"∀z:real. " +
			"∀r N n D:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀ϑ η:real. " +
			"∀χ:(num → num → complex). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    window_comparison(H, 𝒲.host, Θ, V, C, Y.scale, Ω, Ψ) ∧ " +
			"    batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"    packet_system_on(𝒲, G, Y) ∧ " +
			"    1 ≤ L ∧ " +
			"    L ≤ calibration_prefix_levels(G) ∧ " +
			"    nat_prime(p) ∧ " +
			"    k < p ∧ " +
			"    W ∈ nf_above(𝒲.host, p) ∧ " +
			"    Z ∈ Ω(W) ∧ " +
			"    &0 < z ∧ " +
			"    z ≤ &1 ∧ " +
			"    &window_far_leaves(𝒲.offset) * log(&p) ≤ z * &p ∧ " +
			"    injective_on({i:num | i < r}, e) ∧ " +
			"    image(e, {i:num | i < r}) = nf_group(𝒲.host).carrier ∧ " +
			"    &0 < ϑ ∧ " +
			"    ϑ < log(&2) ∧ " +
			"    0 < D ∧ " +
			"    (∀i s:num. " +
			"        i < r ∧ s < N ⇒ " +
			"        short_row(𝒲, e(i), η, ϑ, n + s, χ(i, s)) ∧ " +
			"        complex_of_real(&D) * χ(i, s) ∈ nf_integers(𝒲.host).carrier) ⇒ " +
			"    window_test_value(V, " +
			"        Z, " +
			"        window_test_scale(z, " +
			"            scalar_row_test(𝒲.host, " +
			"                Θ, " +
			"                𝒲.offset, " +
			"                G, " +
			"                δ, " +
			"                μ, " +
			"                F, " +
			"                Y, " +
			"                L, " +
			"                U, " +
			"                t, " +
			"                r, " +
			"                e, " +
			"                N, " +
			"                n, " +
			"                ϑ, " +
			"                χ, " +
			"                D))) ≤ " +
			"    window_test_value(V, " +
			"        Z, " +
			"        window_test_scale(z, scalar_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, 0, L, U, t)))",
	},
		"A window on a multiple of an input is supplied by the window on the input with the top "+
			"shifted by the valuation of the multiplier over the frequency, so a band on which the "+
			"row is integral at the place is supplied by the tap of the coordinate. On a band where "+
			"the row has a pole of order q, the markers at z times the marker top supply the jet of "+
			"order q at the label of the Frobenius of the place before the label of the row, on the "+
			"band divided by p, through z times the depth of the difference forms; subtracting the "+
			"tapped difference moves it to the coordinate, and the tap of the coordinate raises its "+
			"floor to the dilated top, all in one frame whose length exceeds the number of far "+
			"leaves by the bound on the energies in units of log p. One Frobenius step turns the "+
			"height q·log p over the frequency, which is at most z, into the window of order one at "+
			"p times the frequency, with exactly the energy the coefficient p to the −q asks."),
})}

var ShortRowZeroScaleError = shortRowZeroScaleErrorThm{family.Add(registry.ProofEntry{
	Name: "ShortRowZeroScaleError",
	Key:  "prop_8bcde06d481f4d03",
	Reading: "In a system of packets at a large calibration integer there are a constant and a " +
		"threshold such that, for every completely split prime P beyond the threshold and every " +
		"list of nonzero rows on consecutive bands that begin at or above P and cover the circle of " +
		"logarithmic frequency modulo log P at every label, the pure test costs at least as much as " +
		"the test with these rows in place of its last row tap, and at most the constant over P more.",
	Deps: []registry.EntryLike{
		marked_system.PacketSystemTestOn,
		arithmetic_jet.ArithmeticJetTileCost,
		window_supply.ResidueSaturation,
		momentum_profile.WindowScalarPull,
		window_product_formula.WindowTestDomination,
		term_circuit.ProbeListDecoupling,
		probe_lattice.ProbeAttachExtension,
		cone_value.ConeTapBound,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀U t:real.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"𝒲.width < 𝒲.offset",
			"&0 ≤ t",
			"t ≤ U",
		},
		Conclusion: "∃G₀:num. " +
			"∀G:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀Ψ:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀Y:packet_system. " +
			"∀L:num. " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    window_comparison(H, 𝒲.host, Θ, V, C, Y.scale, Ω, Ψ) ∧ " +
			"    batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"    packet_system_on(𝒲, G, Y) ∧ " +
			"    1 ≤ L ∧ " +
			"    L ≤ calibration_prefix_levels(G) ⇒ " +
			"    ∃A:real. " +
			"    ∃P₀:num. " +
			"    ∀P r N n D:num. " +
			"    ∀e:(num → permutation(complex)). " +
			"    ∀ϑ:real. " +
			"    ∀χ:(num → num → complex). " +
			"        P₀ ≤ P ∧ " +
			"        nat_prime(P) ∧ " +
			"        nf_split(𝒲.host, P) ∧ " +
			"        injective_on({i:num | i < r}, e) ∧ " +
			"        image(e, {i:num | i < r}) = nf_group(𝒲.host).carrier ∧ " +
			"        &0 < ϑ ∧ " +
			"        ϑ < log(&2) ∧ " +
			"        &P ≤ exp(&n * ϑ) ∧ " +
			"        0 < D ∧ " +
			"        (∀i s:num. " +
			"            i < r ∧ s < N ⇒ " +
			"            χ(i, s) ∈ 𝒲.host.carrier ∧ " +
			"            χ(i, s) ≠ complex_of_real(&0) ∧ " +
			"            complex_of_real(&D) * χ(i, s) ∈ nf_integers(𝒲.host).carrier) ∧ " +
			"        (∀w:real. ∃s:num. ∃m:int. " +
			"            s < N ∧ " +
			"            &(n + s) * ϑ ≤ w + real_of_int(m) * log(&P) ∧ " +
			"            w + real_of_int(m) * log(&P) ≤ &(n + s + 1) * ϑ) ⇒ " +
			"        &0 ≤ " +
			"        C(scalar_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, 0, L, U, t)) - " +
			"        C(scalar_row_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, L, U, t, r, e, N, n, ϑ, χ, D)) ∧ " +
			"        C(scalar_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, 0, L, U, t)) - " +
			"        C(scalar_row_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, L, U, t, r, e, N, n, ϑ, χ, D)) ≤ " +
			"        A / &P",
	},
		"At scale zero a window on a nonzero multiple of a coordinate is the window on the "+
			"coordinate, so the pure test supplies the other and the difference is the cost of "+
			"restoring the row taps, one coordinate at a time. Add to a coordinate an independent "+
			"input whose alphabet is the tile of the integers with coordinates below P in a fixed "+
			"basis. Above a place over P the residues of the tile at the conjugate places are "+
			"independent digits, and the bands, cut and lifted to one period at each label, read each "+
			"digit once: the windows on the tile cost the degree times log P times the top, in a "+
			"system of positive scale and by domination at scale zero. A tap of the sum pays for these "+
			"windows and, by decoupling, for what is still missing of the coordinate, and costs at "+
			"most the degree times log(P + 2R) times the top, R bounding the coordinates of the output."),
})}

var ShortRowPlaceLoss = shortRowPlaceLossThm{family.Add(registry.ProofEntry{
	Name: "ShortRowPlaceLoss",
	Key:  "prop_c8cdd59c4552fc98",
	Reading: "At a prime of the coefficient field above a prime p beyond the truncation, with " +
		"z the number of far leaves times log p over p below one, the mean value of the test with " +
		"short rows is at most z times the cost of the pure test plus 1 − z times its own cost: " +
		"its loss at the prime is at least minus z times the zero-scale error of the replacement.",
	Deps: []registry.EntryLike{
		ShortRowWindowSupply,
		window_product_formula.WindowRecessionDecay,
		window_product_formula.WindowTestDomination,
		window_product_formula.WindowTestScaleOn,
		marked_system.PacketSystemTestOn,
		ScalarRowTestOn,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀k:num. ∀U t:real.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"∀p:num. nat_prime(p) ∧ k < p ⇒ nf_unramified(𝒲.host, p)",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"𝒲.width < 𝒲.offset",
			"&0 ≤ t",
			"t + &1 < U",
		},
		Conclusion: "∃G₀:num. " +
			"∀G:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀Ψ:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀Y:packet_system. " +
			"∀L p:num. " +
			"∀W:set(complex). " +
			"∀r N n D:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀ϑ η:real. " +
			"∀χ:(num → num → complex). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    window_comparison(H, 𝒲.host, Θ, V, C, Y.scale, Ω, Ψ) ∧ " +
			"    batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"    packet_system_on(𝒲, G, Y) ∧ " +
			"    1 ≤ L ∧ " +
			"    L ≤ calibration_prefix_levels(G) ∧ " +
			"    nat_prime(p) ∧ " +
			"    k < p ∧ " +
			"    W ∈ nf_above(𝒲.host, p) ∧ " +
			"    &window_far_leaves(𝒲.offset) * log(&p) < &p ∧ " +
			"    injective_on({i:num | i < r}, e) ∧ " +
			"    image(e, {i:num | i < r}) = nf_group(𝒲.host).carrier ∧ " +
			"    &0 < ϑ ∧ " +
			"    ϑ < log(&2) ∧ " +
			"    0 < D ∧ " +
			"    (∀i s:num. " +
			"        i < r ∧ s < N ⇒ " +
			"        short_row(𝒲, e(i), η, ϑ, n + s, χ(i, s)) ∧ " +
			"        complex_of_real(&D) * χ(i, s) ∈ nf_integers(𝒲.host).carrier) ⇒ " +
			"    -(&window_far_leaves(𝒲.offset) * " +
			"        log(&p) / " +
			"        &p * " +
			"        (C(scalar_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, 0, L, U, t)) - " +
			"            C(scalar_row_test(𝒲.host, " +
			"                    Θ, " +
			"                    𝒲.offset, " +
			"                    G, " +
			"                    δ, " +
			"                    μ, " +
			"                    F, " +
			"                    Y, " +
			"                    L, " +
			"                    U, " +
			"                    t, " +
			"                    r, " +
			"                    e, " +
			"                    N, " +
			"                    n, " +
			"                    ϑ, " +
			"                    χ, " +
			"                    D)))) ≤ " +
			"    window_test_loss(C, " +
			"        V, " +
			"        Ψ, " +
			"        scalar_row_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, L, U, t, r, e, N, n, ϑ, χ, D), " +
			"        W)",
	},
		"Write the test with short rows as the sum of its dilations by z and by 1 − z. In "+
			"each system of the population recession bounds its value by the value of the first "+
			"plus the cost of the second, which is 1 − z times its cost by homogeneity; the first "+
			"has at most the value of the pure test dilated by z, which supplies it at the place, "+
			"and that value is at most z times the cost of the pure test by domination, the pure "+
			"test being integral. Recession allows the denominators of the rows. Take the mean."),
})}

var ShortRowExtraPlaces = shortRowExtraPlacesThm{family.Add(registry.ProofEntry{
	Name: "ShortRowExtraPlaces",
	Key:  "prop_ceaaf68cff892ae6",
	Reading: "The total cost of the extra places of a replacement by short rows. Once the " +
		"first band lies beyond a bound that depends on the fields, the truncation and the height, " +
		"the losses of the test with short rows at the primes where a row has a pole, with their " +
		"weights, add up to at least minus five times the number of labels, the number of bands, " +
		"the number of far leaves and exp(x + b), times the zero-scale error of the replacement.",
	Deps: []registry.EntryLike{
		ShortRowPlaceLoss,
		ShortRowZeroScaleError,
		short_row.ShortRowPoleBounds,
		prime_distribution.PsiLinearBound,
		number_field_places.PrimeWeightSum,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀k:num. ∀U t:real.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"∀p:num. nat_prime(p) ∧ k < p ⇒ nf_unramified(𝒲.host, p)",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"𝒲.width < 𝒲.offset",
			"&0 ≤ t",
			"t + &1 < U",
		},
		Conclusion: "∃G₀:num. " +
			"∃B:real. " +
			"∀G:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀Ψ:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀Y:packet_system. " +
			"∀L:num. " +
			"∀r N n D:num. " +
			"∀e:(num → permutation(complex)). " +
			"∀ϑ η:real. " +
			"∀χ:(num → num → complex). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    window_comparison(H, 𝒲.host, Θ, V, C, Y.scale, Ω, Ψ) ∧ " +
			"    batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"    packet_system_on(𝒲, G, Y) ∧ " +
			"    1 ≤ L ∧ " +
			"    L ≤ calibration_prefix_levels(G) ∧ " +
			"    B ≤ exp(&n * ϑ) ∧ " +
			"    injective_on({i:num | i < r}, e) ∧ " +
			"    image(e, {i:num | i < r}) = nf_group(𝒲.host).carrier ∧ " +
			"    &0 < ϑ ∧ " +
			"    ϑ < log(&2) ∧ " +
			"    0 < D ∧ " +
			"    (∀i s:num. " +
			"        i < r ∧ s < N ⇒ " +
			"        short_row(𝒲, e(i), η, ϑ, n + s, χ(i, s)) ∧ " +
			"        complex_of_real(&D) * χ(i, s) ∈ nf_integers(𝒲.host).carrier) ⇒ " +
			"    -(&5 * " +
			"        &r * " +
			"        &N * " +
			"        &window_far_leaves(𝒲.offset) * " +
			"        exp(𝒲.offset + 𝒲.width) * " +
			"        (C(scalar_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, 0, L, U, t)) - " +
			"            C(scalar_row_test(𝒲.host, " +
			"                    Θ, " +
			"                    𝒲.offset, " +
			"                    G, " +
			"                    δ, " +
			"                    μ, " +
			"                    F, " +
			"                    Y, " +
			"                    L, " +
			"                    U, " +
			"                    t, " +
			"                    r, " +
			"                    e, " +
			"                    N, " +
			"                    n, " +
			"                    ϑ, " +
			"                    χ, " +
			"                    D)))) ≤ " +
			"    real_sum(scalar_row_poles(𝒲.host, r, N, χ), " +
			"        λW:set(complex). " +
			"            nf_weight(𝒲.host, W) * " +
			"            window_test_loss(C, " +
			"                V, " +
			"                Ψ, " +
			"                scalar_row_test(𝒲.host, " +
			"                    Θ, " +
			"                    𝒲.offset, " +
			"                    G, " +
			"                    δ, " +
			"                    μ, " +
			"                    F, " +
			"                    Y, " +
			"                    L, " +
			"                    U, " +
			"                    t, " +
			"                    r, " +
			"                    e, " +
			"                    N, " +
			"                    n, " +
			"                    ϑ, " +
			"                    χ, " +
			"                    D), " +
			"                W))",
	},
		"A row has a pole only above a prime resonant for its band, a prime between the lower end "+
			"of the band over exp(x + b) and that end, unramified and, the first band being far "+
			"enough, so large that z = M·log p/p is below one. At each such prime the loss is at least "+
			"minus z times the error, which is not negative, and the weights above one rational prime "+
			"add up to one. On one band the sum of z over the resonant primes is at most M·exp(x + b) "+
			"over the lower end times the sum of log p up to that end, which is at most five times the "+
			"end. Add over the bands and the labels, counting a prime as often as it is resonant."),
})}

var ScalarSubstitutionInequality = scalarSubstitutionInequalityThm{family.Add(registry.ProofEntry{
	Name: "ScalarSubstitutionInequality",
	Key:  "prop_a01ff2a6a9145b43",
	Reading: "The substitution inequality without weights. Under the supply of " +
		"completely split primes and of short rows, in every system of packets at a large " +
		"calibration integer, at every prefix level and for every finite set of primes of " +
		"the coefficient field, the loss of the pure test at the set is at most the cost " +
		"of the lowered test less the cost of the pure test plus the fee of the markers.",
	Deps: []registry.EntryLike{
		ShortRowZeroScaleError,
		ShortRowExtraPlaces,
		short_row.ShortRowBandsCoverCircle,
		short_row.ShortRowPoleBounds,
		window_product_formula.WindowRecalibrationCost,
		window_product_formula.WindowTestDomination,
		marked_system.PacketSystemTestOn,
		momentum_profile.WindowScalarPull,
		cone_value.ConeTapBound,
		ScalarRowTestOn,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀k:num. ∀U t:real.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"∀p:num. nat_prime(p) ∧ k < p ⇒ nf_unramified(𝒲.host, p)",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"𝒲.width < 𝒲.offset",
			"∃M:real. ∀X:real. " +
				"    M ≤ X ⇒ " +
				"    X ≤ " +
				"    &2 * " +
				"    &nf_degree(𝒲.host) * " +
				"    log(&2 * X) * " +
				"    &card({p:num | nf_split(𝒲.host, p) ∧ X < &p ∧ &p ≤ &2 * X})",
			"short_row_supply(𝒲)",
			"&2 + &2 * window_depth_drop(𝒲) < t",
			"t + &1 < U",
		},
		Conclusion: "∃G₀:num. " +
			"∀G:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀Ψ:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀Y:packet_system. " +
			"∀L:num. " +
			"∀S:set(set(complex)). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    window_comparison(H, 𝒲.host, Θ, V, C, Y.scale, Ω, Ψ) ∧ " +
			"    batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"    packet_system_on(𝒲, G, Y) ∧ " +
			"    finite(F) ∧ " +
			"    1 ≤ L ∧ " +
			"    L ≤ calibration_prefix_levels(G) ∧ " +
			"    finite(S) ∧ " +
			"    (∀P:set(complex). P ∈ S ⇒ nf_prime(𝒲.host, P)) ⇒ " +
			"    system_loss(C, " +
			"        V, " +
			"        Ψ, " +
			"        𝒲.host, " +
			"        G, " +
			"        Y, " +
			"        scalar_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, 0, L, U, t), " +
			"        S) ≤ " +
			"    scalar_cost(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, 0, L, U, t - window_depth_drop(𝒲)) - " +
			"    scalar_cost(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, 0, L, U, t) + " +
			"    system_marker_fee(𝒲.host, G, Y, scalar_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, 0, L, U, t))",
	},
		"Fix the system and the level. For a tolerance η and a small band ratio take a large "+
			"completely split prime P and short rows on consecutive bands from P on that cover the "+
			"circle modulo log P, and replace the last row tap by windows on the rows. Apply the product "+
			"formula to the new test at the given primes and the primes of the poles, the markers in the "+
			"mode of markers and the new windows recalibrated: their recalibration fees add up to a "+
			"multiple of log P over P, their bounds at the embeddings lower their tops by the depth drop "+
			"less 3η, so the raised test costs at most the lowered test with 3η more on the last row. At "+
			"the given primes the rows are integral and the pure test supplies the windows; the primes "+
			"of the poles lose at most a multiple of log P times the zero-scale error, which is at most "+
			"a constant over P. Let P grow, then let η tend to zero, a tap bound paying for the 3η."),
})}

var ScalarBaselineDifference = scalarBaselineDifferenceThm{family.Add(registry.ProofEntry{
	Name: "ScalarBaselineDifference",
	Key:  "prop_ab4ab6c5be1b31de",
	Reading: "In a system calibrated within ε, the prefix average of the cost of the " +
		"lowered test less the cost of the pure test is, within 2ε, minus the mean " +
		"residual width times the mass of the order profile, plus the prefix term, plus " +
		"the width of the profile times its mass over the degree of the coefficient field, " +
		"plus the mass times half the logarithm of one plus exp(−2b/m) plus exp(−2Mb/m).",
	Deps: []registry.EntryLike{
		marked_system.PacketSystemTestOn,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window.",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"&0 < 𝒲.width",
		},
		Conclusion: "∃G₀:num. " +
			"∀G:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀Ψ:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀Y:packet_system. " +
			"∀a:num. " +
			"∀U t ε:real. " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"    packet_system_on(𝒲, G, Y) ∧ " +
			"    scalar_calibrated(C, V, Ψ, 𝒲, Θ, G, δ, μ, F, Y, U, a, ε) ∧ " +
			"    window_depth_drop(𝒲) ≤ t ∧ " +
			"    t ≤ U ⇒ " +
			"    |prefix_average(G, " +
			"            λL:num. " +
			"                scalar_cost(C, " +
			"                    𝒲.host, " +
			"                    Θ, " +
			"                    𝒲.offset, " +
			"                    G, " +
			"                    δ, " +
			"                    μ, " +
			"                    F, " +
			"                    Y, " +
			"                    0, " +
			"                    L, " +
			"                    U, " +
			"                    t - window_depth_drop(𝒲)) - " +
			"                scalar_cost(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, 0, L, U, t)) - " +
			"        (-(system_mean_width(Y) * window_order_mass(𝒲)) + " +
			"            scalar_prefix_term(𝒲, G, F) + " +
			"            window_order_width(𝒲) * window_order_mass(𝒲) / &nf_degree(𝒲.host) + " +
			"            window_order_mass(𝒲) * " +
			"            (log(&1 + " +
			"                    exp(-(&2 * 𝒲.width / &nf_degree(𝒲.base))) + " +
			"                    exp(-(&2 * &window_far_leaves(𝒲.offset) * 𝒲.width / &nf_degree(𝒲.base)))) / " +
			"                &2))| ≤ " +
			"    &2 * ε",
	},
		"The two tests have the same base and the same increments on the difference forms, so the "+
			"two predictions differ in the last row alone: by the depth drop times the degree times the "+
			"mean width less the logarithm of the prefix modulus, plus the logarithm of the length of "+
			"the coordinate y in the graph metric, the quotient of the row metric by the two difference "+
			"forms, less the pivot deduction, the width of the profile. The depth drop times the degree "+
			"is the mass. Average over the levels; the cost of a base does not depend on the increments."),
})}

var ScalarMarkerAccount = scalarMarkerAccountThm{family.Add(registry.ProofEntry{
	Name: "ScalarMarkerAccount",
	Key:  "prop_8507a278f68f7f07",
	Reading: "The archimedean account of the markers. For every tolerance, in every system of " +
		"packets at a large calibration integer, the fee of the markers of the pure test is at most " +
		"the mean residual width times the mass of the order profile, plus the old-marker term with " +
		"the coefficient one, plus twice the degree of E over K times 1 − exp(−b) times a constant " +
		"of the fields and the width times one plus the square of the rounding ratio, plus the " +
		"tolerance. The constant is b over the degree of K, plus half the logarithm of the root " +
		"discriminant of E, less half of log(2πe), plus the kernel of the second moment at exp(b).",
	Deps: []registry.EntryLike{
		marked_system.TreeSectorShares,
		marked_system.CalibrationScalesOrdered,
		marked_system.PacketSystemTestOn,
		double_window.WindowBandWidthMass,
		double_window.WindowOrderWidthMass,
		double_window.WindowMarkOrders,
		double_window.WindowLeafShares,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀ε:real.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"𝒲.width < 𝒲.offset",
			"&0 < ε",
		},
		Conclusion: "∃G₀:num. " +
			"∀G:num. " +
			"∀Θ:set(real). " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀Y:packet_system. " +
			"∀L:num. " +
			"∀U t:real. " +
			"    G₀ ≤ G ∧ batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ packet_system_on(𝒲, G, Y) ⇒ " +
			"    system_marker_fee(𝒲.host, " +
			"        G, " +
			"        Y, " +
			"        scalar_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, 0, L, U, t)) ≤ " +
			"    system_mean_width(Y) * window_order_mass(𝒲) + " +
			"    scalar_old_term(𝒲, Y) + " +
			"    &2 * " +
			"    &extension_degree(𝒲.host, 𝒲.base.carrier, 𝒲.host.carrier) * " +
			"    (&1 - exp(-𝒲.width)) * " +
			"    (𝒲.width / &nf_degree(𝒲.base) + " +
			"        log(nf_discriminant(𝒲.host)) / (&2 * &nf_degree(𝒲.host)) - " +
			"        log(&2 * π * exp(&1)) / &2 + " +
			"        window_moment_kernel(exp(𝒲.width))) * " +
			"    (&1 + window_rounding(𝒲.offset) ^ 2) + " +
			"    ε",
	},
		"The fee of a window is the mass of its leaf, times the difference of the reciprocals of the "+
			"ends of its band over the scale, times the logarithm of the root of one plus the mean square "+
			"of its input plus the kernel. Sum over the coordinates of a batch and average over the "+
			"embeddings: by concavity of the logarithm the mean squares combine into the root mean square "+
			"of the alphabet of the leaf, which the system bounds by the share times the width, plus the "+
			"length of all the markers of the leaf over the degree, plus a constant. For the current "+
			"markers of a leaf the reciprocal ends give the mass of its marks over its share, so the "+
			"width enters with the mass and the old length with the mass over the degree and the share, "+
			"exactly; what is left is twice the degree over K times 1 − exp(−b) times the constant on the "+
			"near leaf, and the square of the rounding ratio times that on the far leaves. The "+
			"enlargement by the slack, the ratio of the masses of a leaf and of the root, the calibration "+
			"error and the one under the root are smaller than every power of 1/G times the width. An old "+
			"marker lies beyond exp(G) times the scale and pays exp(−G) times a power of G."),
})}

var SystemReducedDepth = systemReducedDepthThm{family.Add(registry.ProofEntry{
	Name: "SystemReducedDepth",
	Key:  "prop_2d209b3a84d5b8d8",
	Reading: "Using part of the depth. In a calibrated system at a large calibration integer " +
		"take the pure or the mixed scalar test, a marker top m and a prefix top u within the full " +
		"tops, and let s be the larger of their ratios to the full tops. At every prime of the " +
		"coefficient field the loss of the test, in the unit of the system, is at least the " +
		"capacity of the prior at the tops m and u, less the mean value of the prior at those tops " +
		"with the background dilated by s above s times the cost of the background, less s·G¹¹⁰.",
	Deps: []registry.EntryLike{
		marked_system.PacketSystemTestOn,
		marked_system.CalibrationScalesOrdered,
		window_product_formula.WindowTestScaleOn,
		window_product_formula.WindowTapEquality,
		cone_value.ConeValueConvex,
		cone_value.ConeTapBound,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀U t:real.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"𝒲.width < 𝒲.offset",
			"&0 ≤ t",
			"t ≤ U",
		},
		Conclusion: "∃G₀:num. " +
			"∀G:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀Ψ:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀Y:packet_system. " +
			"∀a f L:num. " +
			"∀W:set(complex). " +
			"∀m u:real. " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    window_comparison(H, 𝒲.host, Θ, V, C, Y.scale, Ω, Ψ) ∧ " +
			"    batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"    packet_system_on(𝒲, G, Y) ∧ " +
			"    scalar_calibrated(C, V, Ψ, 𝒲, Θ, G, δ, μ, F, Y, U, a, &1) ∧ " +
			"    (f = 0 ∨ f = 2) ∧ " +
			"    1 ≤ L ∧ " +
			"    L ≤ calibration_prefix_levels(G) ∧ " +
			"    nf_prime(𝒲.host, W) ∧ " +
			"    &0 ≤ m ∧ " +
			"    m ≤ calibration_marker_top(G) ∧ " +
			"    &0 ≤ u ∧ " +
			"    u ≤ calibration_prefix_top(G) ∧ " +
			"    &0 < «part»(G, m, u) ⇒ " +
			"    system_unit(G, Y) * " +
			"    (system_prior_capacity(𝒲.host, 𝒲.offset, G, F, Y, f, L, m, u) - " +
			"        «part»(G, m, u) * &G ^ 110) - " +
			"    (Ψ(W, " +
			"            λZ:(num → window_system(num)). " +
			"                window_test_value(V, " +
			"                    Z, " +
			"                    system_prior(𝒲.host, " +
			"                        Θ, " +
			"                        𝒲.offset, " +
			"                        G, " +
			"                        δ, " +
			"                        μ, " +
			"                        F, " +
			"                        Y, " +
			"                        f, " +
			"                        L, " +
			"                        «part»(G, m, u), " +
			"                        m, " +
			"                        u))) - " +
			"        «part»(G, m, u) * C(system_background(𝒲.host, Θ, 𝒲.offset, G, δ, μ, Y, f))) ≤ " +
			"    window_test_loss(C, V, Ψ, scalar_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, f, L, U, t), W)",
		Abbrev: Abbrev{
			{Name: "part", Text: "λG:num. λm:real. λu:real. " +
				"    max(m / calibration_marker_top(G), u / calibration_prefix_top(G))"},
		},
	},
		"Regard the test and the reduced prior as vectors of sites and tops, the background "+
			"included, the reduced prior with every further tap at the origin. Recession bounds the "+
			"value of the test by the value of the reduced prior plus the cost of the difference, and "+
			"by convexity and homogeneity that cost is at most 1 − s times the cost of the test plus s "+
			"times the cost of the difference divided by s. In the latter the background is at the "+
			"origin and the tops are the full ones less m/s and u/s, so its prior costs at most the "+
			"full capacity less the reduced one over s, and its other taps are supplied by a tap of "+
			"every output through twice the basal depth, which costs at most a power of G by the tap "+
			"bound on the ranges. The test costs at least the full capacity, its prior being saturated."),
})}

var ScalarPriorLoss = scalarPriorLossThm{family.Add(registry.ProofEntry{
	Name: "ScalarPriorLoss",
	Key:  "prop_c0272b2d2cd0507a",
	Reading: "The prior at a small place. In a calibrated system at a large " +
		"calibration integer, at a prime of the coefficient field above a prefix prime p " +
		"and at every prefix level L, the loss of the pure and of the mixed scalar test " +
		"is, in the unit of the system and up to the tolerance, at least the mass of the " +
		"order profile times L·log p, the value of the prefix modulus at the place.",
	Deps: []registry.EntryLike{
		SystemReducedDepth,
		marked_system.MarkedLeavesSupply,
		marked_system.TreeSectorShares,
		two_slot_probe.SlotBandCapacity,
		two_slot_probe.SlotPrefixOverlap,
		two_slot_probe.ArithmeticModulusExists,
		arithmetic_jet.ArithmeticJetFirstLayer,
		probe_lattice.ProbeModularLaw,
		probe_lattice.ProbeDefectBound,
		probe_limit.ProbeLimitPullSurjective,
		double_window.WindowOrderWidthMass,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀k:num. ∀F:set(num). ∀U t ε:real.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"∀p:num. nat_prime(p) ∧ k < p ⇒ nf_unramified(𝒲.host, p)",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"𝒲.width < 𝒲.offset",
			"finite(F)",
			"∀p:num. p ∈ F ⇒ nat_prime(p) ∧ k < p",
			"&0 ≤ t",
			"t ≤ U",
			"&0 < ε",
		},
		Conclusion: "∃G₀:num. " +
			"∀G:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀Ψ:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀Y:packet_system. " +
			"∀a f L p:num. " +
			"∀W:set(complex). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    window_comparison(H, 𝒲.host, Θ, V, C, Y.scale, Ω, Ψ) ∧ " +
			"    batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"    packet_system_on(𝒲, G, Y) ∧ " +
			"    scalar_calibrated(C, V, Ψ, 𝒲, Θ, G, δ, μ, F, Y, U, a, &1) ∧ " +
			"    (f = 0 ∨ f = 2) ∧ " +
			"    1 ≤ L ∧ " +
			"    L ≤ calibration_prefix_levels(G) ∧ " +
			"    p ∈ F ∧ " +
			"    W ∈ nf_above(𝒲.host, p) ⇒ " +
			"    system_unit(G, Y) * (window_order_mass(𝒲) * (&L * log(&p)) - ε) ≤ " +
			"    window_test_loss(C, V, Ψ, scalar_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, f, L, U, t), W)",
	},
		"Use part of the depth with the prefix top G⁶⁰ and the marker top 3 to the depth of the tree "+
			"plus one times that, so that the part is G to the −190. In each system of the population "+
			"read the current markers of the reduced prior first: on the nominal bands they are jets of "+
			"order one, a single band below log 2 has no contact with itself at an unramified place, and "+
			"their cost is at most their capacity. They supply on each of x₁ and x₂ the jets of the "+
			"order profile through the prefix top. The cost of adding the prefix tap is at most its "+
			"capacity less the capacity of its meet with the jets, by the defect bound and the modular "+
			"law, and that meet has the mass of the window times the value of the modulus, which is far "+
			"below the top. The old markers and the other prefixes cost at most their capacities, and "+
			"the masses of the leaves are those of the root up to a negligible error."),
})}

var ScalarOldMarkerLoss = scalarOldMarkerLossThm{family.Add(registry.ProofEntry{
	Name: "ScalarOldMarkerLoss",
	Key:  "prop_7afbdcb661abda8b",
	Reading: "Old markers at large primes. Under the band estimates of every label, for every " +
		"tolerance there is, at every large calibration integer, a gap such that in every calibrated " +
		"system whose old markers begin beyond the far band by that gap, at every prefix level, the " +
		"loss of the pure test at any finite set of primes of the coefficient field that holds those " +
		"above the large primes of the old markers is at least the old-marker term less the tolerance.",
	Deps: []registry.EntryLike{
		SystemReducedDepth,
		marked_system.MarkedLeavesSupply,
		marked_system.TreeSectorShares,
		arithmetic_jet.ArithmeticJetFrobenius,
		arithmetic_jet.ArithmeticJetFirstLayer,
		window_supply.WindowFrobeniusSupply,
		probe_lattice.ProbeDefectBound,
		window_product_formula.WindowTestDomination,
		number_field_places.FrobeniusWeight,
		number_field_places.PrimeWeightSum,
		double_window.WindowBandWidthMass,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀k:num. ∀F:set(num). ∀U t ε:real.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"∀p:num. nat_prime(p) ∧ k < p ⇒ nf_unramified(𝒲.host, p)",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"𝒲.width < 𝒲.offset",
			"∀g:permutation(complex). ∀δ:real. " +
				"    g ∈ nf_group(𝒲.host).carrier ∧ &0 < δ ⇒ " +
				"    ∃M:real. " +
				"        &0 < M ∧ " +
				"        (∀A B:real. " +
				"            M ≤ A ∧ A < B ⇒ " +
				"            |(Σ_{p∈{p:num | nat_prime(p) ∧ A < &p ∧ &p ≤ B}} nf_frob_weight(𝒲.host, g, p) * " +
				"                    log(&p) / " +
				"                    &p) - " +
				"                log(B / A) / &nf_degree(𝒲.host)| ≤ " +
				"            δ * (&2 + log(B / A)))",
			"&0 ≤ t",
			"t ≤ U",
			"&0 < ε",
		},
		Conclusion: "∃G₀:num. " +
			"∃Λ:(num → real). " +
			"∀G:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀Ψ:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀Y:packet_system. " +
			"∀a L:num. " +
			"∀S:set(set(complex)). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    window_comparison(H, 𝒲.host, Θ, V, C, Y.scale, Ω, Ψ) ∧ " +
			"    batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"    packet_system_on(𝒲, G, Y) ∧ " +
			"    scalar_calibrated(C, V, Ψ, 𝒲, Θ, G, δ, μ, F, Y, U, a, &1) ∧ " +
			"    (∀α j:num. " +
			"        α < Y.count ∧ j < packet_markers(Y.packet(α, 2)) ⇒ " +
			"        Y.scale * exp(𝒲.offset + 𝒲.width + Λ(G)) ≤ fst(packet_band(Y.packet(α, 2), j))) ∧ " +
			"    1 ≤ L ∧ " +
			"    L ≤ calibration_prefix_levels(G) ∧ " +
			"    finite(S) ∧ " +
			"    (∀P:set(complex). P ∈ S ⇒ nf_prime(𝒲.host, P)) ∧ " +
			"    (∀p:num. ∀W:set(complex). " +
			"        p ∈ scalar_old_primes(𝒲.width, 𝒲.offset, Y) ∧ W ∈ nf_above(𝒲.host, p) ⇒ W ∈ S) ⇒ " +
			"    scalar_old_term(𝒲, Y) - ε ≤ " +
			"    system_loss(C, " +
			"        V, " +
			"        Ψ, " +
			"        𝒲.host, " +
			"        G, " +
			"        Y, " +
			"        scalar_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, 0, L, U, t), " +
			"        S)",
	},
		"The loss at a prime is not negative, the test being integral, so it suffices to bound the "+
			"primes above the large primes. At a place above such a prime p use part of the depth with "+
			"the prefix top zero and the marker top four times log p over p. Read the current markers "+
			"first. For an old marker of label σ on a leaf, and a frequency u of the current band of the "+
			"leaf at the label g with σ the Frobenius of the place after g and p·u in the old band, both "+
			"markers reach the height log p over p·u, of energy log p at p·u: one Frobenius step supplies "+
			"that part of the old marker, whose cost falls short of its capacity by the integral of the "+
			"height. Sum over the places with their weights: at each u the sum of log p over p, weighted "+
			"by the Frobenius weight of σ after the inverse of g, over the primes that carry u into the "+
			"old band, is the logarithmic length of the band over the degree, within δ times two plus "+
			"that length once the primes exceed the threshold of the band estimate, which the gap "+
			"ensures. Integrating over the current band gives the mass of the marks of the leaf over its "+
			"share; the old markers number at most G times a power of log G, so δ a power of 1/G serves, "+
			"and the errors of the reduction, a power of 1/G at each place, add up over the large primes."),
})}

var ScalarMixedExchange = scalarMixedExchangeThm{family.Add(registry.ProofEntry{
	Name: "ScalarMixedExchange",
	Key:  "prop_a9658644ab0dbe5f",
	Reading: "The mixed exchange at a small place. There is a prefix extension a₀ such that " +
		"for every longer extension a and every tolerance, in every system of packets at a large " +
		"calibration integer, every system of its population at a prime W of the coefficient field " +
		"above a prefix prime p and every valuation ring O of the algebraic numbers that cuts out " +
		"W, the value of the mixed test, less the value of the pure test, less the value of the " +
		"base of the reserve with its prefix level raised by a, is at least the unit of the system " +
		"times: t times the width of the order profile, plus the cross term of the two windows at " +
		"O, less the capacity of the longer prefix above the basal depths, less the tolerance.",
	Deps: []registry.EntryLike{
		two_slot_probe.WindowCommonProbe,
		two_slot_probe.CommonProbeDigits,
		two_slot_probe.PrefixRemoval,
		two_slot_probe.ArithmeticModulusExists,
		two_slot_probe.ArithmeticJetModulus,
		marked_system.MarkedLeavesSupply,
		marked_system.PacketSystemTestOn,
		arithmetic_jet.RescaledConjugateSystemExists,
		valuation_tilt.AlgebraicValuationExists,
		marked_system.CalibrationScalesOrdered,
		arithmetic_jet.ArithmeticJetFloor,
		arithmetic_jet.ArithmeticJetScalars,
		term_circuit.ProbeListDecoupling,
		probe_lattice.ProbeAttachExtension,
		probe_lattice.ProbeSuppliedSubgroup,
		probe_lattice.ProbeDefectBound,
		probe_limit.ProbeLimitPullSurjective,
		cone_value.ConeValueProduct,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀k:num. ∀F:set(num). ∀U t:real.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"∀p:num. nat_prime(p) ∧ k < p ⇒ nf_unramified(𝒲.host, p)",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"𝒲.width < 𝒲.offset",
			"finite(F)",
			"∀p:num. p ∈ F ⇒ nat_prime(p) ∧ k < p",
			"&0 ≤ t",
			"t ≤ U",
			"∀p:num. p ∈ F ⇒ &window_far_leaves(𝒲.offset) * log(&p) ≤ &p * (U - t)",
		},
		Conclusion: "∃a₀:num. ∀a:num. ∀ε:real. " +
			"    a₀ ≤ a ∧ &0 < ε ⇒ " +
			"    ∃G₀:num. " +
			"    ∀G:num. " +
			"    ∀H:(site_tensor(complex, num → real) → real). " +
			"    ∀Θ:set(real). " +
			"    ∀V:set(set(num)). " +
			"    ∀C:(window_test → real). " +
			"    ∀Ω:(set(complex) → set(num → window_system(num))). " +
			"    ∀Ψ:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"    ∀δ:complex. " +
			"    ∀μ:(num → num → num → complex). " +
			"    ∀Y:packet_system. " +
			"    ∀L p:num. " +
			"    ∀W:set(complex). " +
			"    ∀Z:(num → window_system(num)). " +
			"    ∀O:set(complex). " +
			"        G₀ ≤ G ∧ " +
			"        window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"        window_comparison(H, 𝒲.host, Θ, V, C, Y.scale, Ω, Ψ) ∧ " +
			"        batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"        packet_system_on(𝒲, G, Y) ∧ " +
			"        1 ≤ L ∧ " +
			"        L ≤ calibration_prefix_levels(G) ∧ " +
			"        p ∈ F ∧ " +
			"        W ∈ nf_above(𝒲.host, p) ∧ " +
			"        Z ∈ Ω(W) ∧ " +
			"        algebraic_valuation_ring(p, O) ∧ " +
			"        place_ideal(O) ∩ nf_integers(𝒲.host).carrier = W ⇒ " +
			"        system_unit(G, Y) * " +
			"        (t * window_order_width(𝒲) + " +
			"            window_cross_term(𝒲, p, O) - " +
			"            &3 * " +
			"            &nf_degree(𝒲.host) * " +
			"            log(&prefix_modulus(F, a)) * " +
			"            (calibration_prefix_top(G) - (Σ_{α<Y.count} Y.depth(α)) / &Y.count) - " +
			"            ε) ≤ " +
			"        window_test_value(V, Z, scalar_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, 2, L, U, t)) - " +
			"        window_test_value(V, Z, scalar_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, 0, L, U, t)) - " +
			"        window_test_value(V, " +
			"            Z, " +
			"            system_test(𝒲.host, " +
			"                Θ, " +
			"                𝒲.offset, " +
			"                G, " +
			"                δ, " +
			"                μ, " +
			"                F, " +
			"                Y, " +
			"                1, " +
			"                L + a, " +
			"                1, " +
			"                scalar_rows, " +
			"                scalar_increments(U, U)))",
	},
		"Fix, for each of the finitely many primes of E above the primes of F, one reference ring "+
			"cutting it out (AlgebraicValuationExists), and take a₀ at least the number of digits "+
			"WindowCommonProbe gives at each of them. The system induces W, so by "+
			"RescaledConjugateSystemExists it is read from the reference ring of W through automorphisms "+
			"of the algebraic numbers over E carrying it onto the place of each index; the jets are read "+
			"through them, and the Frobenius in the group of E, which the cross term reads, is that of "+
			"every index. The cross term at the given O is the one at the reference ring, since it reads O "+
			"only through place_frobenius(p, O, E), which depends only on W. On the triple of primed "+
			"outputs of an index and a coordinate, at the floor of the basal depth, take the prefix at the "+
			"level L through the prefix top, the jets of the two windows through it, the taps of the three "+
			"rows at their increments, and the prefix extended by a₀ digits of p through the increment U: "+
			"their common probe above the prefix has the capacity of the prefix plus the mass times t "+
			"times the width plus the cross term, for a number of digits that depends on neither the level "+
			"nor the tops. On the main outputs the base supplies the prefix with the jets, the markers "+
			"reaching the prefix top through the tree; on the sums the mixed test supplies the prefix with "+
			"the taps; so the mixed test supplies the common probe on the reserve outputs by subtraction, "+
			"and the probe can be attached to the reserve before the mixed taps at no change of the total. "+
			"There it lies between the prefix and the prefix of the level L + a, so it costs at least its "+
			"length less what the longer prefix leaves unpaid over the base of the reserve. The main and "+
			"the reserve packets are independent: by decoupling the mixed taps then cost at least the same "+
			"rows on the main outputs alone, which is the pure test over its base. A base at the level L + "+
			"a has the value of the base at L with the longer prefix tapped."),
})}

var ScalarMixedCold = scalarMixedColdThm{family.Add(registry.ProofEntry{
	Name: "ScalarMixedCold",
	Key:  "prop_9f69f9448d1d8748",
	Reading: "In a system calibrated within ε, the prefix average of the cost of the mixed test, " +
		"less the cost of the pure test, less the cost of the base of the reserve, is t times the " +
		"width of the order profile within 2ε: the pivot deduction is made in the pure test alone.",
	Deps: []registry.EntryLike{
		marked_system.PacketSystemTestOn,
		cone_value.ConeValueProduct,
		window_product_formula.WindowTapEquality,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window.",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"&0 < 𝒲.width",
		},
		Conclusion: "∃G₀:num. " +
			"∀G:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀Ψ:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀Y:packet_system. " +
			"∀a:num. " +
			"∀U t ε:real. " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"    packet_system_on(𝒲, G, Y) ∧ " +
			"    scalar_calibrated(C, V, Ψ, 𝒲, Θ, G, δ, μ, F, Y, U, a, ε) ∧ " +
			"    &0 ≤ t ∧ " +
			"    t ≤ U ⇒ " +
			"    |prefix_average(G, " +
			"            λL:num. " +
			"                scalar_cost(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, 2, L, U, t) - " +
			"                scalar_cost(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, 0, L, U, t) - " +
			"                system_cost(C, " +
			"                    𝒲.host, " +
			"                    Θ, " +
			"                    𝒲.offset, " +
			"                    G, " +
			"                    δ, " +
			"                    μ, " +
			"                    F, " +
			"                    Y, " +
			"                    1, " +
			"                    L, " +
			"                    1, " +
			"                    scalar_rows, " +
			"                    scalar_increments(U, U))) - " +
			"        t * window_order_width(𝒲)| ≤ " +
			"    &2 * ε",
	},
		"The mixed test lies above the two bases by the predictor and the pure test above "+
			"its base by the predictor less t times the width, each within ε in the prefix "+
			"average. The main and the reserve packets are independent, so the cost of the two "+
			"bases together, above the two backgrounds, is the sum of the costs of the bases; "+
			"and the cost of a base does not depend on the rows and increments written in it."),
})}

var WindowCrossTermValue = windowCrossTermValueThm{family.Add(registry.ProofEntry{
	Name: "WindowCrossTermValue",
	Key:  "prop_8220c3cd6fd3bf3b",
	Reading: "The cross term at a place in closed form. For Galois fields K inside E and a " +
		"place above a prime p unramified in E, it is [E:K]·M/exp(x/2) times the sum over the " +
		"shifts j ≥ 1 at which the j-th power of the Frobenius of the place in the group of K " +
		"equals c of log p / p^(j/2) times the window kernel at x − j·log p. It is nonnegative, " +
		"so keeping further places in a sum of cross terms can only increase the sum. Nothing " +
		"is asked of the width or of c: for a c outside the group of K both sides vanish.",
	Deps: []registry.EntryLike{
		double_window.WindowBandCorrelation,
		galois_window.GaloisTowerRestriction,
		galois_window.GaloisTowerFrobeniusWeights,
		valuation_tilt.PlaceFrobeniusCongruence,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀p:num. ∀O:set(complex).",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"nf_unramified(𝒲.host, p)",
			"algebraic_valuation_ring(p, O)",
		},
		Conclusion: "window_cross_term(𝒲, p, O) = " +
			"&extension_degree(𝒲.host, 𝒲.base.carrier, 𝒲.host.carrier) * " +
			"window_rounding(𝒲.offset) * " +
			"(Σ_{j∈{j:num | 0 < j ∧ &p ^ j < exp(𝒲.offset + 𝒲.width)}} COND(permutation_pow(place_frobenius(p, O, 𝒲.base), j) = 𝒲.frobenius, log(&p) / real_sqrt(&p ^ j) * window_kernel(𝒲.width, 𝒲.offset - &j * log(&p)), &0)) ∧ " +
			"&0 ≤ window_cross_term(𝒲, p, O)",
	},
		"A label g of the near band restricts to the identity of K, and restriction to K is a "+
			"homomorphism, so the label Fr^j∘g restricts to the j-th power of the restriction of Fr. That "+
			"restriction satisfies the congruence that singles out the Frobenius of the place in the group "+
			"of K, where p is unramified too, so it is that element by PlaceFrobeniusCongruence. The "+
			"labels that contribute at the shift j are therefore the [E:K] labels over the identity when "+
			"that power is c, and none otherwise. In the frequency p^j·u the integral is p^j times the "+
			"mass of the overlap of the bands at the heights j·log p and x, which WindowBandCorrelation "+
			"gives as exp(−(x + j·log p)/2) times the kernel. Multiply by M·log p/p^j."),
})}

var ScalarLossLowerBound = scalarLossLowerBoundThm{family.Add(registry.ProofEntry{
	Name: "ScalarLossLowerBound",
	Key:  "prop_b8610674c6003f3c",
	Reading: "The cost difference at the finite places. Under the band estimates of every label " +
		"there is a prefix extension such that for every longer one, at every large calibration " +
		"integer and for a gap fixed there, in every system calibrated within ε whose old markers " +
		"begin beyond the far band by the gap, the prefix average of the loss of the pure test, at a " +
		"finite set of primes that holds those above the prefix primes and above the large primes of " +
		"the old markers, is at least the prefix term, plus the old-marker term, plus the sum over " +
		"the prefix primes and the primes of the coefficient field above them of the weight times the " +
		"cross term of the two windows, less ε times one plus four times the number of prefix primes.",
	Deps: []registry.EntryLike{
		ScalarOldMarkerLoss,
		ScalarPriorLoss,
		ScalarMixedExchange,
		ScalarMixedCold,
		window_product_formula.WindowTestDomination,
		WindowCrossTermValue,
		valuation_tilt.PlaceFrobeniusCongruence,
		number_field_places.PrimeWeightSum,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀k:num. ∀F:set(num). ∀U t ε:real.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"∀p:num. nat_prime(p) ∧ k < p ⇒ nf_unramified(𝒲.host, p)",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"𝒲.width < 𝒲.offset",
			"∀g:permutation(complex). ∀δ:real. " +
				"    g ∈ nf_group(𝒲.host).carrier ∧ &0 < δ ⇒ " +
				"    ∃M:real. " +
				"        &0 < M ∧ " +
				"        (∀A B:real. " +
				"            M ≤ A ∧ A < B ⇒ " +
				"            |(Σ_{p∈{p:num | nat_prime(p) ∧ A < &p ∧ &p ≤ B}} nf_frob_weight(𝒲.host, g, p) * " +
				"                    log(&p) / " +
				"                    &p) - " +
				"                log(B / A) / &nf_degree(𝒲.host)| ≤ " +
				"            δ * (&2 + log(B / A)))",
			"finite(F)",
			"∀p:num. p ∈ F ⇒ nat_prime(p) ∧ k < p",
			"&0 ≤ t",
			"t ≤ U",
			"∀p:num. p ∈ F ⇒ &window_far_leaves(𝒲.offset) * log(&p) ≤ &p * (U - t)",
			"&0 < ε",
			"ε ≤ &1",
		},
		Conclusion: "∃a₀:num. ∀a:num. " +
			"    a₀ ≤ a ⇒ " +
			"    ∃G₀:num. " +
			"    ∃Λ:(num → real). " +
			"    ∀G:num. " +
			"    ∀H:(site_tensor(complex, num → real) → real). " +
			"    ∀Θ:set(real). " +
			"    ∀V:set(set(num)). " +
			"    ∀C:(window_test → real). " +
			"    ∀Ω:(set(complex) → set(num → window_system(num))). " +
			"    ∀Ψ:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"    ∀δ:complex. " +
			"    ∀μ:(num → num → num → complex). " +
			"    ∀Y:packet_system. " +
			"    ∀S:set(set(complex)). " +
			"    ∀v:(set(complex) → set(complex)). " +
			"        G₀ ≤ G ∧ " +
			"        window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"        window_comparison(H, 𝒲.host, Θ, V, C, Y.scale, Ω, Ψ) ∧ " +
			"        batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"        packet_system_on(𝒲, G, Y) ∧ " +
			"        scalar_calibrated(C, V, Ψ, 𝒲, Θ, G, δ, μ, F, Y, U, a, ε) ∧ " +
			"        (∀α j:num. " +
			"            α < Y.count ∧ j < packet_markers(Y.packet(α, 2)) ⇒ " +
			"            Y.scale * exp(𝒲.offset + 𝒲.width + Λ(G)) ≤ fst(packet_band(Y.packet(α, 2), j))) ∧ " +
			"        finite(S) ∧ " +
			"        (∀P:set(complex). P ∈ S ⇒ nf_prime(𝒲.host, P)) ∧ " +
			"        (∀p:num. ∀W:set(complex). " +
			"            (p ∈ F ∨ p ∈ scalar_old_primes(𝒲.width, 𝒲.offset, Y)) ∧ W ∈ nf_above(𝒲.host, p) ⇒ " +
			"            W ∈ S) ∧ " +
			"        (∀p:num. ∀W:set(complex). " +
			"            p ∈ F ∧ W ∈ nf_above(𝒲.host, p) ⇒ " +
			"            algebraic_valuation_ring(p, v(W)) ∧ " +
			"            place_ideal(v(W)) ∩ nf_integers(𝒲.host).carrier = W) ⇒ " +
			"        scalar_prefix_term(𝒲, G, F) + " +
			"        scalar_old_term(𝒲, Y) + " +
			"        (Σ_{p∈F} (Σ_{W∈nf_above(𝒲.host, p)} nf_weight(𝒲.host, W) * window_cross_term(𝒲, p, v(W)))) - " +
			"        (&4 * &card(F) + &1) * ε ≤ " +
			"        prefix_average(G, " +
			"            λL:num. " +
			"                system_loss(C, " +
			"                    V, " +
			"                    Ψ, " +
			"                    𝒲.host, " +
			"                    G, " +
			"                    Y, " +
			"                    scalar_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Y, 0, L, U, t), " +
			"                    S))",
	},
		"Let the gap exceed the logarithm of every prefix prime, so that the large primes of the old "+
			"markers are not prefix primes; the loss at each prime being at least zero, the loss at the set "+
			"is at least the losses above the prefix primes plus those above the large primes, and the "+
			"latter are at least the old-marker term. At a prime W above a prefix prime p write the loss of "+
			"the pure test as the loss of the mixed test, plus the mean value of the mixed test less that "+
			"of the pure test less the cost of the base of the reserve, less the same combination of costs. "+
			"The first is at least the mass times L·log p. For the second take the mean of the exchange "+
			"over the population, every system of which induces W, with the valuation ring v(W), whose "+
			"cross term is that of W; the calibration of the reserve turns the mean value of the base at "+
			"the raised level into its cost at the level L plus the capacity of the longer prefix, in the "+
			"prefix average. The third is t times the width, which cancels. Sum over W with the weights: "+
			"above each p they add up to one, and the values of the prefix modulus to its logarithm."),
})}

var WindowCrossTermPrime = windowCrossTermPrimeThm{family.Add(registry.ProofEntry{
	Name: "WindowCrossTermPrime",
	Key:  "prop_866736b556297d03",
	Reading: "The cross terms above one prime. For a prime p unramified in E take one " +
		"valuation ring v(W) of the algebraic numbers above each prime W of E over p. The cross " +
		"terms at these places, each weighted by the local degree of W over the degree of E, add " +
		"up to [E:K]·M/exp(x/2) times the terms of the double window of K at the powers p^j, j ≥ " +
		"1, below exp(x + b). The weights above p add up to one, and each of the [E:K] labels of E " +
		"over c is counted once, at the places whose Frobenius in the group of K has j-th power c.",
	Deps: []registry.EntryLike{
		WindowCrossTermValue,
		galois_window.GaloisTowerRestriction,
		galois_window.GaloisTowerFrobeniusWeights,
		number_field_places.FrobeniusWeight,
		valuation_tilt.PlaceFrobeniusCongruence,
		valuation_tilt.UnramifiedFrobenius,
		valuation_tilt.AlgebraicValuationRestriction,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀p:num. ∀v:(set(complex) → set(complex)).",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"nf_unramified(𝒲.host, p)",
			"∀W:set(complex). " +
				"    W ∈ nf_above(𝒲.host, p) ⇒ " +
				"    algebraic_valuation_ring(p, v(W)) ∧ place_ideal(v(W)) ∩ nf_integers(𝒲.host).carrier = W",
		},
		Conclusion: "Σ_{W∈nf_above(𝒲.host, p)} nf_weight(𝒲.host, W) * window_cross_term(𝒲, p, v(W)) = " +
			"&extension_degree(𝒲.host, 𝒲.base.carrier, 𝒲.host.carrier) * " +
			"window_rounding(𝒲.offset) * " +
			"(Σ_{j∈{j:num | 0 < j ∧ &p ^ j < exp(𝒲.offset + 𝒲.width)}} window_term(𝒲.base, 𝒲.width, 𝒲.frobenius, 𝒲.offset, p, j))",
	},
		"Put the closed form of WindowCrossTermValue at each place. The Frobenius of v(W) in the "+
			"group of E is the Frobenius element of W, and its restriction to K is the Frobenius of "+
			"v(W) in the group of K. So the weighted count of the primes W at which that element has "+
			"j-th power c is the sum, over the elements d of the group of K with j-th power c, of the "+
			"Frobenius weights in E of the labels over d. GaloisTowerFrobeniusWeights turns each inner "+
			"sum into the Frobenius weight of d in K, and their sum is the Frobenius power weight of c."),
})}

var WindowCrossTermSum = windowCrossTermSumThm{family.Add(registry.ProofEntry{
	Name: "WindowCrossTermSum",
	Key:  "prop_f3ef146119c15ab9",
	Reading: "The field descent of the cross term. Select a finite set S of primes above the " +
		"truncation k, unramified in E, that holds every prime above k below exp(x + b), and " +
		"above each prime W of E over a prime of S one valuation ring v(W) of the algebraic " +
		"numbers. The cross terms at these places, each weighted by the local degree of W over " +
		"the degree of E, add up to [E:K]·M/exp(x/2) times the prime sum of the double window of " +
		"K at the same width, truncation, label and height. The hypotheses on S and v say exactly " +
		"which places are selected. A prime of S that is at least exp(x + b) contributes nothing.",
	Deps: []registry.EntryLike{
		WindowCrossTermPrime,
		double_window.WindowPrimeSumFinite,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀k:num. ∀S:set(num). ∀v:(set(complex) → set(complex)).",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"finite(S)",
			"∀p:num. p ∈ S ⇒ k < p ∧ nf_unramified(𝒲.host, p)",
			"∀p:num. nat_prime(p) ∧ k < p ∧ &p < exp(𝒲.offset + 𝒲.width) ⇒ p ∈ S",
			"∀p:num. ∀W:set(complex). " +
				"    p ∈ S ∧ W ∈ nf_above(𝒲.host, p) ⇒ " +
				"    algebraic_valuation_ring(p, v(W)) ∧ place_ideal(v(W)) ∩ nf_integers(𝒲.host).carrier = W",
		},
		Conclusion: "Σ_{p∈S} (Σ_{W∈nf_above(𝒲.host, p)} nf_weight(𝒲.host, W) * window_cross_term(𝒲, p, v(W))) = " +
			"&extension_degree(𝒲.host, 𝒲.base.carrier, 𝒲.host.carrier) * " +
			"window_rounding(𝒲.offset) * " +
			"window_prime_sum(𝒲.base, 𝒲.width, k, 𝒲.frobenius, 𝒲.offset)",
	},
		"Sum WindowCrossTermPrime over the primes of S. The pairs of a prime p of S and a shift "+
			"j ≥ 1 with p^j < exp(x + b) are exactly the pairs of a prime p above k and a j ≥ 1 "+
			"with j·log p < x + b: such a prime is below exp(x + b), hence in S. "+
			"WindowPrimeSumFinite says that the window terms of these pairs add up to the prime sum."),
})}
