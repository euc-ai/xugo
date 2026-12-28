// height_account.go — the height account of a two-letter array and the
// comparison it closes: the height the old markers return above a prime; the
// fee of the markers of a difference test; the capacity of the prior under the
// cost of the test, and the cost of its taps near the origin; the mean value
// of a dilated test at a place above a prefix prime and above a large prime of
// the old markers, the sum of the scales of those primes, and the mean of the
// heights over rotated placements; the sum of the contacts of the two windows;
// and the comparison of the first prime sum of the double window.

package difference_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/dedekind_euler"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/galois_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_lattice"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/galois_primes"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/phase_schedule"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/two_slot_length"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/valuation_tilt"
	"github.com/euc-ai/xugo/library/proofs/complex/prime_tauberian"
	"github.com/euc-ai/xugo/library/proofs/nat_num/prime_distribution"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/arithmetic_jet"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap_bound"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/marked_system"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_adelic"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/two_slot_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_supply"
	"github.com/euc-ai/xugo/library/registry"
)

// DifferenceOldHeightDef — the height the old markers of a two-letter array
// paired at the position g return above the prime q, at the scale κ: the mean
// over the pairs of the sum, over the two letters and the markers of the
// packet of the pair with that letter, of log q over q and the share of the
// leaf of the marker, times the sum, over the labels γ of the marked fibre of
// that leaf and the elements φ of the group with φ ∘ γ the label of the
// marker, of the Frobenius weight of φ at q times the integral against du/u²
// over the frequencies u at which the symbol of the letter marks the leaf at γ
// and q carries κ · u into the band of the marker.
var DifferenceOldHeightDef = differenceOldHeightDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceOldHeightDef",
	Key:   "prop_5d09b40f34ddedf8",
	Const: "difference_old_height",
	Type:  "double_window → num → real → (num → tree_packet) → num → num → real",
	Deps:  []registry.EntryLike{DifferenceWordDef},
	Equations: []string{
		"∀𝒲:double_window. ∀G:num. ∀κ:real. ∀P:(num → tree_packet). ∀g q:num. " +
			"    difference_old_height(𝒲, G, κ, P, g, q) = " +
			"    real_sum({α:num | α < 2 ^ (G - 1)}, " +
			"        λα:num. " +
			"            real_sum({c:num | c < 2}, " +
			"                λc:num. " +
			"                    real_sum({j:num | j < packet_markers(«packet»(α, c))}, " +
			"                        λj:num. " +
			"                            log(&q) / " +
			"                            (&q * " +
			"                                window_leaf_share(𝒲.offset, packet_leaf(«packet»(α, c), j))) * " +
			"                            (Σ_{γ∈window_leaf_labels(𝒲, packet_leaf(«packet»(α, c), j))} (Σ_{φ∈nf_group(𝒲.host).carrier} COND(φ * γ = packet_label(«packet»(α, c), j), nf_frob_weight(𝒲.host, φ, q) * lebesgue_integral(λu:real. window_mark(𝒲, c + 1, packet_leaf(«packet»(α, c), j), γ, u) * COND(fst(packet_band(«packet»(α, c), j)) < κ * &q * u ∧ κ * &q * u ≤ snd(packet_band(«packet»(α, c), j)), &1, &0) / u ^ 2), &0)))))) / " +
			"    &2 ^ (G - 1)",
	},
	Abbrev: Abbrev{
		{Name: "packet", Text: "λα:num. λc:num. P(difference_word(g, α, c))"},
	},
	Reading: "A current mark of a leaf at a label γ and a frequency u reaches, by one step " +
		"of the Frobenius φ of a place above q, the label φ ∘ γ at the frequency q · u, and " +
		"supplies a marker of that label there through the height log q / (q · s · u), s the share " +
		"of the leaf. The term adds these heights against du / u over the frequencies that q " +
		"carries into the band of the marker, each place above q counted with its weight, which is " +
		"why the Frobenius weights of the coefficient field stand in it and no place does. A " +
		"current mark returns nothing, no prime carrying a band of width below log 2 into itself, " +
		"a marker on a leaf the symbol of its packet does not mark returns nothing, and at a prime " +
		"ramified in the coefficient field every weight is zero. No distribution of primes is read.",
})}

var ArrayMarkerFee = arrayMarkerFeeThm{family.Add(registry.ProofEntry{
	Name: "ArrayMarkerFee",
	Key:  "prop_64b2e0ef7a1271af",
	Reading: "The archimedean account of the markers of a two-letter array. For every tolerance, " +
		"at every large calibration integer, the fee of every difference test on the packets of an " +
		"array built through a stage g ≥ 1, at the current scale of the stage, is at most the width of " +
		"a raw packet times the mass of the order profile, plus the old-marker term with the " +
		"coefficient one, plus twice the degree of E over K times 1 − exp(−b) times a constant of the " +
		"fields and the width times one plus the square of the rounding ratio, plus the tolerance. The " +
		"constant is b over the degree of K, plus half the logarithm of the root discriminant of E, " +
		"less half of log(2πe), plus the kernel of the second moment at exp(b); its first term is the " +
		"length of the current marks themselves, which the old-marker term leaves out. The fee reads " +
		"neither the positions nor the tops, so the bound holds at every dilation and every raise, and " +
		"at every prefix level; the scale must be the current one. The current marks give the width " +
		"times the mass, the lengths of the other markers on the marked leaves give the old-marker " +
		"term, and the constant comes with twice the degree of E over K times (1 − exp(−b)) · (1 + M² " +
		"· exp(−x)), M the number of far leaves. A marker that is not a current mark begins at a " +
		"frequency at least exp(x + b + Λ) times the scale, so what it pays is negligible.",
	Deps: []registry.EntryLike{
		DifferenceTestDef,
		DifferenceTableDef,
		DifferenceTestFeeDef,
		DifferenceOldTermDef,
		DifferenceScaleDef,
		marked_system.LevelAlphabetWidths,
		marked_system.TreeSectorShares,
		marked_system.CalibrationScalesOrdered,
		phase_schedule.OldMarkerFrequencyGap,
		phase_schedule.FillerPartitionCounts,
		phase_schedule.WindowMarkLengths,
		double_window.WindowBandWidthMass,
		double_window.WindowOrderWidthMass,
		double_window.WindowLeafShares,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀ε:real.",
		Hypotheses: []string{
			"double_window_on(𝒲)",
			"nf_real_places(𝒲.host) = ∅",
			"&0 < ε",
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
			"    G₀ ≤ G ∧ difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ 1 ≤ g ⇒ " +
			"    difference_test_fee(𝒲.host, " +
			"        G, " +
			"        difference_scale(Y, g), " +
			"        difference_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, g, L, a, s, β, t, u)) ≤ " +
			"    raw_width(G, p, d, raw_modulus(𝒲.offset, F, p, a₁, a₂, 0)) * window_order_mass(𝒲) + " +
			"    difference_old_term(𝒲, G, P, g) + " +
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
			"ends of its band over the scale, times the logarithm of the root of one plus the mean square of "+
			"its input plus the kernel. Sum over the coordinates of a batch and average over the embeddings: "+
			"by concavity of the logarithm the mean squares combine into the root mean square of the "+
			"alphabet of the leaf, at most the share times the width, plus the length of all the markers of "+
			"the leaf over the degree, plus half the logarithm of the root discriminant less half of "+
			"log(2πe). The near packet of a pair has its current marks on the leaf 0 and the far packet on "+
			"the far leaves; for them the reciprocal ends give the mass of the marks over the share, so the "+
			"width enters with the mass, the length of the other markers with the mass over the degree and "+
			"the share, which is the old-marker term, and the length of the marks themselves, the number of "+
			"labels over a class of K times b, gives b over the degree of K beside the constant: twice the "+
			"degree over K times 1 − exp(−b) times the constant on the leaf 0 and the square of the rounding "+
			"ratio times that on the far leaves. The enlargement by the slack, the ratio of the masses of a "+
			"leaf and of the root and the error under the root are smaller than every power of 1/G times the "+
			"width. Every other marker lies beyond exp(4G) times the scale and pays exp(−4G) times a power "+
			"of G, and a level has a bounded power of log G of them."),
})}

var ArrayPriorCapacity = arrayPriorCapacityThm{family.Add(registry.ProofEntry{
	Name: "ArrayPriorCapacity",
	Key:  "prop_f1977ed1e1bb294d",
	Reading: "The prior of a two-letter array under its difference test. At every large " +
		"calibration integer, for one pair: the cost of the backgrounds of the packets, plus the " +
		"capacities of all their markers, plus the capacity of the prefix taps of the two outputs, is " +
		"at most the cost of the difference test at the dilation one with no raise, up to any fixed " +
		"power of 1/G. And the table of the difference tests with the background at the origin, where " +
		"the marker tops are zero, and its taps at any depths between zero and twice r times the " +
		"basal depth costs at most r · G¹⁰⁸: this is the direction from a test dilated by r, with its " +
		"row, difference and residue taps lowered to the origin, back to the dilated test. Both are " +
		"statements about the zero-scale cost alone, and both are stated at the prefix levels up to " +
		"twice the number of levels, the second like the first. The first part is the calibration of " +
		"the outputs at the common depth zero, where the prefix level zero is allowed. The second is " +
		"the cost of a direction, the one the recession of a comparison system reads.",
	Deps: []registry.EntryLike{
		DifferenceBandTestOn,
		DifferenceTestDef,
		DifferenceTableDef,
		DifferenceLetterDef,
		DifferenceTestCostDef,
		DifferenceUnitDef,
		marked_system.PacketOutputCalibration,
		marked_system.LevelAlphabetWidths,
		marked_system.PacketShadowExists,
		marked_system.CalibrationScalesOrdered,
		cone_tap_bound.ConeTapBound,
		cone_tap.ConeTapMonotone,
		probe_limit.ProbeTapFunctionFree,
		window_product_formula.WindowTestScaleOn,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀A:num.",
		Hypotheses: []string{
			"double_window_on(𝒲)",
			"nf_real_places(𝒲.host) = ∅",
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
			"∀L a:num. " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ " +
			"    1 ≤ g ∧ " +
			"    L ≤ 2 * calibration_prefix_levels(G) ⇒ " +
			"    (C(window_test_pile(tensor_words(G, λq:num. 2), " +
			"                λα:num. packet_frame(𝒲.host, Θ, 𝒲.offset, G, δ, μ, P(α)))) + " +
			"        (Σ_{ν<tensor_words(G, λq:num. 2)} packet_capacity(𝒲.offset, G, P(ν)))) / " +
			"    difference_unit(G) + " +
			"    &2 * &nf_degree(𝒲.host) * calibration_prefix_top(G) * log(&prefix_modulus(F, L)) ≤ " +
			"    difference_test_cost(C, " +
			"        G, " +
			"        difference_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, g, L, a, &1, λn:num. &0, &0, &0)) + " +
			"    &1 / &G ^ A ∧ " +
			"    (∀r:real. ∀w:(num → real). " +
			"        &0 ≤ r ∧ " +
			"        (∀j:num. " +
			"            j < 2 * tensor_words(G, λq:num. 2) + 2 ^ (G - 1) * (1 + card(F)) ⇒ " +
			"            &0 ≤ w(j) ∧ w(j) ≤ &2 * r * calibration_depth(G)) ⇒ " +
			"        difference_test_cost(C, " +
			"            G, " +
			"            difference_table(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, g, L, a, &0, w)) ≤ " +
			"        r * &G ^ 108)",
	},
		"The collection of the packets with every literal output tapped at the depth zero and every "+
			"output tapped modulo the prefix modulus through the prefix top has, by the calibration of "+
			"the outputs at the common depth zero, a net cost for one packet equal to the capacity of "+
			"its prefix taps up to a power of 1/G: the cost of the backgrounds, the capacities of the "+
			"markers and the capacities of the prefix taps are all paid. A literal tap of an output at "+
			"the depth zero is a function of the tap the frame has at the origin and costs nothing, and "+
			"the difference test has these prefix taps among its legs and further taps, which do not "+
			"lower a cost; a pair has two packets and the unit is that of a pair. For the second part "+
			"the table at the zero vector costs nothing, a zero-scale cost being homogeneous. Tap every "+
			"output of the collection through twice r times the basal depth: an entry of an output is "+
			"an integer of the coefficient field whose absolute values are at most the exponential of "+
			"the width plus the lengths of the markers over the degree plus a power of log G, by the "+
			"bound of the shadow on the bounds of the leaf alphabets, so the tap bound gives at most "+
			"the depth times the mass of the root times the degree times a multiple of G¹⁰⁰ for each "+
			"coordinate, a multiple of r · G¹⁰⁶ for one pair. The rows, the differences and all the "+
			"residues are functions of the outputs, tapped no deeper, and so cost nothing more."),
})}

var ArrayPrefixPlace = arrayPrefixPlaceThm{family.Add(registry.ProofEntry{
	Name: "ArrayPrefixPlace",
	Key:  "prop_8df0c27de439eb93",
	Reading: "A place above a prefix prime. Let q be a prefix prime unramified in the coefficient " +
		"field, with M · log q ≤ q if it carries the near band into the far band. For every tolerance " +
		"there is a number of digits such that for every larger number a, at every large calibration " +
		"integer and every place above q: the mean value of the difference test dilated by G⁻¹⁹⁰, with " +
		"the residues at q alone raised by one, is at most G⁻¹⁹⁰ times the cost of the test at the " +
		"dilation one with no raise, less the mass of the order profile times L · log q, plus the " +
		"capacity of the new digits at q, the degree times a · log q, less the contact of the two " +
		"windows at the place, plus the tolerance. The raise of the residues is not dilated. At a prime " +
		"that carries no frequency of the near band into the far band the contact is zero and the " +
		"saturation is not asked; the other prefix primes are asked nothing. The number of digits is " +
		"what the short frame of the discount on the new digits asks: a frame of length at most a in " +
		"which the bands of depth two are admissible. The prefix level runs from one to the number of " +
		"prefix levels, G⁴⁰, which keeps the value L · log q of the prefix far below the depth G⁶⁰ of " +
		"the jets under the dilated top. The meet of a prefix tap with the jets is the value L · log q " +
		"times the orders times the mass of the band, the mass of the order profile times L · log q for " +
		"one pair. The discount on the new digits is read with the near orders one, the far orders the " +
		"number M of far leaves, the depth one and a digits, where its saturation is M · log q ≤ q.",
	Deps: []registry.EntryLike{
		ArrayPriorCapacity,
		DifferenceBandTestOn,
		DifferenceTestDef,
		DifferenceTableDef,
		DifferenceTestValueDef,
		DifferenceTestCostDef,
		two_slot_length.WindowContactDef,
		two_slot_probe.SlotPairContactDef,
		two_slot_probe.SlotPrefixOverlap,
		two_slot_probe.SlotPrefixDifferenceDiscount,
		two_slot_probe.PrefixProbeCapacity,
		two_slot_probe.ArithmeticModulusExists,
		two_slot_probe.ArithmeticJetModulus,
		marked_system.MarkedLeavesSupply,
		marked_system.TreeSectorShares,
		marked_system.CalibrationScalesOrdered,
		arithmetic_jet.ArithmeticJetScalars,
		arithmetic_jet.ArithmeticJetFirstLayer,
		arithmetic_jet.RescaledConjugateSystemExists,
		probe_lattice.ProbeModularLaw,
		probe_limit.ProbeLimitDefectBound,
		probe_limit.ProbeLimitSupplyExtension,
		window_product_formula.WindowTapEquality,
		window_product_formula.WindowTestScaleOn,
		double_window.WindowOrderWidthMass,
		valuation_tilt.PlaceFrobeniusCongruence,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀q:num. ∀ε:real.",
		Hypotheses: []string{
			"double_window_on(𝒲)",
			"nf_real_places(𝒲.host) = ∅",
			"q ∈ F",
			"nf_unramified(𝒲.host, q)",
			"exp(𝒲.offset - 𝒲.width) < &q ∧ &q < exp(𝒲.offset + 𝒲.width) ⇒ " +
				"&window_far_leaves(𝒲.offset) * log(&q) ≤ &q",
			"&0 < ε",
		},
		Conclusion: "∃a₀:num. ∀a:num. " +
			"    a₀ ≤ a ⇒ " +
			"    ∃G₀:num. " +
			"    ∀H:(site_tensor(complex, num → real) → real). " +
			"    ∀Θ:set(real). " +
			"    ∀V:set(set(num)). " +
			"    ∀C:(window_test → real). " +
			"    ∀Ω:(set(complex) → set(num → window_system(num))). " +
			"    ∀Ψ:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"    ∀G p d a₁ a₂:num. " +
			"    ∀δ:complex. " +
			"    ∀μ:(num → num → num → complex). " +
			"    ∀R:(num → num). " +
			"    ∀T:filler_table. " +
			"    ∀Λ:real. " +
			"    ∀Y:band_positions. " +
			"    ∀g:num. " +
			"    ∀B P:(num → tree_packet). " +
			"    ∀L:num. " +
			"    ∀W O:set(complex). " +
			"        G₀ ≤ G ∧ " +
			"        window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"        window_comparison(H, 𝒲.host, Θ, V, C, difference_scale(Y, g), Ω, Ψ) ∧ " +
			"        difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ " +
			"        1 ≤ g ∧ " +
			"        1 ≤ L ∧ " +
			"        L ≤ calibration_prefix_levels(G) ∧ " +
			"        W ∈ nf_above(𝒲.host, q) ∧ " +
			"        algebraic_valuation_ring(q, O) ∧ " +
			"        place_ideal(O) ∩ nf_integers(𝒲.host).carrier = W ⇒ " +
			"        difference_test_value(V, " +
			"            Ψ, " +
			"            G, " +
			"            difference_test(𝒲.host, " +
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
			"                &1 / &G ^ 190, " +
			"                λn:num. COND(n = q, &1, &0), " +
			"                &0, " +
			"                &0), " +
			"            W) ≤ " +
			"        difference_test_cost(C, " +
			"            G, " +
			"            difference_test(𝒲.host, " +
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
			"                &1, " +
			"                λn:num. &0, " +
			"                &0, " +
			"                &0)) / " +
			"        &G ^ 190 - " +
			"        window_order_mass(𝒲) * (&L * log(&q)) + " +
			"        &nf_degree(𝒲.host) * &a * log(&q) - " +
			"        window_contact(𝒲, q, O) + " +
			"        ε",
	},
		"Move the dilated test from the same table with the row, difference and residue taps at the "+
			"origin and the residues at q at the depth one: the mean value rises by at most the cost of the "+
			"direction, which the second part of the prior capacity bounds by a power of 1/G. In each system "+
			"of the population read that table in order. The dilated background costs the dilation times its "+
			"cost. The markers, at the top G¹¹⁰, cost at most their capacities, and the current marks supply "+
			"on each output the jets of its band through G⁶⁰, of order one at the labels over the identity "+
			"for a near output and of the order of the far leaves at the labels over the Frobenius class for "+
			"a far one. The prefix tap of an output at G⁶⁰ then costs its capacity less the capacity of its "+
			"meet with the jets, the value L · log q of the modulus at the place times the mass of the band, "+
			"by the defect bound and the modular law: for one pair the mass of the order profile times L · "+
			"log q. The backgrounds, the marker capacities and the prefix capacities, dilated, are at most "+
			"the dilated cost of the test by the first part of the prior capacity. The rows of a pair are "+
			"integral combinations of outputs with one current mark and carry the same jets, and their "+
			"residues modulo the power L of q are known from the prefix taps. The jets stand in a working "+
			"frame whose length grows with G, their depth exceeding by far the value of the prefix times the "+
			"orders over the frequencies, and the bands of depth two are admissible in a frame of the a new "+
			"digits, for a at least the precision those bands ask. So by the discount on the new digits of a "+
			"difference above a known prefix, at the prefix q^L, the residue of the difference of the rows "+
			"modulo the power L + a of q, tapped at the depth one, costs at most the degree times a · log q "+
			"less the contact of the two bands, which on the overlap of the near band with the far band "+
			"divided by q, at the labels of the two marked fibres, is the contact of the two windows at the "+
			"place. Where q joins no near label to a far one the capacity of one prefix over another gives "+
			"the same bound without a contact. The Frobenius the contact reads is that of the place, and the "+
			"mass of a leaf is that of the root up to a negligible factor."),
})}

var ArrayOldPlace = arrayOldPlaceThm{family.Add(registry.ProofEntry{
	Name: "ArrayOldPlace",
	Key:  "prop_c7cdd18321dc17bf",
	Reading: "The places above a large prime of the old markers. At every large calibration integer " +
		"and every prime q, dilate the difference test by 4 · log q / (q · G³⁰⁰), which puts the marker " +
		"top at 4 · log q / q, with no raise. The mean values at the primes of the coefficient field " +
		"above q, added with their weights, are at most the dilation times the cost of the test at the " +
		"dilation one, less the height the old markers return above q, plus the dilation times G¹¹⁰. " +
		"The error carries the dilation as a factor, so the errors of all the large primes can be " +
		"added. No distribution of primes is read: the height is the explicit sum of Frobenius weights. " +
		"At a prime that carries no current band into a marker, and at a ramified prime, the height is " +
		"zero and the bound is the domination of an integral test. The height of one Frobenius step is " +
		"log q / (q · s · u), s the share of the leaf, and it stays at or below the dilated marker top " +
		"4 · log q / q because s · u is at least a quarter on a current band.",
	Deps: []registry.EntryLike{
		ArrayPriorCapacity,
		DifferenceBandTestOn,
		DifferenceOldHeightDef,
		DifferenceTestDef,
		DifferenceTableDef,
		DifferenceTestValueDef,
		DifferenceTestCostDef,
		arithmetic_jet.ArithmeticJetFrobenius,
		arithmetic_jet.ArithmeticJetFirstLayer,
		arithmetic_jet.RescaledConjugateSystemExists,
		window_supply.WindowFrobeniusSupply,
		probe_lattice.ProbeDefectBound,
		probe_limit.ProbeLimitDefectBound,
		probe_limit.ProbeLimitSupplyExtension,
		galois_primes.FrobeniusWeight,
		galois_primes.PrimeWeightSum,
		galois_primes.UnramifiedFrobenius,
		marked_system.TreeSectorShares,
		phase_schedule.OldMarkerFrequencyGap,
		phase_schedule.FillerPartitionCounts,
		window_product_formula.WindowTestDomination,
		window_product_formula.WindowTapEquality,
		window_product_formula.WindowTestScaleOn,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{
			"double_window_on(𝒲)",
			"nf_real_places(𝒲.host) = ∅",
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
			"∀L a q:num. " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    window_comparison(H, 𝒲.host, Θ, V, C, difference_scale(Y, g), Ω, Ψ) ∧ " +
			"    difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ " +
			"    1 ≤ g ∧ " +
			"    L ≤ 2 * calibration_prefix_levels(G) ∧ " +
			"    nat_prime(q) ⇒ " +
			"    (Σ_{W∈nf_above(𝒲.host, q)} nf_weight(𝒲.host, W) * " +
			"        difference_test_value(V, " +
			"            Ψ, " +
			"            G, " +
			"            difference_test(𝒲.host, " +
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
			"                «old dilation»(G, q), " +
			"                λn:num. &0, " +
			"                &0, " +
			"                &0), " +
			"            W)) ≤ " +
			"    «old dilation»(G, q) * " +
			"    difference_test_cost(C, " +
			"        G, " +
			"        difference_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, g, L, a, &1, λn:num. &0, &0, &0)) - " +
			"    difference_old_height(𝒲, G, difference_scale(Y, g), P, g, q) + " +
			"    «old dilation»(G, q) * &G ^ 110",
	},
		"The weights above q add up to one and the test is integral, so its mean value at each place "+
			"is at most its cost, the dilation times the cost at the dilation one: this is the claim "+
			"wherever the height vanishes, and it vanishes unless q is unramified and exceeds exp(4G), "+
			"every marker other than a current mark lying that far beyond the current bands. For such a q "+
			"and a place above it, move the dilated test from the same table with the row, difference and "+
			"residue taps at the origin; the direction costs at most the dilation times G¹⁰⁸ by the prior "+
			"capacity. In a system of the population read the dilated background, then the current marks, "+
			"then the other markers one at a time, then the prefix taps, each at most at its capacity. For "+
			"a marker of label σ on a leaf its packet marks, and a frequency u of the current band at the "+
			"label γ with σ the Frobenius of the place after γ and q · u in the band of the marker, the "+
			"current mark reaches by one Frobenius step the height log q / (q · s · u), s the share of the "+
			"leaf, which is at most the marker top since s · u is at least a quarter: that part of the "+
			"marker is supplied, and its cost falls short of its capacity by the integral of the height "+
			"against du / u, by the defect bound. One label γ serves a marker at a place, so nothing is "+
			"counted twice. The dilated capacities are at most the dilated cost of the test by the prior "+
			"capacity. Sum over the places with their weights: the places whose Frobenius is φ have the "+
			"Frobenius weight of φ for total weight. The masses of the leaves are those of the root up to "+
			"a factor that the error absorbs, the height being at most the dilation times a power of G."),
})}

var ArrayOldScaleSum = arrayOldScaleSumThm{family.Add(registry.ProofEntry{
	Name: "ArrayOldScaleSum",
	Key:  "prop_36511f6e7cab5427",
	Reading: "The large primes of the old markers of a two-letter array are few and large. At " +
		"every large calibration integer, in an array built through a stage g ≥ 1 with the gap Λ, " +
		"the primes that carry a current band of the stage into the band of a marker form a finite " +
		"set, each is at least exp(Λ), and the dilations 4 · log q / (q · G³⁰⁰) of the difference " +
		"test at these primes add up to at most G⁻²⁹⁸. The words are exponentially many, but a level " +
		"has one table of fillers and two patterns of marks, so the bands are polynomially many. " +
		"With the dilations G⁻¹⁹⁰ at the prefix primes the total stays below one at large G, and a " +
		"prime of the set is neither a prefix prime nor ramified once the gap is large. A marker " +
		"that is not a current mark begins at a frequency at least exp(x + b + Λ) times the scale, " +
		"which is the bound exp(Λ) on the primes. The distinct bands are at most G times a power of " +
		"log G, and each adds to the sum of log q / q a multiple of one plus its logarithmic length.",
	Deps: []registry.EntryLike{
		DifferenceOldPrimesDef,
		DifferenceScaleDef,
		phase_schedule.OldMarkerFrequencyGap,
		phase_schedule.FillerPartitionCounts,
		prime_distribution.PsiLinearBound,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{
			"double_window_on(𝒲)",
			"nf_real_places(𝒲.host) = ∅",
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
			"    G₀ ≤ G ∧ difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ 1 ≤ g ⇒ " +
			"    finite(difference_old_primes(𝒲, G, difference_scale(Y, g), P)) ∧ " +
			"    (∀q:num. q ∈ difference_old_primes(𝒲, G, difference_scale(Y, g), P) ⇒ exp(Λ) ≤ &q) ∧ " +
			"    (Σ_{q∈difference_old_primes(𝒲, G, difference_scale(Y, g), P)} «old dilation»(G, q)) ≤ " +
			"    &1 / &G ^ 298",
	},
		"A marker of a packet built through the stage g is a current mark of the stage, a mark of an "+
			"earlier level or a filler of a level up to g. A current mark lies on its own current band, "+
			"which no prime carries into itself at a width below log 2, and every other marker begins at "+
			"least the gap above the end of the interval of the current candidate, so a prime that carries "+
			"a current band into it is at least the exponential of the gap. The bands that occur are those "+
			"of the two patterns of marks and of the one table of fillers of each level, at most G times a "+
			"power of log G of them, each of logarithmic length at most a power of log G; the primes that "+
			"carry one of the two current bands into one band lie in an interval whose ends have the ratio "+
			"of the band enlarged by exp(b), where the sum of log q / q is at most a multiple of one plus "+
			"the logarithm of that ratio, the Chebyshev function being at most linear. Divide by G³⁰⁰."),
})}

var ArrayOldMarkerMean = arrayOldMarkerMeanThm{family.Add(registry.ProofEntry{
	Name: "ArrayOldMarkerMean",
	Key:  "prop_849a2df57004c77d",
	Reading: "The old markers in the mean over rotated placements. Assume that the primes splitting " +
		"completely in K have the band density one over the degree of K, and all primes the band " +
		"density one. For every tolerance, at every large calibration integer and for a gap fixed " +
		"there, take a block table of fillers, n ≥ 1 maps ρ(i) of the labels that fix the marked fibre " +
		"of every leaf, and a two-letter array built through a stage g ≥ 1 on each of the placements " +
		"rotated by them, such that the labels the n placements give to one band outside the marked " +
		"fibre of its leaf fall equally often into each of the other classes of K. Then the mean over " +
		"the placements of the heights the old markers return, added over the large primes, is at least " +
		"the mean of the old-marker terms less the tolerance. The condition is a sum: with m the degree " +
		"of K, m − 1 times the sum, over the placements i, of a function of the restriction to K of the " +
		"label γ with ρ(i, l, γ) = σ, the label the placement i gives the band of σ, is n times the sum " +
		"of the function over the group of K without the marked element of the leaf. Nothing is claimed " +
		"of a single placement. Where K is the rational field every label is marked, the condition is " +
		"empty and one placement serves; for m ≥ 2 it is the orbit of the leaf rotations at n = m − 1. " +
		"A marker other than a current mark, on a leaf its packet marks, returns in the mean its length " +
		"times the coefficient it has in the old-marker term: at the labels of the marked fibre through " +
		"the density of the primes that split completely in K, at the other labels through the mean " +
		"over the placements of one less the indicator of splitting, over m − 1. The threshold Λ₀(G) of " +
		"the gap puts the primes of the old markers beyond the ramified primes and beyond the " +
		"thresholds of the two densities at a tolerance that is a power of 1/G.",
	Deps: []registry.EntryLike{
		DifferenceOldHeightDef,
		DifferenceOldTermDef,
		DifferenceOldPrimesDef,
		DifferenceScaleDef,
		galois_window.GaloisTowerRestriction,
		galois_window.GaloisTowerFrobeniusQuotients,
		galois_window.GaloisTowerFrobeniusWeights,
		galois_window.FrobeniusWeightComplement,
		dedekind_euler.SplitFrobeniusWeight,
		galois_primes.FrobeniusWeight,
		prime_tauberian.PrimeBandDensityDef,
		phase_schedule.RotatedPositionsDef,
		phase_schedule.LeafRotationDef,
		phase_schedule.FillerBlockDef,
		double_window.WindowLeafClassDef,
		double_window.WindowLeafLabelsDef,
		phase_schedule.OldMarkerFrequencyGap,
		phase_schedule.FillerPartitionCounts,
		phase_schedule.WindowMarkLengths,
		number_field_lattice.DiscriminantRamification,
		double_window.WindowBandWidthMass,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀ε:real.",
		Hypotheses: []string{
			"double_window_on(𝒲)",
			"nf_real_places(𝒲.host) = ∅",
			"prime_band_density(λq:num. COND(nf_split(𝒲.base, q), &1, &0), &1 / &nf_degree(𝒲.base))",
			"prime_band_density(λq:num. &1, &1)",
			"&0 < ε",
		},
		Conclusion: "∃G₀:num. " +
			"∃Λ₀:(num → real). " +
			"∀Θ:set(real). " +
			"∀G p d a₁ a₂:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀g:num. " +
			"∀B:(num → tree_packet). " +
			"∀n:num. " +
			"∀ρ:(num → num → permutation(complex) → permutation(complex)). " +
			"∀P:(num → num → tree_packet). " +
			"    G₀ ≤ G ∧ " +
			"    Λ₀(G) ≤ Λ ∧ " +
			"    filler_block(𝒲, T) ∧ " +
			"    1 ≤ g ∧ " +
			"    1 ≤ n ∧ " +
			"    (∀i:num. " +
			"        i < n ⇒ " +
			"        leaf_rotation(𝒲, ρ(i)) ∧ " +
			"        difference_array_on(𝒲, " +
			"            Θ, " +
			"            G, " +
			"            F, " +
			"            p, " +
			"            d, " +
			"            a₁, " +
			"            a₂, " +
			"            δ, " +
			"            μ, " +
			"            R, " +
			"            T, " +
			"            Λ, " +
			"            rotated_positions(ρ(i), Y), " +
			"            g, " +
			"            B, " +
			"            P(i))) ∧ " +
			"    (∀l:num. ∀σ:permutation(complex). ∀w:(permutation(complex) → real). " +
			"        l ≤ window_far_leaves(𝒲.offset) ∧ " +
			"        σ ∈ nf_group(𝒲.host).carrier ∧ " +
			"        σ ∉ window_leaf_labels(𝒲, l) ⇒ " +
			"        &(nf_degree(𝒲.base) - 1) * " +
			"        (Σ_{i<n} Σ_{γ∈{γ:permutation(complex) | γ ∈ nf_group(𝒲.host).carrier ∧ ρ(i, l, γ) = σ}} w(permutation_restrict(𝒲.base.carrier, γ))) = " +
			"        &n * (Σ_{c∈nf_group(𝒲.base).carrier ∖ {window_leaf_class(𝒲, l)}} w(c))) ⇒ " +
			"    (Σ_{i<n} difference_old_term(𝒲, G, P(i), g)) / &n - ε ≤ " +
			"    (Σ_{i<n} (Σ_{q∈difference_old_primes(𝒲, G, difference_scale(Y, g), P(i))} difference_old_height(𝒲, G, difference_scale(Y, g), P(i), g, q))) / " +
			"    &n",
	},
		"Exchange the sums in a height: for a marker of label σ on a leaf its packet marks, and a "+
			"frequency u of the current band, it holds the sum, over the primes q that carry u into the band "+
			"of the marker, of log q / q times the sum of the Frobenius weights of the elements that carry a "+
			"label of the marked fibre to σ, the quotients of σ by the labels of the fibre, which is the "+
			"Frobenius weight in K of the class of σ after the inverse of the class of the fibre "+
			"(GaloisTowerFrobeniusQuotients), the weights of E adding up along the classes of K at a prime "+
			"unramified in E; such a prime is unramified in K (GaloisTowerFrobeniusWeights). A mark of an "+
			"earlier level lies in the marked fibre, where every placement gives the weight of the identity, "+
			"one at the primes that split completely in K and zero at the others (SplitFrobeniusWeight). A "+
			"filler is one band of the block table in every placement, with the label the rotation gives it; "+
			"outside the fibre the condition, read at the Frobenius weight in K of a class after the inverse "+
			"of the marked element, makes the mean over the placements the sum of the weights of the other "+
			"classes over their number, and those weights add up to one less the weight of the identity "+
			"(FrobeniusWeightComplement): one less the indicator of splitting over the number of the other "+
			"classes. By the two band densities either mean, summed against log q / q over the primes of an "+
			"interval, is the logarithm of the ratio of its ends over the degree of K within η times two "+
			"plus that logarithm, once the primes exceed the threshold of η and every ramified prime, which "+
			"the gap ensures. The ratio is that of the band, and the integral over the current band gives "+
			"the mass of the marks of the leaf over its share: the coefficient of the length of the marker "+
			"in the old-marker term, a fibre having the degree of E over K labels. The markers are at most G "+
			"times a power of log G with lengths at most a power of log G, so η a power of 1/G serves."),
})}

var FirstContactSum = firstContactSumThm{family.Add(registry.ProofEntry{
	Name: "FirstContactSum",
	Key:  "prop_7cbe7f7a4e36e489",
	Reading: "The contacts of the two windows add up to the first prime sum. For Galois fields K " +
		"inside E, a finite set S of primes above the truncation k and unramified in E that holds " +
		"every prime above k strictly between exp(x − b) and exp(x + b), and one valuation ring of " +
		"the algebraic numbers above each prime of E over a prime of S: the contact at a place is the " +
		"number of labels of the marked fibre of the leaf 0 that the Frobenius of the place carries " +
		"into the marked fibre of a far leaf, times the rounding ratio times log p / √p times the " +
		"window kernel at x − log p; the contacts above one prime, weighted by the local degrees, add " +
		"up to the degree of E over K times the rounding ratio times the term of the double window of " +
		"K at the first power of the prime; and over S they add up to that degree times the rounding " +
		"ratio times the first prime sum. A prime of S outside the two bounds contributes nothing, so " +
		"S may hold more primes. Nothing is asked of the width or of c. At a place the labels counted " +
		"are as many as the degree of E over K when the Frobenius of the place restricts to c and " +
		"none otherwise, and the mass of the overlap of the two bands against du/u² is √p · exp(−x/2) " +
		"times the window kernel at x − log p. At a prime equal to exp(x − b) or to exp(x + b), at a " +
		"width that is not positive and at an element c outside the group of K both sides are zero.",
	Deps: []registry.EntryLike{
		two_slot_length.WindowContactDef,
		double_window.WindowLeafLabelsDef,
		double_window.WindowBandCorrelation,
		double_window.WindowKernelSupport,
		double_window.FrobPowerWeightFirst,
		galois_window.GaloisTowerRestriction,
		galois_window.GaloisTowerFrobeniusWeights,
		galois_primes.FrobeniusWeight,
		valuation_tilt.PlaceFrobeniusCongruence,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀k:num. ∀S:set(num). ∀v:(set(complex) → set(complex)).",
		Hypotheses: []string{
			"nf_galois_tower(𝒲.base, 𝒲.host)",
			"finite(S)",
			"∀p:num. p ∈ S ⇒ k < p ∧ nf_unramified(𝒲.host, p)",
			"∀p:num. " +
				"    nat_prime(p) ∧ k < p ∧ exp(𝒲.offset - 𝒲.width) < &p ∧ &p < exp(𝒲.offset + 𝒲.width) ⇒ p ∈ S",
			"∀p:num. ∀W:set(complex). " +
				"    p ∈ S ∧ W ∈ nf_above(𝒲.host, p) ⇒ " +
				"    algebraic_valuation_ring(p, v(W)) ∧ place_ideal(v(W)) ∩ nf_integers(𝒲.host).carrier = W",
		},
		Conclusion: "(∀p:num. ∀W:set(complex). " +
			"    p ∈ S ∧ W ∈ nf_above(𝒲.host, p) ⇒ " +
			"    window_contact(𝒲, p, v(W)) = " +
			"    &card({g:permutation(complex) | " +
			"            g ∈ window_leaf_labels(𝒲, 0) ∧ " +
			"            place_frobenius(p, v(W), 𝒲.host) * g ∈ window_leaf_labels(𝒲, 1)}) * " +
			"    (window_rounding(𝒲.offset) * " +
			"        (log(&p) / real_sqrt(&p)) * " +
			"        window_kernel(𝒲.width, 𝒲.offset - log(&p)))) ∧ " +
			"(∀p:num. " +
			"    p ∈ S ⇒ " +
			"    (Σ_{W∈nf_above(𝒲.host, p)} nf_weight(𝒲.host, W) * window_contact(𝒲, p, v(W))) = " +
			"    &extension_degree(𝒲.host, 𝒲.base.carrier, 𝒲.host.carrier) * " +
			"    window_rounding(𝒲.offset) * " +
			"    window_term(𝒲.base, 𝒲.width, 𝒲.frobenius, 𝒲.offset, p, 1)) ∧ " +
			"Σ_{p∈S} (Σ_{W∈nf_above(𝒲.host, p)} nf_weight(𝒲.host, W) * window_contact(𝒲, p, v(W))) = " +
			"&extension_degree(𝒲.host, 𝒲.base.carrier, 𝒲.host.carrier) * " +
			"window_rounding(𝒲.offset) * " +
			"window_first_sum(𝒲.base, 𝒲.width, k, 𝒲.frobenius, 𝒲.offset)",
	},
		"A label of the group of E counts in the contact when it restricts to the identity of K and the "+
			"Frobenius of the place after it restricts to c; the Frobenius lies in the group, the prime "+
			"being unramified. The frequencies u of the near band that p carries into the far band are those "+
			"of the overlap of the bands at the heights 0 and x − log p, whose mass against du/u² is √p · "+
			"exp(−x/2) times the kernel at x − log p, and M · exp(−x/2) is the rounding ratio. Restriction "+
			"to K is a homomorphism, so the labels counted are all the labels over the identity, as many as "+
			"the degree of E over K, when the Frobenius of the place restricts to c, and none otherwise. The "+
			"Frobenius of the valuation ring is the Frobenius element of the prime it cuts out, so the "+
			"weights of the primes above p at which it restricts to c add up to the sum of the Frobenius "+
			"weights in E of the labels over c, which is the Frobenius weight of c in K, the first power "+
			"weight of the term; for c outside the group of K both sides vanish. The terms of the first sum "+
			"at the primes outside the two bounds vanish with the kernel, and S holds the others."),
})}

var DifferenceComparison = differenceComparisonThm{family.Add(registry.ProofEntry{
	Name: "DifferenceComparison",
	Key:  "prop_e997c22639af76a",
	Reading: "The comparison of the first prime sum of the double window. Let K be a Galois " +
		"number field inside a Galois number field E with no real embedding, the width positive and " +
		"at most 1/10, and the truncation at least every prime ramified in E. Assume that the primes " +
		"splitting completely in E are dense enough in every interval (X, 2X], that the primes " +
		"splitting completely in K have the band density one over the degree of K and all primes the " +
		"band density one, and the supply of block partitions of fillers at every element and " +
		"height. Then one constant κ ≥ 0, chosen before the element c of the group of K and the " +
		"height x, serves at every c and every x above the width whose far band ends at or above a " +
		"prime above the truncation: the degree of E over K times the rounding ratio times the sum " +
		"over the primes of the terms of the double window at their first powers is at most the mass " +
		"of the order profile times half the logarithm of exp(2b/m) + exp(2Mb/m), which is the depth " +
		"drop times the length of the difference row, plus a multiple of κ in which x enters through " +
		"the rounding ratio alone. Without a prime above the truncation below exp(x + b) the left " +
		"side is zero and the inequality holds as well; the higher powers of the primes are not in " +
		"it. It is a one-sided bound, with a constant free of the height, on the sum over the first " +
		"powers of the primes, and its main term is exactly the one the density of the primes gives: " +
		"a bound of the strength of the generalized Riemann hypothesis. The count of the split " +
		"primes of E in the intervals (X, 2X] is read twice, by the schedule with a block table for " +
		"its calibrated periods and by the digit frame for its auxiliary prime.",
	Deps: []registry.EntryLike{
		TemplateHeightBound,
		DifferenceBandTestOn,
		DifferenceRowsAdmissible,
		DifferenceTowerExists,
		DifferenceTemplateCosts,
		ArrayCommonShift,
		ArrayDifferenceMean,
		ArrayPrefixGap,
		ArrayMarkerFee,
		ArrayPrefixPlace,
		ArrayOldPlace,
		ArrayOldScaleSum,
		ArrayOldMarkerMean,
		FirstContactSum,
		DifferenceGapDef,
		DifferenceTowerOnDef,
		DifferenceArrayCostDef,
		DifferenceRowLengthDef,
		DifferenceWidthDef,
		phase_schedule.LeafRotationOrbit,
		phase_schedule.BandPlacementRotation,
		phase_schedule.BlockFillerPartitionSupplyDef,
		prime_tauberian.PrimeBandDensityDef,
		window_product_formula.WindowProductFormula,
		tensor_adelic.HomogeneousAdelicComparison,
		phase_schedule.BlockPhaseScheduleExists,
		marked_system.AuxiliaryPrimeFrame,
		marked_system.LeafAlphabetsExist,
		marked_system.PacketLevelExists,
		valuation_tilt.AlgebraicValuationExists,
		galois_primes.PrimeWeightSum,
		double_window.WindowOrderWidthMass,
		double_window.WindowTreeRounding,
		double_window.WindowPrimeSumBound,
		field_extension.ExtensionDegreePositive,
	},
	Build: family.Card(Statement{
		Binders: "∀K E:field_ops(complex). ∀b:real. ∀k:num.",
		Hypotheses: []string{
			"nf_galois_tower(K, E)",
			"nf_real_places(E) = ∅",
			"&0 < b",
			"b ≤ &1 / &10",
			"∀p:num. nat_prime(p) ∧ k < p ⇒ nf_unramified(E, p)",
			"split_prime_supply(E)",
			"prime_band_density(λp:num. COND(nf_split(K, p), &1, &0), &1 / &nf_degree(K))",
			"prime_band_density(λp:num. &1, &1)",
			"∀c:permutation(complex). ∀x:real. " +
				"    c ∈ nf_group(K).carrier ∧ b < x ⇒ " +
				"    block_filler_partition_supply(double_window_of(K, E, b, c, x), k)",
		},
		Conclusion: "∃κ:real. " +
			"    &0 ≤ κ ∧ " +
			"    (∀c:permutation(complex). ∀x:real. " +
			"        c ∈ nf_group(K).carrier ∧ b < x ∧ (∃p:num. nat_prime(p) ∧ k < p ∧ &p ≤ exp(x + b)) ⇒ " +
			"        &extension_degree(E, K.carrier, E.carrier) * " +
			"        window_rounding(x) * " +
			"        window_first_sum(K, b, k, c, x) ≤ " +
			"        «mass»(x) * " +
			"        (log(exp(&2 * b / &nf_degree(K)) + " +
			"                exp(&2 * &window_far_leaves(x) * b / &nf_degree(K))) / " +
			"            &2) + " +
			"        &2 * " +
			"        &extension_degree(E, K.carrier, E.carrier) * " +
			"        (&1 - exp(-b)) * " +
			"        κ * " +
			"        (&1 + window_rounding(x) ^ 2))",
		Abbrev: Abbrev{
			{Name: "mass", Text: "λx:real. " +
				"    &extension_degree(E, K.carrier, E.carrier) * " +
				"    (&1 - exp(-b)) * " +
				"    (&1 + &window_far_leaves(x) * exp(-x))"},
		},
	},
		"Below a height x₀ of the width alone the first sum is bounded, the prime sum being at most a "+
			"Chebyshev function, and a large κ serves; beyond it every prime between exp(x − b) and exp(x + "+
			"b) has M · log p ≤ p. Fix c and such an x and take for prefix primes the primes above the "+
			"truncation up to exp(x + b), a nonempty finite set of primes unramified in E, with a valuation "+
			"ring above each prime of E over them and a number of digits large for each. At a large "+
			"calibration integer take a digit frame and a gap beyond every threshold, and for the prefix "+
			"primes with the auxiliary prime of the frame as the forbidden set take the schedule with a "+
			"block table at that gap: calibrated periods, a block table from the supply and a placement of "+
			"that table, which together are the conclusion of BlockPhaseScheduleExists at the double window "+
			"of c and x. Take also the placements rotated by the orbit of the leaf rotations, which fix the "+
			"marked fibres and move each other class of K once through the others and are placements of the "+
			"same table, one placement where K is the rational field; on each build the tower of two-letter "+
			"arrays of all the stages, and take a zero-scale cost with its comparison systems at the "+
			"current scales. For one array, stage and prefix level, read the difference test with every "+
			"residue raised by one at a vector of its own at each place: dilated by G⁻¹⁹⁰ with the residues "+
			"of its prime raised above a prefix prime, dilated by 4 · log q / (q · G³⁰⁰) above a large "+
			"prime q of the old markers, and the remaining fraction of the unraised test at scale zero, the "+
			"dilations adding up to less than one. The raises of the places above a prefix prime are one at "+
			"that prime and zero at the others, the weights of those places add up to one, and neither a "+
			"place of the old markers, whose prime lies beyond every prefix prime, nor the further test "+
			"raises a residue: the weighted raises are one at every prefix prime, which is the relation the "+
			"height bound asks, on the prefix primes alone, with the multiple one of the test and no raise "+
			"in the further test. The height bound of the difference test then puts below the fee: the mass "+
			"times the logarithm of the prefix modulus, the contacts at the prefix places, the heights of "+
			"the old markers, and the depth drop times twice the cost of the unraised test less the cost of "+
			"the lowered test less the cost of the test with the differences raised, all less the capacity "+
			"gap of the residues one plus twice the depth drop times and errors that vanish. Average over "+
			"the placements, the stages and the prefix levels. The gap vanishes in the mean; the secant is "+
			"the common width less the length of the difference row up to a vanishing error, by the common "+
			"shift and the mean cost of a difference; the fee is at most the width times the mass plus the "+
			"old-marker term plus the constant; the mean heights are at least the mean old-marker terms. "+
			"The depth drop times the common width is the mass times the width less the logarithm of the "+
			"prefix modulus, so the widths, the prefix and the old markers cancel, and the calibration "+
			"integer goes to infinity. The contacts add up to the degree of E over K times the rounding "+
			"ratio times the first prime sum."),
})}
