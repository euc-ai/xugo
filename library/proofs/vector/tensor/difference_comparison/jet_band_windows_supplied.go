// jet_band_windows_supplied.go — beyond some dilation the jets of the markers supply
// each window on a band, with the statements it stands on: the frame of a
// packet inside the read body, the marker windows supplied, and the jets on
// the near output of a pair.

package difference_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/phase_schedule"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_exp_log"
	"github.com/euc-ai/xugo/library/proofs/real/real_order_ring"
	"github.com/euc-ai/xugo/library/proofs/real/real_pow"
	"github.com/euc-ai/xugo/library/proofs/sets/indexed_functions"
	"github.com/euc-ai/xugo/library/proofs/topology/ultrafilter"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/arithmetic_jet"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_context"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/marked_system"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_lattice"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_array"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_window"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/two_slot_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

// JetBandFrameExtension — at every large calibration integer, in a rescaled
// limit system, the read body of a band test of a two-letter array extends, in
// the limit, the body of the dilated packet frame of each word along the shift
// by the arity of the pile of the frames before it. On the block of the word
// the test has the variables, the legs and the tapped values of the frame, its
// sites dilated, so the body of the test extends the body of the dilated frame
// along the shift in one step; attaching the readings extends the body of the
// test along the identity.
var JetBandFrameExtension = jetBandFrameExtensionThm{family.Add(registry.ProofEntry{
	Name: "JetBandFrameExtension",
	Key:  "prop_200a034439727db3",
	Reading: "The context MarkedLeavesSupply reads the supply of a packet's leaves in: at almost " +
		"every index of the rescaled system the read body of the band test, its body with all its " +
		"readings attached, extends the body of the frame of the word ν dilated by s, along the " +
		"shift by the arity of the pile of the ν earlier frames. The variables of the test are those " +
		"of the packets' frames in the order of the words, which is the shift; the taps add legs and " +
		"no variable, and each reading adds the seeds of its probe as new variables after those of " +
		"the test, none before or among them. The bound on ν makes P(ν) a packet of the array. The " +
		"hypothesis on e and I makes the band test a test over the host, which its readings need to " +
		"be probes; the tops z are not read. The scale s is any real number and g any stage, and J = " +
		"0 or an empty F only shortens the test. The threshold G₀ depends on 𝒲 and F alone.",
	Deps: []registry.EntryLike{
		DifferenceBandTestOn,
		marked_system.PacketShadowExists,
		window_product_formula.WindowTestScaleOn,
		tensor_window.RescaledSystemOn,
		tensor_window.WindowSystemLimit,
		window_product_formula.WindowTestBodyContext,
		window_product_formula.WindowTestReadingsOn,
		probe_limit.ProbeLimitReadingsTogether,
		probe_lattice.ProbeListAttachExtension,
		cone_context.ConeExtensionCompose,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{
			"double_window_on(𝒲)",
		},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀q:num. " +
			"∀ϑ:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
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
			"∀ν:num. " +
			"    G₀ ≤ G ∧ " +
			"    rescaled_limit_system(H, q, ϑ, V, Z) ∧ " +
			"    difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ " +
			"    (∀i:num. " +
			"        i < J ⇒ e(i) ∈ nf_group(𝒲.host).carrier ∧ &0 < fst(I(i)) ∧ fst(I(i)) < snd(I(i))) ∧ " +
			"    ν < tensor_words(G, λq:num. 2) ⇒ " +
			"    probe_limit_extension(rescaled_system(V, Z).filter, " +
			"        window_field(rescaled_system(V, Z)), " +
			"        window_valuation(rescaled_system(V, Z)), " +
			"        λw:prod(num, D). " +
			"            window_test_body(window_field(rescaled_system(V, Z), w), " +
			"                window_test_scale(s, packet_frame(𝒲.host, Θ, 𝒲.offset, G, δ, μ, P(ν)))), " +
			"        window_test_read_body(V, " +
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
			"                s, " +
			"                β, " +
			"                t, " +
			"                u, " +
			"                J, " +
			"                e, " +
			"                I, " +
			"                z)), " +
			"        λw:prod(num, D). λi:num. " +
			"            window_test_arity(window_test_pile(ν, " +
			"                    λα:num. packet_frame(𝒲.host, Θ, 𝒲.offset, G, δ, μ, P(α)))) + " +
			"            i)",
	},
		"The host is a Galois number field (DoubleWindowOnDef); take G₀ past the thresholds of "+
			"DifferenceBandTestOn at (𝒲, F) and of PacketShadowExists at (𝒲.host, 𝒲.offset). Write U for "+
			"the band test and Φ for the frame of P(ν). The array is a tensor array "+
			"(DifferenceArrayOnDef, TensorArrayOnDef), so its batch ring is on and P(ν) is a packet of "+
			"the tree, ν being below the number of words: Φ is a test over the host with no mask and no "+
			"window (PacketShadowExists, PacketFrameDef, PacketShadowDef), and so is its dilation by s "+
			"(WindowTestScaleOn). U is a test over the host by DifferenceBandTestOn, the hypothesis on e "+
			"and I being its premise. The rescaled system is a window system (RescaledSystemOn), hence a "+
			"limit system (WindowSystemLimit): at almost every index the scalars are a field with an "+
			"ultrametric valuation (ProbeLimitSystemDef, tensor_functional.TensorFunctional), and there "+
			"the bodies of U and of the dilated frame are contexts (WindowTestBodyContext, its premises "+
			"clauses of window_test_on). At such an index the body of U extends the body of the dilated "+
			"frame along the shift by the arity of the pile of the ν earlier frames, in one step from the "+
			"definitions (ConeExtensionDef). U has the variables, legs, tapped values and sites of the "+
			"difference test (DifferenceBandTestDef), which is the dilated pile of the packet tests with "+
			"the taps of difference_letter added after its legs (DifferenceTestDef, DifferenceTableDef, "+
			"WindowTestTapsDef); dilation keeps variables, legs and tapped values and multiplies the "+
			"sites by s (WindowTestScaleDef, WindowTestMoveDef); a packet test has those of its frame "+
			"(PacketTestDef); and in the pile (PacketPileDef, WindowTestPileDef, WindowTestJoinDef) the "+
			"block of ν starts at that arity and at the legs of the ν earlier frames, with the alphabets, "+
			"sectors and sites of Φ, a leg of the block tapping what Φ taps at the part of the assignment "+
			"on the block. So the shift sends the variables of Φ injectively to variables of U with the "+
			"same alphabets and sectors and the legs of Φ injectively to legs of U with the same dilated "+
			"sites, the labels of U on those legs at an assignment are the labels of Φ at its pull along "+
			"the shift, and the coefficient of the body of U, which is one at the word of its labels and "+
			"zero elsewhere (WindowTestBodyDef, SiteWordDef), is the coefficient of Φ at the pull times a "+
			"factor that reads the other legs alone. Every reading of U is a probe of the limit with an "+
			"admissible argument (WindowTestReadingsOn), so at almost every index all of them are probes "+
			"with arguments together (ProbeLimitReadingsTogether), and there the read body "+
			"(WindowTestReadBodyDef) extends the body of U along the identity (ProbeListAttachExtension). "+
			"Compose the two extensions (ConeExtensionCompose); the indices where all of this holds are a "+
			"large set, which is the extension in the limit (ProbeLimitExtensionDef)."),
})}

// JetBandMarkerWindowsSupplied — at every large calibration integer, in a
// rescaled limit system, for a word ν of the array whose letter at the position
// g is c and a label γ of the fibre of the leaf class c, the window on the leaf
// i marked by c — the leaf 0 for c = 0, a far leaf for c = 1 — from the floor
// zero to s times the marker top, across the sector of the leaf, on the band of
// the current marker of the leaf moved to the leaf and enlarged by the slack,
// reading the residue of the image under γ of the coordinate j of the decoded
// letter of the leaf, is supplied by the read body of the band test. The packet
// of ν carries, from the level g, one marker on each leaf marked by its symbol
// c + 1 per label of the fibre, on the current band of the leaf; in the packet
// test that marker is a window of exactly this shape, read in the pile at the
// block of ν, and the band test keeps the windows of the difference test, so
// the window is a reading of the test and supplied by its read body.
var JetBandMarkerWindowsSupplied = jetBandMarkerWindowsSuppliedThm{family.Add(registry.ProofEntry{
	Name: "JetBandMarkerWindowsSupplied",
	Key:  "prop_6dbd68000f80577d",
	Reading: "MarkedLeavesSupply's leaf window at the label γ, supplied by the read body of the " +
		"band test, its body with all its readings attached: the window on the leaf i from the floor " +
		"zero to s times the marker top, on the band of the current marker of the leaf — the near " +
		"band at the scale of the stage on the leaf 0, the far band on the far leaves — widened by " +
		"the slack, reading the residue of the image under γ of the coordinate j of the vector the " +
		"letter of the leaf decodes to, the letter being the variable i of the frame of the word ν " +
		"at its place in the test. The letter c of ν at g is a digit in radix two, so 0 or 1; i = 0 " +
		"⇔ c = 0 says which leaves the symbol c + 1 marks, the leaf 0 for the near letter and every " +
		"far leaf for the far letter, and γ ∈ window_leaf_labels(𝒲, c) that the mark of that symbol " +
		"on the leaf at γ has positive length. 1 ≤ g makes g a level of the packet, and 0 ≤ s keeps " +
		"the top at or above the floor, as the profile of the reading needs: at s = 0 the window is " +
		"its floor, and a negative s is excluded. A label outside the fibre marks nothing. The tops " +
		"z are not read, and e and I only through the test being a test over the host.",
	Deps: []registry.EntryLike{
		DifferenceBandTestOn,
		marked_system.PacketShadowExists,
		phase_schedule.WindowMarkLengths,
		window_product_formula.RescaledValuationOne,
		tensor_window.RescaledSystemOn,
		tensor_window.WindowSystemLimit,
		window_product_formula.WindowTestBodyContext,
		window_product_formula.WindowTestReadingsOn,
		window_product_formula.WindowTestReadingsSupplied,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{
			"double_window_on(𝒲)",
		},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀q:num. " +
			"∀ϑ:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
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
			"∀ν c:num. " +
			"∀γ:permutation(complex). " +
			"∀i j:num. " +
			"    G₀ ≤ G ∧ " +
			"    rescaled_limit_system(H, q, ϑ, V, Z) ∧ " +
			"    difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ " +
			"    (∀i:num. " +
			"        i < J ⇒ e(i) ∈ nf_group(𝒲.host).carrier ∧ &0 < fst(I(i)) ∧ fst(I(i)) < snd(I(i))) ∧ " +
			"    &0 ≤ s ∧ " +
			"    1 ≤ g ∧ " +
			"    ν < tensor_words(G, λq:num. 2) ∧ " +
			"    word_digit(λq:num. 2, g, ν) = c ∧ " +
			"    γ ∈ window_leaf_labels(𝒲, c) ∧ " +
			"    i ≤ window_far_leaves(𝒲.offset) ∧ " +
			"    (i = 0 ⇔ c = 0) ∧ " +
			"    j < calibration_batch(G) ⇒ " +
			"    window_supplied(rescaled_system(V, Z), " +
			"        window_test_read_body(V, " +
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
			"                s, " +
			"                β, " +
			"                t, " +
			"                u, " +
			"                J, " +
			"                e, " +
			"                I, " +
			"                z)), " +
			"        window_probe(Z, " +
			"            leaf_sector(calibration_pitch(G), window_tree_depth(𝒲.offset), i), " +
			"            &0, " +
			"            window_rectangle(&0, " +
			"                s * calibration_marker_top(G), " +
			"                {ξ:num → real | " +
			"                    ξ ∈ " +
			"                    momentum_cone( " +
			"                        leaf_sector(calibration_pitch(G), window_tree_depth(𝒲.offset), i)) ∧ " +
			"                    window_leaf_share(𝒲.offset, i) * " +
			"                    (difference_scale(Y, g) * exp(COND(i = 0, &0, 𝒲.offset))) * " +
			"                    exp(-calibration_slack(G)) ≤ " +
			"                    ξ(1) ∧ " +
			"                    ξ(1) ≤ " +
			"                    window_leaf_share(𝒲.offset, i) * " +
			"                    (difference_scale(Y, g) * exp(COND(i = 0, &0, 𝒲.offset) + 𝒲.width)) * " +
			"                    exp(calibration_slack(G))})), " +
			"        λw:prod(num, D). λy:(num → num). " +
			"            window_residue(rescaled_system(V, Z), " +
			"                w, " +
			"                window_constant(rescaled_system(V, Z), " +
			"                    w, " +
			"                    permutation_map(γ, " +
			"                        P(ν).decode(i, " +
			"                            y(window_test_arity(window_test_pile(ν, " +
			"                                        λα:num. " +
			"                                            packet_frame(𝒲.host, " +
			"                                                Θ, " +
			"                                                𝒲.offset, " +
			"                                                G, " +
			"                                                δ, " +
			"                                                μ, " +
			"                                                P(α)))) + " +
			"                                i), " +
			"                            j)))))",
	},
		"The array is a tensor array (DifferenceArrayOnDef, TensorArrayOnDef), so the packet of ν is "+
			"built through the stage g from a raw packet (PacketBuiltDef), and g ≥ 1 makes its last level "+
			"a packet_level (PacketLevelDef) whose completion step is the packet_step for the symbol "+
			"word_digit(λq. 2, g, ν) + 1 = c + 1 at the candidate 1 (PacketStepDef), which adds every "+
			"marker of symbol_markers(𝒲, c + 1, Y.candidate(g, 1)) (SymbolMarkersDef): one marker per leaf "+
			"l and label γ with 0 < window_mark_length(𝒲, c + 1, l, γ), on the band from "+
			"exp(Y.candidate(g, 1) + filler_cut(𝒲.offset, l) − filler_cut(𝒲.offset, 0)) to that times "+
			"exp(𝒲.width). c is a remainder modulo 2 (WordDigitDef), so c + 1 is 1 or 2, and by "+
			"WindowMarkLengths, the width being positive (DoubleWindowOnDef), the length is positive "+
			"exactly on the leaf 0 at the labels over the identity for c = 0 and on the far leaves at the "+
			"labels over the Frobenius for c = 1, which are the fibres window_leaf_labels(𝒲, c) "+
			"(WindowLeafLabelsDef, WindowLeafClassDef); exp(Y.candidate(g, 1)) is difference_scale(Y, g) "+
			"(DifferenceScaleDef), and the difference of the cuts is zero on the leaf 0 and the offset on "+
			"a far leaf (FillerCutDef). In packet_test the marker m is the windows m · batch + j "+
			"(PacketTestDef): leg the leaf, which the frame taps at the origin as the variable of the leaf "+
			"(PacketShadowExists, PacketFrameDef, PacketShadowDef), number the image under the label of "+
			"the decoded letter at the coordinate j, denominator 1, type and sector the leaf's, band the "+
			"marker's band times the share of the leaf and the slack, top the marker top. In the pile the "+
			"window keeps its shape at the leg and variable of the block of ν (PacketPileDef, "+
			"WindowTestPileDef, WindowTestJoinDef); window_test_scale multiplies the top by s and leaves "+
			"the site at the origin (WindowTestScaleDef), and the band test has no mask and keeps every "+
			"window of the difference test (DifferenceBandTestDef, DifferenceTableDef, WindowTestTapsDef). "+
			"Its probe is the window probe of the profile (WindowTestProbeDef, WindowTestProfileDef), "+
			"which on the rectangle of the window is max(0, s times the marker top + rescaled_valuation(V, "+
			"Z, 1) / ξ(1)) and zero off it. The valuation is zero (RescaledValuationOne), and here 0 ≤ s "+
			"is read: the marker top is not negative (CalibrationMarkerTopDef), so the maximum is s times "+
			"the marker top and the profile is the rectangle of the card. Its argument reads the leg's "+
			"tap, the variable of the leaf, through the number (WindowTestArgumentDef). The band test is a "+
			"test over the host (DifferenceBandTestOn, the host Galois by DoubleWindowOnDef and the "+
			"hypothesis on e and I its premise), so every reading is a probe of the limit with an "+
			"admissible argument (WindowTestReadingsOn); the rescaled system is a limit system "+
			"(RescaledSystemOn, WindowSystemLimit) in which the body of the test is a context at almost "+
			"every index (WindowTestBodyContext); and WindowTestReadingsSupplied gives the supply of the "+
			"reading by the read body (WindowTestReadBodyDef, WindowSuppliedDef), its argument read at the "+
			"variables of the test, where the variable of the leaf lies."),
})}

// JetBandNearOutputJet — at every large calibration integer, in a rescaled
// limit system of scale κ read from a reference place O above the prime q
// through conjugations σ over the host, with the integers of the host modulo
// q^L' coded by ρ: for a pair α and a coordinate j, a label γ of the fibre of
// the leaf class c, and a band (l, h) inside the current band of the leaves
// marked by c dilated by q, the near output of the pair, as a value of the
// rings Q tapped at the depth of the pair, carries at the label γ the jet of
// order 1 for c = 0 and the number of far leaves for c = 1 of the window at
// the depth of the pair raised by ζ ≤ u on the band (l, h) read at frequencies
// q times higher, provided the raised depth stays below s times the marker top
// divided by 3 to the depth of the tree plus one, s being the factor of the
// floor, and the frame's length admits the order and the energy. The packet of every word with the letter c at g
// carries the jet of its markers on its output (MarkedLeavesSupply, in the
// read body by JetBandFrameExtension and JetBandMarkerWindowsSupplied), the
// output of the pair with the letter c is a ±1 combination of those outputs
// (ArithmeticJetScalars), the join with the tap of the output at the depth of
// the pair raises the floor and the window lowers to the band
// (ArithmeticJetFloor, ArithmeticJetProbe), and for c = 1 the near output is
// the far output plus the difference of the pair, tapped at the depth plus u,
// which supplies every window of top at most that depth.
var JetBandNearOutputJet = jetBandNearOutputJetThm{family.Add(registry.ProofEntry{
	Name: "JetBandNearOutputJet",
	Key:  "prop_5b51267aa172e84f",
	Reading: "Three things are stated of the near output of the pair α at the coordinate j, " +
		"coded by ρ, in the read body of the band test, its body with all its readings attached: it " +
		"is an admissible value of the root type in the additive groups of the rings Q; its tap at " +
		"the floor, s times the depth of the near row plus t, is supplied; and so is its jet at the " +
		"label γ of the window from the floor to ζ above it on the band (l, h) read at frequencies q " +
		"times higher, of order one for c = 0 and the number of far leaves for c = 1. The two cases " +
		"are the two CONDs of the height bound of JetBandSupply: the near markers pay for a band " +
		"inside the near band at the scale of the stage, dilated by q, and the far markers for a " +
		"band inside the far band. The window is the one JetWindowFromConjugateJet reads at " +
		"frequencies q times higher, so its band is (l, h) divided by q. 0 ≤ t keeps the floor at or " +
		"above zero, the floor of the jets of the marked leaves, and ζ ≤ u is read in the far case " +
		"alone, the difference of the pair being tapped u above the pair. The length L' grows with " +
		"s: the energy of the marker windows is 2 h τ ≤ n κ log q with τ = s times the marker top, " +
		"and the order plus n must fit below L'; in the near case these bounds are the far case's, " +
		"more than it needs. The limit system is read by the cards of the frame and of the markers, " +
		"the jet frame carrying a system of its own scales. At ζ = 0 the window is its floor.",
	Deps: []registry.EntryLike{
		JetBandFrameExtension,
		JetBandMarkerWindowsSupplied,
		DifferenceOutputVector,
		DifferenceDepthBounds,
		DifferenceBandTestOn,
		marked_system.MarkedLeavesSupply,
		marked_system.PacketShadowExists,
		marked_system.LiteralCodeInjective,
		arithmetic_jet.ArithmeticJetScalars,
		arithmetic_jet.ArithmeticJetFloor,
		arithmetic_jet.ArithmeticJetProbe,
		probe_limit.ProbeLimitJoinSupply,
		probe_limit.ProbeLimitOrderSupply,
		probe_limit.ProbeLimitTapImageSupplied,
		window_product_formula.WindowTestLegsSupplied,
		window_product_formula.WindowTestLegGroups,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{
			"double_window_on(𝒲)",
		},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀q:num. " +
			"∀ϑ:(num → real). " +
			"∀V:set(set(num)). " +
			"∀Z:(num → window_system(D)). " +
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
			"∀κ:real. " +
			"∀O:set(complex). " +
			"∀σ:(prod(num, D) → permutation(complex)). " +
			"∀L' m n:num. " +
			"∀Q:(prod(num, D) → ring_ops(num)). " +
			"∀ρ:(prod(num, D) → complex → num). " +
			"∀c:num. " +
			"∀γ:permutation(complex). " +
			"∀α j:num. " +
			"∀l h ζ:real. " +
			"    G₀ ≤ G ∧ " +
			"    rescaled_limit_system(H, q, ϑ, V, Z) ∧ " +
			"    difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ " +
			"    (∀i:num. " +
			"        i < J ⇒ e(i) ∈ nf_group(𝒲.host).carrier ∧ &0 < fst(I(i)) ∧ fst(I(i)) < snd(I(i))) ∧ " +
			"    1 ≤ g ∧ " +
			"    &0 < s ∧ " +
			"    &0 ≤ t ∧ " +
			"    jet_frame_on(H, jet_frame_of(Z, V, κ, q, O, 𝒲.host, σ)) ∧ " +
			"    arithmetic_quotient(rescaled_system(V, Z).filter, 𝒲.host, q, L', Q, ρ) ∧ " +
			"    ((c = 0 ∧ " +
			"            γ ∈ window_leaf_labels(𝒲, 0) ∧ " +
			"            h < difference_scale(Y, g) * exp(𝒲.width) * &q ∧ " +
			"            difference_scale(Y, g) * &q < l) ∨ " +
			"        (c = 1 ∧ " +
			"            γ ∈ window_leaf_labels(𝒲, 1) ∧ " +
			"            h < difference_scale(Y, g) * exp(𝒲.offset + 𝒲.width) * &q ∧ " +
			"            difference_scale(Y, g) * exp(𝒲.offset) * &q < l)) ∧ " +
			"    l < h ∧ " +
			"    α < 2 ^ (G - 1) ∧ " +
			"    j < calibration_batch(G) ∧ " +
			"    &0 ≤ ζ ∧ " +
			"    ζ ≤ u ∧ " +
			"    s * " +
			"    tensor_depth(G, " +
			"        λq:num. 2, " +
			"        calibration_depth(G), " +
			"        difference_rise(g - 1), " +
			"        difference_word(g, α, 0)) + " +
			"    t + " +
			"    ζ ≤ " +
			"    s * calibration_marker_top(G) / &3 ^ (window_tree_depth(𝒲.offset) + 1) ∧ " +
			"    0 < n ∧ " +
			"    window_far_leaves(𝒲.offset) + 1 + n ≤ L' + 1 ∧ " +
			"    L' < m ∧ " +
			"    n ≤ q ^ (m - L') ∧ " +
			"    &2 * (difference_scale(Y, g) * exp(𝒲.offset + 𝒲.width)) * (s * calibration_marker_top(G)) ≤ " +
			"    &n * (κ * log(&q)) ⇒ " +
			"    probe_limit_argument(rescaled_system(V, Z).filter, " +
			"        window_test_read_body(V, " +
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
			"                s, " +
			"                β, " +
			"                t, " +
			"                u, " +
			"                J, " +
			"                e, " +
			"                I, " +
			"                z)), " +
			"        λw:prod(num, D). additive_group(Q(w)), " +
			"        λw:prod(num, D). root_sector(calibration_pitch(G)), " +
			"        λw:prod(num, D). λy:(num → num). " +
			"            ρ(w, difference_output(𝒲.host, Θ, 𝒲.offset, G, δ, μ, P, g, α, 0, y, j))) ∧ " +
			"    window_supplied(rescaled_system(V, Z), " +
			"        window_test_read_body(V, " +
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
			"                s, " +
			"                β, " +
			"                t, " +
			"                u, " +
			"                J, " +
			"                e, " +
			"                I, " +
			"                z)), " +
			"        λw:prod(num, D). " +
			"            probe_tap(window_field(rescaled_system(V, Z), w), " +
			"                additive_group(Q(w)), " +
			"                root_sector(calibration_pitch(G)), " +
			"                depth_site(s * " +
			"                    tensor_depth(G, " +
			"                        λq:num. 2, " +
			"                        calibration_depth(G), " +
			"                        difference_rise(g - 1), " +
			"                        difference_word(g, α, 0)) + " +
			"                    t)), " +
			"        λw:prod(num, D). λy:(num → num). " +
			"            ρ(w, difference_output(𝒲.host, Θ, 𝒲.offset, G, δ, μ, P, g, α, 0, y, j))) ∧ " +
			"    window_supplied(rescaled_system(V, Z), " +
			"        window_test_read_body(V, " +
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
			"                s, " +
			"                β, " +
			"                t, " +
			"                u, " +
			"                J, " +
			"                e, " +
			"                I, " +
			"                z)), " +
			"        arithmetic_jet(jet_frame_of(Z, V, κ, q, O, 𝒲.host, σ), " +
			"            L', " +
			"            m, " +
			"            Q, " +
			"            ρ, " +
			"            γ, " +
			"            0, " +
			"            COND(c = 0, 1, window_far_leaves(𝒲.offset)), " +
			"            root_sector(calibration_pitch(G)), " +
			"            s * " +
			"            tensor_depth(G, " +
			"                λq:num. 2, " +
			"                calibration_depth(G), " +
			"                difference_rise(g - 1), " +
			"                difference_word(g, α, 0)) + " +
			"            t, " +
			"            λξ:(num → real). " +
			"                window_rectangle(s * " +
			"                    tensor_depth(G, " +
			"                        λq:num. 2, " +
			"                        calibration_depth(G), " +
			"                        difference_rise(g - 1), " +
			"                        difference_word(g, α, 0)) + " +
			"                    t, " +
			"                    s * " +
			"                    tensor_depth(G, " +
			"                        λq:num. 2, " +
			"                        calibration_depth(G), " +
			"                        difference_rise(g - 1), " +
			"                        difference_word(g, α, 0)) + " +
			"                    t + " +
			"                    ζ, " +
			"                    {ξ:num → real | " +
			"                        ξ ∈ momentum_cone(root_sector(calibration_pitch(G))) ∧ " +
			"                        l ≤ ξ(1) ∧ " +
			"                        ξ(1) ≤ h}, " +
			"                    λk:num. &q * ξ(k))), " +
			"        λw:prod(num, D). λy:(num → num). " +
			"            ρ(w, difference_output(𝒲.host, Θ, 𝒲.offset, G, δ, μ, P, g, α, 0, y, j)))",
	},
		"The host is a Galois number field (DoubleWindowOnDef); take G₀ past the thresholds of the cards "+
			"cited, at (𝒲, F) or at (𝒲.host, 𝒲.offset). Write C for the read body of the band test "+
			"(WindowTestReadBodyDef). Instantiate MarkedLeavesSupply at each word ν with the letter c at g: "+
			"E the host, x the offset, the packet P(ν), the frame, the quotient, s, τ = s times the marker "+
			"top, the label γ, A the leaves marked by c, its band the current band of those leaves — (κ', κ' "+
			"e^width) or (κ' e^offset, κ' e^(offset + width)) with κ' = difference_scale(Y, g) — the context "+
			"C and u the shift of the block of ν: JetBandFrameExtension is its extension hypothesis and "+
			"JetBandMarkerWindowsSupplied its leaf windows; it gives the jet of order card(A) from the floor "+
			"0 to τ / 3^(depth + 1) on the current band on ρ(w, pile_output(…, ν, y, j)), the pull along the "+
			"shift being pile_output's inner assignment (PileOutputDef). The outputs are admissible values "+
			"of C of the root type in the additive group of Q, which for the near output of the pair is the "+
			"first claim. C keeps the variables of the test, with their alphabets and sectors, before the "+
			"seeds of its readings (ProbeListAttachDef, ProbeAttachDef), so an assignment of C takes values "+
			"in the alphabets of the test on the variables of the test: there the output of a pair is a "+
			"vector of a batch of integers of the host, and the output reads those variables alone "+
			"(DifferenceOutputVector), so ρ carries its coordinates into Q (ArithmeticQuotientDef). The "+
			"output of a packet is a function of the tap of the root leg of its frame, an argument of the "+
			"root type (PacketShadowExists, PacketFrameDef, PacketShadowDef), so the output of a word, and "+
			"every function of the outputs of the words, reads the variables of the root type alone "+
			"(ConeTypeDef). The output of the pair with the letter c is the module_sum over the words of the "+
			"tensor coefficient, which is 0 or ±1 and zero off the words with that letter at g, times the "+
			"pile output (DifferenceOutputDef, TensorRowDef, TensorCoefficientDef, DifferenceRowsDef): "+
			"ArithmeticJetScalars carries the jet through the sum and the integer scalars, each output "+
			"tapped at the floor 0, its tap being below its jet (ArithmeticJetProbe) and so supplied "+
			"(ProbeLimitOrderSupply). The row of the output is a leg of the test, tapping the letter of the "+
			"output at s times the depth of the pair plus t (DifferenceLetterDef, DifferenceTopDef). "+
			"WindowTestLegGroups gives a finite abelian group on the values of the leg, with a type of its "+
			"own; the letter is first shown again as an argument of the root type, being a function of the "+
			"outputs of the packets, and WindowTestLegsSupplied at the root sector, the band test being a "+
			"test over the host (DifferenceBandTestOn), then supplies the tap of the letter in that group. "+
			"The value in Q is a function of the letter, the literal code telling the vectors of a batch "+
			"apart (LiteralCodeInjective), so ProbeLimitTapImageSupplied passes from the tap of the letter "+
			"to the tap of the value in the additive group of Q at the same site: the second claim. Here 0 ≤ "+
			"t is read: with 0 < s and the depth of a row at least calibration_depth(G), which is not "+
			"negative (DifferenceDepthBounds, CalibrationDepthDef), the floor s times the depth plus t is at "+
			"or above zero, the floor of the jet of the marked leaves, as the join law of ArithmeticJetFloor "+
			"asks. The join of that jet with the tap at the floor is then the jet at that floor of the "+
			"window raised to it (ArithmeticJetFloor), supplied with both (ProbeLimitJoinSupply), and the "+
			"window of the conclusion lies pointwise below it — its band (l, h) divided by q lies inside the "+
			"current band and its top below τ / 3^(depth + 1) — so its jet is below (the max law of "+
			"ArithmeticJetProbe) and supplied (ProbeLimitOrderSupply). For c = 1 the near output is the far "+
			"output plus the row difference_word(g, α, 0) of difference_rows(g), the difference of the pair, "+
			"a leg of the test tapped u above the floor, whose letter passes to its value in Q as the letter "+
			"of a row does; the tap at a height supplies the jet of every window at most that height "+
			"(ArithmeticJetProbe), and ζ ≤ u, so the difference carries the same jet and the sum "+
			"(ArithmeticJetScalars) gives the near output. The depths of the two rows of a pair agree, their "+
			"digits before g being those of α."),
})}

// JetBandWindowsSupplied — at every large calibration integer and beyond some
// dilation, in every rescaled limit system at the scale of the stage, at an
// unramified prime q, that induces a set W modulo which φ acts on the integers
// of the host as the q-th power, each auxiliary window of the test on the
// bands at the tops the jets supply is supplied in the limit by the read body
// of the test with those windows at their floors: at a zero top by that test's
// own readings, at a positive top by the jet of the near output of the
// window's pair at the label φ⁻¹σ, whose conjugate by φ reads the window.
var JetBandWindowsSupplied = jetBandWindowsSuppliedThm{family.Add(registry.ProofEntry{
	Name: "JetBandWindowsSupplied",
	Key:  "prop_e58794bb7e06d154",
	Reading: "At every large calibration integer and beyond some dilation the jets of the " +
		"markers supply each auxiliary window: with the array and the bands as in JetBandSupply, a " +
		"set W and an element φ of the group of the host that acts on its integers as the q-th " +
		"power modulo W, W not being asked to be a prime above q, there are a G₀ and, for G ≥ G₀, " +
		"a ρ₀ independent of the system, such that for ρ ≥ ρ₀ and every rescaled limit system at " +
		"q, at the scale of the stage, that induces W, each reading of the test past the windows " +
		"of the difference test, a window at the top z(i), is supplied in the limit by the read " +
		"body of the test with the windows at their floors, its body with all its readings attached.",
	Build: family.Sections(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{
			"double_window_on(𝒲)",
		},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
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
			"    difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ " +
			"    1 ≤ g ∧ " +
			"    σ ∈ nf_group(𝒲.host).carrier ∧ " +
			"    nf_unramified(𝒲.host, q) ∧ " +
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
			"        ρ₀ ≤ ρ ∧ " +
			"        rescaled_limit_system(H, q, λb:num. difference_scale(Y, g) / &b, V, Z) ∧ " +
			"        window_system_induces(𝒲.host, W, rescaled_system(V, Z)) ⇒ " +
			"        ∀k:num. " +
			"            window_test_masks(difference_band_test(𝒲.host, " +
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
			"                    ρ, " +
			"                    λn:num. ρ, " +
			"                    &0, " +
			"                    &1, " +
			"                    J, " +
			"                    λi:num. σ, " +
			"                    I, " +
			"                    z)) + " +
			"            window_test_windows(difference_test(𝒲.host, " +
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
			"                    ρ, " +
			"                    λn:num. ρ, " +
			"                    &0, " +
			"                    &1)) ≤ " +
			"            k ∧ " +
			"            k < " +
			"            window_test_masks(difference_band_test(𝒲.host, " +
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
			"                    ρ, " +
			"                    λn:num. ρ, " +
			"                    &0, " +
			"                    &1, " +
			"                    J, " +
			"                    λi:num. σ, " +
			"                    I, " +
			"                    z)) + " +
			"            window_test_windows(difference_band_test(𝒲.host, " +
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
			"                    ρ, " +
			"                    λn:num. ρ, " +
			"                    &0, " +
			"                    &1, " +
			"                    J, " +
			"                    λi:num. σ, " +
			"                    I, " +
			"                    z)) ⇒ " +
			"            probe_limit_supplied(rescaled_system(V, Z).filter, " +
			"                window_field(rescaled_system(V, Z)), " +
			"                window_valuation(rescaled_system(V, Z)), " +
			"                window_price(rescaled_system(V, Z)), " +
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
			"                        ρ, " +
			"                        λn:num. ρ, " +
			"                        &0, " +
			"                        &1, " +
			"                        J, " +
			"                        λi:num. σ, " +
			"                        I, " +
			"                        λi:num. &0)), " +
			"                λw:prod(num, num). " +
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
			"                            ρ, " +
			"                            λn:num. ρ, " +
			"                            &0, " +
			"                            &1, " +
			"                            J, " +
			"                            λi:num. σ, " +
			"                            I, " +
			"                            z), " +
			"                        w, " +
			"                        k), " +
			"                λw:prod(num, num). λx:(num → num). " +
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
			"                            ρ, " +
			"                            λn:num. ρ, " +
			"                            &0, " +
			"                            &1, " +
			"                            J, " +
			"                            λi:num. σ, " +
			"                            I, " +
			"                            z), " +
			"                        w, " +
			"                        k, " +
			"                        cone_assignment_pull(window_test_arity(difference_band_test(𝒲.host, " +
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
			"                                    ρ, " +
			"                                    λn:num. ρ, " +
			"                                    &0, " +
			"                                    &1, " +
			"                                    J, " +
			"                                    λi:num. σ, " +
			"                                    I, " +
			"                                    z)), " +
			"                            λi:num. i, " +
			"                            x)))",
		// After «height», the entries are written over the names the proof fixes — the array, the bands
		// and the system, the window k with its band i, pair α and coordinate j, the place O with its
		// conjugations τ, the integer n₀ and the coding ϱ — and are spelled by the claims of the proof alone.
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
			{Name: "words", Text: "tensor_words(G, λs:num. 2)"},
			{Name: "depth", Text: "tensor_depth(G, " +
				"    λs:num. 2, " +
				"    calibration_depth(G), " +
				"    difference_rise(g - 1), " +
				"    difference_word(g, α, 0))"},
			{Name: "floor", Text: "ρ * «depth» + &0"},
			{Name: "rect", Text: "{ξ:num → real | " +
				"    ξ ∈ momentum_cone(root_sector(calibration_pitch(G))) ∧ fst(I(i)) ≤ ξ(1) ∧ ξ(1) ≤ snd(I(i))}"},
			{Name: "window", Text: "window_rectangle(«floor», «floor» + z(i), «rect»)"},
			{Name: "dilated", Text: "λξ:(num → real). «window»(λs:num. &q * ξ(s))"},
			{Name: "frame", Text: "jet_frame_of(Z, V, difference_scale(Y, g), q, O, 𝒲.host, τ)"},
			{Name: "length", Text: "2 * window_far_leaves(𝒲.offset) + n₀ + 1"},
			{Name: "layers", Text: "window_far_leaves(𝒲.offset) + n₀ + 1"},
			{Name: "root", Text: "«length» + «layers»"},
			{Name: "pull", Text: "cone_assignment_pull(«tops».arity, λs:num. s)"},
			{Name: "argument", Text: "λw:prod(num, num). λx:(num → num). " +
				"    window_test_argument(V, Z, «tops», w, k, «pull»(x))"},
			{Name: "pile", Text: "pile_output(𝒲.host, Θ, 𝒲.offset, G, δ, μ, P)"},
			{Name: "letter", Text: "λy:(num → num). " +
				"    tensor_letter(𝒲.host, " +
				"        G, " +
				"        F, " +
				"        λs:num. 2, " +
				"        L, " +
				"        difference_rows(g - 1), " +
				"        difference_word(g, α, 0), " +
				"        λν:num. COND(ν < «words», «pile»(ν, y), λs:num. complex_of_real(&0)))"},
			{Name: "output", Text: "difference_output(𝒲.host, Θ, 𝒲.offset, G, δ, μ, P, g, α, 0)"},
			{Name: "code", Text: "λw:prod(num, num). λy:(num → num). ϱ(w, «output»(y, j))"},
			{Name: "class", Text: "λw:prod(num, num). λt:complex. " +
				"    window_quotient_map(rescaled_system(V, Z), " +
				"        q, " +
				"        «length», " +
				"        w, " +
				"        window_residue(rescaled_system(V, Z), " +
				"            w, " +
				"            window_constant(rescaled_system(V, Z), w, permutation_map(σ, t))))"},
			{Name: "classes", Text: "{w:prod(num, num) | " +
				"    ∀t t':complex. " +
				"        t ∈ nf_integers(𝒲.host).carrier ∧ " +
				"        t' ∈ nf_integers(𝒲.host).carrier ∧ " +
				"        ϱ(w, t) = ϱ(w, t') ⇒ " +
				"        «class»(w, t) = «class»(w, t')}"},
			{Name: "reduces", Text: "{w:prod(num, num) | " +
				"    ∀e:(num → num). ∀t:complex. " +
				"        e ∈ cone_assignments(window_test_read_body(V, Z, «floors», w)) ∧ " +
				"        t ∈ nf_integers(𝒲.host).carrier ∧ " +
				"        ϱ(w, t) = «code»(w, e) ⇒ " +
				"        window_quotient_map(rescaled_system(V, Z), q, «length», w, «argument»(w, e)) = " +
				"        «class»(w, t)}"},
		},
	}, func(ctx *Script, headline string) *GoalStackNode {
		// At one index and one assignment: where integers of one code have σ-conjugates of one class, an
		// assignment of the read body on which the near output of the pair has the code of an integer t
		// reads the window k at the class of the σ-conjugate of t.
		readsConjugate := ctx.Lemma(Statement{
			Binders: "∀𝒲:double_window. " +
				"∀F:set(num). " +
				"∀Θ:set(real). " +
				"∀V:set(set(num)). " +
				"∀G:num. " +
				"∀δ:complex. " +
				"∀μ:(num → num → num → complex). " +
				"∀P:(num → tree_packet). " +
				"∀g L a J:num. " +
				"∀σ:permutation(complex). " +
				"∀I:(num → prod(real, real)). " +
				"∀z:(num → real). " +
				"∀q:num. " +
				"∀ρ:real. " +
				"∀Z:(num → window_system(num)). " +
				"∀k n₀:num. " +
				"∀ϱ:(prod(num, num) → complex → num). " +
				"∀α j:num. " +
				"∀w:prod(num, num). " +
				"∀e:(num → num). " +
				"∀t:complex.",
			Hypotheses: []string{
				"nf_host(𝒲.host)",
				"α < 2 ^ (G - 1)",
				"j < calibration_batch(G)",
				"∀y:(num → num). " +
					"    (∀v:num. v < «tops».arity ⇒ y(v) ∈ «tops».alphabet(v)) ⇒ " +
					"    (λv:num. «output»(y, v)) ∈ batch_vectors(𝒲.host, calibration_batch(G)) ∧ " +
					"    (∀x:(num → num). " +
					"        (∀v:num. v < «tops».arity ⇒ x(v) = y(v)) ⇒ ∀v:num. «output»(x, v) = «output»(y, v))",
				"∀y:(num → num). " +
					"    window_test_argument(V, Z, «tops», w, k, y) = " +
					"    window_residue(rescaled_system(V, Z), " +
					"        w, " +
					"        window_constant(rescaled_system(V, Z), " +
					"            w, " +
					"            permutation_map(σ, literal_vector(𝒲.host, calibration_batch(G), «letter»(y), j))))",
				"w ∈ «classes»",
				"e ∈ cone_assignments(window_test_read_body(V, Z, «floors», w))",
				"t ∈ nf_integers(𝒲.host).carrier",
				"ϱ(w, t) = «code»(w, e)",
			},
			Conclusion: "window_quotient_map(rescaled_system(V, Z), q, «length», w, «argument»(w, e)) = " +
				"«class»(w, t)",
		}, func(
			arg *Argument,
			𝒲 *Expr[DoubleWindow],
			F *Expr[Set[Nat]],
			Θ *Expr[Set[Real]],
			V *Expr[Set[Set[Nat]]],
			G *Expr[Nat],
			δ *Expr[Complex],
			μ *Expr[Fun3[Nat, Nat, Nat, Complex]],
			P *Arrow[Nat, TreePacket],
			g, L, a, J *Expr[Nat],
			σ *Expr[Permutation[Complex]],
			I *Arrow[Nat, Prod[Real, Real]],
			z *Arrow[Nat, Real],
			q *Expr[Nat],
			ρ *Expr[Real],
			Z *Arrow[Nat, WindowSystem[Nat]],
			k, n0 *Expr[Nat],
			ϱ *Arrow2[Prod[Nat, Nat], Complex, Nat],
			α, j *Expr[Nat],
			w *Expr[Prod[Nat, Nat]],
			e *Arrow[Nat, Nat],
			t *Expr[Complex],
			hostOn, pairBelow, coordinateBelow, vectors, reads, sameClass, eIn, tIn, coded Fact,
		) {
			host := arg.TermAs[FieldOps[Complex]]("𝒲.host")
			offset := arg.TermAs[Real]("𝒲.offset")
			batch := arg.TermAs[Nat]("calibration_batch(G)")
			atFloors := arg.TermAs[WindowTest]("«floors»")
			pulled := arg.TermAs[Fun[Nat, Nat]]("«pull»(e)")
			pairRaise := arg.TermAs[Real]("&0")
			differenceRaise := arg.TermAs[Real]("&1")
			shared := arg.Have(
				"the tests at the tops and at the floors have the same variables with the same alphabets",
				"«tops».arity = «floors».arity ∧ «tops».alphabet = «floors».alphabet",
				By(At(
					DifferenceBandTestRaises,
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
					arg.TermAs[Fun[Nat, Real]]("λs:num. ρ"),
					pairRaise,
					differenceRaise,
					pairRaise,
					differenceRaise,
					J,
					arg.TermAs[Fun[Nat, Permutation[Complex]]]("λs:num. σ"),
					I,
					z,
					arg.TermAs[Fun[Nat, Real]]("λs:num. &0"))))
			restricted := arg.Have(
				"the restriction of e to the variables of the test is "+
					"an assignment of the body of the test at the floors",
				"«pull»(e) ∈ cone_assignments(window_test_body(window_field(rescaled_system(V, Z), w), «floors»))",
				By(eIn, shared, At(window_product_formula.WindowTestAttachedAssignments, V, Z, atFloors, w, e)))
			indexed := arg.Have(
				"so a function on the variables of the test with values in their alphabets",
				"«pull»(e) ∈ indexed_functions({v:num | v < «floors».arity}, λs:num. 0, «floors».alphabet)",
				By(
					restricted,
					At(
						window_product_formula.WindowTestBodyShape,
						arg.Term("window_field(rescaled_system(V, Z), w)"),
						atFloors)))
			alphabets := arg.Have(
				"on the variables of the test the values of e lie in the alphabets",
				"∀v:num. v < «tops».arity ⇒ «pull»(e, v) ∈ «tops».alphabet(v)",
				Derive(func(b *Argument) {
					v := b.FixAs[Nat]("v")
					below := b.Assume()
					variable := b.Have(
						"v is a variable of the test at the floors",
						"v ∈ {v:num | v < «floors».arity}",
						BySets(below, shared))
					b.Show(
						"an indexed function takes its values in the indexed sets",
						By(
							indexed,
							variable,
							shared,
							indexed_functions.IndexedFunctionsCoordinate.At(
								b.TermAs[Set[Nat]]("{v:num | v < «floors».arity}"),
								b.TermAs[Fun[Nat, Nat]]("λs:num. 0"),
								b.TermAs[Fun[Nat, Set[Nat]]]("«floors».alphabet"),
								v,
								pulled)))
				}))
			vector := arg.Conjuncts(
				GroupPremises(alphabets, vectors.At(pulled)),
				"the outputs of the pair at the restriction of e form a batch vector",
				"and depend on the restriction alone")
			batchVector, restrictionAlone := vector[0], vector[1]
			local := arg.Have(
				"the output of the pair at e is its output at the restriction",
				"«output»(e, j) = «output»(«pull»(e), j)",
				By(restrictionAlone.At(e), cone_context.ConeAssignmentPullDef))
			summands := arg.Have(
				"summed over the words, the entries of the letter are the outputs of the row",
				"∀v:num. "+
					"    module_sum(complex_add, "+
					"        &0, "+
					"        {ν:num | ν < «words»}, "+
					"        λν:num. "+
					"            tensor_coefficient(G, "+
					"                λs:num. 2, "+
					"                difference_rows(g - 1), "+
					"                difference_word(g, α, 0), "+
					"                ν) * "+
					"            COND(ν < «words», «pile»(ν, «pull»(e)), λs:num. complex_of_real(&0))(v)) = "+
					"    module_sum(complex_add, "+
					"        &0, "+
					"        {ν:num | ν < «words»}, "+
					"        λν:num. "+
					"            tensor_coefficient(G, "+
					"                λs:num. 2, "+
					"                difference_rows(g - 1), "+
					"                difference_word(g, α, 0), "+
					"                ν) * "+
					"            «pile»(ν, «pull»(e), v))",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("v")
					b.Show(
						"sums of termwise equal summands agree",
						BySets(
							finite_sum.ModuleSumCongruence.At(
								b.TermAs[Fun2[Complex, Complex, Complex]]("complex_add"),
								b.TermAs[Complex]("&0"),
								b.TermAs[Set[Nat]]("{ν:num | ν < «words»}"),
								b.TermAs[Fun[Nat, Complex]](
									"λν:num. "+
										"    tensor_coefficient(G, λs:num. 2, difference_rows(g - 1), difference_word(g, α, 0), ν) * "+
										"    COND(ν < «words», «pile»(ν, «pull»(e)), λs:num. complex_of_real(&0))(v)"),
								b.TermAs[Fun[Nat, Complex]](
									"λν:num. "+
										"    tensor_coefficient(G, λs:num. 2, difference_rows(g - 1), difference_word(g, α, 0), ν) * "+
										"    «pile»(ν, «pull»(e), v)"))))
				}))
			letterCode := arg.Have(
				"the letter of the pair's row at the restriction is the literal code of the output vector",
				"«letter»(«pull»(e)) = literal_code(𝒲.host, calibration_batch(G), λv:num. «output»(«pull»(e), v))",
				Simp(Fwd(tensor_array.TensorLetterDef), Fwd(DifferenceOutputDef), Fwd(tensor_array.TensorRowDef)),
				By(pairBelow, At(DifferenceWordBelow, G, g, α), summands))
			decoded := arg.Have(
				"so the literal vector of that letter at the coordinate j is the output of the pair at e",
				"literal_vector(𝒲.host, calibration_batch(G), «letter»(«pull»(e)), j) = «output»(e, j)",
				By(
					hostOn,
					batchVector,
					letterCode,
					local,
					At(
						marked_system.LiteralVectorOfCode,
						host,
						batch,
						arg.TermAs[Fun[Nat, Complex]]("λv:num. «output»(«pull»(e), v)"))))
			integers := arg.Have(
				"the outputs of the pair are integers of the host",
				"∀v:num. v < calibration_batch(G) ⇒ «output»(«pull»(e), v) ∈ nf_integers(𝒲.host).carrier",
				BySets(batchVector, marked_system.BatchVectorsDef))
			outputInt := arg.Have(
				"the output of the pair at e is an integer of the host with the code of t",
				"«output»(e, j) ∈ nf_integers(𝒲.host).carrier ∧ ϱ(w, «output»(e, j)) = ϱ(w, t)",
				By(integers.At(j), coordinateBelow, local, coded))
			valueIs := arg.Have(
				"the argument of the window at e is the residue of the σ-conjugate of that output",
				"«argument»(w, e) = "+
					"window_residue(rescaled_system(V, Z), "+
					"    w, "+
					"    window_constant(rescaled_system(V, Z), w, permutation_map(σ, «output»(e, j))))",
				By(reads.At(pulled), decoded))
			arg.Show(
				"integers of one code have conjugates of one class",
				By(sameClass, tIn, outputInt, valueIs))
		})
		return ctx.Theorem(headline, func(
			arg *Argument,
			𝒲 *Expr[DoubleWindow],
			F *Expr[Set[Nat]],
			double Fact,
		) {
			host := arg.TermAs[FieldOps[Complex]]("𝒲.host")
			offset := arg.TermAs[Real]("𝒲.offset")
			treeDepth := arg.TermAs[Nat]("window_tree_depth(𝒲.offset)")
			farLeaves := arg.TermAs[Nat]("window_far_leaves(𝒲.offset)")
			zero := arg.TermAs[Nat]("0")
			one := arg.TermAs[Nat]("1")
			two := arg.TermAs[Nat]("2")
			hostGalois := arg.Have(
				"the host is a Galois number field",
				"nf_galois(𝒲.host)",
				By(double, double_window.DoubleWindowOnDef, number_field_places.NfGaloisTowerDef))
			// The thresholds of the jets of the near outputs, of the band tests as marker tests, of the
			// calibration scales and of the integrality of the outputs.
			_, nearJet := arg.Unpack(GroupPremises(double, At(JetBandNearOutputJet, 𝒲, F)), "G₁")
			_, bandsOn := arg.Unpack(GroupPremises(hostGalois, DifferenceBandTestOn.At(𝒲, F)), "G₂")
			_, scales := arg.Unpack(marked_system.CalibrationScalesOrdered.At(treeDepth, two), "G₃")
			_, outputs := arg.Unpack(GroupPremises(double, At(DifferenceOutputVector, 𝒲, F)), "G₄")
			arg.Take(arg.TermAs[Nat]("G₁ + G₂ + G₃ + G₄"))
			H := arg.Fix("H")
			Θ := arg.FixAs[Set[Real]]("Θ")
			V := arg.FixAs[Set[Set[Nat]]]("V")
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
				"G is past the thresholds",
				"the array",
				"the array is paired at a position g ≥ 1",
				"the colour σ is an automorphism of the host",
				"q is unramified in the host",
				"φ is an automorphism of the host",
				"φ raises every integer of the host to its q-th power modulo W",
				"the bands are positive and in order, with tops between zero, one and the heights the jets supply")
			past, array, position, colour, unramified, frobenius, congruence, bands :=
				parts[0], parts[1], parts[2], parts[3], parts[4], parts[5], parts[6], parts[7]
			thresholds := arg.Conjuncts(
				arg.Have(
					"so G is past each of them",
					"G₁ ≤ G ∧ G₂ ≤ G ∧ G₃ ≤ G ∧ G₄ ≤ G",
					ByArith(past)),
				"G is past the threshold of the jets",
				"of the band tests",
				"of the calibration scales",
				"and of the outputs")
			pastJets, pastBands, pastScales, pastOutputs :=
				thresholds[0], thresholds[1], thresholds[2], thresholds[3]
			calibrated := arg.Have(
				"the calibration scales are in order at G",
				"&3 ^ (window_tree_depth(𝒲.offset) + 1) * calibration_prefix_top(G) < "+
					"calibration_marker_top(G) ∧ "+
					"calibration_depth(G) + &G ^ 2 < calibration_prefix_top(G) ∧ "+
					"&G ^ 2 ≤ &calibration_batch(G)",
				ByArith(pastScales, scales.At(G)))
			gSquare := arg.Have(
				"G is at most its square",
				"&G ≤ &G ^ 2",
				Simp(Fwd(real_pow.OfNumPow)),
				ByArith(nat_order.LessEqSelfPow.At(G, two)))
			threePos := arg.Have(
				"the power of three is positive",
				"&0 < &3 ^ (window_tree_depth(𝒲.offset) + 1)",
				ByArith(
					real_pow.PowPos.At(arg.TermAs[Real]("&3"), arg.TermAs[Nat]("window_tree_depth(𝒲.offset) + 1"))))
			_, roomDef := arg.LetAs[Real](
				"D",
				"calibration_marker_top(G) / &3 ^ (window_tree_depth(𝒲.offset) + 1) - (calibration_depth(G) + &G)")
			roomPos := arg.Have(
				"the room D between the marker top over the power "+
					"of three and the greatest depth of a row is positive",
				"&0 < D",
				ByArith(roomDef, calibrated, gSquare, threePos))
			// ρ₀ is the inverse of the room: from ρ₀ on, ρ times the room is at least one, the greatest top.
			arg.Take(arg.TermAs[Real]("&1 / D"))
			ρ := arg.FixAs[Real]("ρ")
			Z := arg.FixAs[Fun[Nat, WindowSystem[Nat]]]("Z")
			system := arg.Conjuncts(
				arg.Assume(),
				"ρ is at least ρ₀",
				"Z is a rescaled limit system at q, at the scale of the stage",
				"and induces W")
			dilationBound, limitSystem, induces := system[0], system[1], system[2]
			k := arg.FixAs[Nat]("k")
			auxiliary := arg.Assume()
			// The terms the cites are read at: the scale of the stage and the rate of the system, the raises
			// and the colours of the two tests, and the parameters the tests and the array share.
			scale := arg.TermAs[Real]("difference_scale(Y, g)")
			rate := arg.TermAs[Fun[Nat, Real]]("λb:num. difference_scale(Y, g) / &b")
			rescaled := arg.TermAs[WindowSystem[Prod[Nat, Nat]]]("rescaled_system(V, Z)")
			residueRaise := arg.TermAs[Fun[Nat, Real]]("λs:num. ρ")
			pairRaise := arg.TermAs[Real]("&0")
			differenceRaise := arg.TermAs[Real]("&1")
			colours := arg.TermAs[Fun[Nat, Permutation[Complex]]]("λs:num. σ")
			zeroTops := arg.TermAs[Fun[Nat, Real]]("λs:num. &0")
			sector := arg.TermAs[Prod[Real, Real]]("root_sector(calibration_pitch(G))")
			batch := arg.TermAs[Nat]("calibration_batch(G)")
			pairCount := arg.TermAs[Nat]("2 ^ (G - 1)")
			atFloors := arg.TermAs[WindowTest]("«floors»")
			readBody := arg.Term("window_test_read_body(V, Z, «floors»)")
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
			raiseParams := []TermLike{L, a, ρ, residueRaise, pairRaise, differenceRaise}
			limitParams := []TermLike{H, q, rate, V, Z}
			prime := arg.Have(
				"q is prime",
				"nat_prime(q)",
				By(unramified, number_field_places.NfUnramifiedDef))
			hostOn := arg.Have(
				"the host is a number field host",
				"nf_host(𝒲.host)",
				By(hostGalois, number_field_places.NfGaloisDef))
			noMaskTops := At(DifferenceBandTestMasks, testParams...).At(J, colours, I, z)
			noMaskFloors := At(DifferenceBandTestMasks, testParams...).At(J, colours, I, zeroTops)
			count := arg.Have(
				"past the windows of the difference test the band test "+
					"has one window per band, pair and coordinate of the batch",
				"«tops».windows = «base».windows + J * 2 ^ (G - 1) * calibration_batch(G)",
				Simp(Fwd(DifferenceBandTestDef)),
				Basic())
			ranged := arg.Conjuncts(
				arg.Have(
					"a band test has no mask, so k is one of its windows, past the windows of the difference test",
					"«base».windows ≤ k ∧ k < «tops».windows",
					ByArith(auxiliary, noMaskTops)),
				"k is past the windows of the difference test",
				"and below the windows of the band test")
			pastBase, belowWindows := ranged[0], ranged[1]
			scalePos := arg.Have(
				"the scale of the stage is positive",
				"&0 < difference_scale(Y, g)",
				Simp(Fwd(DifferenceScaleDef)),
				By(real_exp_log.ExpPositive))
			rateAtScale := arg.Have(
				"the rate of the system at b, times b, is the scale",
				"∀b:num. 0 < b ⇒ &b * (difference_scale(Y, g) / &b) = difference_scale(Y, g)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("b")
					positive := b.Assume()
					b.Show(
						"b cancels against its inverse",
						ByArith(positive))
				}))
			O, τ, place := arg.Unpack2(
				GroupPremises(
					limitSystem, scalePos, rateAtScale, hostGalois, unramified, induces, frobenius, congruence,
					At(marked_system.JetFrameAtPrime, H, q, rate, scale, V, Z, host, W, φ)),
				"O", "τ")
			placed := arg.Conjuncts(
				place,
				"O is a valuation ring at q",
				"whose place meets the integers of the host in W",
				"whose Frobenius element is φ",
				"and the frame of the system over O with the conjugations τ is a jet frame")
			frobeniusAtPlace, frameOn := placed[2], placed[3]
			twoLeQ := arg.Have(
				"q is at least two",
				"2 ≤ q",
				By(prime, nat_prime.PrimeAtLeastTwo))
			logPos := arg.Have(
				"its logarithm is positive",
				"&0 < log(&q)",
				ByArith(twoLeQ, real_exp_log.LogPos))
			dilationPos := arg.Have(
				"the dilation is positive",
				"&0 < ρ",
				ByArith(dilationBound, roomPos))
			n0, archimedes := arg.Obtain(
				"an integer n₀ above the energy of the far band at "+
					"the marker top, in units of the scale times log q",
				"∃n:num. "+
					"    &2 * "+
					"    (difference_scale(Y, g) * exp(𝒲.offset + 𝒲.width)) * "+
					"    (ρ * calibration_marker_top(G)) / "+
					"    (difference_scale(Y, g) * log(&q)) ≤ "+
					"    &n",
				By(real_archimedean.ExistsNumAbove),
				Named("n₀"))
			length := arg.TermAs[Nat]("«length»")
			layers := arg.TermAs[Nat]("«layers»")
			root := arg.TermAs[Nat]("«root»")
			frame := arg.Term("«frame»")
			Q, ϱ, quotient := arg.Unpack2(arg.Have(
				"with M far leaves, the integers of the host modulo q to the length "+
					"2M + n₀ + 1 are coded (the modulus 1 is of a second coding, unread)",
				"∃Q:(prod(num, num) → ring_ops(num)). ∃ϱ:(prod(num, num) → complex → num). "+
					"    arithmetic_quotient(rescaled_system(V, Z).filter, 𝒲.host, q, «length», Q, ϱ)",
				By(
					limitSystem,
					hostGalois,
					unramified,
					At(two_slot_probe.ArithmeticModulusExists, H, q, rate, V, Z, length, one, host))))
			orders := arg.Conjuncts(
				arg.Have(
					"the length 2M + n₀ + 1, the M + n₀ + 1 layers and their sum, "+
						"the root index, leave room for the jets of the far leaves",
					"0 < «layers» ∧ "+
						"window_far_leaves(𝒲.offset) + 1 + «layers» ≤ «length» + 1 ∧ "+
						"«length» < «root» ∧ "+
						"«root» - «length» = «layers» ∧ "+
						"1 ≤ window_far_leaves(𝒲.offset)",
					ByArith(nat_order.PowPositive.At(two, treeDepth), double_window.WindowFarLeavesDef)),
				"there is at least one layer",
				"the far leaves, one more and the layers fit the length plus one",
				"the length is below the root index",
				"the root index exceeds the length by the layers",
				"there is at least one far leaf")
			layersPos, layersFit, belowRoot, rootGap, farLeaf :=
				orders[0], orders[1], orders[2], orders[3], orders[4]
			powerRoom := arg.Have(
				"the layers are at most q to the power the root index exceeds the length by",
				"«layers» ≤ q ^ («root» - «length»)",
				ByArith(twoLeQ, rootGap, nat_order.LessThanPowSelf.At(q, layers)))
			energyRoom := arg.Have(
				"so the energy of the far band at the marker top is at most "+
					"as many units of the scale times log q as there are layers",
				"&2 * (difference_scale(Y, g) * exp(𝒲.offset + 𝒲.width)) * (ρ * calibration_marker_top(G)) ≤ "+
					"&(«layers») * (difference_scale(Y, g) * log(&q))",
				ByArith(archimedes, scalePos, logPos))
			gPos := arg.Have(
				"G is at least one: at G = 0 every calibration scale vanishes and the scales could not be in order",
				"1 ≤ G",
				Derive(func(b *Argument) {
					b.Cases(b.TermAs[Bool]("G = 0"))
					b.When(
						"at G = 0 the prefix top and the marker top both vanish",
						func(c *Argument, none Fact) {
							c.Show(
								"so the first scale inequality fails",
								ByArith(c.Simplified(
									c.Simplified(calibrated, Fwd(none)),
									Fwd(marked_system.CalibrationDepthDef),
									Fwd(marked_system.CalibrationPrefixTopDef),
									Fwd(marked_system.CalibrationMarkerTopDef),
									Fwd(real_pow.ZeroPow))))
						})
					b.Otherwise(
						"otherwise G is at least one",
						func(c *Argument, some Fact) {
							c.Show(
								"a nonzero number is at least one",
								ByArith(some))
						})
				}))
			// The window k decodes into a band i, a pair α and a coordinate j of the batch.
			sizes := arg.Have(
				"the batch, the number of pairs and their product are nonzero",
				"calibration_batch(G) ≠ 0 ∧ 2 ^ (G - 1) ≠ 0 ∧ calibration_batch(G) * 2 ^ (G - 1) ≠ 0",
				ByArith(
					gPos,
					gSquare,
					calibrated,
					nat_order.PowPositive.At(two, arg.TermAs[Nat]("G - 1")),
					nat_order.MulPositive.At(batch, pairCount)))
			i, iDef := arg.LetAs[Nat](
				"i",
				"div(k - «base».windows, calibration_batch(G) * 2 ^ (G - 1))")
			α, αDef := arg.LetAs[Nat](
				"α",
				"rem(div(k - «base».windows, calibration_batch(G)), 2 ^ (G - 1))")
			j, jDef := arg.LetAs[Nat](
				"j",
				"rem(k - «base».windows, calibration_batch(G))")
			iBelow := arg.Have(
				"the band index is below J",
				"i < J",
				ByArith(
					pastBase,
					belowWindows,
					count,
					sizes,
					iDef,
					nat_div_mod.LessEqRightDivEq.At(
						arg.TermAs[Nat]("calibration_batch(G) * 2 ^ (G - 1)"),
						arg.TermAs[Nat]("k - «base».windows"),
						J)))
			columns := arg.Conjuncts(
				arg.Have(
					"the pair is one of the 2^(G − 1) pairs and the coordinate one of the batch",
					"α < 2 ^ (G - 1) ∧ j < calibration_batch(G)",
					By(
						sizes,
						αDef,
						jDef,
						nat_div_mod.Division.At(
							arg.TermAs[Nat]("div(k - «base».windows, calibration_batch(G))"), pairCount),
						nat_div_mod.Division.At(arg.TermAs[Nat]("k - «base».windows"), batch))),
				"the pair is below 2^(G − 1)",
				"the coordinate is below the batch")
			pairBelow, coordinateBelow := columns[0], columns[1]
			band := arg.Conjuncts(
				GroupPremises(iBelow, bands.At(i)),
				"the lower end of the band is positive",
				"and below its upper end",
				"its top is nonnegative",
				"at most one",
				"and at most the height the jets supply")
			lowPos, inOrder, topNonnegative, topBelowOne, height := band[0], band[1], band[2], band[3], band[4]
			low := arg.TermAs[Real]("fst(I(i))")
			high := arg.TermAs[Real]("snd(I(i))")
			top := arg.TermAs[Real]("z(i)")
			floor := arg.TermAs[Real]("«floor»")
			label := arg.TermAs[Permutation[Complex]]("permutation_inverse(φ) * σ")
			_, towerDef := arg.LetAs[Real](
				"χ", "calibration_marker_top(G) / &3 ^ (window_tree_depth(𝒲.offset) + 1)")
			deepest := arg.Have(
				"ρ times the depth of the near row of the pair is at most ρ times the greatest depth of a row",
				"ρ * «depth» ≤ ρ * (calibration_depth(G) + &G)",
				ByArith(
					dilationPos,
					At(
						DifferenceDepthBounds,
						G,
						arg.TermAs[Fun[Nat, Nat]]("λs:num. 2"),
						arg.TermAs[Real]("calibration_depth(G)"),
						arg.TermAs[Nat]("g - 1"),
						arg.TermAs[Nat]("difference_word(g, α, 0)")),
					real_order_ring.LessEqMulLeft.At(
						ρ,
						arg.TermAs[Real]("«depth»"),
						arg.TermAs[Real]("calibration_depth(G) + &G"))))
			unitBelow := arg.Have(
				"one is at most ρ times the room",
				"&1 ≤ ρ * D",
				ByArith(dilationBound, roomPos))
			roomSplit := arg.Have(
				"ρ times the room is ρ χ less ρ times the greatest depth",
				"ρ * D = ρ * χ - ρ * (calibration_depth(G) + &G)",
				ByArith(roomDef, towerDef))
			scaledTop := arg.Have(
				"ρ times the marker top over the power of three is ρ χ",
				"ρ * calibration_marker_top(G) / &3 ^ (window_tree_depth(𝒲.offset) + 1) = ρ * χ",
				ByArith(towerDef, threePos))
			floorRaised := arg.Have(
				"the floor of the window raised by its top lies "+
					"below ρ times the marker top over the power of three",
				"«floor» + z(i) ≤ ρ * calibration_marker_top(G) / &3 ^ (window_tree_depth(𝒲.offset) + 1)",
				ByArith(scaledTop, deepest, unitBelow, roomSplit, topBelowOne, topNonnegative))
			// The window k, read in the test at the tops z and in the test at the floors.
			readingParams := append(append(append([]TermLike{}, limitParams...), testParams...), J, colours, I)
			atTops := arg.Conjuncts(
				arg.Have(
					"in the test at the tops the window k probes the rectangle of height "+
						"z(i) over the band, on the residue of the σ-conjugate of its letter at j",
					"(λw:prod(num, num). window_test_probe(V, Z, «tops», w, k)) = "+
						"window_probe(Z, root_sector(calibration_pitch(G)), «floor», «window») ∧ "+
						"(∀w:prod(num, num). ∀y:(num → num). "+
						"    window_test_argument(V, Z, «tops», w, k, y) = "+
						"    window_residue(rescaled_system(V, Z), "+
						"        w, "+
						"        window_constant(rescaled_system(V, Z), "+
						"            w, "+
						"            permutation_map(σ, literal_vector(𝒲.host, calibration_batch(G), «letter»(y), j)))))",
					By(
						limitSystem,
						pastBase,
						topNonnegative,
						iDef,
						αDef,
						jDef,
						At(JetBandWindowReading, readingParams...).At(z, k))),
				"the probe of the window in the test at the tops",
				"its argument in the test at the tops")
			topsProbe, topsArgument := atTops[0], atTops[1]
			zeroNonneg := arg.Have(
				"a top of zero is nonnegative",
				"&0 ≤ &0",
				ByArith())
			inFloors := arg.Conjuncts(
				arg.Have(
					"in the test at the floors the window k is of the root type, at the "+
						"same floor, with the rectangle of height zero and the same argument",
					"«floors».window_type(k) = root_sector(calibration_pitch(G)) ∧ "+
						"«floors».site(«floors».window_leg(k), 1) = «floor» ∧ "+
						"(λw:prod(num, num). window_test_probe(V, Z, «floors», w, k)) = "+
						"window_probe(Z, "+
						"    root_sector(calibration_pitch(G)), "+
						"    «floor», "+
						"    window_rectangle(«floor», «floor» + &0, «rect»)) ∧ "+
						"(∀w:prod(num, num). ∀y:(num → num). "+
						"    window_test_argument(V, Z, «floors», w, k, y) = "+
						"    window_residue(rescaled_system(V, Z), "+
						"        w, "+
						"        window_constant(rescaled_system(V, Z), "+
						"            w, "+
						"            permutation_map(σ, literal_vector(𝒲.host, calibration_batch(G), «letter»(y), j)))))",
					By(
						limitSystem,
						pastBase,
						zeroNonneg,
						iDef,
						αDef,
						jDef,
						At(JetBandWindowReading, readingParams...).At(zeroTops, k))),
				"the type of the window in the test at the floors",
				"its floor",
				"its probe",
				"its argument")
			floorsType, floorsSite, floorsProbe, floorsArgument :=
				inFloors[0], inFloors[1], inFloors[2], inFloors[3]
			// The Galois group of the host, and the label φ⁻¹σ in it.
			groupOn := arg.Have(
				"the Galois group of the host is a group",
				"group_on(nf_group(𝒲.host))",
				Simp(Fwd(number_field_places.NfGroupDef)),
				By(
					hostOn,
					number_field_places.IntegersSubring.At(host),
					field_automorphism.GaloisGroupOn.At(
						host,
						arg.TermAs[Set[Complex]]("rational_image(𝒲.host)"),
						arg.TermAs[Set[Complex]]("𝒲.host.carrier"))))
			labelIn := arg.Have(
				"the label φ⁻¹σ lies in the Galois group",
				"permutation_inverse(φ) * σ ∈ nf_group(𝒲.host).carrier",
				By(
					groupOn,
					colour,
					frobenius,
					At(group.InvIn, arg.Term("nf_group(𝒲.host)"), φ),
					At(
						group.MulIn,
						arg.Term("nf_group(𝒲.host)"),
						arg.TermAs[Permutation[Complex]]("permutation_inverse(φ)"),
						σ),
					number_field_places.NfGroupDef,
					field_automorphism.GaloisGroupDef,
					group.RestrictGroupDef,
					symmetric_group.PermutationGroupDef,
					group.GroupInvDef,
					group.GroupMulDef))
			carried := arg.Have(
				"the Frobenius element of the place carries the label to σ",
				"place_frobenius(q, O, 𝒲.host) * (permutation_inverse(φ) * σ) = σ",
				By(
					groupOn,
					colour,
					frobenius,
					frobeniusAtPlace,
					At(group.MulInvCancelLeftOn, arg.Term("nf_group(𝒲.host)"), φ, σ),
					number_field_places.NfGroupDef))
			sectorProper := arg.Have(
				"the root sector is a proper interval",
				"fst(root_sector(calibration_pitch(G))) < snd(root_sector(calibration_pitch(G)))",
				Simp(
					Fwd(marked_system.RootSectorDef),
					Fwd(marked_system.CalibrationPitchDef),
					Fwd(pairs.Fst),
					Fwd(pairs.Snd)),
				ByArith(
					real_exp_log.ExpPositive.At(arg.TermAs[Real]("-log(&G) ^ 4")),
					real_pow.PowPos.At(arg.TermAs[Real]("exp(-log(&G) ^ 4)"), two)))
			colourBands := arg.Have(
				"the windows lie on bands at the colour σ",
				"∀m:num. m < J ⇒ σ ∈ nf_group(𝒲.host).carrier ∧ &0 < fst(I(m)) ∧ fst(I(m)) < snd(I(m))",
				By(bands, colour))
			// DifferenceBandTestOn speaks of the table of the taps at given depths as well, which is not read
			// here: any depths serve.
			anyDepths := arg.TermAs[Fun[Nat, Real]]("λs:num. &0")
			floorsOn := arg.Have(
				"the test at the floors is a marker test on the host, and so a test on it",
				"window_test_on(𝒲.host, Θ, «floors»)",
				By(
					pastBands,
					array,
					colourBands,
					bandsOn.At(arrayParams...).At(
						L, a, ρ, anyDepths, residueRaise, pairRaise, differenceRaise, J, colours, I, zeroTops),
					window_product_formula.WindowMarkerTestOnDef))
			shared := arg.Have(
				"the two tests have the same variables with the same alphabets, and the same windows",
				"«tops».arity = «floors».arity ∧ "+
					"«tops».alphabet = «floors».alphabet ∧ "+
					"«tops».windows = «floors».windows",
				By(At(DifferenceBandTestRaises, testParams...).At(
					pairRaise, differenceRaise, J, colours, I, z, zeroTops)))
			argumentsAgree := arg.Have(
				"the argument of the window k, read on the variables of the body, is the same in both tests",
				"(λw:prod(num, num). λx:(num → num). "+
					"    window_test_argument(V, "+
					"        Z, "+
					"        «floors», "+
					"        w, "+
					"        k, "+
					"        cone_assignment_pull(«floors».arity, λs:num. s, x))) = "+
					"«argument»",
				Funext(),
				StripQuant(),
				By(floorsArgument, topsArgument, shared))
			inRange := arg.Have(
				"k is a window of the test at the floors",
				"«floors».masks ≤ k ∧ k < «floors».masks + «floors».windows",
				ByArith(belowWindows, shared, noMaskFloors))
			unmasked := arg.Have(
				"with no mask, the reading k of the test at the floors is its window k",
				"k - «floors».masks = k",
				ByArith(noMaskFloors))
			positive := arg.Unless(
				arg.TermAs[Bool]("z(i) = &0"),
				"at a zero top the window is a window of the test at the floors, which its own readings supply",
				Given(func(b *Argument, flat Fact) {
					limit := b.Have(
						"the filter of the system carries a system of probe limits",
						"probe_limit_system(rescaled_system(V, Z).filter, "+
							"    window_field(rescaled_system(V, Z)), "+
							"    window_valuation(rescaled_system(V, Z)), "+
							"    window_price(rescaled_system(V, Z)))",
						By(
							limitSystem,
							At(tensor_window.RescaledSystemOn, limitParams...),
							At(tensor_window.WindowSystemLimit, H, q, rescaled)))
					bodyContext := b.Have(
						"the body of the test at the floors is a context of the limit",
						"probe_limit_context(rescaled_system(V, Z).filter, "+
							"    window_field(rescaled_system(V, Z)), "+
							"    window_valuation(rescaled_system(V, Z)), "+
							"    λw:prod(num, num). window_test_body(window_field(rescaled_system(V, Z), w), «floors»))",
						By(
							limitSystem,
							floorsOn,
							At(window_product_formula.WindowTestBodyLimitContext, limitParams...).At(host, Θ, atFloors)))
					readingsOn := b.Have(
						"every reading of the test at the floors is a probe "+
							"of the limit on an admissible argument of its body",
						Statement{
							Binders:    "∀m:num.",
							Hypotheses: []string{"m < «floors».masks + «floors».windows"},
							Conclusion: "probe_limit_on(rescaled_system(V, Z).filter, " +
								"    window_field(rescaled_system(V, Z)), " +
								"    window_valuation(rescaled_system(V, Z)), " +
								"    λw:prod(num, num). " +
								"        COND(m < «floors».masks, " +
								"            «floors».mask_group(m), " +
								"            window_group(rescaled_system(V, Z), w)), " +
								"    λw:prod(num, num). " +
								"        COND(m < «floors».masks, " +
								"            «floors».mask_type(m), " +
								"            «floors».window_type(m - «floors».masks)), " +
								"    λw:prod(num, num). window_test_probe(V, Z, «floors», w, m)) ∧ " +
								"probe_limit_argument(rescaled_system(V, Z).filter, " +
								"    λw:prod(num, num). window_test_body(window_field(rescaled_system(V, Z), w), «floors»), " +
								"    λw:prod(num, num). " +
								"        COND(m < «floors».masks, " +
								"            «floors».mask_group(m), " +
								"            window_group(rescaled_system(V, Z), w)), " +
								"    λw:prod(num, num). " +
								"        COND(m < «floors».masks, " +
								"            «floors».mask_type(m), " +
								"            «floors».window_type(m - «floors».masks)), " +
								"    λw:prod(num, num). window_test_argument(V, Z, «floors», w, m))",
						},
						Derive(func(c *Argument) {
							m := c.FixAs[Nat]("m")
							below := c.Assume()
							c.Show(
								"a mask reads its group on its type, a window the group of the index on its type",
								By(
									limitSystem,
									hostOn,
									floorsOn,
									below,
									At(window_product_formula.WindowTestReadingsOn, limitParams...).At(host, Θ, atFloors, m)))
						}))
					probesAgree := b.Have(
						"with the top zero the probe of the window k is the same in both tests",
						"(λw:prod(num, num). window_test_probe(V, Z, «tops», w, k)) = "+
							"λw:prod(num, num). window_test_probe(V, Z, «floors», w, k)",
						By(topsProbe, floorsProbe, flat))
					b.Show(
						"so the read body of the test at the floors supplies the window as one of its own readings",
						By(
							limit,
							bodyContext,
							readingsOn,
							inRange,
							probesAgree,
							argumentsAgree,
							At(
								window_product_formula.WindowTestReadingsSupplied,
								V,
								Z,
								atFloors,
								b.Term(
									"λw:prod(num, num). λm:num. "+
										"    COND(m < «floors».masks, «floors».mask_group(m), window_group(rescaled_system(V, Z), w))"),
								b.TermAs[Fun[Nat, Prod[Real, Real]]](
									"λm:num. "+
										"    COND(m < «floors».masks, «floors».mask_type(m), «floors».window_type(m - «floors».masks))"),
								k)))
				}))
			topPos := arg.Have(
				"so the top is positive",
				"&0 < z(i)",
				ByArith(positive, topNonnegative))
			upperPos := arg.Have(
				"the upper end of the band is positive",
				"&0 < snd(I(i))",
				ByArith(lowPos, inOrder))
			tap := arg.Conjuncts(
				arg.Have(
					"the read body of the test at the floors is a context; the argument "+
						"of the window k is a value of it, and its tap at the floor is supplied",
					"window_context(rescaled_system(V, Z), window_test_read_body(V, Z, «floors»)) ∧ "+
						"window_value(rescaled_system(V, Z), "+
						"    window_test_read_body(V, Z, «floors»), "+
						"    root_sector(calibration_pitch(G)), "+
						"    «argument») ∧ "+
						"window_supplied(rescaled_system(V, Z), "+
						"    window_test_read_body(V, Z, «floors»), "+
						"    window_tap(rescaled_system(V, Z), root_sector(calibration_pitch(G)), depth_site(«floor»)), "+
						"    «argument»)",
					By(
						limitSystem,
						hostOn,
						floorsOn,
						inRange,
						unmasked,
						floorsType,
						floorsSite,
						argumentsAgree,
						At(window_product_formula.WindowTestReadingTapSupplied, limitParams...).At(host, Θ, atFloors, k))),
				"the read body is a context of the system",
				"the argument of the window is a value of it on the root type",
				"it supplies the tap of the argument at the floor")
			context, valueOn, tapSupplied := tap[0], tap[1], tap[2]
			projections := arg.Have(
				"the jet frame over O has the rescaled system for system, at the prime "+
					"q, the host, the place O, the scale of the stage and the systems Z",
				"jet_system(«frame») = rescaled_system(V, Z) ∧ "+
					"jet_system(«frame»).filter = rescaled_system(V, Z).filter ∧ "+
					"«frame».prime = q ∧ "+
					"«frame».field = 𝒲.host ∧ "+
					"«frame».place = O ∧ "+
					"«frame».scale = difference_scale(Y, g) ∧ "+
					"«frame».system = Z",
				Simp(Fwd(arithmetic_jet.JetSystemDef)),
				Basic())
			classesLarge := arg.Have(
				"at almost every index two integers of the host with one code "+
					"have σ-conjugates whose residues agree modulo q to the length",
				"«classes» ∈ rescaled_system(V, Z).filter",
				By(
					frameOn,
					quotient,
					colour,
					projections,
					At(arithmetic_jet.ResidueClassQuotient, H, frame, length, Q, ϱ, σ)))
			ultra := arg.Have(
				"the filter of the system is an ultrafilter",
				"ultra_on(rescaled_system(V, Z).filter)",
				By(
					limitSystem,
					At(tensor_window.RescaledSystemOn, limitParams...),
					At(tensor_window.WindowSystemLimit, H, q, rescaled),
					probe_limit.ProbeLimitSystemDef))
			vectors := arg.Have(
				"the outputs of the pair at an assignment in the alphabets of the "+
					"test form a batch vector and read the variables of the test alone",
				Statement{
					Binders:    "∀y:(num → num).",
					Hypotheses: []string{"∀v:num. v < «tops».arity ⇒ y(v) ∈ «tops».alphabet(v)"},
					Conclusion: "(λv:num. «output»(y, v)) ∈ batch_vectors(𝒲.host, calibration_batch(G)) ∧ " +
						"(∀x:(num → num). " +
						"    (∀v:num. v < «tops».arity ⇒ x(v) = y(v)) ⇒ ∀v:num. «output»(x, v) = «output»(y, v))",
				},
				arg.ForEach(func(y *Expr[Fun[Nat, Nat]]) Action {
					return By(
						pastOutputs,
						array,
						outputs.At(arrayParams...).At(raiseParams...).At(J, colours, I, z, α, zero, y))
				}))
			reducing := arg.Have(
				"so the indices of one class per code are indices where the window reduces along the pair's output",
				"«classes» ⊆ «reduces»",
				BySets(
					hostOn,
					pairBelow,
					coordinateBelow,
					vectors,
					topsArgument,
					At(readsConjugate, 𝒲, F, Θ, V, G, δ, μ, P, g, L, a, J, σ, I, z, q, ρ, Z, k, n0, ϱ, α, j)))
			reducesLarge := arg.Have(
				"almost everywhere an assignment on which the pair's output has "+
					"the code of t reads the window at the class of the σ-conjugate of t",
				"«reduces» ∈ rescaled_system(V, Z).filter",
				By(ultra, classesLarge, reducing, ultrafilter.UltraOnDef))
			// One argument for the two bands: the jet of the near output at φ⁻¹σ, of the order of the leaf
			// class, is carried by the Frobenius element to the window at σ.
			carries := arg.Have(
				"for a leaf class c of n leaves labelled by φ⁻¹σ, the window is supplied "+
					"if its band lies in that of c dilated by q, its energy in n units",
				Statement{
					Binders: "∀c n:num.",
					Hypotheses: []string{
						"1 ≤ n ∧ n ≤ window_far_leaves(𝒲.offset)",
						"(c = 0 ∧ " +
							"    permutation_inverse(φ) * σ ∈ window_leaf_labels(𝒲, 0) ∧ " +
							"    snd(I(i)) < difference_scale(Y, g) * exp(𝒲.width) * &q ∧ " +
							"    difference_scale(Y, g) * &q < fst(I(i))) ∨ " +
							"(c = 1 ∧ " +
							"    permutation_inverse(φ) * σ ∈ window_leaf_labels(𝒲, 1) ∧ " +
							"    snd(I(i)) < difference_scale(Y, g) * exp(𝒲.offset + 𝒲.width) * &q ∧ " +
							"    difference_scale(Y, g) * exp(𝒲.offset) * &q < fst(I(i)))",
						"n = COND(c = 0, 1, window_far_leaves(𝒲.offset))",
						"snd(I(i)) * z(i) ≤ &n * (difference_scale(Y, g) * log(&q))",
					},
					Conclusion: "probe_limit_supplied(rescaled_system(V, Z).filter, " +
						"    window_field(rescaled_system(V, Z)), " +
						"    window_valuation(rescaled_system(V, Z)), " +
						"    window_price(rescaled_system(V, Z)), " +
						"    window_test_read_body(V, Z, «floors»), " +
						"    λw:prod(num, num). window_test_probe(V, Z, «tops», w, k), " +
						"    «argument»)",
				},
				Derive(func(b *Argument) {
					c := b.FixAs[Nat]("c")
					n := b.FixAs[Nat]("n")
					assumed := b.Conjuncts(
						b.Assume(),
						"n is at least one",
						"and at most the number of far leaves",
						"the band lies inside the band of the class c dilated by q, and φ⁻¹σ is a label of the class",
						"n is the number of leaves of the class",
						"the energy of the window is at most n units of the scale times log q")
					atLeastOne, atMostFar, inClass, leaves, energy :=
						assumed[0], assumed[1], assumed[2], assumed[3], assumed[4]
					fits := b.Have(
						"the order n + 1 with n layers fits the length and the root index",
						"0 < n ∧ n + 1 + n ≤ «length» + 1 ∧ 0 < «length» ∧ n ≤ q ^ («root» - «length»)",
						ByArith(atLeastOne, atMostFar, layersPos, layersFit, powerRoom))
					admissible := b.Have(
						"the rectangle of the window and its reading at frequencies q "+
							"times higher are admissible for jets of order n + 1 with n layers",
						"arithmetic_jet_window(q, "+
							"    difference_scale(Y, g), "+
							"    «length», "+
							"    «root», "+
							"    n + 1, "+
							"    n, "+
							"    root_sector(calibration_pitch(G)), "+
							"    «floor», "+
							"    «window») ∧ "+
							"arithmetic_jet_window(q, "+
							"    difference_scale(Y, g), "+
							"    «length», "+
							"    «root», "+
							"    n + 1, "+
							"    n, "+
							"    root_sector(calibration_pitch(G)), "+
							"    «floor», "+
							"    «dilated»)",
						By(
							twoLeQ,
							scalePos,
							sectorProper,
							topNonnegative,
							lowPos,
							inOrder,
							energy,
							fits,
							belowRoot,
							At(
								arithmetic_jet.RectangleJetWindow,
								q,
								scale,
								length,
								root,
								b.TermAs[Nat]("n + 1"),
								n,
								sector,
								floor,
								top,
								low,
								high)))
					jets := b.Conjuncts(
						b.Have(
							"the jets on the near output of the pair: its code is a value of the "+
								"quotient; its tap at the floor and its jet of order n are supplied",
							"probe_limit_argument(rescaled_system(V, Z).filter, "+
								"    window_test_read_body(V, Z, «floors»), "+
								"    λw:prod(num, num). additive_group(Q(w)), "+
								"    λw:prod(num, num). root_sector(calibration_pitch(G)), "+
								"    «code») ∧ "+
								"window_supplied(rescaled_system(V, Z), "+
								"    window_test_read_body(V, Z, «floors»), "+
								"    λw:prod(num, num). "+
								"        probe_tap(window_field(rescaled_system(V, Z), w), "+
								"            additive_group(Q(w)), "+
								"            root_sector(calibration_pitch(G)), "+
								"            depth_site(«floor»)), "+
								"    «code») ∧ "+
								"window_supplied(rescaled_system(V, Z), "+
								"    window_test_read_body(V, Z, «floors»), "+
								"    arithmetic_jet(«frame», "+
								"        «length», "+
								"        «root», "+
								"        Q, "+
								"        ϱ, "+
								"        permutation_inverse(φ) * σ, "+
								"        0, "+
								"        n, "+
								"        root_sector(calibration_pitch(G)), "+
								"        «floor», "+
								"        «dilated»), "+
								"    «code»)",
							By(
								pastJets,
								limitSystem,
								array,
								colourBands,
								position,
								dilationPos,
								zeroNonneg,
								frameOn,
								quotient,
								inClass,
								leaves,
								inOrder,
								pairBelow,
								coordinateBelow,
								topNonnegative,
								topBelowOne,
								floorRaised,
								layersPos,
								layersFit,
								belowRoot,
								powerRoom,
								energyRoom,
								nearJet.At(limitParams...).At(arrayParams...).At(raiseParams...).At(
									J, colours, I, zeroTops, scale, O, τ, length, root, layers, Q, ϱ, c, label, α, j, low, high, top))),
						"the code of the output is a value of the root type in the groups of the quotient",
						"its tap at the floor is supplied",
						"and so is its jet of order n at the label φ⁻¹σ")
					outputValue, outputTap, outputJet := jets[0], jets[1], jets[2]
					conjugate := b.Simplified(
						At(
							arithmetic_jet.JetWindowFromConjugateJet,
							H,
							frame,
							length,
							root,
							n,
							Q,
							ϱ,
							label,
							σ,
							sector,
							floor,
							b.TermAs[Fun[Fun[Nat, Real], Real]]("«window»"),
							readBody,
							b.TermAs[Fun2[Prod[Nat, Nat], Fun[Nat, Nat], Nat]]("«code»"),
							b.TermAs[Fun2[Prod[Nat, Nat], Fun[Nat, Nat], Nat]]("«argument»")),
						Fwd(projections))
					carriedWindow := b.Have(
						"the Frobenius element carries the jet at φ⁻¹σ to the window at σ: "+
							"the read body supplies the window probe on the argument of the window",
						"window_supplied(rescaled_system(V, Z), "+
							"    window_test_read_body(V, Z, «floors»), "+
							"    window_probe(Z, root_sector(calibration_pitch(G)), «floor», «window»), "+
							"    «argument»)",
						By(
							conjugate,
							frameOn,
							quotient,
							labelIn,
							colour,
							carried,
							admissible,
							context,
							outputValue,
							outputTap,
							valueOn,
							tapSupplied,
							reducesLarge,
							outputJet))
					b.Show(
						"and that probe is the probe of the window k of the test at the tops",
						By(carriedWindow, topsProbe, tensor_window.WindowSuppliedDef))
				}))
			arg.Cases(arg.TermAs[Bool](
				"permutation_inverse(φ) * σ ∈ window_leaf_labels(𝒲, 0) ∧ " +
					"snd(I(i)) < difference_scale(Y, g) * exp(𝒲.width) * &q ∧ " +
					"difference_scale(Y, g) * &q < fst(I(i))"))
			arg.When(
				"the band is near: the leaf class 0 has one leaf, and "+
					"the height is one unit over the upper end of the band",
				func(b *Argument, nearBand Fact) {
					widthBelow := b.Have(
						"the width of the double window is below the offset",
						"𝒲.width < 𝒲.offset",
						By(double, double_window.DoubleWindowOnDef))
					expMono := b.Have(
						"so the exponential of the width is below that of the offset",
						"exp(𝒲.width) < exp(𝒲.offset)",
						By(widthBelow, real_exp_log.ExpLessIff.At(b.TermAs[Real]("𝒲.width"), offset)))
					qPos := b.Have(
						"q is positive as a real",
						"&0 < &q",
						ByArith(twoLeQ, real_order_ring.OfNumLessThan.At(zero, q)))
					scaledExp := b.Have(
						"the upper end of the near band dilated by q lies below the lower end of the far one",
						"difference_scale(Y, g) * exp(𝒲.width) * &q < difference_scale(Y, g) * exp(𝒲.offset) * &q",
						By(
							expMono,
							scalePos,
							qPos,
							real_order_ring.LessThanMulLeft.At(
								scale,
								b.TermAs[Real]("exp(𝒲.width)"),
								b.TermAs[Real]("exp(𝒲.offset)")),
							real_order_ring.LessThanMulRight.At(
								b.TermAs[Real]("difference_scale(Y, g) * exp(𝒲.width)"),
								b.TermAs[Real]("difference_scale(Y, g) * exp(𝒲.offset)"),
								b.TermAs[Real]("&q"))))
					notFar := b.Have(
						"so the band is not far",
						"¬(permutation_inverse(φ) * σ ∈ window_leaf_labels(𝒲, 1) ∧ "+
							"    snd(I(i)) < difference_scale(Y, g) * exp(𝒲.offset + 𝒲.width) * &q ∧ "+
							"    difference_scale(Y, g) * exp(𝒲.offset) * &q < fst(I(i)))",
						ByArith(nearBand, inOrder, scaledExp))
					heightNear := b.Have(
						"so the height is the scale times log q over the upper end of the band",
						"«height»(difference_scale(Y, g), q, permutation_inverse(φ) * σ, fst(I(i)), snd(I(i))) = "+
							"difference_scale(Y, g) * log(&q) / snd(I(i)) + &0",
						By(nearBand, notFar))
					energy := b.Have(
						"the energy of the window is at most one unit of the scale times log q",
						"snd(I(i)) * z(i) ≤ &1 * (difference_scale(Y, g) * log(&q))",
						ByArith(height, heightNear, upperPos))
					b.Show(
						"so the window is supplied at the class 0, with one leaf",
						By(carries.At(zero, one), farLeaf, nearBand, energy))
				})
			arg.Otherwise(
				"the band is far: the leaf class 1 has the far leaves, and "+
					"the height is as many units over the upper end of the band",
				func(b *Argument, notNear Fact) {
					farBand := b.Have(
						"a positive top below the height makes the band far",
						"permutation_inverse(φ) * σ ∈ window_leaf_labels(𝒲, 1) ∧ "+
							"snd(I(i)) < difference_scale(Y, g) * exp(𝒲.offset + 𝒲.width) * &q ∧ "+
							"difference_scale(Y, g) * exp(𝒲.offset) * &q < fst(I(i))",
						ByArith(height, notNear, topPos))
					heightFar := b.Have(
						"so the height is the number of far leaves times "+
							"the scale times log q over the upper end of the band",
						"«height»(difference_scale(Y, g), q, permutation_inverse(φ) * σ, fst(I(i)), snd(I(i))) = "+
							"&0 + &window_far_leaves(𝒲.offset) * (difference_scale(Y, g) * log(&q) / snd(I(i)))",
						By(notNear, farBand))
					energy := b.Have(
						"the energy of the window is at most as many units "+
							"of the scale times log q as there are far leaves",
						"snd(I(i)) * z(i) ≤ &window_far_leaves(𝒲.offset) * (difference_scale(Y, g) * log(&q))",
						ByArith(height, heightFar, upperPos))
					b.Show(
						"so the window is supplied at the class 1, with the far leaves",
						ByArith(carries.At(one, farLeaves), farLeaf, farBand, energy))
				})
		})
	}),
})}
