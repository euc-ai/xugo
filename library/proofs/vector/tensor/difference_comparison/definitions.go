// definitions.go — the chapter's definitional layer: the matrices and the
// increments of a two-letter array with some of its positions differenced, the
// pairing of its words at a position and the two outputs of a pair, the array
// and the tower of the arrays of all the stages, with the current scale of a
// stage; the tensor test of the array and its cost for one pair, the common
// width and the length of the difference row; the unit of the normalization;
// the letters of the taps of a difference test, its table at any depths, the
// depths that are linear in the four parameters, the test, and the test with
// windows on auxiliary bands; the cost, the mean value, the loss and the fee
// of a test in the unit; the capacity gap of the residues, the old-marker term
// and the large primes of the old markers.

package difference_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// DifferenceRowsDef — the matrices of a two-letter array with its first r
// positions differenced: at a position up to r the rows (1, −1) and (0, 1),
// and the identity at every other position.
var DifferenceRowsDef = differenceRowsDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceRowsDef",
	Key:   "prop_b3bc89c4f543559b",
	Const: "difference_rows",
	Type:  "num → num → num → num → complex",
	Equations: []string{
		"∀r q i k:num. " +
			"    difference_rows(r, q, i, k) = " +
			"    COND(i = k, " +
			"        complex_of_real(&1), " +
			"        COND(q ≤ r ∧ i = 0 ∧ k = 1, complex_of_real(-(&1)), complex_of_real(&0)))",
	},
	Reading: "The entry difference_rows(r, q, i, k) stands at the row i and the letter k of the " +
		"position q. At a differenced position the row 0 is the difference of the letter 0, which " +
		"carries the near mark, and the letter 1, which carries the far mark, and the row 1 is the " +
		"letter 1. The matrix has determinant one and rational integers for entries, so for r ≤ g " +
		"these matrices are admissible at the stage g of an array with two letters at every position.",
})}

// DifferenceRiseDef — the increments of a two-letter array with its first r
// positions differenced: one on the difference row of a position up to r, and
// zero on every other row.
var DifferenceRiseDef = differenceRiseDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceRiseDef",
	Key:   "prop_9b127761b443ce8c",
	Const: "difference_rise",
	Type:  "num → num → num → real",
	Equations: []string{
		"∀r q l:num. difference_rise(r, q, l) = COND(q ≤ r ∧ l = 0, &1, &0)",
	},
	Reading: "The difference of a differenced position is tapped one unit deeper " +
		"than its far letter. For r ≤ g these increments are admissible at the stage g " +
		"with the bound one, and the depth of a tensor row over a common depth is that " +
		"depth plus the number of the positions up to r at which the digit of the row is 0.",
})}

// DifferenceWordDef — the word of a two-letter array with the letter c at
// the position g ≥ 1 and the letters of the word α, of one position less, at
// the other positions in their order.
var DifferenceWordDef = differenceWordDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceWordDef",
	Key:   "prop_d0184f0ad2d974fd",
	Const: "difference_word",
	Type:  "num → num → num → num",
	Equations: []string{
		"∀g α c:num. " +
			"    difference_word(g, α, c) = " +
			"    rem(α, 2 ^ (g - 1)) + c * 2 ^ (g - 1) + div(α, 2 ^ (g - 1)) * 2 ^ g",
	},
	Reading: "The words of an array with two letters at each of G positions " +
		"pair up at the position g: the pair α, below 2^(G − 1), holds the words " +
		"difference_word(g, α, 0) and difference_word(g, α, 1), which differ at g " +
		"alone, and every word lies in one pair. The tensor rows are numbered as the " +
		"words, so these are also the two rows of the pair. It is read at c below 2.",
})}

// DifferenceOutputDef — the output number c of the pair α of a two-letter
// array paired at the position g: the tensor row difference_word(g, α, c) of
// the matrices with the positions before g differenced, the combination of the
// outputs of the packets of the words that those matrices give.
var DifferenceOutputDef = differenceOutputDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceOutputDef",
	Key:   "prop_ed5fc93bbd1334e4",
	Const: "difference_output",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"(num → tree_packet) → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"num → " +
		"complex",
	Deps: []registry.EntryLike{DifferenceRowsDef, DifferenceWordDef},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀P:(num → tree_packet). " +
			"∀g α c:num. " +
			"    difference_output(E, Θ, x, G, δ, μ, P, g, α, c) = " +
			"    tensor_row(E, Θ, x, G, δ, μ, λq:num. 2, P, difference_rows(g - 1), difference_word(g, α, c))",
	},
	Reading: "At c = 0 it is the near output of the pair and at c = 1 the far output: the two " +
		"words of the pair differ at the position g alone, where the first has the letter of the near " +
		"mark, and the matrices mix the other positions and leave g as it is. At an assignment of the " +
		"collection of the packets it is a vector of a batch of integers, read at the assignment and " +
		"the coordinate. The difference of the two outputs of a pair is the tensor row " +
		"difference_word(g, α, 0) of the matrices with the position g differenced too, for g ≥ 1; at " +
		"g = 0 the matrices are those of no position differenced and the words pair at no position.",
})}

// DifferenceArrayOnDef — a two-letter array of packets of a schedule, built
// through the stage g: an array with two letters at every position, the
// letter 0 with the symbol 1 and the letter 1 with the symbol 2, no reserve
// letter, and the candidate 1 at every level.
var DifferenceArrayOnDef = differenceArrayOnDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceArrayOnDef",
	Key:   "prop_ea03a85770894a07",
	Const: "difference_array_on",
	Type: "double_window → " +
		"set(real) → " +
		"num → " +
		"set(num) → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"(num → num) → " +
		"filler_table → " +
		"real → " +
		"band_positions → " +
		"num → " +
		"(num → tree_packet) → " +
		"(num → tree_packet) → " +
		"bool",
	Equations: []string{
		"∀𝒲:double_window. " +
			"∀Θ:set(real). " +
			"∀G:num. " +
			"∀F:set(num). " +
			"∀p d a₁ a₂:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀g:num. " +
			"∀B P:(num → tree_packet). " +
			"    difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ⇔ " +
			"    tensor_array_on(𝒲, " +
			"        Θ, " +
			"        G, " +
			"        F, " +
			"        p, " +
			"        d, " +
			"        a₁, " +
			"        a₂, " +
			"        δ, " +
			"        μ, " +
			"        R, " +
			"        T, " +
			"        Λ, " +
			"        Y, " +
			"        2, " +
			"        g, " +
			"        λq:num. 2, " +
			"        λq:num. λk:num. k + 1, " +
			"        λq:num. ∅, " +
			"        λq:num. 1, " +
			"        B, " +
			"        P)",
	},
	Reading: "The letter 0 of a position carries the near mark and the letter 1 the far " +
		"mark. No letter is blank, so every packet is built from the raw packet of the width " +
		"index zero, B(0), and all the packets have one residual width. It is a tensor array at " +
		"these alphabets: what is stated of the tensor arrays holds of it, with λq. 2 for the " +
		"numbers of letters, λq. λk. k + 1 for the symbols and λq. ∅ for the reserve letters.",
})}

// DifferenceTowerOnDef — the two-letter arrays Q(0), …, Q(G) of one schedule
// form a tower: Q(g) is a two-letter array built through the stage g, and the
// packet of each word in Q(g + 1) arises from its packet in Q(g) by the level
// g + 1, for the symbol of the letter of the word at the position g + 1 and at
// the candidate 1.
var DifferenceTowerOnDef = differenceTowerOnDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceTowerOnDef",
	Key:   "prop_79f24b19f21593d1",
	Const: "difference_tower_on",
	Type: "double_window → " +
		"set(real) → " +
		"num → " +
		"set(num) → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"(num → num) → " +
		"filler_table → " +
		"real → " +
		"band_positions → " +
		"(num → tree_packet) → " +
		"(num → num → tree_packet) → " +
		"bool",
	Deps: []registry.EntryLike{DifferenceArrayOnDef},
	Equations: []string{
		"∀𝒲:double_window. " +
			"∀Θ:set(real). " +
			"∀G:num. " +
			"∀F:set(num). " +
			"∀p d a₁ a₂:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀B:(num → tree_packet). " +
			"∀Q:(num → num → tree_packet). " +
			"    difference_tower_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, B, Q) ⇔ " +
			"    (∀g:num. " +
			"        g ≤ G ⇒ difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, Q(g))) ∧ " +
			"    (∀g ν:num. " +
			"        g < G ∧ ν < tensor_words(G, λq:num. 2) ⇒ " +
			"        packet_level(𝒲, " +
			"            G, " +
			"            R, " +
			"            T, " +
			"            Y, " +
			"            suc(g), " +
			"            word_digit(λq:num. 2, suc(g), ν) + 1, " +
			"            1, " +
			"            Q(g, ν), " +
			"            Q(suc(g), ν)))",
	},
	Reading: "Truncating the array of a stage by its last level gives the array " +
		"of the stage before: the tensor tests of consecutive stages are compared on " +
		"the same packets, and a sum over the stages of the differences of consecutive " +
		"discrepancies telescopes. At the stage 0 every packet is the raw packet B(0).",
})}

// DifferenceScaleDef — the current scale of the stage g of a two-letter
// array with the band positions Y: the scale of the candidate 1 of the level
// g.
var DifferenceScaleDef = differenceScaleDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceScaleDef",
	Key:   "prop_31a5438ef77e4144",
	Const: "difference_scale",
	Type:  "band_positions → num → real",
	Equations: []string{
		"∀Y:band_positions. ∀g:num. difference_scale(Y, g) = exp(Y.candidate(g, 1))",
	},
	Reading: "The current markers of an array built through the stage g lie on the near band and " +
		"on the far band multiplied by this scale, and its tests are compared in a comparison system " +
		"of this scale. The markers of the earlier levels and the fillers lie at higher frequencies.",
})}

// DifferenceArrayTestDef — the tensor test of a two-letter array at the prefix
// level L with its first r positions differenced and the common depth t above
// the basal depth: the tensor test with the matrices difference_rows(r) and the
// depths of the increments difference_rise(r) over calibration_depth(G) + t.
var DifferenceArrayTestDef = differenceArrayTestDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceArrayTestDef",
	Key:   "prop_dc9965b1e81e99a0",
	Const: "difference_array_test",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"set(num) → " +
		"(num → tree_packet) → " +
		"num → " +
		"num → " +
		"real → " +
		"window_test",
	Deps: []registry.EntryLike{DifferenceRowsDef, DifferenceRiseDef},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀P:(num → tree_packet). " +
			"∀L r:num. " +
			"∀t:real. " +
			"    difference_array_test(E, Θ, x, G, δ, μ, F, P, L, r, t) = " +
			"    tensor_test(E, " +
			"        Θ, " +
			"        x, " +
			"        G, " +
			"        δ, " +
			"        μ, " +
			"        F, " +
			"        λq:num. 2, " +
			"        P, " +
			"        L, " +
			"        difference_rows(r), " +
			"        tensor_depth(G, λq:num. 2, calibration_depth(G) + t, difference_rise(r)))",
	},
	Reading: "On the packets of an array built through the stage g: at r = g − 1 and t = 0 it " +
		"taps the two outputs of every pair at the position g, mixed by the differences of the earlier " +
		"positions, at their common depth; at t = −1 that depth is lowered by one for all the pairs; " +
		"and at r = g the difference of each pair is tapped one unit deeper than its far output. It is " +
		"the collection of the packets with their markers at the marker top, the literal taps of the " +
		"tensor rows and the prefix taps of the outputs: the whole test, nothing subtracted.",
})}

// DifferenceArrayCostDef — the cost, for one pair of words, of the tensor
// test of a two-letter array at the prefix level L with its first r positions
// differenced and the common depth t above the basal depth: twice the cost of
// the test for one word, which is its zero-scale cost less the cost of the
// backgrounds of the packets and the capacities of their markers, over the
// number of words, the batch size and the mass of the sector of the root, less
// the capacity of the prefix taps of one packet.
var DifferenceArrayCostDef = differenceArrayCostDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceArrayCostDef",
	Key:   "prop_1f0aa3c5ee4eb34d",
	Const: "difference_array_cost",
	Type: "(window_test → real) → " +
		"field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"set(num) → " +
		"(num → tree_packet) → " +
		"num → " +
		"num → " +
		"real → " +
		"real",
	Deps: []registry.EntryLike{DifferenceArrayTestDef},
	Equations: []string{
		"∀C:(window_test → real). " +
			"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀P:(num → tree_packet). " +
			"∀L r:num. " +
			"∀t:real. " +
			"    difference_array_cost(C, E, Θ, x, G, δ, μ, F, P, L, r, t) = " +
			"    &2 * " +
			"    ((C(difference_array_test(E, Θ, x, G, δ, μ, F, P, L, r, t)) - " +
			"            C(window_test_pile(tensor_words(G, λq:num. 2), " +
			"                    λα:num. packet_frame(E, Θ, x, G, δ, μ, P(α)))) - " +
			"            Σ_{α<tensor_words(G, λq:num. 2)} packet_capacity(x, G, P(α))) / " +
			"        (&tensor_words(G, λq:num. 2) * " +
			"            &calibration_batch(G) * " +
			"            sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)})) - " +
			"        &nf_degree(E) * calibration_prefix_top(G) * log(&prefix_modulus(F, L)))",
	},
	Reading: "It is twice tensor_cost at the two-letter alphabets, the matrices " +
		"difference_rows(r) and the depths of difference_array_test, with the definitions of the " +
		"tensor cost and of the net cost of a collection written out: what is stated of the cost of " +
		"a tensor test holds of half of it. A tensor cost is for one word and a pair has two, which " +
		"is the factor. The terms subtracted read the packets and the prefix level alone, so they " +
		"cancel in the difference of two of these costs on the same packets at one level, which is " +
		"then the difference of the costs of the two tests over the unit of the chapter, for G ≥ 1.",
})}

// DifferenceWidthDef — the common width of a two-letter array at the prefix
// level L, for all the embeddings: the degree of the coefficient field times
// the width of a raw packet at the width index zero less the logarithm of the
// prefix modulus.
var DifferenceWidthDef = differenceWidthDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceWidthDef",
	Key:   "prop_29d0ea5be16a51d9",
	Const: "difference_width",
	Type:  "double_window → num → set(num) → num → num → num → num → num → real",
	Equations: []string{
		"∀𝒲:double_window. ∀G:num. ∀F:set(num). ∀p d a₁ a₂ L:num. " +
			"    difference_width(𝒲, G, F, p, d, a₁, a₂, L) = " +
			"    &nf_degree(𝒲.host) * " +
			"    (raw_width(G, p, d, raw_modulus(𝒲.offset, F, p, a₁, a₂, 0)) - log(&prefix_modulus(F, L)))",
	},
	Reading: "It is the predicted width of a tensor row of a two-letter array at the positions " +
		"where the matrix is the identity: what one more unit of depth of a tap of an output is " +
		"predicted to cost, for one coordinate, when the output is known modulo the prefix modulus.",
})}

// DifferenceRowLengthDef — the logarithmic length of the difference row of
// a built position, for all the embeddings: half the degree of the coefficient
// field times the logarithm of exp(2b/m) + exp(2Mb/m), with b the width, m the
// degree of the base field and M the number of far leaves.
var DifferenceRowLengthDef = differenceRowLengthDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceRowLengthDef",
	Key:   "prop_9187980bdbe903e2",
	Const: "difference_row_length",
	Type:  "double_window → real",
	Equations: []string{
		"∀𝒲:double_window. " +
			"    difference_row_length(𝒲) = " +
			"    &nf_degree(𝒲.host) / " +
			"    &2 * " +
			"    log(exp(&2 * 𝒲.width / &nf_degree(𝒲.base)) + " +
			"        exp(&2 * &window_far_leaves(𝒲.offset) * 𝒲.width / &nf_degree(𝒲.base)))",
	},
	Reading: "The two letters of a built position have the scales exp(b/m) and " +
		"exp(M·b/m), so this is the length of the row (1, −1) of the scaled matrix, summed " +
		"over the embeddings. That row is a pivot of neither marked letter, and the row " +
		"(0, 1), a pivot of both, has a residual length less its pivot length equal to " +
		"minus this number: the two rows together change no prediction at equal depths.",
})}

// DifferenceUnitDef — the unit of the normalization of a two-letter array at
// the calibration integer G: the number of pairs of words, times the batch
// size, times the mass of the sector of the root.
var DifferenceUnitDef = differenceUnitDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceUnitDef",
	Key:   "prop_a304fbfe79f977f2",
	Const: "difference_unit",
	Type:  "num → real",
	Equations: []string{
		"∀G:num. " +
			"    difference_unit(G) = " +
			"    &2 ^ (G - 1) * " +
			"    &calibration_batch(G) * " +
			"    sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)})",
	},
	Reading: "The costs, the values and the fees of the tests of a two-letter " +
		"array are divided by it. It is half the divisor of the net cost of the packets " +
		"of the words, so a quantity for one pair is twice the quantity for one word.",
})}

// DifferenceLetterDef — the letters of the taps of a difference test of a
// two-letter array paired at the position g, at the prefix level L with a more
// digits: first those of the tensor test with the positions before g
// differenced, its rows and then its prefix taps; then, for each pair, the
// letter of the difference of its two rows; then, for each prefix prime in
// increasing order and each pair, the letter of that difference modulo the
// prime to the power L + a.
var DifferenceLetterDef = differenceLetterDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceLetterDef",
	Key:   "prop_9d4beb25e8b45a3f",
	Const: "difference_letter",
	Type: "field_ops(complex) → " +
		"num → " +
		"set(num) → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → num → complex) → " +
		"num",
	Deps: []registry.EntryLike{DifferenceRowsDef, DifferenceWordDef},
	Equations: []string{
		"∀E:field_ops(complex). ∀G:num. ∀F:set(num). ∀g L a:num. " +
			"    difference_letter(E, G, F, g, L, a) = " +
			"    λj:num. λv:(num → num → complex). " +
			"        COND(j < 2 * «words», " +
			"            tensor_letter(E, G, F, λq:num. 2, L, difference_rows(g - 1), j, v), " +
			"            COND(j < 2 * «words» + 2 ^ (G - 1), " +
			"                tensor_letter(E, " +
			"                    G, " +
			"                    F, " +
			"                    λq:num. 2, " +
			"                    L, " +
			"                    difference_rows(g), " +
			"                    difference_word(g, j - 2 * «words», 0), " +
			"                    v), " +
			"                residue_code(E, " +
			"                    calibration_batch(G), " +
			"                    num_set_nth(F, div(«tail»(j), 2 ^ (G - 1))) ^ (L + a), " +
			"                    λi:num. " +
			"                        module_sum(complex_add, " +
			"                            &0, " +
			"                            {ν:num | ν < «words»}, " +
			"                            λν:num. " +
			"                                tensor_coefficient(G, " +
			"                                    λq:num. 2, " +
			"                                    difference_rows(g), " +
			"                                    difference_word(g, rem(«tail»(j), 2 ^ (G - 1)), 0), " +
			"                                    ν) * " +
			"                                v(ν, i)))))",
	},
	Abbrev: Abbrev{
		{Name: "words", Text: "tensor_words(G, λq:num. 2)"},
		{Name: "tail", Text: "λj:num. j - (2 * tensor_words(G, λq:num. 2) + 2 ^ (G - 1))"},
	},
	Reading: "With W the number of words and H the number of pairs, the tap j is the tensor " +
		"row j for j < W, the prefix tap of the word j − W for j < 2W, the literal tap of the " +
		"difference of the pair j − 2W for j < 2W + H, and from there on the tap of the difference " +
		"of the pair (j − 2W − H) mod H modulo a power of the prefix prime number (j − 2W − H) div " +
		"H. The two rows of the pair α are the rows difference_word(g, α, 0) and difference_word(g, " +
		"α, 1) of the matrices difference_rows(g − 1), the near and the far output of the pair, and " +
		"their difference is the row difference_word(g, α, 0) of difference_rows(g). The prefix " +
		"primes are numbered in increasing order by num_set_nth, the prime number i for i below the " +
		"number of primes; a test has no tap beyond those, and what the letters are there is not read.",
})}

// DifferenceTopDef — the depths of the taps of a difference test with the
// scale s, the raises β of the prefix primes, the common raise t and the raise
// u of the differences: with d the depths of the rows of the tensor test at
// the basal depth, the row j is tapped through s · d(j) + t, a prefix tap
// through s times the prefix top, the difference of a pair through s times the
// depth of the pair plus t + u, and the difference modulo the power of the
// prefix prime p through s times the depth of the pair plus β(p).
var DifferenceTopDef = differenceTopDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceTopDef",
	Key:   "prop_5ae0d41a89eb084e",
	Const: "difference_top",
	Type:  "num → set(num) → num → real → (num → real) → real → real → num → real",
	Deps:  []registry.EntryLike{DifferenceRiseDef, DifferenceWordDef},
	Equations: []string{
		"∀G:num. ∀F:set(num). ∀g:num. ∀s:real. ∀β:(num → real). ∀t u:real. " +
			"    difference_top(G, F, g, s, β, t, u) = " +
			"    λj:num. " +
			"        COND(j < «words», " +
			"            s * «depth»(j) + t, " +
			"            COND(j < 2 * «words», " +
			"                s * calibration_prefix_top(G), " +
			"                COND(j < 2 * «words» + 2 ^ (G - 1), " +
			"                    s * «depth»(difference_word(g, j - 2 * «words», 0)) + t + u, " +
			"                    s * «depth»(difference_word(g, rem(«tail»(j), 2 ^ (G - 1)), 0)) + " +
			"                    COND(div(«tail»(j), 2 ^ (G - 1)) < card(F), " +
			"                        β(num_set_nth(F, div(«tail»(j), 2 ^ (G - 1)))), " +
			"                        &0))))",
	},
	Abbrev: Abbrev{
		{Name: "words", Text: "tensor_words(G, λq:num. 2)"},
		{Name: "tail", Text: "λj:num. j - (2 * tensor_words(G, λq:num. 2) + 2 ^ (G - 1))"},
		{Name: "depth", Text: "tensor_depth(G, λq:num. 2, calibration_depth(G), difference_rise(g - 1))"},
	},
	Reading: "The two rows of a pair have one depth, the depth of the pair: the basal " +
		"depth plus the number of the positions before g at which the digit of the pair is 0. " +
		"The depths are linear in (s, β, t, u) together, and nothing else of a difference test " +
		"but the positions of its background and its marker top depends on them. The raise β " +
		"is read at the prefix primes alone, the members of a finite F: beyond the last tap, " +
		"where no prime is numbered, the entry is s times the depth of a pair, so two families " +
		"of raises that agree on F give one function, and so does the linearity entry by entry.",
})}

// DifferenceTableDef — the table of the difference tests of a two-letter
// array paired at the position g, at the prefix level L with a more digits,
// with the background dilated by s and the taps at the depths w: the
// collection of the packets of the words with their markers at the marker top,
// dilated by s, and the taps of difference_letter, the tap j at the depth w(j).
var DifferenceTableDef = differenceTableDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceTableDef",
	Key:   "prop_ba42d6524b302db4",
	Const: "difference_table",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"set(num) → " +
		"(num → tree_packet) → " +
		"num → " +
		"num → " +
		"num → " +
		"real → " +
		"(num → real) → " +
		"window_test",
	Deps: []registry.EntryLike{DifferenceLetterDef},
	Equations: []string{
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
			"∀w:(num → real). " +
			"    difference_table(E, Θ, x, G, δ, μ, F, P, g, L, a, s, w) = " +
			"    window_test_taps(window_test_scale(s, " +
			"            packet_pile(E, " +
			"                Θ, " +
			"                x, " +
			"                G, " +
			"                δ, " +
			"                μ, " +
			"                tensor_words(G, λq:num. 2), " +
			"                P, " +
			"                calibration_marker_top(G))), " +
			"        2 * tensor_words(G, λq:num. 2) + 2 ^ (G - 1) * (1 + card(F)), " +
			"        λj:num. λy:(num → num). " +
			"            difference_letter(E, " +
			"                G, " +
			"                F, " +
			"                g, " +
			"                L, " +
			"                a, " +
			"                j, " +
			"                λα:num. " +
			"                    COND(α < tensor_words(G, λq:num. 2), " +
			"                        pile_output(E, Θ, x, G, δ, μ, P, α, y), " +
			"                        λi:num. complex_of_real(&0))), " +
			"        w)",
	},
	Reading: "The depths of the taps are free: a difference test is this table at the depths " +
		"that are linear in its four parameters, and the table with the background at the origin, " +
		"s = 0, and its taps at any depths is the one whose cost bounds what the taps of a dilated " +
		"test cost near the origin. The dilation multiplies the positions of the background and " +
		"the marker top by s and does not touch the depths w. The windows of the table are the " +
		"markers of the packets, read across the whole sectors of their leaves at the constant top " +
		"s times the marker top; the taps are legs on the vertical, the tap j at the height w(j).",
})}

// DifferenceTestDef — the difference test of a two-letter array paired at
// the position g, at the prefix level L with a more digits: the table of the
// difference tests with the background dilated by s and the taps at the depths
// of difference_top.
var DifferenceTestDef = differenceTestDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceTestDef",
	Key:   "prop_9f941319b5bb40ca",
	Const: "difference_test",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"set(num) → " +
		"(num → tree_packet) → " +
		"num → " +
		"num → " +
		"num → " +
		"real → " +
		"(num → real) → " +
		"real → " +
		"real → " +
		"window_test",
	Deps: []registry.EntryLike{DifferenceTableDef, DifferenceTopDef},
	Equations: []string{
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
			"    difference_test(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u) = " +
			"    difference_table(E, Θ, x, G, δ, μ, F, P, g, L, a, s, difference_top(G, F, g, s, β, t, u))",
	},
	Reading: "At s = 1 and β, t, u zero it is the tensor test with the positions before g " +
		"differenced, together with taps of functions of its rows at the depths of those rows: the " +
		"difference of each pair and its residues. Setting β(p) to 1 at every prefix prime p taps the " +
		"residues one unit above their pairs; t moves the two rows of every pair and their difference " +
		"together, and u the differences alone. The dilation multiplies the positions of the " +
		"background, the marker top, the prefix top and the depths of the pairs by s and leaves the " +
		"raises as they are, so the test at (r · s, r · β, r · t, r · u) is the test at (s, β, t, u) " +
		"dilated by r. The tests at all (s, β, t, u) are one test moved in its positions and tops.",
})}

// DifferenceBandTestDef — a difference test with windows on J auxiliary
// bands: for each band k < J, each pair and each coordinate of the batch, a
// window that reads the image under the label e(k) of that coordinate of the
// near row of the pair, across the sector of the root, on the band I(k), at
// the constant top z(k) above the depth of the row.
var DifferenceBandTestDef = differenceBandTestDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceBandTestDef",
	Key:   "prop_b40f8527cdc1924f",
	Const: "difference_band_test",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"set(num) → " +
		"(num → tree_packet) → " +
		"num → " +
		"num → " +
		"num → " +
		"real → " +
		"(num → real) → " +
		"real → " +
		"real → " +
		"num → " +
		"(num → permutation(complex)) → " +
		"(num → prod(real, real)) → " +
		"(num → real) → " +
		"window_test",
	Deps: []registry.EntryLike{
		DifferenceRiseDef,
		DifferenceWordDef,
		DifferenceTestDef,
	},
	Equations: []string{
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
			"    difference_band_test(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u, J, e, I, z) = " +
			"    window_test_of(window_test_arity(«base»), " +
			"        window_test_alphabet(«base»), " +
			"        window_test_sector(«base»), " +
			"        window_test_legs(«base»), " +
			"        window_test_tapped(«base»), " +
			"        window_test_site(«base»), " +
			"        window_test_masks(«base»), " +
			"        window_test_mask_leg(«base»), " +
			"        window_test_mask_group(«base»), " +
			"        window_test_mask_type(«base»), " +
			"        window_test_mask_across(«base»), " +
			"        window_test_mask_top(«base»), " +
			"        window_test_windows(«base») + J * 2 ^ (G - 1) * calibration_batch(G), " +
			"        λj:num. " +
			"            COND(j < window_test_windows(«base»), " +
			"                window_test_window_leg(«base», j), " +
			"                window_test_legs(packet_pile(E, " +
			"                        Θ, " +
			"                        x, " +
			"                        G, " +
			"                        δ, " +
			"                        μ, " +
			"                        tensor_words(G, λq:num. 2), " +
			"                        P, " +
			"                        calibration_marker_top(G))) + " +
			"                difference_word(g, «pair»(j), 0)), " +
			"        λj:num. λc:num. " +
			"            COND(j < window_test_windows(«base»), " +
			"                window_test_number(«base», j, c), " +
			"                permutation_map(e(«band»(j)), " +
			"                    literal_vector(E, " +
			"                        calibration_batch(G), " +
			"                        c, " +
			"                        rem(j - window_test_windows(«base»), calibration_batch(G))))), " +
			"        λj:num. " +
			"            COND(j < window_test_windows(«base»), " +
			"                window_test_denominator(«base», j), " +
			"                complex_of_real(&1)), " +
			"        λj:num. " +
			"            COND(j < window_test_windows(«base»), " +
			"                window_test_window_type(«base», j), " +
			"                root_sector(calibration_pitch(G))), " +
			"        λj:num. " +
			"            COND(j < window_test_windows(«base»), " +
			"                window_test_window_across(«base», j), " +
			"                root_sector(calibration_pitch(G))), " +
			"        λj:num. " +
			"            COND(j < window_test_windows(«base»), window_test_band(«base», j), I(«band»(j))), " +
			"        λj:num. λξ:(num → real). " +
			"            COND(j < window_test_windows(«base»), " +
			"                window_test_top(«base», j, ξ), " +
			"                s * " +
			"                tensor_depth(G, " +
			"                    λq:num. 2, " +
			"                    calibration_depth(G), " +
			"                    difference_rise(g - 1), " +
			"                    difference_word(g, «pair»(j), 0)) + " +
			"                t + " +
			"                z(«band»(j))))",
	},
	Abbrev: Abbrev{
		{Name: "base", Text: "difference_test(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u)"},
		{Name: "pair", Text: "λj:num. " +
			"    rem(div(j - " +
			"            window_test_windows(difference_test(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u)), " +
			"            calibration_batch(G)), " +
			"        2 ^ (G - 1))"},
		{Name: "band", Text: "λj:num. " +
			"    div(j - window_test_windows(difference_test(E, Θ, x, G, δ, μ, F, P, g, L, a, s, β, t, u)), " +
			"        calibration_batch(G) * 2 ^ (G - 1))"},
	},
	Reading: "A new window names the leg of the row tap it reads, so its floor is the depth of " +
		"that row, s times the depth of the pair plus t, and moves with it; at z(k) = 0 its top is " +
		"its floor and it reads no more than the tap. The windows of the difference test, the " +
		"markers, come first and are unchanged. The bands are frequencies as they stand, not " +
		"multiples of a scale, the labels are elements of the group of E, and the denominators are one.",
})}

// DifferenceTestCostDef — the cost of a test of a two-letter array under
// the zero-scale cost C, for one pair: the cost of the test over the unit.
var DifferenceTestCostDef = differenceTestCostDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceTestCostDef",
	Key:   "prop_3e115bc2ca18e084",
	Const: "difference_test_cost",
	Type:  "(window_test → real) → num → window_test → real",
	Deps:  []registry.EntryLike{DifferenceUnitDef},
	Equations: []string{
		"∀C:(window_test → real). ∀G:num. ∀T:window_test. " +
			"    difference_test_cost(C, G, T) = C(T) / difference_unit(G)",
	},
	Reading: "Nothing is subtracted: the cost of the background and the capacities of the " +
		"markers and of the prefix taps, which a tensor cost leaves out, are in it. They cancel in " +
		"a combination of the costs of tests on one background whose coefficients add up to zero.",
})}

// DifferenceTestValueDef — the mean value of a test of a two-letter array at
// the prime W of the coefficient field, for one pair: the mean Ψ(W) of the
// values of the test in the systems of the population of W, over the unit.
var DifferenceTestValueDef = differenceTestValueDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceTestValueDef",
	Key:   "prop_df4d812f737f1c76",
	Const: "difference_test_value",
	Type: "set(set(num)) → " +
		"(set(complex) → ((num → window_system(num)) → real) → real) → " +
		"num → " +
		"window_test → " +
		"set(complex) → " +
		"real",
	Deps: []registry.EntryLike{DifferenceUnitDef},
	Equations: []string{
		"∀V:set(set(num)). " +
			"∀Ψ:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀G:num. " +
			"∀T:window_test. " +
			"∀W:set(complex). " +
			"    difference_test_value(V, Ψ, G, T, W) = «mean»(W, T) / difference_unit(G)",
	},
	Reading: "Ψ holds the means of a comparison system along the " +
		"ultrafilter V. Tests at different places need not be the same test: " +
		"each place may read the common test at positions and tops of its own.",
})}

// DifferenceTestFeeDef — the fee of the windows of a test of a two-letter
// array at the scale κ, for one pair: the scale times the average over the
// embeddings of the coefficient field of the sum of the marker fees of all the
// windows of the test, over the unit.
var DifferenceTestFeeDef = differenceTestFeeDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceTestFeeDef",
	Key:   "prop_59c5ad7148630a70",
	Const: "difference_test_fee",
	Type:  "field_ops(complex) → num → real → window_test → real",
	Deps:  []registry.EntryLike{DifferenceUnitDef},
	Equations: []string{
		"∀K:field_ops(complex). ∀G:num. ∀κ:real. ∀T:window_test. " +
			"    difference_test_fee(K, G, κ, T) = " +
			"    κ * " +
			"    (Σ_{u∈nf_embeddings(K)} Σ_{j<T.windows} window_marker_fee(K, T, j, u)) / " +
			"    &nf_degree(K) / " +
			"    difference_unit(G)",
	},
	Reading: "It is the whole archimedean fee of the test with every window read as a marker: for " +
		"an integral test with constant tops whose windows are read across the sectors of their types, " +
		"it bounds the sum over any finite set of primes of the weight times the loss, in a comparison " +
		"system of the scale κ. It reads neither the positions nor the tops, and the legs only through " +
		"the assignments, so all the difference tests on the packets of one array have one fee.",
})}

// DifferenceGapDef — the capacity gap of the residues of the differences of
// a two-letter array paired at the position g: the capacity, for one pair, of
// a more digits at every prefix prime through one unit of depth, the degree
// times the logarithm of the prefix modulus of the level a, less what tapping
// the residues of the differences one unit above their pairs adds to the cost.
var DifferenceGapDef = differenceGapDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceGapDef",
	Key:   "prop_d5caa4137bcba80f",
	Const: "difference_gap",
	Type: "(window_test → real) → " +
		"field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"set(num) → " +
		"(num → tree_packet) → " +
		"num → " +
		"num → " +
		"num → " +
		"real",
	Deps: []registry.EntryLike{DifferenceTestDef, DifferenceTestCostDef},
	Equations: []string{
		"∀C:(window_test → real). " +
			"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀P:(num → tree_packet). " +
			"∀g L a:num. " +
			"    difference_gap(C, E, Θ, x, G, δ, μ, F, P, g, L, a) = " +
			"    &nf_degree(E) * log(&prefix_modulus(F, a)) - " +
			"    (difference_test_cost(C, " +
			"            G, " +
			"            difference_test(E, Θ, x, G, δ, μ, F, P, g, L, a, &1, λq:num. &1, &0, &0)) - " +
			"        difference_test_cost(C, " +
			"            G, " +
			"            difference_test(E, Θ, x, G, δ, μ, F, P, g, L, a, &1, λq:num. &0, &0, &0)))",
	},
	Reading: "The residues of the differences modulo the prefix modulus of the " +
		"level L are known from the prefix taps, so a digits at each prefix prime are new " +
		"and the tap of one prime costs at most the degree times a times the logarithm of " +
		"the prime. Where the gap is small the new digits of the differences cost their " +
		"whole capacity: they are nearly independent of everything else the test taps.",
})}

// DifferenceOldTermDef — the old-marker term of a two-letter array paired at
// the position g: the mean over the pairs of the sum, over the two letters and
// the leaves, of the mass of the mark of the symbol of the letter on the leaf,
// times the total length on that leaf of the markers of the packet of the pair
// with that letter other than its current marks, over the degree of the
// coefficient field and the share of the leaf.
var DifferenceOldTermDef = differenceOldTermDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceOldTermDef",
	Key:   "prop_3e82b2209a7d2030",
	Const: "difference_old_term",
	Type:  "double_window → num → (num → tree_packet) → num → real",
	Deps:  []registry.EntryLike{DifferenceWordDef},
	Equations: []string{
		"∀𝒲:double_window. ∀G:num. ∀P:(num → tree_packet). ∀g:num. " +
			"    difference_old_term(𝒲, G, P, g) = " +
			"    real_sum({α:num | α < 2 ^ (G - 1)}, " +
			"        λα:num. " +
			"            real_sum({c:num | c < 2}, " +
			"                λc:num. " +
			"                    real_sum(0 .. window_far_leaves(𝒲.offset), " +
			"                        λl:num. " +
			"                            window_profile_mass(𝒲.host, window_mark(𝒲, c + 1, l)) * " +
			"                            «old»(α, c, l) / " +
			"                            (&nf_degree(𝒲.host) * window_leaf_share(𝒲.offset, l))))) / " +
			"    &2 ^ (G - 1)",
	},
	Abbrev: Abbrev{
		{Name: "old", Text: "λα:num. λc:num. λl:num. " +
			"    packet_length(P(difference_word(g, α, c)), l) - " +
			"    Σ_{γ∈nf_group(𝒲.host).carrier} window_mark_length(𝒲, c + 1, l, γ)"},
	},
	Reading: "The symbol 1 marks the leaf 0 and the symbol 2 the far leaves, so the lengths " +
		"counted are those of the near packet of a pair on the leaf 0 and of its far packet on the " +
		"far leaves. The markers other than the current marks are those of the earlier levels and the " +
		"fillers of the level g, the same for the two packets of a pair. The coefficient of a length " +
		"is the mass of the current marks of its leaf over the degree and the share, with no other " +
		"factor: the one the logarithm of the size of the leaf has in the fee of its current markers.",
})}

// DifferenceOldPrimesDef — the large primes of the old markers of a
// two-letter array at the scale κ: the primes p that carry a frequency of the
// current band of a leaf into the output band of a marker on that leaf of the
// packet of some word.
var DifferenceOldPrimesDef = differenceOldPrimesDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceOldPrimesDef",
	Key:   "prop_efebb6243db86492",
	Const: "difference_old_primes",
	Type:  "double_window → num → real → (num → tree_packet) → set(num)",
	Equations: []string{
		"∀𝒲:double_window. ∀G:num. ∀κ:real. ∀P:(num → tree_packet). " +
			"    difference_old_primes(𝒲, G, κ, P) = " +
			"    {p:num | " +
			"        nat_prime(p) ∧ " +
			"        (∃ν j:num. " +
			"            ν < tensor_words(G, λq:num. 2) ∧ " +
			"            j < packet_markers(P(ν)) ∧ " +
			"            fst(packet_band(P(ν), j)) ≤ " +
			"            &p * COND(packet_leaf(P(ν), j) = 0, κ, κ * exp(𝒲.offset)) * exp(𝒲.width) ∧ " +
			"            &p * COND(packet_leaf(P(ν), j) = 0, κ, κ * exp(𝒲.offset)) ≤ " +
			"            snd(packet_band(P(ν), j)))}",
	},
	Reading: "The current band is the near band at the scale κ on the leaf 0 and " +
		"the far band on every other leaf. For a width below log 2 no prime carries a " +
		"current band into itself, so the markers met are those of the earlier levels " +
		"and the fillers. The labels are not read, and the set may hold primes at " +
		"which no current mark meets an old marker; it is finite for a positive scale.",
})}

// DifferenceOutputSeparatedDef — the near outputs of the pairs of a two-letter
// array are separated at the prime number Q: two of them, of any two pairs,
// coordinates and assignments of the pile, are equal as soon as their
// difference lies in a prime of the field above Q.
var DifferenceOutputSeparatedDef = differenceOutputSeparatedDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceOutputSeparatedDef",
	Key:   "prop_d1b1f4bdc994de87",
	Const: "difference_output_separated",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"(num → tree_packet) → " +
		"num → " +
		"num → " +
		"bool",
	Deps: []registry.EntryLike{DifferenceOutputDef},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀P:(num → tree_packet). " +
			"∀g Q:num. " +
			"    difference_output_separated(E, Θ, x, G, δ, μ, P, g, Q) ⇔ " +
			"    (∀α α' i i':num. ∀y y':(num → num). ∀U:set(complex). " +
			"        α < 2 ^ (G - 1) ∧ " +
			"        α' < 2 ^ (G - 1) ∧ " +
			"        i < calibration_batch(G) ∧ " +
			"        i' < calibration_batch(G) ∧ " +
			"        y ∈ «assignments» ∧ " +
			"        y' ∈ «assignments» ∧ " +
			"        U ∈ nf_above(E, Q) ∧ " +
			"        difference_output(E, Θ, x, G, δ, μ, P, g, α, 0, y, i) - " +
			"        difference_output(E, Θ, x, G, δ, μ, P, g, α', 0, y', i') ∈ " +
			"        U ⇒ " +
			"        difference_output(E, Θ, x, G, δ, μ, P, g, α, 0, y, i) = " +
			"        difference_output(E, Θ, x, G, δ, μ, P, g, α', 0, y', i'))",
	},
	Abbrev: Abbrev{
		{Name: "assignments", Text: "cone_assignments(window_test_body(E, " +
			"        packet_pile(E, " +
			"            Θ, " +
			"            x, " +
			"            G, " +
			"            δ, " +
			"            μ, " +
			"            tensor_words(G, λq:num. 2), " +
			"            P, " +
			"            calibration_marker_top(G))))"},
	},
	Reading: "Reduction modulo a prime above Q is one-to-one on the values the " +
		"near outputs take, so the residue of a near output names it: this is what lets " +
		"a window read at Q recover the letter of a row. It holds of every Q outside a " +
		"finite set, the primes that divide a difference of two distinct values.",
})}

// DifferenceBandsCoverDef — the bands I(0), …, I(J − 1) cover the circle of
// the number Q: every real number is, up to an integer multiple of log Q, in
// the logarithmic interval of one of them.
var DifferenceBandsCoverDef = differenceBandsCoverDefThm{family.Define(registry.DefEntry{
	Name:  "DifferenceBandsCoverDef",
	Key:   "prop_c36fce625df345d2",
	Const: "difference_bands_cover",
	Type:  "num → (num → prod(real, real)) → num → bool",
	Equations: []string{
		"∀J:num. ∀I:(num → prod(real, real)). ∀Q:num. " +
			"    difference_bands_cover(J, I, Q) ⇔ " +
			"    (∀v:real. ∃i:num. ∃m:int. " +
			"        i < J ∧ " +
			"        log(fst(I(i))) ≤ v + real_of_int(m) * log(&Q) ∧ " +
			"        v + real_of_int(m) * log(&Q) ≤ log(snd(I(i))))",
	},
	Reading: "Each frequency has a multiple by a power of Q in one of the bands, so windows on " +
		"the bands read every frequency through a dilation by a power of Q. With J = 0 no bands cover.",
})}
