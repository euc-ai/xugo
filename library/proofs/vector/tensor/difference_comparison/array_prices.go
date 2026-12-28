// array_prices.go — the prices of a two-letter array: the admissibility of
// its matrices and increments, the lengths and the pivots of the rows of a
// position, the tower of the arrays of all the stages, the cost of a tensor
// test for one pair as a tensor cost, the costs of the difference tests
// against those of the tensor tests, and the estimates of the costs: a common
// shift of the pairs, the extension by a level, the mean over the stages of
// the tap of a difference, and the capacity gap of the residues.

package difference_comparison

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_extension"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/galois_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/phase_schedule"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/cone_value/cone_tap_bound"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/marked_system"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/probe_limit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_array"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/two_slot_probe"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

var DifferenceRowsAdmissible = differenceRowsAdmissibleThm{family.Add(registry.ProofEntry{
	Name: "DifferenceRowsAdmissible",
	Key:  "prop_a864bb614566c7de",
	Reading: "With its first r positions differenced, r at most the stage g, a " +
		"two-letter array has admissible matrices at that stage and admissible increments " +
		"with the bound one: what is stated of the tensor tests of an array holds of these. " +
		"The field enters through its integers 0, 1 and −1 alone. The hypothesis r ≤ g is " +
		"what leaves the identity and zero increments at every position beyond the stage.",
	Deps: []registry.EntryLike{
		DifferenceRowsDef,
		DifferenceRiseDef,
		tensor_array.TensorRowsOnDef,
		tensor_array.TensorRiseOnDef,
	},
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀G g r:num.",
		Hypotheses: []string{
			"nf_host(E)",
			"r ≤ g",
		},
		Conclusion: "tensor_rows_on(E, G, g, λq:num. 2, difference_rows(r)) ∧ " +
			"tensor_rise_on(G, g, λq:num. 2, &1, difference_rise(r))",
	},
		"Unfold the two definitions. The entries are 0, 1 and −1, integers of every number field, "+
			"of absolute value at most one at every embedding. The matrix of a differenced position "+
			"has the inverse with the rows (1, 1) and (0, 1), and a position beyond r, so every "+
			"position beyond the stage, carries the identity and zero increments. The increments of a "+
			"differenced position are 1 and 0 along the rows, between zero and one and not increasing."),
})}

var DifferenceRowLengths = differenceRowLengthsThm{family.Add(registry.ProofEntry{
	Name: "DifferenceRowLengths",
	Key:  "prop_47ae6573b8155adc",
	Reading: "At a differenced position of a two-letter array the difference row is a pivot of " +
		"neither marked letter and has the logarithmic residual length difference_row_length(𝒲), " +
		"and the row of the far letter is a pivot of both: the residual length less the pivot " +
		"length is that number for the first row and minus that number for the second. At every " +
		"other position, built or not, each row has its residual length equal to its pivot length. " +
		"The two letters of a built position have the scales exp(b/m) and exp(M·b/m), b the width, " +
		"m the degree of the base field and M the number of far leaves; the second needs the class " +
		"of the window in the group of the base field. The drop D of a reserve letter is not read. " +
		"With the scales s₀ and s₁ of the two letters the difference row has the residual length " +
		"√(s₀² + s₁²) and the row of the far letter s₀ · s₁ over that root, which gives the two " +
		"signs. The claim holds at every position q and asks neither b < x nor b ≤ 1/10.",
	Deps: []registry.EntryLike{
		DifferenceRowsDef,
		DifferenceRowLengthDef,
		tensor_array.RowLengthSum,
		tensor_array.MarkedPivotCount,
		phase_schedule.WindowMarkLengths,
		galois_window.GaloisTowerRestriction,
		field_extension.TowerLaw,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀D:real. ∀g r q l:num.",
		Hypotheses: []string{
			"nf_galois_tower(𝒲.base, 𝒲.host)",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"&0 < 𝒲.width",
			"r ≤ g",
			"l < 2",
		},
		Conclusion: "(q ≤ r ⇒ " +
			"    (marked_pivot(2, difference_rows(r, q), {k:num | k < 2 ∧ k + 1 = 1}, l) ⇔ l = 1) ∧ " +
			"    (marked_pivot(2, difference_rows(r, q), {k:num | k < 2 ∧ k + 1 = 2}, l) ⇔ l = 1) ∧ " +
			"    row_length(𝒲.host, 2, difference_rows(r, q), «scale», 0) = difference_row_length(𝒲)) ∧ " +
			"row_length(𝒲.host, 2, difference_rows(r, q), «scale», l) - " +
			"tensor_pivot(𝒲, g, λv:num. 2, λv:num. λk:num. k + 1, difference_rows(r), q, l) = " +
			"COND(q ≤ r, COND(l = 0, difference_row_length(𝒲), -difference_row_length(𝒲)), &0)",
		Abbrev: Abbrev{
			{Name: "scale", Text: "tensor_scale(𝒲, D, g, λv:num. λk:num. k + 1, λv:num. ∅, q)"},
		},
	},
		"The entries are rational integers, fixed by every embedding, so a logarithmic length is "+
			"the degree of the host field times the logarithm of a residual length of one real matrix. "+
			"The mark of the symbol 1 has the length b at the labels over the identity on the leaf 0, "+
			"that of the symbol 2 at the labels over the class of the window on each far leaf, and a "+
			"fibre of the restriction to the base field has as many labels as the degree of the host "+
			"field over the base field; with the degrees multiplying along the tower this gives the two "+
			"scales. The row (1, −1) comes first, so its residual length is its length, the root of the "+
			"sum of the squares of the two scales, and no multiple of it but zero vanishes at a letter. "+
			"The sum of the two rows vanishes outside the near letter and the row (0, 1) outside the "+
			"far letter, so the second row is a pivot of both, as the count of the pivots also gives; "+
			"its pivot length is the sum of the lengths of the two patterns, which is the sum of the "+
			"two residual lengths, the matrix having an integral inverse. Under the identity each row "+
			"is the pivot of its own letter alone and has the scale of that letter for residual length; "+
			"at a position not built the scales are one and the pivot lengths zero."),
})}

var DifferenceTowerExists = differenceTowerExistsThm{family.Add(registry.ProofEntry{
	Name: "DifferenceTowerExists",
	Key:  "prop_2d5c99bd77430d1b",
	Reading: "At every large calibration integer, for the data of a schedule and raw " +
		"packets at every width index, there is a tower of two-letter arrays: at the stage 0 " +
		"every packet is the raw packet of the width index zero, and each stage arises from the " +
		"one before by one level, a word taking the level for the symbol of its letter at the " +
		"new position, at the candidate 1. The raw packets of the other width indices are " +
		"required by the definition of an array and are not used. The threshold does not depend " +
		"on the set of the prefix primes. The tower is built by recursion from B(0), each step " +
		"a level of the schedule with the forbidden set F ∪ {p}, for a symbol at most 2 and the " +
		"candidate 1; the threshold is the one of the existence of a level, taken at least 1.",
	Deps: []registry.EntryLike{
		DifferenceArrayOnDef,
		DifferenceTowerOnDef,
		marked_system.PacketLevelExists,
		tensor_array.TensorAlphabetOnDef,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window.",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"&0 < 𝒲.width",
		},
		Conclusion: "∃G₀:num. " +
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
			"    G₀ ≤ G ∧ " +
			"    batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"    digit_frame(𝒲.host, 𝒲.offset, G, F, p, d, a₁, a₂, δ) ∧ " +
			"    calibrated_periods(𝒲.host, G, F ∪ {p}, R) ∧ " +
			"    filler_partition(𝒲, G, R, F ∪ {p}, T) ∧ " +
			"    band_placement(𝒲, G, R, T, Λ, Y) ∧ " +
			"    &4 * &G ≤ Λ ∧ " +
			"    (∀i:num. " +
			"        i ≤ G ⇒ " +
			"        tree_packet_on(𝒲.host, 𝒲.offset, G, B(i)) ∧ " +
			"        packet_raw(𝒲.host, " +
			"            𝒲.offset, " +
			"            G, " +
			"            p, " +
			"            d, " +
			"            raw_modulus(𝒲.offset, F, p, a₁, a₂, i), " +
			"            μ, " +
			"            B(i))) ⇒ " +
			"    ∃Q:(num → num → tree_packet). " +
			"        difference_tower_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, B, Q)",
	},
		"By recursion on the stage. A packet of the tree can be taken through any level of the "+
			"schedule for any symbol up to 2 and any candidate, and what arises is a packet of the "+
			"tree; choose one for each word at each stage, the symbol being the digit of the word "+
			"at the new position plus one, starting from the raw packet of the width index zero. "+
			"By construction the packet of a word at a stage is built from that raw packet through "+
			"the levels up to the stage, with the symbols of its letters and the candidate 1, and "+
			"no word has a reserve letter. Alphabets with two letters, the symbols 1 and 2 and no "+
			"reserve letter are admissible, and the candidate 1 lies in the range of a level."),
})}

var DifferenceArrayCostTensor = differenceArrayCostTensorThm{family.Add(registry.ProofEntry{
	Name: "DifferenceArrayCostTensor",
	Key:  "prop_d24acd991292cc50",
	Reading: "The cost of a tensor test of a two-letter array for one pair is twice the tensor " +
		"cost at the two-letter alphabets, the matrices difference_rows(r) and the depths of the " +
		"increments difference_rise(r) over the basal depth plus t. It holds at every value of " +
		"every parameter, being the two definitions read side by side; what the chapter of the " +
		"tensor arrays states of a tensor cost is read of the costs of this chapter through it.",
	Deps: []registry.EntryLike{
		DifferenceArrayCostDef,
		DifferenceArrayTestDef,
		tensor_array.TensorCostDef,
		tensor_array.TensorTestDef,
		marked_system.PacketNetCostDef,
	},
	Build: family.Card(
		"∀C:(window_test → real). "+
			"∀E:field_ops(complex). "+
			"∀Θ:set(real). "+
			"∀x:real. "+
			"∀G:num. "+
			"∀δ:complex. "+
			"∀μ:(num → num → num → complex). "+
			"∀F:set(num). "+
			"∀P:(num → tree_packet). "+
			"∀L r:num. "+
			"∀t:real. "+
			"    difference_array_cost(C, E, Θ, x, G, δ, μ, F, P, L, r, t) = "+
			"    &2 * "+
			"    tensor_cost(C, "+
			"        E, "+
			"        Θ, "+
			"        x, "+
			"        G, "+
			"        δ, "+
			"        μ, "+
			"        F, "+
			"        λq:num. 2, "+
			"        P, "+
			"        L, "+
			"        difference_rows(r), "+
			"        tensor_depth(G, λq:num. 2, calibration_depth(G) + t, difference_rise(r)))",
		"Unfold the cost and the tensor test of the array on the left, and on the right "+
			"the tensor cost, the net cost of a collection and the tensor test. The two sides "+
			"are one term: the zero-scale cost of the collection of the packets of the words "+
			"with the taps of the tensor test, less the cost of the pile of the frames and the "+
			"capacities of the markers, over the number of words, the batch size and the mass "+
			"of the sector of the root, less the capacity of the prefix taps of one packet."),
})}

var DifferenceTemplateCosts = differenceTemplateCostsThm{family.Add(registry.ProofEntry{
	Name: "DifferenceTemplateCosts",
	Key:  "prop_dc7ee07d4e8e3283",
	Reading: "The costs of the difference tests against those of the tensor tests. At every large " +
		"calibration integer, on the packets of a two-letter array built through a stage g ≥ 1, at " +
		"every prefix level L and number a of further digits, three difference tests have the " +
		"zero-scale costs of tensor tests: the test with no raise costs what the tensor test with the " +
		"positions before g differenced costs at the basal depth; the test with the pairs, their " +
		"differences and the residues lowered by one, what that tensor test costs one unit lower; and " +
		"the test with the differences raised by one, what the tensor test with the position g " +
		"differenced too costs. With the differences raised by one the test costs the same whether the " +
		"residues stand one above the pairs or at them. And the test with the pairs lowered by one and " +
		"the residues raised by one costs, for one pair, at most the lowered test plus twice the " +
		"capacity of the new digits, the degree times the logarithm of the prefix modulus of the level " +
		"a. The four equalities are between costs of whole tests, nothing subtracted: the background " +
		"and the capacities that the cost of a tensor test for one pair leaves out read the packets " +
		"and L alone, so the difference of two of these costs is, over the unit, the difference of the " +
		"corresponding costs for one pair. In the lowered test the residues go down with the pairs; " +
		"left in place they would stand above the lowered rows and would not be free. The tests " +
		"compared are different records with different legs: a tap added on one side is a function of " +
		"tapped legs at a site no deeper than theirs. In the test with the differences raised the near " +
		"row of a pair is recovered as its difference, one unit deeper, plus its far row.",
	Deps: []registry.EntryLike{
		DifferenceBandTestOn,
		DifferenceWordDef,
		DifferenceLetterDef,
		DifferenceTopDef,
		DifferenceTableDef,
		DifferenceTestDef,
		DifferenceTestCostDef,
		DifferenceArrayTestDef,
		DifferenceUnitDef,
		tensor_array.TensorTestDef,
		window_product_formula.WindowZeroCostDef,
		marked_system.PacketShadowExists,
		marked_system.CalibrationScalesOrdered,
		cone_tap_bound.ConeReadTapFree,
		probe_limit.ProbeTapFunctionFree,
		probe_limit.ProbeLimitTapFunctionSupplied,
		probe_limit.ProbeLimitDefectBound,
		two_slot_probe.PrefixProbeCapacity,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{
			"double_window_on(𝒲)",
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
			"    1 ≤ g ⇒ " +
			"    C(difference_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, g, L, a, &1, λn:num. &0, &0, &0)) = " +
			"    C(difference_array_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, L, g - 1, &0)) ∧ " +
			"    C(difference_test(𝒲.host, " +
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
			"            &1, " +
			"            λn:num. -(&1), " +
			"            -(&1), " +
			"            &0)) = " +
			"    C(difference_array_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, L, g - 1, -(&1))) ∧ " +
			"    C(difference_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, g, L, a, &1, λn:num. &0, &0, &1)) = " +
			"    C(difference_array_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, L, g, &0)) ∧ " +
			"    C(difference_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, g, L, a, &1, λn:num. &1, &0, &1)) = " +
			"    C(difference_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, g, L, a, &1, λn:num. &0, &0, &1)) ∧ " +
			"    difference_test_cost(C, " +
			"        G, " +
			"        difference_test(𝒲.host, " +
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
			"            &1, " +
			"            λn:num. &1, " +
			"            -(&1), " +
			"            &0)) ≤ " +
			"    difference_test_cost(C, " +
			"        G, " +
			"        difference_test(𝒲.host, " +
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
			"            &1, " +
			"            λn:num. -(&1), " +
			"            -(&1), " +
			"            &0)) + " +
			"    &2 * (&nf_degree(𝒲.host) * log(&prefix_modulus(F, a)))",
	},
		"The tests are admissible, so their costs are their values in a limit system of scale zero, "+
			"where a tap of a function of tapped values, at a site no deeper than theirs, costs nothing in "+
			"a test and in every extension of it, and neither the dilation by one nor the order of the legs "+
			"enters a cost. At equal depths the difference of a pair and its residues are functions of its "+
			"two rows, so the difference test with no raise costs what the tensor test with the positions "+
			"before g differenced costs, with the same prefix taps on the same packets, and so does the "+
			"test with everything lowered by one against the tensor test at the common depth lowered by "+
			"one. With the difference of a pair tapped one unit above its far row, the near row is their "+
			"sum and the residues are functions of the difference, wherever between the two depths they "+
			"stand: this is the tensor test with the position g differenced too, the first row of the "+
			"position tapped one unit deeper than the second, and the fourth equality. For the inequality "+
			"start from the lowered test and raise the residues by two units: the residue of a difference "+
			"modulo the prefix modulus of the level L is a function of the prefix taps of the outputs, "+
			"which stand at the prefix top, far above, so by the capacity of one prefix over another the "+
			"residue modulo the power L + a of a prime costs at most the height times the degree times a "+
			"times the logarithm of the prime for each coordinate, and the primes of the frame are distinct."),
})}

var ArrayCommonShift = arrayCommonShiftThm{family.Add(registry.ProofEntry{
	Name: "ArrayCommonShift",
	Key:  "prop_7976cb29bf57699e",
	Reading: "At every large calibration integer, lowering by one the common depth of the " +
		"tensor test of a two-letter array with its first r ≤ g positions differenced lowers the " +
		"cost for one pair by twice the common width, up to 2/G⁵, at every prefix level from 1 to " +
		"twice the number of prefix levels. At r = g − 1 it compares the test that taps the two " +
		"outputs of every pair at their common depth with the test that taps them one unit lower. " +
		"The factor two is the two words of a pair; the background and the capacities that a tensor " +
		"cost leaves out are the same in the two tests. The range of the prefix level is the one of " +
		"the common shift of a tensor test, read at the shift by one up to the basal depth, and r ≤ " +
		"g is all the admissibility of the matrices asks, so the stage g = 0 is allowed.",
	Deps: []registry.EntryLike{
		DifferenceArrayOnDef,
		DifferenceArrayCostTensor,
		DifferenceWidthDef,
		DifferenceRowsAdmissible,
		tensor_array.TensorCommonShift,
		tensor_array.TensorPredictionUniform,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{
			"double_window_on(𝒲)",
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
			"∀L r:num. " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ " +
			"    r ≤ g ∧ " +
			"    1 ≤ L ∧ " +
			"    L ≤ 2 * calibration_prefix_levels(G) ⇒ " +
			"    |difference_array_cost(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, L, r, &0) - " +
			"        difference_array_cost(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, L, r, -(&1)) - " +
			"        &2 * difference_width(𝒲, G, F, p, d, a₁, a₂, L)| ≤ " +
			"    &2 / &G ^ 5",
	},
		"The cost for one pair is twice a tensor cost. A tensor cost is its prediction plus "+
			"its discrepancy, and the matrices and the increments are admissible at the stage. "+
			"A common shift of all the depths by one, from one unit below the basal depth, "+
			"changes the discrepancy by at most 1/G⁵. The prediction is affine in the depths, "+
			"so it changes by its value at the common depth one, which is the degree times the "+
			"common width, there being no reserve letter. Double for the two words of a pair."),
})}

var ArrayLevelExtension = arrayLevelExtensionThm{family.Add(registry.ProofEntry{
	Name: "ArrayLevelExtension",
	Key:  "prop_45047fa393521135",
	Reading: "At every large calibration integer, taking a two-letter array through the level " +
		"g + 1 without differencing the new position lowers the discrepancy of its tensor test at " +
		"the basal depth by at most 1/G², at every prefix level. Every packet goes through the " +
		"level for the symbol of its letter at the new position, at the candidate 1, and the " +
		"matrices and the increments stay those of the first g positions differenced. Only this " +
		"side is stated: nothing bounds the rise of the discrepancy. The two predictions are " +
		"equal, the new position carrying the identity, and the prefix level is unrestricted " +
		"because the targets of the prefix taps are over the prefix primes, which the schedule " +
		"avoids. The step on the costs is the additivity of a cost over the two interleaved " +
		"halves of the collection, each with its markers and taps, read in both directions.",
	Deps: []registry.EntryLike{
		DifferenceArrayOnDef,
		DifferenceRowLengths,
		marked_system.PacketLevelComparison,
		marked_system.PacketReadingSplitCost,
		marked_system.WindowTestPileCost,
		tensor_array.TensorDiscrepancyDef,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{
			"double_window_on(𝒲)",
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
			"∀B P Q:(num → tree_packet). " +
			"∀L:num. " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ " +
			"    difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, suc(g), B, Q) ∧ " +
			"    (∀ν:num. " +
			"        ν < tensor_words(G, λq:num. 2) ⇒ " +
			"        packet_level(𝒲, " +
			"            G, " +
			"            R, " +
			"            T, " +
			"            Y, " +
			"            suc(g), " +
			"            word_digit(λq:num. 2, suc(g), ν) + 1, " +
			"            1, " +
			"            P(ν), " +
			"            Q(ν))) ⇒ " +
			"    tensor_discrepancy(C, " +
			"        𝒲, " +
			"        Θ, " +
			"        G, " +
			"        δ, " +
			"        μ, " +
			"        F, " +
			"        p, " +
			"        d, " +
			"        a₁, " +
			"        a₂, " +
			"        g, " +
			"        λq:num. 2, " +
			"        λq:num. λk:num. k + 1, " +
			"        λq:num. ∅, " +
			"        P, " +
			"        L, " +
			"        difference_rows(g), " +
			"        tensor_depth(G, λq:num. 2, calibration_depth(G), difference_rise(g))) - " +
			"    &1 / &G ^ 2 ≤ " +
			"    tensor_discrepancy(C, " +
			"        𝒲, " +
			"        Θ, " +
			"        G, " +
			"        δ, " +
			"        μ, " +
			"        F, " +
			"        p, " +
			"        d, " +
			"        a₁, " +
			"        a₂, " +
			"        suc(g), " +
			"        λq:num. 2, " +
			"        λq:num. λk:num. k + 1, " +
			"        λq:num. ∅, " +
			"        Q, " +
			"        L, " +
			"        difference_rows(g), " +
			"        tensor_depth(G, λq:num. 2, calibration_depth(G), difference_rise(g)))",
	},
		"The two predictions are equal row by row: the stage enters a predicted width at the new "+
			"position alone, where the matrix is the identity and each row has its residual length "+
			"equal to its pivot length once the position is built, both being zero before. For the "+
			"costs, split the words by their letter at the new position. The matrix there is the "+
			"identity, so a tensor row combines outputs of words with its own letter and a prefix tap "+
			"reads one output. The two sets of words are interleaved in the numbering of the words, and "+
			"the tensor test is a reading of the whole collection whose taps each read the packets of "+
			"one of the two; so by the split of a reading its cost is the sum of the costs of the two "+
			"halves, each with its packets, markers and taps, before the level and after it. The cost "+
			"of the pile of the frames is the sum of the costs of the frames, and the capacities of the "+
			"markers add, so the net cost of the whole is the mean of the two net costs. In each half "+
			"every packet takes the level for one symbol at one candidate, and the half is an output "+
			"test with targets over the prefix primes, which are among the primes the schedule avoids; "+
			"by the comparison of a level its net cost is at least that of the truncated collection "+
			"less 1/G². The capacity of the prefix taps is the same before and after."),
})}

var ArrayDifferenceMean = arrayDifferenceMeanThm{family.Add(registry.ProofEntry{
	Name: "ArrayDifferenceMean",
	Key:  "prop_38489e71d00036b",
	Reading: "On a tower of two-letter arrays, at one prefix level from 1 to twice the number of " +
		"prefix levels: the mean over the stages g = 1, …, G of what tapping the difference of every " +
		"pair one unit deeper adds to the cost for one pair, less the common width and the length of " +
		"the difference row, is at most 4·(log G)^ρ/√G + 2/G², with one exponent ρ at all large " +
		"calibration integers. The bound is one-sided and is for the mean over the stages; nothing is " +
		"stated of a single stage. The tower is load-bearing: the sum telescopes because the array of " +
		"a stage, truncated by its last level, is the array of the stage before. For one word the " +
		"difference rows with the increment one raise the prediction by half of the common width plus " +
		"the row length, so a summand is twice the rise of the discrepancy between the two sets of " +
		"rows on the packets of its stage. In the bound the first term is the two discrepancies at " +
		"the stages 0 and G over G, and the second the 1/G² that each extension of a level loses.",
	Deps: []registry.EntryLike{
		DifferenceTowerOnDef,
		DifferenceArrayCostTensor,
		DifferenceWidthDef,
		DifferenceRowsAdmissible,
		DifferenceRowLengths,
		ArrayLevelExtension,
		marked_system.PacketReadingSplitCost,
		tensor_array.TensorRowPrediction,
		tensor_array.TensorDiscrepancy,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{
			"double_window_on(𝒲)",
		},
		Conclusion: "∃ρ:num. " +
			"∃G₀:num. " +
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
			"∀B:(num → tree_packet). " +
			"∀Q:(num → num → tree_packet). " +
			"∀L:num. " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    difference_tower_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, B, Q) ∧ " +
			"    1 ≤ L ∧ " +
			"    L ≤ 2 * calibration_prefix_levels(G) ⇒ " +
			"    real_sum(1 .. G, " +
			"        λg:num. " +
			"            difference_array_cost(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Q(g), L, g, &0) - " +
			"            difference_array_cost(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, Q(g), L, g - 1, &0) - " +
			"            difference_width(𝒲, G, F, p, d, a₁, a₂, L) - " +
			"            difference_row_length(𝒲)) / " +
			"    &G ≤ " +
			"    &4 * log(&G) ^ ρ / real_sqrt(&G) + &2 / &G ^ 2",
	},
		"At the stage g the two costs are on the packets of that stage, and their difference is "+
			"twice the difference of the predictions plus twice the difference of the "+
			"discrepancies. Replacing the identity and the zero increments of the position g by the "+
			"difference rows with the increment one on the first raises the prediction, for one "+
			"word, by half of the common width plus the residual length of the difference row less "+
			"its pivot length, which is zero. The discrepancy with the position g not differenced "+
			"is at least that of the stage before less 1/G², by the extension of a level. So the "+
			"summand is at most twice the rise of the discrepancy from the stage g − 1 to the stage "+
			"g, plus 2/G². The sum telescopes to twice the discrepancy at the stage G less that at "+
			"the stage 0, each at most √G times a power of log G in absolute value; divide by G."),
})}

var ArrayPrefixGap = arrayPrefixGapThm{family.Add(registry.ProofEntry{
	Name: "ArrayPrefixGap",
	Key:  "prop_b0a1ac5ac8bc8d4b",
	Reading: "At every large calibration integer the capacity gap of the residues of the " +
		"differences of a two-letter array is at least zero at every prefix level: tapping the a new " +
		"digits of every difference at every prefix prime one unit above its pair costs at most their " +
		"capacity. And its mean over the prefix levels 1, …, G⁴⁰ is at most 2/G³⁰, at every stage g ≥ 1 " +
		"and for every number a ≤ G of new digits: on average over the levels the new digits cost their " +
		"whole capacity. With no prefix prime, and at a = 0, the gap is zero. Given its residue modulo " +
		"the power L of a prefix prime, which the prefix taps hold, a coordinate has at most as many " +
		"residues modulo the power L + a as the a-th power of the norm of the prime: this is the sign. " +
		"The bound a ≤ G is the range in which the extension of the prefix by a further digits is read.",
	Deps: []registry.EntryLike{
		DifferenceGapDef,
		DifferenceRowsAdmissible,
		DifferenceBandTestOn,
		DifferenceTemplateCosts,
		DifferenceArrayCostTensor,
		two_slot_probe.PrefixProbeCapacity,
		cone_tap_bound.ConeTapBound,
		probe_limit.ProbeLimitTapFunctionSupplied,
		tensor_array.TensorPrefixExtension,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num).",
		Hypotheses: []string{
			"double_window_on(𝒲)",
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
			"∀a:num. " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    difference_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, g, B, P) ∧ " +
			"    1 ≤ g ∧ " +
			"    a ≤ G ⇒ " +
			"    (∀L:num. &0 ≤ difference_gap(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, g, L, a)) ∧ " +
			"    prefix_average(G, λL:num. difference_gap(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, P, g, L, a)) ≤ " +
			"    &2 / &G ^ 30",
	},
		"For the sign: the residue of a difference modulo the power L of a prefix prime is a function of "+
			"the prefix taps, which stand at the prefix top, far above the pair. Given it, the residue "+
			"modulo the power L + a takes at most as many values as the a-th power of the norm of the prime, "+
			"and by the capacity of one prefix over another its tap through one more unit of depth costs at "+
			"most the mass of the sector times the logarithm of that number. For the mean: from the test "+
			"with the residues raised, read the new digits of every difference from one unit above its pair "+
			"to the prefix top and those of every far output from the depth of its pair to the prefix top, "+
			"each unit of depth at no more than the capacity of the digits. Differences and far outputs give "+
			"the near outputs and the inverse matrices the outputs of the packets, so the tensor test of the "+
			"level L + a is supplied and costs no more. The test with no raise costs what the tensor test of "+
			"the level L costs. So the gap is at most the rise of the capacity of the prefix taps of a pair "+
			"from the level L to the level L + a, less twice the capacity of the digits times the mean depth "+
			"of the rows, less the rise of the whole cost; and the first of these is what the rise of a "+
			"tensor cost leaves out. By the extension of the prefix the prefix average of the rise of the "+
			"tensor cost for one pair is minus twice the capacity times the mean depth, up to 2/G³⁰."),
})}
