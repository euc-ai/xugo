package tree_calibration

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/double_window"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/phase_schedule"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/arithmetic_jet"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/marked_system"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/term_circuit"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/window_product_formula"
	"github.com/euc-ai/xugo/library/registry"
)

var RowLengthSum = rowLengthSumThm{family.Add(registry.ProofEntry{
	Name: "RowLengthSum",
	Key:  "prop_e4825d1f5a082ce0",
	Reading: "For a square matrix of integers of a number field with an inverse of the same " +
		"kind and a positive diagonal scale of the columns, the logarithmic residual lengths of " +
		"the rows add up to the degree of the field times the sum of the logarithms of the scale.",
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀n:num. ∀A:(num → num → complex). ∀S:(num → real).",
		Hypotheses: []string{
			"nf_galois(E)",
			"∀i k:num. i < n ∧ k < n ⇒ A(i, k) ∈ nf_integers(E).carrier",
			"∃J:(num → num → complex). " +
				"    (∀i k:num. i < n ∧ k < n ⇒ J(i, k) ∈ nf_integers(E).carrier) ∧ " +
				"    (∀i k:num. " +
				"        i < n ∧ k < n ⇒ " +
				"        module_sum(complex_add, &0, {t:num | t < n}, λt:num. A(i, t) * J(t, k)) = " +
				"        COND(i = k, complex_of_real(&1), complex_of_real(&0)))",
			"∀k:num. k < n ⇒ &0 < S(k)",
		},
		Conclusion: "(Σ_{l<n} row_length(E, n, A, S, l)) = &nf_degree(E) * (Σ_{k<n} log(S(k)))",
	},
		"At one embedding the residual lengths of the rows of the embedded and scaled matrix "+
			"multiply to the absolute value of its determinant, by orthogonalizing the rows in "+
			"order. That determinant is the image of the determinant of the matrix times the "+
			"product of the scale. The determinant is a unit of the integers, so the product of "+
			"its absolute values over the embeddings, the absolute value of its norm, is one."),
})}

var MarkedPivotCount = markedPivotCountThm{family.Add(registry.ProofEntry{
	Name: "MarkedPivotCount",
	Key:  "prop_b338871d648567ad",
	Reading: "For a square matrix with independent rows, the rows that " +
		"are pivots of a set of columns are as many as the columns of the set.",
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀A:(num → num → complex). ∀S:set(num).",
		Hypotheses: []string{
			"∀c:(num → complex). " +
				"    (∀k:num. " +
				"        k < n ⇒ module_sum(complex_add, &0, {i:num | i < n}, λi:num. c(i) * A(i, k)) = &0) ⇒ " +
				"    (∀i:num. i < n ⇒ c(i) = &0)",
		},
		Conclusion: "card({l:num | l < n ∧ marked_pivot(n, A, S, l)}) = card({k:num | k < n ∧ k ∈ S})",
	},
		"Let U be the space of the vectors that vanish outside S and F(l) the span of the "+
			"rows up to l. The dimension of the intersection of F(l) with U rises by one at l "+
			"exactly when a vector of the intersection has a nonzero coefficient at the row l, "+
			"the rows being independent, and by nothing otherwise. The n rows span everything, "+
			"so the rises add up to the dimension of U, the number of columns of S."),
})}

var TensorPredictionUniform = tensorPredictionUniformThm{family.Add(registry.ProofEntry{
	Name: "TensorPredictionUniform",
	Key:  "prop_d5e7c6835a33cd41",
	Reading: "When every tensor row is tapped through one depth, the predicted cost is the " +
		"depth times the degree times the common width less the drop at a reserve letter times " +
		"the mean number of reserve letters of a word: the pivot lengths cancel the growth of " +
		"the marked letters, and the prediction is the degree times the mean residual width.",
	Deps: []registry.EntryLike{
		RowLengthSum,
		MarkedPivotCount,
		phase_schedule.WindowMarkLengths,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. " +
			"∀G n₀:num. " +
			"∀D W t:real. " +
			"∀g:num. " +
			"∀n:(num → num). " +
			"∀σ:(num → num → num). " +
			"∀Z:(num → set(num)). " +
			"∀m:(num → num → num → complex).",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"tensor_alphabet_on(G, n₀, n, σ, Z)",
			"tensor_rows_on(𝒲.host, G, g, n, m)",
		},
		Conclusion: "tensor_prediction(𝒲, G, D, W, g, n, σ, Z, m, λj:num. t) = " +
			"t * &nf_degree(𝒲.host) * (W - D * real_sum(1 .. G, λq:num. &card(Z(q)) / &n(q)))",
	},
		"The digits of a uniform row are uniform at each position, so the mean over the rows of the "+
			"sum over the positions is the sum of the means over the rows of each matrix. At one position "+
			"the residual lengths add up to the degree times the sum of the logarithms of the scale, and "+
			"the pivot lengths to the length of the pattern of each marked letter, once for each such "+
			"letter; the two agree on the marked letters, the patterns of the blank symbol and of the "+
			"symbols above 2 are empty, and each reserve letter leaves minus the degree times the drop."),
})}

var TensorWidthModerate = tensorWidthModerateThm{family.Add(registry.ProofEntry{
	Name: "TensorWidthModerate",
	Key:  "prop_4839026237f74704",
	Reading: "At every large calibration integer the predicted width of " +
		"every tensor row differs from the degree times the common width by " +
		"at most G⁶, when the drop at a reserve letter is between zero and G.",
	Deps: []registry.EntryLike{RowLengthSum},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀n₀:num.",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
		},
		Conclusion: "∃G₀:num. " +
			"∀G g:num. " +
			"∀D W:real. " +
			"∀n:(num → num). " +
			"∀σ:(num → num → num). " +
			"∀Z:(num → set(num)). " +
			"∀m:(num → num → num → complex). " +
			"∀j:num. " +
			"    G₀ ≤ G ∧ " +
			"    tensor_alphabet_on(G, n₀, n, σ, Z) ∧ " +
			"    tensor_rows_on(𝒲.host, G, g, n, m) ∧ " +
			"    &0 ≤ D ∧ " +
			"    D ≤ &G ∧ " +
			"    j < tensor_words(G, n) ⇒ " +
			"    |tensor_width(𝒲, G, D, W, g, n, σ, Z, m, j) - &nf_degree(𝒲.host) * W| ≤ &G ^ 6",
	},
		"At one embedding a residual length is at most the length of its row, so its logarithm "+
			"is at most G⁴ plus a constant of the alphabet bound and the patterns. The residual "+
			"lengths of one position add up over the rows and the embeddings to the degree times the "+
			"sum of the logarithms of the scale, which is at least minus a multiple of the drop; "+
			"with a bounded number of summands each is therefore at least minus a multiple of G⁴. "+
			"The pivot lengths are bounded by the lengths of the two patterns. Sum over G positions."),
})}

var TensorUniformDepth = tensorUniformDepthThm{family.Add(registry.ProofEntry{
	Name: "TensorUniformDepth",
	Key:  "prop_f9167e85993dd4f9",
	Reading: "At every large calibration integer the discrepancy of a tensor test whose " +
		"rows are all tapped through one depth, up to the prefix top, is at most a fixed " +
		"power of 1/G, at every prefix level from 1 up to twice the number of prefix levels.",
	Deps: []registry.EntryLike{
		TensorPredictionUniform,
		marked_system.PacketOutputCalibration,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀n₀ A:num.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"𝒲.width < 𝒲.offset",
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
			"∀n:(num → num). " +
			"∀σ:(num → num → num). " +
			"∀Z:(num → set(num)). " +
			"∀κ:(num → num). " +
			"∀B P:(num → tree_packet). " +
			"∀m:(num → num → num → complex). " +
			"∀L:num. " +
			"∀t:real. " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    tensor_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, n₀, g, n, σ, Z, κ, B, P) ∧ " +
			"    tensor_rows_on(𝒲.host, G, g, n, m) ∧ " +
			"    1 ≤ L ∧ " +
			"    L ≤ 2 * calibration_prefix_levels(G) ∧ " +
			"    &0 ≤ t ∧ " +
			"    t ≤ calibration_prefix_top(G) ⇒ " +
			"    |tensor_discrepancy(C, 𝒲, Θ, G, δ, μ, F, p, d, a₁, a₂, g, n, σ, Z, P, L, m, λj:num. t)| ≤ " +
			"    &1 / &G ^ A",
	},
		"The tensor product of the matrices has an inverse with integers for entries, so at a common "+
			"depth the taps of the rows and the taps of the outputs supply each other and the two tests cost "+
			"the same. The calibration of the outputs of a collection gives the net cost of the latter: the "+
			"degree times the depth times the mean residual width less the logarithm of the prefix modulus, "+
			"plus the capacity of the prefix taps. The width of the raw packet of a word is the width at the "+
			"index zero less the drop for each of its reserve letters, the first digit number exceeding the "+
			"drops of G letters for G large; and the prediction at a common depth is the same expression."),
})}

var TensorRowRaise = tensorRowRaiseThm{family.Add(registry.ProofEntry{
	Name: "TensorRowRaise",
	Key:  "prop_3490f9493fda16a2",
	Reading: "At every large calibration integer, in a rescaled system of positive scale read, " +
		"through automorphisms of the algebraic numbers over E, from a place above the auxiliary " +
		"period prime, take the tensor test with its markers and any bounded readings on its " +
		"variables attached, the rows below a given row in every digit being tapped through a target " +
		"depth. Raising the tap of that row to the target costs at most the batch size times the mass " +
		"of the root sector times the rise times the predicted width plus a power of log G, less the " +
		"savings: for each jet supplied on every coordinate of the row on a band of a candidate " +
		"interval where the row has no pivot, one for each label, order and band, its height times " +
		"its logarithmic length; and for each tap of the reduction at a place above a completely " +
		"split prime supplied on every coordinate, its height times the logarithm of the prime.",
	Deps: []registry.EntryLike{
		TensorWidthModerate,
		marked_system.MarkedLeavesSupply,
		marked_system.PacketShadowExists,
		marked_system.LevelAlphabetWidths,
		arithmetic_jet.ArithmeticJetTileCost,
		arithmetic_jet.ArithmeticJetFloor,
		arithmetic_jet.ArithmeticJetScalars,
		term_circuit.ProbeListDecoupling,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀n₀:num.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"𝒲.width < 𝒲.offset",
		},
		Conclusion: "∃ρ:num. " +
			"∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀G p d a₁ a₂:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Λ:real. " +
			"∀Y:band_positions. " +
			"∀g:num. " +
			"∀n:(num → num). " +
			"∀σ:(num → num → num). " +
			"∀Z:(num → set(num)). " +
			"∀κ:(num → num). " +
			"∀B P:(num → tree_packet). " +
			"∀m:(num → num → num → complex). " +
			"∀L:num. " +
			"∀u:(num → real). " +
			"∀j:num. " +
			"∀t s:real. " +
			"∀V:set(set(num)). " +
			"∀S:(num → window_system(D)). " +
			"∀O:set(complex). " +
			"∀ζ:(prod(num, D) → permutation(complex)). " +
			"∀e₁ e₂ w:num. " +
			"∀Q:(prod(num, D) → ring_ops(num)). " +
			"∀χ:(prod(num, D) → complex → num). " +
			"∀k:num. " +
			"∀X:(prod(num, D) → num → cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀f:(prod(num, D) → num → (num → num) → num). " +
			"∀k₁:num. " +
			"∀γ:(num → permutation(complex)). " +
			"∀o:(num → num). " +
			"∀α β ε:(num → real). " +
			"∀k₂:num. " +
			"∀q:(num → num). " +
			"∀v:(num → set(complex)). " +
			"∀A:(num → group_ops(num)). " +
			"∀φ:(num → complex → num). " +
			"∀θ:(num → real). " +
			"∀W:(prod(num, D) → group_ops(num)). " +
			"∀ψ:(prod(num, D) → (num → int) → num). " +
			"    G₀ ≤ G ∧ " +
			"    tensor_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, n₀, g, n, σ, Z, κ, B, P) ∧ " +
			"    tensor_rows_on(𝒲.host, G, g, n, m) ∧ " +
			"    1 ≤ L ∧ " +
			"    L ≤ 2 * calibration_prefix_levels(G) ∧ " +
			"    j < tensor_words(G, n) ∧ " +
			"    (∀i:num. i < tensor_words(G, n) ⇒ &0 ≤ u(i) ∧ u(i) ≤ calibration_prefix_top(G)) ∧ " +
			"    u(j) ≤ t ∧ " +
			"    t ≤ calibration_prefix_top(G) ∧ " +
			"    (∀i:num. " +
			"        i < tensor_words(G, n) ∧ " +
			"        i ≠ j ∧ " +
			"        (∀l:num. 1 ≤ l ∧ l ≤ G ⇒ word_digit(n, l, i) ≤ word_digit(n, l, j)) ⇒ " +
			"        t ≤ u(i)) ∧ " +
			"    jet_frame_on(H, jet_frame_of(S, V, s, R(3), O, 𝒲.host, ζ)) ∧ " +
			"    arithmetic_quotient(rescaled_system(V, S).filter, 𝒲.host, R(3), e₁, Q, χ) ∧ " +
			"    0 < w ∧ " +
			"    window_far_leaves(𝒲.offset) + 1 + w ≤ e₁ + 1 ∧ " +
			"    e₁ < e₂ ∧ " +
			"    w ≤ R(3) ^ (e₂ - e₁) ∧ " +
			"    (∀ν i:num. " +
			"        ν < tensor_words(G, n) ∧ i < packet_markers(P(ν)) ⇒ " +
			"        &2 * " +
			"        &3 ^ (window_tree_depth(𝒲.offset) + 1) * " +
			"        snd(packet_band(P(ν), i)) * " +
			"        calibration_prefix_top(G) ≤ " +
			"        &w * (s * log(&R(3)))) ∧ " +
			"    (∀z:prod(num, D). ∀i:num. " +
			"        i < " +
			"        window_test_masks(tensor_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, n, P, L, m, u)) + " +
			"        window_test_windows(tensor_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, n, P, L, m, u)) ⇒ " +
			"        X(z, i) = " +
			"        window_test_probe(V, " +
			"            S, " +
			"            tensor_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, n, P, L, m, u), " +
			"            z, " +
			"            i) ∧ " +
			"        f(z, i) = " +
			"        window_test_argument(V, " +
			"            S, " +
			"            tensor_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, n, P, L, m, u), " +
			"            z, " +
			"            i)) ∧ " +
			"    window_test_masks(tensor_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, n, P, L, m, u)) + " +
			"    window_test_windows(tensor_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, n, P, L, m, u)) ≤ " +
			"    k ∧ " +
			"    (∀i:num. " +
			"        window_test_masks(tensor_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, n, P, L, m, u)) + " +
			"        window_test_windows(tensor_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, n, P, L, m, u)) ≤ " +
			"        i ∧ " +
			"        i < k ⇒ " +
			"        ∃N:(prod(num, D) → group_ops(num)). ∃I:prod(real, real). " +
			"            probe_limit_bounded(rescaled_system(V, S).filter, " +
			"                window_field(rescaled_system(V, S)), " +
			"                window_valuation(rescaled_system(V, S)), " +
			"                window_price(rescaled_system(V, S)), " +
			"                N, " +
			"                I, " +
			"                λz:prod(num, D). X(z, i)) ∧ " +
			"            probe_limit_argument(rescaled_system(V, S).filter, " +
			"                λz:prod(num, D). " +
			"                    window_test_body(window_field(rescaled_system(V, S), z), " +
			"                        tensor_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, n, P, L, m, u)), " +
			"                N, " +
			"                λz:prod(num, D). I, " +
			"                λz:prod(num, D). f(z, i))) ∧ " +
			"    (∀i:num. " +
			"        i < k₁ ⇒ " +
			"        γ(i) ∈ nf_group(𝒲.host).carrier ∧ " +
			"        1 ≤ o(i) ∧ " +
			"        o(i) ≤ window_far_leaves(𝒲.offset) + 1 ∧ " +
			"        &0 < α(i) ∧ " +
			"        α(i) < β(i) ∧ " +
			"        &0 ≤ ε(i) ∧ " +
			"        ε(i) ≤ t - u(j) ∧ " +
			"        &2 * β(i) * calibration_prefix_top(G) ≤ &w * (s * log(&R(3))) ∧ " +
			"        (∃a r:num. " +
			"            1 ≤ a ∧ " +
			"            a ≤ G ∧ " +
			"            1 ≤ r ∧ " +
			"            r ≤ G ^ 2 ∧ " +
			"            Y.candidate(a, r) ≤ log(α(i)) ∧ " +
			"            log(β(i)) ≤ Y.candidate(a, r) + 𝒲.offset + 𝒲.width ∧ " +
			"            (a ≤ g ∧ r = κ(a) ⇒ " +
			"                (∀y:num. " +
			"                    1 ≤ y ∧ y ≤ 2 ⇒ " +
			"                    ¬marked_pivot(n(a), " +
			"                        m(a), " +
			"                        {l:num | l < n(a) ∧ σ(a, l) = y}, " +
			"                        word_digit(n, a, j))))) ∧ " +
			"        (∀l:num. " +
			"            l < calibration_batch(G) ⇒ " +
			"            window_supplied(rescaled_system(V, S), " +
			"                λz:prod(num, D). " +
			"                    probe_list_attach(window_field(rescaled_system(V, S), z), " +
			"                        window_test_body(window_field(rescaled_system(V, S), z), " +
			"                            tensor_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, n, P, L, m, u)), " +
			"                        X(z), " +
			"                        f(z), " +
			"                        k), " +
			"                arithmetic_jet(jet_frame_of(S, V, s, R(3), O, 𝒲.host, ζ), " +
			"                    e₁, " +
			"                    e₂, " +
			"                    Q, " +
			"                    χ, " +
			"                    γ(i), " +
			"                    0, " +
			"                    o(i), " +
			"                    root_sector(calibration_pitch(G)), " +
			"                    u(j), " +
			"                    window_rectangle(u(j), " +
			"                        u(j) + ε(i), " +
			"                        {ξ:num → real | " +
			"                            ξ ∈ momentum_cone(root_sector(calibration_pitch(G))) ∧ " +
			"                            α(i) ≤ ξ(1) ∧ " +
			"                            ξ(1) ≤ β(i)})), " +
			"                λz:prod(num, D). λy:(num → num). " +
			"                    χ(z, tensor_row(𝒲.host, Θ, 𝒲.offset, G, δ, μ, n, P, m, j, y, l))))) ∧ " +
			"    (∀i l:num. i < l ∧ l < k₁ ∧ γ(i) = γ(l) ∧ o(i) = o(l) ⇒ β(i) ≤ α(l) ∨ β(l) ≤ α(i)) ∧ " +
			"    (∀i:num. " +
			"        i < k₂ ⇒ " +
			"        nf_split(𝒲.host, q(i)) ∧ " +
			"        q(i) ∉ F ∧ " +
			"        q(i) ≠ R(3) ∧ " +
			"        v(i) ∈ nf_above(𝒲.host, q(i)) ∧ " +
			"        abelian_group_on(A(i)) ∧ " +
			"        finite(A(i).carrier) ∧ " +
			"        image(φ(i), nf_integers(𝒲.host).carrier) = A(i).carrier ∧ " +
			"        (∀y z:complex. " +
			"            y ∈ nf_integers(𝒲.host).carrier ∧ z ∈ nf_integers(𝒲.host).carrier ⇒ " +
			"            φ(i, y + z) = A(i).mul(φ(i, y), φ(i, z)) ∧ (φ(i, y) = A(i).one ⇔ y ∈ v(i))) ∧ " +
			"        &0 ≤ θ(i) ∧ " +
			"        θ(i) ≤ t - u(j) ∧ " +
			"        (∀l:num. " +
			"            l < calibration_batch(G) ⇒ " +
			"            probe_limit_supplied(rescaled_system(V, S).filter, " +
			"                window_field(rescaled_system(V, S)), " +
			"                window_valuation(rescaled_system(V, S)), " +
			"                window_price(rescaled_system(V, S)), " +
			"                λz:prod(num, D). " +
			"                    probe_list_attach(window_field(rescaled_system(V, S), z), " +
			"                        window_test_body(window_field(rescaled_system(V, S), z), " +
			"                            tensor_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, n, P, L, m, u)), " +
			"                        X(z), " +
			"                        f(z), " +
			"                        k), " +
			"                λz:prod(num, D). " +
			"                    probe_tap(window_field(rescaled_system(V, S), z), " +
			"                        A(i), " +
			"                        root_sector(calibration_pitch(G)), " +
			"                        depth_site(u(j) + θ(i))), " +
			"                λz:prod(num, D). λy:(num → num). " +
			"                    φ(i, tensor_row(𝒲.host, Θ, 𝒲.offset, G, δ, μ, n, P, m, j, y, l))))) ∧ " +
			"    (∀i l:num. i < l ∧ l < k₂ ⇒ v(i) ≠ v(l)) ∧ " +
			"    real_sum({y:num | ∃i:num. i < k₂ ∧ y = q(i)}, λy:num. log(&y)) ≤ &G ^ 6 ∧ " +
			"    {z:prod(num, D) | literal_additive(calibration_batch(G) * nf_degree(𝒲.host), W(z), ψ(z))} ∈ " +
			"    rescaled_system(V, S).filter ⇒ " +
			"    ultra_below(rescaled_system(V, S).filter, " +
			"        λz:prod(num, D). " +
			"            probe_cost(window_field(rescaled_system(V, S), z), " +
			"                window_price(rescaled_system(V, S), z), " +
			"                probe_list_attach(window_field(rescaled_system(V, S), z), " +
			"                    window_test_body(window_field(rescaled_system(V, S), z), " +
			"                        tensor_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, n, P, L, m, u)), " +
			"                    X(z), " +
			"                    f(z), " +
			"                    k), " +
			"                probe_tap(window_field(rescaled_system(V, S), z), " +
			"                    W(z), " +
			"                    root_sector(calibration_pitch(G)), " +
			"                    depth_site(t)), " +
			"                λy:(num → num). " +
			"                    ψ(z, " +
			"                        batch_coordinates(𝒲.host, " +
			"                            tensor_row(𝒲.host, Θ, 𝒲.offset, G, δ, μ, n, P, m, j, y)))), " +
			"        λz:prod(num, D). " +
			"            &calibration_batch(G) * " +
			"            sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)}) * " +
			"            ((t - u(j)) * " +
			"                (tensor_width(𝒲, " +
			"                        G, " +
			"                        &(2 * window_far_leaves(𝒲.offset)) * log(&p), " +
			"                        raw_width(G, p, d, raw_modulus(𝒲.offset, F, p, a₁, a₂, 0)) - " +
			"                        log(&prefix_modulus(F, L)), " +
			"                        g, " +
			"                        n, " +
			"                        σ, " +
			"                        Z, " +
			"                        m, " +
			"                        j) + " +
			"                    log(&G) ^ ρ) - " +
			"                (Σ_{i<k₁} ε(i) * log(β(i) / α(i))) - " +
			"                (Σ_{i<k₂} θ(i) * log(&q(i)))))",
	},
		"Raise one coordinate at a time, and compare with the tap of the coordinate plus the prefix "+
			"modulus times a fresh input, uniform modulo the product of a power of the period prime and "+
			"the primes of the taps, tapped at the starting depth on a factor of its own. The sum tap "+
			"gives every counted jet and residue tap on the fresh input, by subtraction and division by "+
			"the prefix modulus, a unit at these places; on the filler bands and on the slots where the "+
			"digit of the row is a pivot the markers and the rows below supply a jet through the target, "+
			"with denominators that are units at the period prime. Attached first, these readings cost "+
			"on the independent tiles of the fresh input, the bands being simple modulo the logarithm of "+
			"the period prime by the placement, the rise times the lengths of the fillers and the pivot "+
			"length plus the savings; by decoupling the sum tap costs at least that much more than the "+
			"coordinate. From above, project the scaled row off the rows below it at each embedding, the "+
			"attached readings keeping the uniform law of the variables, round the estimate to the class "+
			"of the prefix, and bound the cost of the sum tap by the rise times the Gaussian entropy of "+
			"the quotient: the sum over the embeddings of the residual length less the logarithm of the "+
			"prefix modulus, with the fillers, up to a power of log G. The fillers cancel."),
})}

var TensorSweepCost = tensorSweepCostThm{family.Add(registry.ProofEntry{
	Name: "TensorSweepCost",
	Key:  "prop_356854c4a1dcf054",
	Reading: "At every large calibration integer, raising the taps of the tensor rows from any " +
		"depths to any greater depths up to the prefix top, the targets not increasing when a digit " +
		"of the row is raised, raises the cost of the tensor test by at most the mean over the rows " +
		"of the rise times the predicted width plus a fixed power of log G: the fillers cancel, the " +
		"pivot lengths are deducted, and the error for one unit of depth is polylogarithmic.",
	Deps: []registry.EntryLike{
		TensorRowRaise,
		window_product_formula.WindowTestDomination,
		window_product_formula.WindowMarkerCost,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀n₀:num.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"𝒲.width < 𝒲.offset",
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
			"∀g:num. " +
			"∀n:(num → num). " +
			"∀σ:(num → num → num). " +
			"∀Z:(num → set(num)). " +
			"∀κ:(num → num). " +
			"∀B P:(num → tree_packet). " +
			"∀m:(num → num → num → complex). " +
			"∀L:num. " +
			"∀u w:(num → real). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    tensor_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, n₀, g, n, σ, Z, κ, B, P) ∧ " +
			"    tensor_rows_on(𝒲.host, G, g, n, m) ∧ " +
			"    1 ≤ L ∧ " +
			"    L ≤ 2 * calibration_prefix_levels(G) ∧ " +
			"    (∀j:num. " +
			"        j < tensor_words(G, n) ⇒ &0 ≤ u(j) ∧ u(j) ≤ w(j) ∧ w(j) ≤ calibration_prefix_top(G)) ∧ " +
			"    (∀i j:num. " +
			"        i < tensor_words(G, n) ∧ " +
			"        j < tensor_words(G, n) ∧ " +
			"        (∀q:num. 1 ≤ q ∧ q ≤ G ⇒ word_digit(n, q, i) ≤ word_digit(n, q, j)) ⇒ " +
			"        w(j) ≤ w(i)) ⇒ " +
			"    tensor_cost(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, n, P, L, m, w) - " +
			"    tensor_cost(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, n, P, L, m, u) ≤ " +
			"    (Σ_{j<tensor_words(G, n)} (w(j) - u(j)) * " +
			"        (tensor_width(𝒲, " +
			"                G, " +
			"                &(2 * window_far_leaves(𝒲.offset)) * log(&p), " +
			"                raw_width(G, p, d, raw_modulus(𝒲.offset, F, p, a₁, a₂, 0)) - " +
			"                log(&prefix_modulus(F, L)), " +
			"                g, " +
			"                n, " +
			"                σ, " +
			"                Z, " +
			"                m, " +
			"                j) + " +
			"            log(&G) ^ ρ)) / " +
			"    &tensor_words(G, n)",
	},
		"Order the rows by decreasing target, breaking ties in an order that extends the product order, "+
			"and raise one coordinate of one row at a time in a system of positive scale at a place above "+
			"the auxiliary period prime. Compare with the tap of the coordinate plus the prefix modulus "+
			"times a fresh input, uniform modulo a power of that prime: on each filler band and on each slot "+
			"where the digit of the row is a pivot the markers and the earlier rows supply a jet through the "+
			"target, its denominators being units at the prime, so the sum tap supplies these jets on the "+
			"fresh input, whose cost on its independent tiles is the rise times the lengths of the fillers "+
			"and the pivot length; by decoupling the sum tap costs at least that much more than the "+
			"coordinate. From above, project the scaled row off the earlier scaled rows at each embedding, "+
			"round the estimate to the class the prefix gives, and bound the entropy of the quotient by the "+
			"Gaussian entropy of its variance: the rise times the sum over the embeddings of the residual "+
			"length less the logarithm of the prefix modulus, up to a power of log G. The fillers cancel. "+
			"Take the means of the two fixed tests at that place and let the scale tend to zero."),
})}

var TensorDiscrepancy = tensorDiscrepancyThm{family.Add(registry.ProofEntry{
	Name: "TensorDiscrepancy",
	Key:  "prop_c65c03306db0eb8d",
	Reading: "At every large calibration integer the discrepancy of every tensor test, " +
		"with a common depth between half and twice the basal depth and admissible " +
		"increments, is at most the square root of G times a fixed power of log G in " +
		"absolute value, at every prefix level from 1 up to twice the number of prefix levels.",
	Deps: []registry.EntryLike{
		TensorUniformDepth,
		TensorSweepCost,
		TensorWidthModerate,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀n₀:num. ∀h₀:real.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"𝒲.width < 𝒲.offset",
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
			"∀g:num. " +
			"∀n:(num → num). " +
			"∀σ:(num → num → num). " +
			"∀Z:(num → set(num)). " +
			"∀κ:(num → num). " +
			"∀B P:(num → tree_packet). " +
			"∀m:(num → num → num → complex). " +
			"∀h:(num → num → real). " +
			"∀L:num. " +
			"∀t:real. " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    tensor_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, n₀, g, n, σ, Z, κ, B, P) ∧ " +
			"    tensor_rows_on(𝒲.host, G, g, n, m) ∧ " +
			"    tensor_rise_on(G, g, n, h₀, h) ∧ " +
			"    1 ≤ L ∧ " +
			"    L ≤ 2 * calibration_prefix_levels(G) ∧ " +
			"    calibration_depth(G) / &2 ≤ t ∧ " +
			"    t ≤ &2 * calibration_depth(G) ⇒ " +
			"    |tensor_discrepancy(C, " +
			"            𝒲, " +
			"            Θ, " +
			"            G, " +
			"            δ, " +
			"            μ, " +
			"            F, " +
			"            p, " +
			"            d, " +
			"            a₁, " +
			"            a₂, " +
			"            g, " +
			"            n, " +
			"            σ, " +
			"            Z, " +
			"            P, " +
			"            L, " +
			"            m, " +
			"            tensor_depth(G, n, t, h))| ≤ " +
			"    real_sqrt(&G) * log(&G) ^ ρ",
	},
		"For a uniform row the increments of the positions are independent and bounded, so by "+
			"the inequality of Hoeffding all but a negligible fraction of the depths lie within √G · "+
			"log G of their mean. Sweep from the uniform depth that far below the mean to the depths "+
			"clipped from below, and from the depths clipped from above to the uniform depth that "+
			"far above the mean: the targets do not increase with a digit, clipping moves the cost "+
			"in the favourable direction and the prediction by a negligible amount, the widths and "+
			"the depths being moderate, and each sweep raises the discrepancy by at most the mean "+
			"rise times the polylogarithmic error. At the uniform ends the discrepancy is negligible."),
})}

var TensorCommonShift = tensorCommonShiftThm{family.Add(registry.ProofEntry{
	Name: "TensorCommonShift",
	Key:  "prop_74e1afe37fe2950f",
	Reading: "At every large calibration integer, moving the common depth of a tensor test by a " +
		"bounded amount, within a bounded distance of the basal depth, changes the discrepancy by at " +
		"most 1/G⁵: near the basal depth a common shift of all the rows costs what the prediction says.",
	Deps: []registry.EntryLike{
		TensorDiscrepancy,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀n₀:num. ∀h₀ s₀:real.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"𝒲.width < 𝒲.offset",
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
			"∀n:(num → num). " +
			"∀σ:(num → num → num). " +
			"∀Z:(num → set(num)). " +
			"∀κ:(num → num). " +
			"∀B P:(num → tree_packet). " +
			"∀m:(num → num → num → complex). " +
			"∀h:(num → num → real). " +
			"∀L:num. " +
			"∀t θ:real. " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    tensor_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, n₀, g, n, σ, Z, κ, B, P) ∧ " +
			"    tensor_rows_on(𝒲.host, G, g, n, m) ∧ " +
			"    tensor_rise_on(G, g, n, h₀, h) ∧ " +
			"    1 ≤ L ∧ " +
			"    L ≤ 2 * calibration_prefix_levels(G) ∧ " +
			"    |t| ≤ s₀ ∧ " +
			"    &0 ≤ θ ∧ " +
			"    θ ≤ s₀ ⇒ " +
			"    |tensor_discrepancy(C, " +
			"            𝒲, " +
			"            Θ, " +
			"            G, " +
			"            δ, " +
			"            μ, " +
			"            F, " +
			"            p, " +
			"            d, " +
			"            a₁, " +
			"            a₂, " +
			"            g, " +
			"            n, " +
			"            σ, " +
			"            Z, " +
			"            P, " +
			"            L, " +
			"            m, " +
			"            tensor_depth(G, n, calibration_depth(G) + t + θ, h)) - " +
			"        tensor_discrepancy(C, " +
			"            𝒲, " +
			"            Θ, " +
			"            G, " +
			"            δ, " +
			"            μ, " +
			"            F, " +
			"            p, " +
			"            d, " +
			"            a₁, " +
			"            a₂, " +
			"            g, " +
			"            n, " +
			"            σ, " +
			"            Z, " +
			"            P, " +
			"            L, " +
			"            m, " +
			"            tensor_depth(G, n, calibration_depth(G) + t, h))| ≤ " +
			"    &1 / &G ^ 5",
	},
		"The cost of a test is convex in the depths of its taps and the prediction is affine, "+
			"so the discrepancy is a convex function of the common depth. Between half and twice "+
			"the basal depth it is bounded by √G times a power of log G; comparing with the two "+
			"ends, every secant slope between three quarters and three halves of the basal depth "+
			"is at most eight times that bound over the basal depth G⁶ in absolute value."),
})}

var LevelSelection = levelSelectionThm{family.Add(registry.ProofEntry{
	Name: "LevelSelection",
	Key:  "prop_c3e6c56a91804a9d",
	Reading: "For every tolerance, at every large calibration integer, for every schedule " +
		"and every family of raw packets there are a stage below G and a tensor test on the " +
		"alphabet of the calibration, built through that stage, that is selected: at the next " +
		"level no candidate, no extension of the packets and no admissible matrix and " +
		"increments raise the level-averaged discrepancy above that of the basal extension by " +
		"more than the tolerance. One selection serves every test and every candidate.",
	Deps: []registry.EntryLike{
		TensorDiscrepancy,
		marked_system.PacketLevelComparison,
		marked_system.PacketLevelExists,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀h₀ ε:real.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"𝒲.width < 𝒲.offset",
			"&0 ≤ h₀",
			"&0 < ε",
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
			"∀B:(num → tree_packet). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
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
			"    ∃g:num. " +
			"    ∃κ:(num → num). " +
			"    ∃P:(num → tree_packet). " +
			"    ∃m:(num → num → num → complex). " +
			"    ∃h:(num → num → real). " +
			"        g < G ∧ " +
			"        tensor_array_on(𝒲, " +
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
			"            Y, " +
			"            12, " +
			"            g, " +
			"            λq:num. 12, " +
			"            λq:num. calibration_symbol, " +
			"            λq:num. calibration_reserve, " +
			"            κ, " +
			"            B, " +
			"            P) ∧ " +
			"        tensor_rows_on(𝒲.host, G, g, λq:num. 12, m) ∧ " +
			"        tensor_rise_on(G, g, λq:num. 12, h₀, h) ∧ " +
			"        level_selected(C, 𝒲, Θ, G, δ, μ, F, p, d, a₁, a₂, R, T, Y, h₀, ε, g, P, m, h)",
	},
		"Start at the stage zero with the raw packets, the identity matrices and zero increments, and "+
			"extend by one level whenever some candidate, extension of the packets, matrix and increments "+
			"raise the level-averaged discrepancy by more than G to the power −1/4; a packet can be taken "+
			"through any level. Reaching the stage G would raise it by more than G to the power 3/4, against "+
			"the bound √G times a power of log G at both ends. At the stopping test every extension raises "+
			"it by at most that much. The basal extension has the same prediction row by row, a marked "+
			"letter adding the length of its pattern both to its residual length and to its pivot length; "+
			"and its cost is lower by a negligible amount at most, by the comparison of a level applied to "+
			"each group of packets with one letter at the new position, where the test is an output test."),
})}

var BlankLevelCandidateFree = blankLevelCandidateFreeThm{family.Add(registry.ProofEntry{
	Name: "BlankLevelCandidateFree",
	Key:  "prop_5082b9b0ee7e7bd7",
	Reading: "A level of a schedule for the blank symbol does not depend on the candidate: " +
		"a packet arises from another by the level at one candidate exactly when it does at " +
		"any other, so the packets of the blank letters can be the same at all the candidates.",
	Deps: []registry.EntryLike{
		phase_schedule.WindowMarkLengths,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. " +
			"∀G:num. " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Y:band_positions. " +
			"∀a r s:num. " +
			"∀P Q:tree_packet.",
		Conclusion: "packet_level(𝒲, G, R, T, Y, a, 0, r, P, Q) ⇔ " +
			"packet_level(𝒲, G, R, T, Y, a, 0, s, P, Q)",
	},
		"The mark of the blank symbol vanishes on every leaf, label and frequency, so its length is zero "+
			"and the set of the current markers of the blank symbol is empty at every scale. The steps of "+
			"the groups above the symbol and the fillers of the completion step do not mention the candidate."),
})}

var TensorRowPrediction = tensorRowPredictionThm{family.Add(registry.ProofEntry{
	Name: "TensorRowPrediction",
	Key:  "prop_87b0505346dd63d5",
	Reading: "Replace the identity and the zero increments of one position of a tensor " +
		"test by a matrix and increments. The predicted cost rises by the mean over the rows " +
		"of the matrix of the increment times the predicted width of the row: the degree " +
		"times the common width less the drop times the mean number of reserve letters at " +
		"the other positions, plus the residual length of the row less its pivot length.",
	Deps: []registry.EntryLike{RowLengthSum, MarkedPivotCount},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. " +
			"∀G n₀:num. " +
			"∀D W a:real. " +
			"∀g s:num. " +
			"∀n:(num → num). " +
			"∀σ:(num → num → num). " +
			"∀Z:(num → set(num)). " +
			"∀m:(num → num → num → complex). " +
			"∀h:(num → num → real). " +
			"∀M:(num → num → complex). " +
			"∀η:(num → real).",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"tensor_alphabet_on(G, n₀, n, σ, Z)",
			"1 ≤ s",
			"s ≤ G",
			"tensor_rows_on(𝒲.host, G, g, n, m)",
			"tensor_rows_on(𝒲.host, G, g, n, «rows»)",
			"∀i k:num. " +
				"    i < n(s) ∧ k < n(s) ⇒ m(s, i, k) = COND(i = k, complex_of_real(&1), complex_of_real(&0))",
			"∀l:num. l < n(s) ⇒ h(s, l) = &0",
		},
		Conclusion: "tensor_prediction(𝒲, G, D, W, g, n, σ, Z, «rows», tensor_depth(G, n, a, «rise»)) - " +
			"tensor_prediction(𝒲, G, D, W, g, n, σ, Z, m, tensor_depth(G, n, a, h)) = " +
			"(Σ_{l<n(s)} η(l) * " +
			"    (&nf_degree(𝒲.host) * " +
			"        (W - D * real_sum({q:num | 1 ≤ q ∧ q ≤ G ∧ q ≠ s}, λq:num. &card(Z(q)) / &n(q))) + " +
			"        row_length(𝒲.host, n(s), M, tensor_scale(𝒲, D, g, σ, Z, s), l) - " +
			"        tensor_pivot(𝒲, g, n, σ, «rows», s, l))) / " +
			"&n(s)",
		Abbrev: Abbrev{
			{Name: "rows", Text: "λv:num. COND(v = s, M, m(v))"},
			{Name: "rise", Text: "λv:num. COND(v = s, η, h(v))"},
		},
	},
		"Write a row as its digit at the position s and its digits elsewhere. The depth is the "+
			"old depth, which does not depend on the digit at s, plus the increment of that digit; "+
			"the width is a part that depends on the other digits plus the residual length less the "+
			"pivot length of the row of the digit at s. The sums over the rows of one matrix of the "+
			"residual lengths less the pivot lengths are the same for the new matrix and for the "+
			"identity, minus the degree times the drop for each reserve letter, so the term in the "+
			"old depth cancels. The part of the other digits has the degree times the common width "+
			"less the drop times the mean number of reserve letters at the other positions for mean."),
})}

var SelectedLevelUpper = selectedLevelUpperThm{family.Add(registry.ProofEntry{
	Name: "SelectedLevelUpper",
	Key:  "prop_7b09b7e179e00af2",
	Reading: "At a selected level, for every candidate, every extension of the packets " +
		"and every admissible matrix and increments at the selected position: in the prefix " +
		"average, the cost of tapping the rows of the matrix above the base, for the twelve " +
		"letters of one index, is at most the sum over the rows of the increment times the " +
		"degree times the mean width less the logarithm of the prefix modulus, plus the " +
		"residual length of the row less its pivot length, up to twelve times the tolerance.",
	Deps: []registry.EntryLike{TensorRowPrediction},
	Build: family.Card(Statement{
		Binders: "∀C:(window_test → real). " +
			"∀𝒲:double_window. " +
			"∀Θ:set(real). " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀p d a₁ a₂:num. " +
			"∀R:(num → num). " +
			"∀T:filler_table. " +
			"∀Y:band_positions. " +
			"∀h₀ ε:real. " +
			"∀g r:num. " +
			"∀P Q:(num → tree_packet). " +
			"∀m:(num → num → num → complex). " +
			"∀h:(num → num → real). " +
			"∀M:(num → num → complex). " +
			"∀η:(num → real).",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"g < G",
			"tensor_rows_on(𝒲.host, G, g, λv:num. 12, m)",
			"tensor_rise_on(G, g, λv:num. 12, h₀, h)",
			"level_selected(C, 𝒲, Θ, G, δ, μ, F, p, d, a₁, a₂, R, T, Y, h₀, ε, g, P, m, h)",
			"1 ≤ r",
			"r ≤ G ^ 2",
			"level_extension(𝒲, G, R, T, Y, g, r, P, Q)",
			"tensor_rows_on(𝒲.host, G, g + 1, λv:num. 12, «rows»)",
			"tensor_rise_on(G, g + 1, λv:num. 12, h₀, «rise»)",
		},
		Conclusion: "prefix_average(G, " +
			"    λL:num. " +
			"        &12 * " +
			"        (tensor_cost(C, " +
			"                𝒲.host, " +
			"                Θ, " +
			"                𝒲.offset, " +
			"                G, " +
			"                δ, " +
			"                μ, " +
			"                F, " +
			"                λv:num. 12, " +
			"                Q, " +
			"                L, " +
			"                «rows», " +
			"                tensor_depth(G, λv:num. 12, calibration_depth(G), «rise»)) - " +
			"            tensor_cost(C, " +
			"                𝒲.host, " +
			"                Θ, " +
			"                𝒲.offset, " +
			"                G, " +
			"                δ, " +
			"                μ, " +
			"                F, " +
			"                λv:num. 12, " +
			"                Q, " +
			"                L, " +
			"                m, " +
			"                tensor_depth(G, λv:num. 12, calibration_depth(G), h)))) ≤ " +
			"prefix_average(G, " +
			"    λL:num. " +
			"        Σ_{l<12} η(l) * " +
			"        (&nf_degree(𝒲.host) * " +
			"            (raw_width(G, p, d, raw_modulus(𝒲.offset, F, p, a₁, a₂, 0)) - " +
			"                log(&prefix_modulus(F, L)) - " +
			"                «drop» * &(G - 1) / &2) + " +
			"            row_length(𝒲.host, " +
			"                12, " +
			"                M, " +
			"                tensor_scale(𝒲, " +
			"                    «drop», " +
			"                    g + 1, " +
			"                    λv:num. calibration_symbol, " +
			"                    λv:num. calibration_reserve, " +
			"                    g + 1), " +
			"                l) - " +
			"            tensor_pivot(𝒲, " +
			"                g + 1, " +
			"                λv:num. 12, " +
			"                λv:num. calibration_symbol, " +
			"                «rows», " +
			"                g + 1, " +
			"                l))) + " +
			"&12 * ε",
		Abbrev: Abbrev{
			{Name: "rows", Text: "λv:num. COND(v = g + 1, M, m(v))"},
			{Name: "rise", Text: "λv:num. COND(v = g + 1, η, h(v))"},
			{Name: "drop", Text: "&(2 * window_far_leaves(𝒲.offset)) * log(&p)"},
		},
	},
		"Unfold the selection: the level-averaged discrepancy of the extended test is at most "+
			"that of the basal extension plus the tolerance, and the prefix average is linear, so "+
			"the average of the difference of the costs is at most the average of the difference "+
			"of the predictions plus the tolerance. The matrix and the increments of the selected "+
			"test at the new position are the identity and zero, so the difference of the "+
			"predictions is the prediction of the rows of one position, with six reserve letters "+
			"among the twelve at each of the other G − 1 positions. Multiply by the twelve letters."),
})}

var TensorPrefixExtension = tensorPrefixExtensionThm{family.Add(registry.ProofEntry{
	Name: "TensorPrefixExtension",
	Key:  "prop_79f1fc4f7b8eed69",
	Reading: "At every large calibration integer, for a tensor test at the basal depth " +
		"with admissible increments: raising the prefix level by a fixed step lowers the cost " +
		"of the tensor test, in the prefix average, by the degree times the step times the " +
		"logarithm of the product of the prefix primes times the mean depth of the rows, up " +
		"to 1/G³⁰. The taps of the extended prefix so cost their whole capacity above the rows.",
	Deps: []registry.EntryLike{TensorDiscrepancy},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀n₀:num. ∀h₀:real.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"𝒲.width < 𝒲.offset",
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
			"∀n:(num → num). " +
			"∀σ:(num → num → num). " +
			"∀Z:(num → set(num)). " +
			"∀κ:(num → num). " +
			"∀B P:(num → tree_packet). " +
			"∀m:(num → num → num → complex). " +
			"∀h:(num → num → real). " +
			"∀s:num. " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    tensor_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, n₀, g, n, σ, Z, κ, B, P) ∧ " +
			"    tensor_rows_on(𝒲.host, G, g, n, m) ∧ " +
			"    tensor_rise_on(G, g, n, h₀, h) ∧ " +
			"    1 ≤ s ∧ " +
			"    s ≤ G ⇒ " +
			"    |prefix_average(G, " +
			"            λL:num. " +
			"                tensor_cost(C, " +
			"                    𝒲.host, " +
			"                    Θ, " +
			"                    𝒲.offset, " +
			"                    G, " +
			"                    δ, " +
			"                    μ, " +
			"                    F, " +
			"                    n, " +
			"                    P, " +
			"                    L + s, " +
			"                    m, " +
			"                    tensor_depth(G, n, calibration_depth(G), h)) - " +
			"                tensor_cost(C, " +
			"                    𝒲.host, " +
			"                    Θ, " +
			"                    𝒲.offset, " +
			"                    G, " +
			"                    δ, " +
			"                    μ, " +
			"                    F, " +
			"                    n, " +
			"                    P, " +
			"                    L, " +
			"                    m, " +
			"                    tensor_depth(G, n, calibration_depth(G), h))) + " +
			"        &nf_degree(𝒲.host) * " +
			"        &s * " +
			"        log(&nat_product(F, λq:num. q)) * " +
			"        ((Σ_{j<tensor_words(G, n)} tensor_depth(G, n, calibration_depth(G), h, j)) / " +
			"            &tensor_words(G, n))| ≤ " +
			"    &1 / &G ^ 30",
	},
		"The cost is the prediction plus the discrepancy. Raising the prefix level by the "+
			"step lowers the common width by the step times the logarithm of the product of the "+
			"primes, hence the prediction by the degree times that times the mean depth. Over "+
			"the prefix levels the discrepancies telescope to the sum of as many of them as the "+
			"step beyond the last level less as many at the start, over the number G⁴⁰ of "+
			"levels; each is at most √G times a power of log G up to twice the number of levels."),
})}

var SystemOldMarkerMeans = systemOldMarkerMeansThm{family.Add(registry.ProofEntry{
	Name: "SystemOldMarkerMeans",
	Key:  "prop_30842e064adc6edb",
	Reading: "At every large calibration integer, in every system of packets and at every " +
		"prime of the coefficient field: the mean, over a comparison system at the current " +
		"scale of the system, of the value of a test of the reserve family, its prior, its " +
		"base or its rows at any prefix level, is its zero-scale cost up to a fixed power of " +
		"1/G in the normalization of a system. The markers of the reserve packets are all old.",
	Deps: []registry.EntryLike{
		marked_system.PacketSystemTestOn,
		marked_system.TreeSectorShares,
		window_product_formula.WindowTestDomination,
		window_product_formula.WindowMarkerCost,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀A:num.",
		Hypotheses: []string{
			"nf_galois(𝒲.host)",
			"&0 < 𝒲.width",
		},
		Conclusion: "∃G₀:num. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀S:packet_system. " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀U:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀q:num. " +
			"∀v:set(complex). " +
			"∀L r:num. " +
			"∀m:(num → num → complex). " +
			"∀h:(num → real). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    window_comparison(H, 𝒲.host, Θ, V, C, S.scale, Ω, U) ∧ " +
			"    batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"    packet_system_on(𝒲, G, S) ∧ " +
			"    nat_prime(q) ∧ " +
			"    v ∈ nf_above(𝒲.host, q) ∧ " +
			"    r ≤ 2 ⇒ " +
			"    U(v, " +
			"        λZ:(num → window_system(num)). " +
			"            window_test_value(V, " +
			"                Z, " +
			"                system_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, S, 1, L, r, m, h))) ≤ " +
			"    C(system_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, S, 1, L, r, m, h)) ∧ " +
			"    C(system_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, S, 1, L, r, m, h)) - " +
			"    &S.count * " +
			"    &calibration_batch(G) * " +
			"    sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)}) / " +
			"    &G ^ A ≤ " +
			"    U(v, " +
			"        λZ:(num → window_system(num)). " +
			"            window_test_value(V, " +
			"                Z, " +
			"                system_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, S, 1, L, r, m, h)))",
	},
		"The test is admissible and integral, so its value in each system of the comparison is at "+
			"most its cost, and so is the mean. For the other side apply the inequality of the comparison "+
			"at the one prime with every window as a marker: nothing is raised, and what remains is the "+
			"scale times the fee. A window of a reserve packet belongs to an old marker, whose leaf band "+
			"begins above exp(G) times the scale and has a logarithmic length at least the width of the "+
			"double window; its input has absolute value at most exp(G¹⁰¹) and the mass of its leaf is at "+
			"most that of the root. There are at most three times G · (log G)⁹ markers for an index, each "+
			"with a batch of windows, and the weight of a prime is at least the reciprocal of the degree."),
})}

var SystemPrefixCapacity = systemPrefixCapacityThm{family.Add(registry.ProofEntry{
	Name: "SystemPrefixCapacity",
	Key:  "prop_1250c0931171a7cc",
	Reading: "At every large calibration integer, in every system of packets and in " +
		"each limit system of a comparison system at a prime: raising the prefix level of " +
		"the base of the reserve family by a step raises its value by at most the capacity " +
		"of the extended prefix taps above the basal taps, three times the degree times " +
		"the step times the logarithm of the product of the prefix primes times the mean " +
		"of the prefix top less the basal depth, in the normalization of a system.",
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
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀Θ:set(real). " +
			"∀V:set(set(num)). " +
			"∀C:(window_test → real). " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀S:packet_system. " +
			"∀κ:real. " +
			"∀Ω:(set(complex) → set(num → window_system(num))). " +
			"∀U:(set(complex) → ((num → window_system(num)) → real) → real). " +
			"∀q:num. " +
			"∀v:set(complex). " +
			"∀Z:(num → window_system(num)). " +
			"∀L s:num. " +
			"∀m:(num → num → complex). " +
			"∀h:(num → real). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    window_comparison(H, 𝒲.host, Θ, V, C, κ, Ω, U) ∧ " +
			"    batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"    packet_system_on(𝒲, G, S) ∧ " +
			"    finite(F) ∧ " +
			"    (∀t:num. t ∈ F ⇒ nat_prime(t)) ∧ " +
			"    nat_prime(q) ∧ " +
			"    v ∈ nf_above(𝒲.host, q) ∧ " +
			"    Z ∈ Ω(v) ⇒ " +
			"    window_test_value(V, " +
			"        Z, " +
			"        system_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, S, 1, L + s, 1, m, h)) - " +
			"    window_test_value(V, Z, system_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, S, 1, L, 1, m, h)) ≤ " +
			"    &calibration_batch(G) * " +
			"    sector_width(root_sector(calibration_pitch(G)), {depth_site(&1)}) * " +
			"    (&3 * &nf_degree(𝒲.host) * &s * log(&nat_product(F, λt:num. t))) * " +
			"    (Σ_{α<S.count} (calibration_prefix_top(G) - S.depth(α)))",
	},
		"The prefix taps at the higher level supply those at the lower one, and the mixing matrix "+
			"has an integral inverse, so the base at the higher level has the value of the base at the "+
			"lower level with, at each index and coordinate, the tap of the three primed outputs "+
			"modulo the higher modulus through the prefix top attached. The basal taps supply the "+
			"floor, the basal depth, which is below the prefix top; a tap of a quotient above a floor "+
			"has the mass of the sector times the logarithm of the size of the quotient times the "+
			"height for capacity, a surjective pull keeping capacities; and the cost of a reading over "+
			"a context that supplies a smaller one is at most the difference of the two capacities."),
})}

var ReverseRowRanks = reverseRowRanksThm{family.Add(registry.ProofEntry{
	Name: "ReverseRowRanks",
	Key:  "prop_661ec2e26d2798a9",
	Reading: "For the pure or the mixed basis M of order six, six distinct primes above 6 and " +
		"an integral lower triangular matrix R with those primes on the diagonal, there is a " +
		"matrix U of six rows and three columns with entries from 0 to 6 such that, modulo each of " +
		"the primes, the six rows of R·M with the columns of the two marked letters deleted and U " +
		"adjoined are independent, and so are the six rows of R with the first column of U adjoined.",
	Build: family.Card(Statement{
		Binders: "∀Q:(num → num). ∀R M:(num → num → int).",
		Hypotheses: []string{
			"∀j:num. j < 6 ⇒ nat_prime(Q(j)) ∧ 6 < Q(j)",
			"∀i j:num. i < j ∧ j < 6 ⇒ Q(i) ≠ Q(j)",
			"∀i k:num. i < k ∧ k < 6 ⇒ R(i, k) = int_of_num(0)",
			"∀j:num. j < 6 ⇒ R(j, j) = int_of_num(Q(j))",
			"M = pure_rows ∨ M = mixed_rows",
		},
		Conclusion: "∃U:(num → num → num). " +
			"    (∀i k:num. i < 6 ∧ k < 3 ⇒ U(i, k) ≤ 6) ∧ " +
			"    (∀j:num. " +
			"        j < 6 ⇒ " +
			"        rows_free_modulo(Q(j), " +
			"            6, " +
			"            7, " +
			"            λi:num. λk:num. " +
			"                COND(k < 4, " +
			"                    int_sum({t:num | t < 6}, λt:num. R(i, t) * M(t, k + 2)), " +
			"                    int_of_num(U(i, k - 4)))) ∧ " +
			"        rows_free_modulo(Q(j), 6, 7, λi:num. λk:num. COND(k < 6, R(i, k), int_of_num(U(i, 0)))))",
	},
		"Modulo one of the primes R has rank five: deleting the row and the column of that prime leaves "+
			"a triangular matrix whose diagonal entries are the other primes. The basis is invertible, so "+
			"R·M has the column space of R, and deleting two columns leaves rank at least three. Choose the "+
			"first column of U outside the column space of R modulo every prime, and each later column "+
			"outside the span of the columns already there wherever that span is proper: after three "+
			"columns the rank is six everywhere. A column avoids at most six proper subspaces, one for each "+
			"prime; a hyperplane modulo a prime above 6 holds at most 7⁵ of the 7⁶ points with coordinates "+
			"from 0 to 6, one coordinate being determined by the others, and six times 7⁵ is less than 7⁶."),
})}

var ReverseRowCompletion = reverseRowCompletionThm{family.Add(registry.ProofEntry{
	Name: "ReverseRowCompletion",
	Key:  "prop_14574fcf5a4ec8c2",
	Reading: "Under the same hypotheses, when the rows of R with the first column of " +
		"U adjoined are independent modulo each prime and the entries of R are at most N " +
		"in absolute value, the six rows of R·M with U adjoined, taken in the reverse " +
		"order, are the first six rows of an integral matrix of order nine with an " +
		"integral inverse, all of whose entries are at most 10000 · N⁶ in absolute value.",
	Deps: []registry.EntryLike{ReverseRowRanks},
	Build: family.Card(Statement{
		Binders: "∀Q:(num → num). ∀R M:(num → num → int). ∀U:(num → num → num). ∀N:num.",
		Hypotheses: []string{
			"∀j:num. j < 6 ⇒ nat_prime(Q(j)) ∧ 6 < Q(j)",
			"∀i j:num. i < j ∧ j < 6 ⇒ Q(i) ≠ Q(j)",
			"∀i k:num. i < k ∧ k < 6 ⇒ R(i, k) = int_of_num(0)",
			"∀j:num. j < 6 ⇒ R(j, j) = int_of_num(Q(j))",
			"∀i k:num. i < 6 ∧ k < 6 ⇒ |R(i, k)| ≤ int_of_num(N)",
			"M = pure_rows ∨ M = mixed_rows",
			"∀i k:num. i < 6 ∧ k < 3 ⇒ U(i, k) ≤ 6",
			"∀j:num. " +
				"    j < 6 ⇒ " +
				"    rows_free_modulo(Q(j), 6, 7, λi:num. λk:num. COND(k < 6, R(i, k), int_of_num(U(i, 0))))",
		},
		Conclusion: "∃W J:(num → num → int). " +
			"    (∀i k:num. " +
			"        i < 6 ∧ k < 9 ⇒ " +
			"        W(i, k) = " +
			"        COND(k < 6, " +
			"            int_sum({t:num | t < 6}, λt:num. R(5 - i, t) * M(t, k)), " +
			"            int_of_num(U(5 - i, k - 6)))) ∧ " +
			"    (∀i k:num. " +
			"        i < 9 ∧ k < 9 ⇒ " +
			"        int_sum({t:num | t < 9}, λt:num. W(i, t) * J(t, k)) = " +
			"        COND(i = k, int_of_num(1), int_of_num(0))) ∧ " +
			"    (∀i k:num. i < 9 ∧ k < 9 ⇒ |W(i, k)| ≤ int_of_num(10000 * N ^ 6))",
	},
		"In the coordinates of the rows of M and the three blank letters the six rows are R with U "+
			"adjoined. Adjoin the coordinate rows of the second and the third blank letter; the "+
			"determinant with one more row is then a linear form in that row, with the six-rowed minors "+
			"of R with the first column of U for coefficients, at most 720 · N⁶ in absolute value, the "+
			"last one being plus or minus the product of the primes. Modulo each prime some coefficient "+
			"is not zero, so by the Chinese remainder theorem a row with entries below the product gives "+
			"a value congruent to one modulo the product; changing its last entry by the quotient of the "+
			"defect, at most 5040 · N⁶ + 1, makes the determinant one. Multiply the six first columns by "+
			"M, whose columns have at most four entries, all of absolute value one, and reorder the rows."),
})}

var ReverseRowLengths = reverseRowLengthsThm{family.Add(registry.ProofEntry{
	Name: "ReverseRowLengths",
	Key:  "prop_b1c4010039fddf69",
	Reading: "At every large G, for the pure or the mixed basis M scaled by the scale of a system, " +
		"with a drop at most a power of log G, primes at least exp(G³) and R the triangular matrix " +
		"whose entries below the diagonal are within one of the prime of the row times the coefficients " +
		"that project the row of M off the rows before it: the residual length of a row of R·M with U " +
		"adjoined, in the reverse order of the rows, is the prime of the row times the residual length " +
		"of the row of M, up to a factor whose logarithm is at most a fixed power of 1/G.",
	Build: family.Card(Statement{
		Binders: "∀β₁ β₂:real. ∀ρ A:num.",
		Conclusion: "∃G₀:num. " +
			"∀G:num. " +
			"∀D:real. " +
			"∀Q:(num → num). " +
			"∀R M:(num → num → int). " +
			"∀U:(num → num → num). " +
			"∀a:(num → num → real). " +
			"∀j:num. " +
			"    G₀ ≤ G ∧ " +
			"    &0 ≤ D ∧ " +
			"    D ≤ log(&G) ^ ρ ∧ " +
			"    (∀i:num. i < 6 ⇒ exp(&G ^ 3) ≤ &Q(i) ∧ R(i, i) = int_of_num(Q(i))) ∧ " +
			"    (∀i k:num. i < k ∧ k < 6 ⇒ R(i, k) = int_of_num(0)) ∧ " +
			"    (M = pure_rows ∨ M = mixed_rows) ∧ " +
			"    (∀i k:num. i < 6 ∧ k < 3 ⇒ U(i, k) ≤ 6) ∧ " +
			"    (∀i k:num. " +
			"        k < i ∧ i < 6 ⇒ " +
			"        (Σ_{t<6} (real_of_int(M(i, t)) * reverse_scale(β₁, β₂, D, t) + (Σ_{v<i} a(i, v) * (real_of_int(M(v, t)) * reverse_scale(β₁, β₂, D, t)))) * " +
			"            (real_of_int(M(k, t)) * reverse_scale(β₁, β₂, D, t))) = " +
			"        &0 ∧ " +
			"        |real_of_int(R(i, k)) - &Q(i) * a(i, k)| ≤ &1) ∧ " +
			"    j < 6 ⇒ " +
			"    |log(row_residual(9, " +
			"                λi:num. λk:num. " +
			"                    complex_of_real(COND(k < 6, " +
			"                            real_of_int( " +
			"                                int_sum({t:num | t < 6}, λt:num. R(5 - i, t) * M(t, k))) * " +
			"                            reverse_scale(β₁, β₂, D, k), " +
			"                            &U(5 - i, k - 6))), " +
			"                5 - j)) - " +
			"        log(&Q(j)) - " +
			"        log(row_residual(6, " +
			"                λi:num. λk:num. " +
			"                    complex_of_real(real_of_int(M(i, k)) * reverse_scale(β₁, β₂, D, k)), " +
			"                j))| ≤ " +
			"    &1 / &G ^ A",
	},
		"The scaled basis and its inverse have norm at most a constant times the exponential "+
			"of the drop. The scaled row of R·M with U is the prime of the row times the residual "+
			"of the row of the scaled basis, plus a combination with coefficients of absolute "+
			"value at most one of the earlier rows of the scaled basis, plus the row of U; the "+
			"residual has norm at least the reciprocal of the norm of the inverse. Divided by the "+
			"prime times that norm, the rows are within exp(−G³) times a power of the bound of "+
			"the orthonormal system of the normalized residuals, so the Gram determinants of all "+
			"their prefixes in the reverse order are one up to as much; take successive ratios."),
})}

var DepthMatching = depthMatchingThm{family.Add(registry.ProofEntry{
	Name: "DepthMatching",
	Key:  "prop_98c826d94be30b22",
	Reading: "Over a field give the coordinate rows of length N decreasing weights below H " +
		"and the rows of a subspace the weight H, a row being available at a weight when it is " +
		"in the span of the rows of at least that weight. Then there are rows with first " +
		"nonzero entries at the places 0, …, N − 1, the i-th available at a weight between the " +
		"weight of the i-th coordinate row and H, and the total gain of weight is the sum, over " +
		"the places where a nonzero row of the subspace ends, of H less the weight of the place.",
	Build: family.Card(Statement{
		Binders: "∀F:field_ops(A). ∀N r:num. ∀a:(num → num → A). ∀H:real. ∀h:(num → real).",
		Hypotheses: []string{
			"field_on(F)",
			"∀t k:num. t < r ∧ k < N ⇒ a(t, k) ∈ F.carrier",
			"∀i:num. i < N ⇒ &0 < h(i) ∧ h(i) < H",
			"∀i k:num. i < k ∧ k < N ⇒ h(k) < h(i)",
		},
		Conclusion: "∃v:(num → num → A). ∃w:(num → real). " +
			"    (∀i:num. " +
			"        i < N ⇒ " +
			"        (∀k:num. k < N ⇒ v(i, k) ∈ F.carrier) ∧ " +
			"        (∀k:num. k < i ⇒ v(i, k) = F.zero) ∧ " +
			"        v(i, i) ≠ F.zero ∧ " +
			"        h(i) ≤ w(i) ∧ " +
			"        w(i) ≤ H ∧ " +
			"        (∃y z:(num → A). " +
			"            (∀t:num. t < r ⇒ y(t) ∈ F.carrier) ∧ " +
			"            (∀k:num. k < N ⇒ z(k) ∈ F.carrier ∧ (h(k) < w(i) ⇒ z(k) = F.zero)) ∧ " +
			"            (∀k:num. " +
			"                k < N ⇒ " +
			"                v(i, k) = " +
			"                F.add(module_sum(F.add, F.zero, {t:num | t < r}, λt:num. F.mul(y(t), a(t, k))), " +
			"                    z(k))))) ∧ " +
			"    (Σ_{i<N} (w(i) - h(i))) = " +
			"    real_sum({j:num | " +
			"            j < N ∧ " +
			"            (∃y:(num → A). " +
			"                (∀t:num. t < r ⇒ y(t) ∈ F.carrier) ∧ " +
			"                module_sum(F.add, F.zero, {t:num | t < r}, λt:num. F.mul(y(t), a(t, j))) ≠ " +
			"                F.zero ∧ " +
			"                (∀k:num. " +
			"                    j < k ∧ k < N ⇒ " +
			"                    module_sum(F.add, F.zero, {t:num | t < r}, λt:num. F.mul(y(t), a(t, k))) = " +
			"                    F.zero))}, " +
			"        λj:num. H - h(j))",
	},
		"Insert a basis of the subspace and then the coordinate rows in order, cancelling the first "+
			"nonzero entry of an incoming row against a retained row with the same first place, and keep "+
			"each nonzero remainder with its insertion weight: only rows of at least that weight entered it. "+
			"The retained rows have distinct first places and span what was inserted, so after the i-th "+
			"coordinate row there is a retained row with first place i, of weight at least that of the row. "+
			"The coordinate row j leaves no remainder exactly when the dimension of the subspace plus the "+
			"first j + 1 coordinate rows does not rise, that is when a row of the subspace ends at j; so the "+
			"weights retained are those of the coordinate rows with H in place of the weight at those places."),
})}

var LevelCandidateShortfall = levelCandidateShortfallThm{family.Add(registry.ProofEntry{
	Name: "LevelCandidateShortfall",
	Key:  "prop_8d462048a718aab6",
	Reading: "Fix increments strictly decreasing on the six letters of a system, strictly " +
		"between zero and the bound. At every large calibration integer, at a selected level, " +
		"choose for each candidate the pure or the mixed basis, in any way, the packets of " +
		"the blank letters being the same at all the candidates. Then the mean over the " +
		"candidates of the amount by which the level-averaged discrepancy of the rows of the " +
		"chosen basis falls below that of the basal extension is at most the tolerance: the " +
		"upper bound of the selected level is sharp on average, uniformly in the choices.",
	Deps: []registry.EntryLike{
		SelectedLevelUpper,
		TensorCommonShift,
		TensorRowRaise,
		window_product_formula.WindowTestDomination,
		window_product_formula.WindowMarkerCost,
		ReverseRowRanks,
		ReverseRowCompletion,
		ReverseRowLengths,
		DepthMatching,
		BlankLevelCandidateFree,
		marked_system.MarkedLeavesSupply,
		term_circuit.TermDecoupling,
		term_circuit.TermValueConvex,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀h₀ ε:real. ∀η:(num → real).",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"𝒲.width < 𝒲.offset",
			"&0 < ε",
			"∃M:real. ∀X:real. " +
				"    M ≤ X ⇒ " +
				"    X ≤ " +
				"    &2 * " +
				"    &nf_degree(𝒲.host) * " +
				"    log(&2 * X) * " +
				"    &card({p:num | nf_split(𝒲.host, p) ∧ X < &p ∧ &p ≤ &2 * X})",
			"η(0) < h₀",
			"∀l:num. l < 5 ⇒ η(l + 1) < η(l)",
			"&0 < η(5)",
			"∀l:num. 6 ≤ l ⇒ η(l) = &0",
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
			"∀κ:(num → num). " +
			"∀B P:(num → tree_packet). " +
			"∀m:(num → num → num → complex). " +
			"∀h:(num → num → real). " +
			"∀Q:(num → num → tree_packet). " +
			"∀M:(num → num → num → complex). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    g < G ∧ " +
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
			"        12, " +
			"        g, " +
			"        λq:num. 12, " +
			"        λq:num. calibration_symbol, " +
			"        λq:num. calibration_reserve, " +
			"        κ, " +
			"        B, " +
			"        P) ∧ " +
			"    tensor_rows_on(𝒲.host, G, g, λq:num. 12, m) ∧ " +
			"    tensor_rise_on(G, g, λq:num. 12, h₀, h) ∧ " +
			"    level_selected(C, 𝒲, Θ, G, δ, μ, F, p, d, a₁, a₂, R, T, Y, h₀, ε / &100, g, P, m, h) ∧ " +
			"    (∀r:num. " +
			"        1 ≤ r ∧ r ≤ G ^ 2 ⇒ " +
			"        level_extension(𝒲, G, R, T, Y, g, r, P, Q(r)) ∧ " +
			"        (M(r) = (λi:num. λk:num. complex_of_real(real_of_int(pure_rows(i, k)))) ∨ " +
			"            M(r) = (λi:num. λk:num. complex_of_real(real_of_int(mixed_rows(i, k)))))) ∧ " +
			"    (∀r s ν:num. " +
			"        1 ≤ r ∧ " +
			"        r ≤ G ^ 2 ∧ " +
			"        1 ≤ s ∧ " +
			"        s ≤ G ^ 2 ∧ " +
			"        ν < tensor_words(G, λq:num. 12) ∧ " +
			"        calibration_symbol(word_digit(λq:num. 12, g + 1, ν)) = 0 ⇒ " +
			"        Q(r, ν) = Q(s, ν)) ⇒ " +
			"    real_sum(1 .. G ^ 2, " +
			"        λr:num. " +
			"            level_gap(C, 𝒲, Θ, G, δ, μ, F, p, d, a₁, a₂, g + 1, Q(r), m, h) - " +
			"            level_gap(C, " +
			"                𝒲, " +
			"                Θ, " +
			"                G, " +
			"                δ, " +
			"                μ, " +
			"                F, " +
			"                p, " +
			"                d, " +
			"                a₁, " +
			"                a₂, " +
			"                g + 1, " +
			"                Q(r), " +
			"                λq:num. COND(q = g + 1, M(r), m(q)), " +
			"                λq:num. COND(q = g + 1, η, h(q)))) / " +
			"    &(G ^ 2) ≤ " +
			"    ε",
	},
		"For each candidate pair the test of its basis, with the three blank letters raised by some τ "+
			"with η(0) < τ < h₀, with the test of integral reverse rows in the reverse order with the "+
			"increments τ less the given ones, each row cleared by its own completely split prime near "+
			"exp(G³), the primes distinct over the candidates. The upper bound of the selected level holds "+
			"for both, and the two predictions add up to that of the common shift by τ plus the pivot "+
			"lengths and the logarithms of the primes weighted by τ less the increments. At the midpoint the "+
			"literal taps are a common shift by τ/2, whose cost is known; keep at both ends, on each jet "+
			"layer and at each place above a prime, the rows of matched depths, so that convexity bounds the "+
			"midpoint with these readings by the mean of the ends. Charge the midpoint taps and set the "+
			"marked letters to zero by decoupling: the readings then live on the blank letters, whose "+
			"packets do not depend on the candidate, and stay independent by the rank conditions. Average "+
			"the candidates by convexity in that one context, each reading at its depth divided by G², and "+
			"sweep by τ/(2G²) with these readings as savings: the polylogarithmic error is multiplied by "+
			"1/G². Return to scale zero through the means at the place of the auxiliary period."),
})}

var LevelCandidateCalibration = levelCandidateCalibrationThm{family.Add(registry.ProofEntry{
	Name: "LevelCandidateCalibration",
	Key:  "prop_fef03de9acdcff79",
	Reading: "At every large calibration integer, at a selected level with packets of " +
		"the blank letters common to the candidates, there is one candidate at which, for " +
		"the pure and for the mixed basis and for all increments on the six letters of a " +
		"system that do not increase and lie between zero and the bound, ties and zeros " +
		"included, the level-averaged discrepancy of the rows of the basis is that of the " +
		"basal extension up to the tolerance: the cost above the base is the prediction.",
	Deps: []registry.EntryLike{
		LevelCandidateShortfall,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀h₀ ε:real.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"𝒲.width < 𝒲.offset",
			"&0 < h₀",
			"&0 < ε",
			"∃M:real. ∀X:real. " +
				"    M ≤ X ⇒ " +
				"    X ≤ " +
				"    &2 * " +
				"    &nf_degree(𝒲.host) * " +
				"    log(&2 * X) * " +
				"    &card({p:num | nf_split(𝒲.host, p) ∧ X < &p ∧ &p ≤ &2 * X})",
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
			"∀κ:(num → num). " +
			"∀B P:(num → tree_packet). " +
			"∀m:(num → num → num → complex). " +
			"∀h:(num → num → real). " +
			"∀Q:(num → num → tree_packet). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
			"    g < G ∧ " +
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
			"        12, " +
			"        g, " +
			"        λq:num. 12, " +
			"        λq:num. calibration_symbol, " +
			"        λq:num. calibration_reserve, " +
			"        κ, " +
			"        B, " +
			"        P) ∧ " +
			"    tensor_rows_on(𝒲.host, G, g, λq:num. 12, m) ∧ " +
			"    tensor_rise_on(G, g, λq:num. 12, h₀, h) ∧ " +
			"    level_selected(C, 𝒲, Θ, G, δ, μ, F, p, d, a₁, a₂, R, T, Y, h₀, ε / &1000, g, P, m, h) ∧ " +
			"    (∀r:num. 1 ≤ r ∧ r ≤ G ^ 2 ⇒ level_extension(𝒲, G, R, T, Y, g, r, P, Q(r))) ∧ " +
			"    (∀r s ν:num. " +
			"        1 ≤ r ∧ " +
			"        r ≤ G ^ 2 ∧ " +
			"        1 ≤ s ∧ " +
			"        s ≤ G ^ 2 ∧ " +
			"        ν < tensor_words(G, λq:num. 12) ∧ " +
			"        calibration_symbol(word_digit(λq:num. 12, g + 1, ν)) = 0 ⇒ " +
			"        Q(r, ν) = Q(s, ν)) ⇒ " +
			"    ∃r:num. " +
			"        1 ≤ r ∧ " +
			"        r ≤ G ^ 2 ∧ " +
			"        (∀M:(num → num → complex). ∀η:(num → real). " +
			"            (M = (λi:num. λk:num. complex_of_real(real_of_int(pure_rows(i, k)))) ∨ " +
			"                M = (λi:num. λk:num. complex_of_real(real_of_int(mixed_rows(i, k))))) ∧ " +
			"            η(0) ≤ h₀ ∧ " +
			"            (∀l:num. l < 5 ⇒ η(l + 1) ≤ η(l)) ∧ " +
			"            &0 ≤ η(5) ∧ " +
			"            (∀l:num. 6 ≤ l ⇒ η(l) = &0) ⇒ " +
			"            |level_gap(C, " +
			"                    𝒲, " +
			"                    Θ, " +
			"                    G, " +
			"                    δ, " +
			"                    μ, " +
			"                    F, " +
			"                    p, " +
			"                    d, " +
			"                    a₁, " +
			"                    a₂, " +
			"                    g + 1, " +
			"                    Q(r), " +
			"                    λq:num. COND(q = g + 1, M, m(q)), " +
			"                    λq:num. COND(q = g + 1, η, h(q))) - " +
			"                level_gap(C, 𝒲, Θ, G, δ, μ, F, p, d, a₁, a₂, g + 1, Q(r), m, h)| ≤ " +
			"            ε)",
	},
		"Take the increments at the barycentre of the simplex of ordered increments on the six "+
			"letters and, at each candidate, the basis whose shortfall there, the discrepancy of "+
			"the basal extension less that of the rows, is the greater. The mean of these over the "+
			"candidates is small, so one candidate has both shortfalls small at the barycentre. The "+
			"shortfall is a concave function of the increments, the prediction being affine and the "+
			"cost convex, and by the selection it is at least minus the tolerance on the closed "+
			"simplex. The barycentre is one seventh of any point plus six sevenths of another point "+
			"of the simplex, so the shortfall at any point is at most seven times the sum of the "+
			"shortfall at the barycentre and the tolerance. The selection gives the other side."),
})}

var SymbolLengthTotal = symbolLengthTotalThm{family.Add(registry.ProofEntry{
	Name: "SymbolLengthTotal",
	Key:  "prop_f9c0be482d2513f9",
	Reading: "The lengths of the patterns of the two marked symbols of the " +
		"double window add up to the logarithmic width of its order profile.",
	Deps: []registry.EntryLike{
		double_window.WindowOrderWidthMass,
		phase_schedule.WindowMarkLengths,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"&0 ≤ 𝒲.width",
		},
		Conclusion: "symbol_length(𝒲, 1) + symbol_length(𝒲, 2) = window_order_width(𝒲)",
	},
		"The symbol 1 marks the leaf 0 alone, on the near band, and the symbol 2 "+
			"marks each of the far leaves on the far band. The order profile is the near "+
			"band plus the number of far leaves times the far band, and the integral "+
			"against du/u, summed over the labels, is linear on these bounded bands."),
})}

var CalibrationRowPivots = calibrationRowPivotsThm{family.Add(registry.ProofEntry{
	Name: "CalibrationRowPivots",
	Key:  "prop_eef88fc5cb5ec000",
	Reading: "In the pure basis on at least six letters the row of y, and no other " +
		"row, is a pivot of the letter x₁, and likewise of the letter x₂. In the mixed " +
		"basis the only pivot of x₁ is the coordinate row of z₁ and the only pivot of " +
		"x₂ that of z₂: none of its first three rows is a pivot of a marked letter.",
	Build: family.Card(Statement{
		Binders: "∀n l:num.",
		Hypotheses: []string{
			"6 ≤ n",
			"l < n",
		},
		Conclusion: "(marked_pivot(n, «pure», {k:num | k < n ∧ calibration_symbol(k) = 1}, l) ⇔ l = 2) ∧ " +
			"(marked_pivot(n, «pure», {k:num | k < n ∧ calibration_symbol(k) = 2}, l) ⇔ l = 2) ∧ " +
			"(marked_pivot(n, «mixed», {k:num | k < n ∧ calibration_symbol(k) = 1}, l) ⇔ l = 3) ∧ " +
			"(marked_pivot(n, «mixed», {k:num | k < n ∧ calibration_symbol(k) = 2}, l) ⇔ l = 4)",
		Abbrev: Abbrev{
			{Name: "pure", Text: "λi:num. λv:num. complex_of_real(real_of_int(pure_rows(i, v)))"},
			{Name: "mixed", Text: "λi:num. λv:num. complex_of_real(real_of_int(mixed_rows(i, v)))"},
		},
	},
		"In the pure basis x₁ is the first row plus the third and x₂ the second plus the "+
			"third, and a combination that ends at another row has a nonzero coefficient at y, at "+
			"x₂ or at the letter of that row. In the mixed basis x₁ is the first row plus the "+
			"third less the row of z₁, and x₂ the second plus the third less the row of z₂; a "+
			"combination of the first three rows has the same coefficients on the reserve letters "+
			"as on the main ones, so it vanishes there only if it is zero, and a combination that "+
			"ends at any other row has a nonzero coefficient outside the marked letter."),
})}

var MixedRowLengths = mixedRowLengthsThm{family.Add(registry.ProofEntry{
	Name: "MixedRowLengths",
	Key:  "prop_44a40885c9de640",
	Reading: "With a scale at least one on the three main letters and exp(−D) on the three " +
		"reserve letters, the logarithmic residual length of each of the first three rows of " +
		"the mixed basis is at least that of the row of the pure basis on the main letters " +
		"alone and exceeds it by at most half the degree times log(1 + exp(−2D)); and the first " +
		"three rows of the pure basis have the same residual lengths on any number of letters.",
	Build: family.Card(Statement{
		Binders: "∀E:field_ops(complex). ∀n l:num. ∀S:(num → real). ∀D:real.",
		Hypotheses: []string{
			"nf_galois(E)",
			"6 ≤ n",
			"l < 3",
			"∀k:num. k < 3 ⇒ &1 ≤ S(k)",
			"∀k:num. 3 ≤ k ∧ k < 6 ⇒ S(k) = exp(-D)",
			"∀k:num. 6 ≤ k ∧ k < n ⇒ &0 < S(k)",
		},
		Conclusion: "row_length(E, n, «pure», S, l) = row_length(E, 3, «pure», S, l) ∧ " +
			"row_length(E, 3, «pure», S, l) ≤ row_length(E, n, «mixed», S, l) ∧ " +
			"row_length(E, n, «mixed», S, l) ≤ " +
			"row_length(E, 3, «pure», S, l) + &nf_degree(E) / &2 * log(&1 + exp(-(&2 * D)))",
		Abbrev: Abbrev{
			{Name: "pure", Text: "λi:num. λv:num. complex_of_real(real_of_int(pure_rows(i, v)))"},
			{Name: "mixed", Text: "λi:num. λv:num. complex_of_real(real_of_int(mixed_rows(i, v)))"},
		},
	},
		"The entries are rational integers, fixed by every embedding. The first three rows of either "+
			"basis vanish beyond the sixth letter, and those of the pure basis beyond the third. A "+
			"combination of the first three rows of the mixed basis has the same coefficients on the reserve "+
			"letters as on the main ones, so its squared norm is the sum over the main letters of the "+
			"squared coefficient times the squared scale plus exp(−2D), between the squared norm for the "+
			"scale of the main letters and 1 + exp(−2D) times it. The infimum over the combinations that end "+
			"at a row with the coefficient one keeps these bounds; sum the logarithms over the embeddings."),
})}

var TreeCalibration = treeCalibrationThm{family.Add(registry.ProofEntry{
	Name: "TreeCalibration",
	Key:  "prop_45a73c358b26a166",
	Reading: "For every tolerance, at every large calibration integer, for every schedule " +
		"and every family of raw packets there is one system of packets of the double window, " +
		"built from the raw packets through the levels of the schedule up to a selected level " +
		"at one candidate, on which at once, in the prefix average and for all increments that " +
		"do not increase along the three rows and lie between zero and the bound: the pure " +
		"test costs, above its base, the prediction less the increment of the last row times " +
		"the logarithmic width of the order profile; the mixed test costs, above the two " +
		"bases, the prediction; and raising the prefix level of the base of the reserve by a " +
		"fixed step costs the whole capacity of the extended prefix taps above the basal taps.",
	Deps: []registry.EntryLike{
		LevelSelection,
		LevelCandidateCalibration,
		BlankLevelCandidateFree,
		TensorRowPrediction,
		TensorPrefixExtension,
		CalibrationRowPivots,
		MixedRowLengths,
		SymbolLengthTotal,
		marked_system.PacketLevelExists,
		marked_system.LevelAlphabetWidths,
		marked_system.LevelMultiplierLength,
		phase_schedule.OldMarkerFrequencyGap,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀h₀ ε:real. ∀s₀:num.",
		Hypotheses: []string{
			"nf_galois(𝒲.base)",
			"nf_galois(𝒲.host)",
			"𝒲.base.carrier ⊆ 𝒲.host.carrier",
			"𝒲.frobenius ∈ nf_group(𝒲.base).carrier",
			"&0 < 𝒲.width",
			"𝒲.width ≤ &1 / &10",
			"𝒲.width < 𝒲.offset",
			"&0 < h₀",
			"&0 < ε",
			"∃M:real. ∀X:real. " +
				"    M ≤ X ⇒ " +
				"    X ≤ " +
				"    &2 * " +
				"    &nf_degree(𝒲.host) * " +
				"    log(&2 * X) * " +
				"    &card({p:num | nf_split(𝒲.host, p) ∧ X < &p ∧ &p ≤ &2 * X})",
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
			"∀B:(num → tree_packet). " +
			"    G₀ ≤ G ∧ " +
			"    window_zero_cost(H, 𝒲.host, Θ, V, C) ∧ " +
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
			"    ∃S:packet_system. ∃a:num. ∃κ:(num → num). ∃σ:(num → num → num). ∃ι:(num → num). " +
			"        packet_system_on(𝒲, G, S) ∧ " +
			"        1 ≤ a ∧ " +
			"        a ≤ G ∧ " +
			"        (∀q:num. 1 ≤ q ∧ q ≤ a ⇒ 1 ≤ κ(q) ∧ κ(q) ≤ G ^ 2) ∧ " +
			"        log(S.scale) = Y.candidate(a, κ(a)) ∧ " +
			"        (∀α j:num. " +
			"            α < S.count ∧ j < 6 ⇒ " +
			"            (∀q:num. 1 ≤ q ∧ q < a ⇒ σ(α, q) ≤ 2) ∧ " +
			"            ι(α) + 1 ≤ G ∧ " +
			"            packet_built(𝒲, " +
			"                G, " +
			"                R, " +
			"                T, " +
			"                Y, " +
			"                λq:num. COND(q = a, calibration_symbol(j), σ(α, q)), " +
			"                κ, " +
			"                a, " +
			"                B(ι(α) + COND(j < 3, 0, 1)), " +
			"                S.packet(α, j)) ∧ " +
			"            S.width(α) = raw_width(G, p, d, raw_modulus(𝒲.offset, F, p, a₁, a₂, ι(α))) ∧ " +
			"            S.reserve(α) = raw_width(G, p, d, raw_modulus(𝒲.offset, F, p, a₁, a₂, ι(α) + 1))) ∧ " +
			"        (∀h:(num → real). " +
			"            h(0) ≤ h₀ ∧ h(1) ≤ h(0) ∧ h(2) ≤ h(1) ∧ &0 ≤ h(2) ⇒ " +
			"            |prefix_average(G, " +
			"                    λL:num. " +
			"                        system_cost(C, " +
			"                            𝒲.host, " +
			"                            Θ, " +
			"                            𝒲.offset, " +
			"                            G, " +
			"                            δ, " +
			"                            μ, " +
			"                            F, " +
			"                            S, " +
			"                            0, " +
			"                            L, " +
			"                            2, " +
			"                            λi:num. λk:num. complex_of_real(real_of_int(pure_rows(i, k))), " +
			"                            h) - " +
			"                        system_cost(C, " +
			"                            𝒲.host, " +
			"                            Θ, " +
			"                            𝒲.offset, " +
			"                            G, " +
			"                            δ, " +
			"                            μ, " +
			"                            F, " +
			"                            S, " +
			"                            0, " +
			"                            L, " +
			"                            1, " +
			"                            λi:num. λk:num. complex_of_real(real_of_int(pure_rows(i, k))), " +
			"                            h) - " +
			"                        (Σ_{j<3} h(j) * " +
			"                            (&nf_degree(𝒲.host) * " +
			"                                ((Σ_{α<S.count} S.width(α)) / &S.count - " +
			"                                    log(&prefix_modulus(F, L))) + " +
			"                                row_length(𝒲.host, " +
			"                                    3, " +
			"                                    λi:num. λk:num. " +
			"                                        complex_of_real(real_of_int(pure_rows(i, k))), " +
			"                                    λk:num. " +
			"                                        exp(symbol_length(𝒲, calibration_symbol(k)) / " +
			"                                            &nf_degree(𝒲.host)), " +
			"                                    j)))) + " +
			"                h(2) * window_order_width(𝒲)| ≤ " +
			"            ε ∧ " +
			"            |prefix_average(G, " +
			"                    λL:num. " +
			"                        system_cost(C, " +
			"                            𝒲.host, " +
			"                            Θ, " +
			"                            𝒲.offset, " +
			"                            G, " +
			"                            δ, " +
			"                            μ, " +
			"                            F, " +
			"                            S, " +
			"                            2, " +
			"                            L, " +
			"                            2, " +
			"                            λi:num. λk:num. complex_of_real(real_of_int(pure_rows(i, k))), " +
			"                            h) - " +
			"                        system_cost(C, " +
			"                            𝒲.host, " +
			"                            Θ, " +
			"                            𝒲.offset, " +
			"                            G, " +
			"                            δ, " +
			"                            μ, " +
			"                            F, " +
			"                            S, " +
			"                            2, " +
			"                            L, " +
			"                            1, " +
			"                            λi:num. λk:num. complex_of_real(real_of_int(pure_rows(i, k))), " +
			"                            h) - " +
			"                        (Σ_{j<3} h(j) * " +
			"                            (&nf_degree(𝒲.host) * " +
			"                                ((Σ_{α<S.count} S.width(α)) / &S.count - " +
			"                                    log(&prefix_modulus(F, L))) + " +
			"                                row_length(𝒲.host, " +
			"                                    3, " +
			"                                    λi:num. λk:num. " +
			"                                        complex_of_real(real_of_int(pure_rows(i, k))), " +
			"                                    λk:num. " +
			"                                        exp(symbol_length(𝒲, calibration_symbol(k)) / " +
			"                                            &nf_degree(𝒲.host)), " +
			"                                    j))))| ≤ " +
			"            ε) ∧ " +
			"        (∀s:num. ∀h:(num → real). " +
			"            1 ≤ s ∧ s ≤ s₀ ⇒ " +
			"            |prefix_average(G, " +
			"                    λL:num. " +
			"                        system_cost(C, " +
			"                            𝒲.host, " +
			"                            Θ, " +
			"                            𝒲.offset, " +
			"                            G, " +
			"                            δ, " +
			"                            μ, " +
			"                            F, " +
			"                            S, " +
			"                            1, " +
			"                            L + s, " +
			"                            1, " +
			"                            λi:num. λk:num. complex_of_real(real_of_int(pure_rows(i, k))), " +
			"                            h) - " +
			"                        system_cost(C, " +
			"                            𝒲.host, " +
			"                            Θ, " +
			"                            𝒲.offset, " +
			"                            G, " +
			"                            δ, " +
			"                            μ, " +
			"                            F, " +
			"                            S, " +
			"                            1, " +
			"                            L, " +
			"                            1, " +
			"                            λi:num. λk:num. complex_of_real(real_of_int(pure_rows(i, k))), " +
			"                            h)) - " +
			"                &3 * " +
			"                &nf_degree(𝒲.host) * " +
			"                &s * " +
			"                log(&nat_product(F, λq:num. q)) * " +
			"                ((Σ_{α<S.count} (calibration_prefix_top(G) - S.depth(α))) / &S.count)| ≤ " +
			"            ε)",
	},
		"Select a level on the alphabet of the calibration at a thousandth of the tolerance, take "+
			"every packet of the selected test through the next level at each candidate, the blank letters "+
			"once for all the candidates, and take the candidate of the calibration of a candidate. The "+
			"system has for indices the words on the other positions, for packets those of the six first "+
			"letters, for mixing matrix the tensor product of the other matrices and for basal depths the "+
			"depths of the selected test; its old markers are the fillers and the earlier marks, which the "+
			"placement puts far above the candidate. A letter of a level alphabet is the rational integer "+
			"product of the level multipliers, at most its nominal value, times a raw letter plus digit "+
			"vectors of logarithmic size at most G times a power of log G, so its root mean square is that "+
			"of the raw alphabet, within the calibration error of the nominal one, times that product up "+
			"to an error far below the calibration error: within twice it. The widths of the system are at "+
			"most a₁ · log p ≤ 3G¹⁰⁰/2 plus (d / b) · log p and a₂ times the logarithm of the product of "+
			"F, both small against G¹⁰⁰ for F fixed, and at least G¹⁰⁰ less G · 2M · log p. The packets of "+
			"the other letters and their taps are independent of the rest, so the cost of the rows of a "+
			"basis above the basal extension, times twelve, is the cost of the test of the system above "+
			"its base. For the pure basis the first three residual lengths are those on the main letters "+
			"and the only pivot is the row of y, for both marked letters; for the mixed basis the first "+
			"three rows have no pivot and residual lengths within half the degree times log(1 + exp(−2D)) "+
			"of the same, D the drop of the width, which tends to infinity. The reserve is the prefix "+
			"extension of the array of the three reserve letters."),
})}
