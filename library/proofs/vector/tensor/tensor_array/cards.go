package tensor_array

import (
	. "github.com/euc-ai/xugo/library/authoring"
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
	Key:  "prop_e341fbb99c7362b9",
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
	Key:  "prop_fc18311a42cd3ec7",
	Reading: "At every large calibration integer, in a rescaled system of positive scale with " +
		"natural number indices read, through automorphisms of the algebraic numbers over the host " +
		"field, from a place above the auxiliary period prime, take the tensor test with its " +
		"markers and any bounded readings on its variables attached, all other rows whose digits " +
		"are coordinatewise at most those of the chosen row being tapped through a target depth. " +
		"Raising the tap of that row to the target costs at most the batch size times the mass of " +
		"the root sector times the rise times the predicted width plus a power of log G, less the " +
		"savings: for each jet supplied on every coordinate of the row on a band of a candidate " +
		"interval where the row has no pivot, one for each label, order and band, its height times " +
		"its logarithmic length; and for each tap of the reduction at a place above a completely " +
		"split prime supplied on every coordinate, its height times the logarithm of the prime.",
	Deps: []registry.EntryLike{
		TensorWidthModerate,
		TensorRowDecoupling,
		TensorRowTileOrbits,
		marked_system.JetRectangleWindow,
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
			"double_window_on(𝒲)",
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
			"∀S:(num → window_system(num)). " +
			"∀O:set(complex). " +
			"∀ζ:(prod(num, num) → permutation(complex)). " +
			"∀e₁ e₂ w:num. " +
			"∀Q:(prod(num, num) → ring_ops(num)). " +
			"∀χ:(prod(num, num) → complex → num). " +
			"∀k:num. " +
			"∀X:(prod(num, num) → " +
			"        num → " +
			"        cone_probe(set(prod((num → num) → complex, (num → num) → complex)))). " +
			"∀f:(prod(num, num) → num → (num → num) → num). " +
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
			"∀W:(prod(num, num) → group_ops(num)). " +
			"∀ψ:(prod(num, num) → (num → int) → num). " +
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
			"    (∀z:prod(num, num). ∀i:num. " +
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
			"        ∃N:(prod(num, num) → group_ops(num)). ∃I:prod(real, real). " +
			"            probe_limit_bounded(rescaled_system(V, S).filter, " +
			"                window_field(rescaled_system(V, S)), " +
			"                window_valuation(rescaled_system(V, S)), " +
			"                window_price(rescaled_system(V, S)), " +
			"                N, " +
			"                I, " +
			"                λz:prod(num, num). X(z, i)) ∧ " +
			"            probe_limit_argument(rescaled_system(V, S).filter, " +
			"                λz:prod(num, num). " +
			"                    window_test_body(window_field(rescaled_system(V, S), z), " +
			"                        tensor_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, n, P, L, m, u)), " +
			"                N, " +
			"                λz:prod(num, num). I, " +
			"                λz:prod(num, num). f(z, i))) ∧ " +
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
			"                λz:prod(num, num). " +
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
			"                λz:prod(num, num). λy:(num → num). " +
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
			"                λz:prod(num, num). " +
			"                    probe_list_attach(window_field(rescaled_system(V, S), z), " +
			"                        window_test_body(window_field(rescaled_system(V, S), z), " +
			"                            tensor_test(𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, n, P, L, m, u)), " +
			"                        X(z), " +
			"                        f(z), " +
			"                        k), " +
			"                λz:prod(num, num). " +
			"                    probe_tap(window_field(rescaled_system(V, S), z), " +
			"                        A(i), " +
			"                        root_sector(calibration_pitch(G)), " +
			"                        depth_site(u(j) + θ(i))), " +
			"                λz:prod(num, num). λy:(num → num). " +
			"                    φ(i, tensor_row(𝒲.host, Θ, 𝒲.offset, G, δ, μ, n, P, m, j, y, l))))) ∧ " +
			"    (∀i l:num. i < l ∧ l < k₂ ⇒ v(i) ≠ v(l)) ∧ " +
			"    real_sum({y:num | ∃i:num. i < k₂ ∧ y = q(i)}, λy:num. log(&y)) ≤ &G ^ 6 ∧ " +
			"    {z:prod(num, num) | " +
			"        literal_additive(calibration_batch(G) * nf_degree(𝒲.host), W(z), ψ(z))} ∈ " +
			"    rescaled_system(V, S).filter ⇒ " +
			"    ultra_below(rescaled_system(V, S).filter, " +
			"        λz:prod(num, num). " +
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
			"        λz:prod(num, num). " +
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
	Key:  "prop_7e0fcfb9489c3557",
	Reading: "At every large calibration integer, raising the taps of the tensor rows from any " +
		"depths to any greater depths up to the prefix top, the targets not increasing when a digit " +
		"of the row is raised, raises the cost of the tensor test by at most the mean over the rows " +
		"of the rise times the predicted width plus a fixed power of log G: the fillers cancel, the " +
		"pivot lengths are deducted, and the error for one unit of depth is polylogarithmic.",
	Deps: []registry.EntryLike{
		TensorRowRaise,
		window_product_formula.WindowZeroCostComparison,
		window_product_formula.WindowTestDomination,
		window_product_formula.WindowMarkerCost,
	},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀n₀:num.",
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
		"Take a comparison system for C on the finitely many sector ends of the sweep. Order the rows "+
			"by decreasing target, breaking ties in an order that extends the product order, and raise one "+
			"coordinate of one row at a time in a system of positive scale at a place above the auxiliary "+
			"period prime. Compare with the tap of the coordinate plus the prefix modulus times a fresh "+
			"input, uniform modulo a power of that prime: on each filler band and on each slot where the "+
			"digit of the row is a pivot the markers and the earlier rows supply a jet through the target, "+
			"its denominators being units at the prime, so the sum tap supplies these jets on the fresh "+
			"input, whose cost on its independent tiles is the rise times the lengths of the fillers and "+
			"the pivot length; by decoupling the sum tap costs at least that much more than the "+
			"coordinate. From above, project the scaled row off the earlier scaled rows at each embedding, "+
			"round the estimate to the class the prefix gives, and bound the entropy of the quotient by "+
			"the Gaussian entropy of its variance: the rise times the sum over the embeddings of the "+
			"residual length less the logarithm of the prefix modulus, up to a power of log G. The fillers "+
			"cancel. Take the means of the two fixed tests at that place and let the scale tend to zero."),
})}

var TensorDiscrepancy = tensorDiscrepancyThm{family.Add(registry.ProofEntry{
	Name: "TensorDiscrepancy",
	Key:  "prop_5e2118fbb952e92c",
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

var TensorPrefixExtension = tensorPrefixExtensionThm{family.Add(registry.ProofEntry{
	Name: "TensorPrefixExtension",
	Key:  "prop_561ac2f8b7072ea0",
	Reading: "At every large calibration integer, for a tensor test at the basal depth " +
		"with admissible increments: raising the prefix level by a fixed step lowers the cost " +
		"of the tensor test, in the prefix average, by the degree times the step times the " +
		"logarithm of the product of the prefix primes times the mean depth of the rows, up " +
		"to 1/G³⁰. The taps of the extended prefix so cost their whole capacity above the rows.",
	Deps: []registry.EntryLike{TensorDiscrepancy},
	Build: family.Card(Statement{
		Binders: "∀𝒲:double_window. ∀F:set(num). ∀n₀:num. ∀h₀:real.",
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
