// definitions.go — the chapter's definitional layer: the residual lengths and
// the marked pivots of the rows of a matrix; the words of an array of packets
// with one letter at each position, the tensor rows of the matrices of the
// positions and the test that taps them; the predicted width of a row, the
// predicted cost and the discrepancy; the alphabet of the calibration and a
// selected level; and the two integral bases of the pure and the mixed test
// with the independence of integral rows modulo a prime.

package tensor_array

import (
	"github.com/euc-ai/xugo/library/registry"
)

// RowResidualDef — the residual length of the row l of a complex matrix with
// n columns: the Hermitian distance of the row from the span of the rows
// before it.
var RowResidualDef = rowResidualDefThm{family.Define(registry.DefEntry{
	Name:  "RowResidualDef",
	Key:   "prop_a766de135ba0c7b8",
	Const: "row_residual",
	Type:  "num → (num → num → complex) → num → real",
	Equations: []string{
		"∀n:num. ∀A:(num → num → complex). ∀l:num. " +
			"    row_residual(n, A, l) = " +
			"    inf( " +
			"        {real_sqrt(Σ_{k<n} |A(l, k) - module_sum(complex_add, &0, {i:num | i < l}, λi:num. c(i) * A(i, k))| ^ 2):real | " +
			"            c:num → complex | " +
			"            ⊤})",
	},
	Reading: "For independent rows it is positive, and the product of the " +
		"residual lengths of the n rows of a square matrix is the absolute value " +
		"of its determinant. The residual length of the row 0 is its length.",
})}

// RowLengthDef — the logarithmic residual length of the row l of a matrix A
// with n columns and entries in the number field E, with the columns scaled
// by S: the sum over the embeddings of E of the logarithm of the residual
// length of the row l of the embedded matrix times the diagonal scale.
var RowLengthDef = rowLengthDefThm{family.Define(registry.DefEntry{
	Name:  "RowLengthDef",
	Key:   "prop_b7386d3c9a306e61",
	Const: "row_length",
	Type:  "field_ops(complex) → num → (num → num → complex) → (num → real) → num → real",
	Deps:  []registry.EntryLike{RowResidualDef},
	Equations: []string{
		"∀E:field_ops(complex). ∀n:num. ∀A:(num → num → complex). ∀S:(num → real). ∀l:num. " +
			"    row_length(E, n, A, S, l) = " +
			"    real_sum(nf_embeddings(E), " +
			"        λu:(complex → complex). " +
			"            log(row_residual(n, λi:num. λk:num. u(A(i, k)) * complex_of_real(S(k)), l)))",
	},
	Reading: "Rows tapped earlier estimate a row by orthogonal projection at each " +
		"embedding, and the residual length is the size of the error. A matrix with " +
		"rational integers for entries has the same residual lengths at every embedding.",
})}

// MarkedPivotDef — the row l of a matrix A with n columns is a pivot of the
// columns of the set S: some combination of the rows up to l, with a nonzero
// coefficient at l, vanishes at every column outside S.
var MarkedPivotDef = markedPivotDefThm{family.Define(registry.DefEntry{
	Name:  "MarkedPivotDef",
	Key:   "prop_b92391a006fe8bb6",
	Const: "marked_pivot",
	Type:  "num → (num → num → complex) → set(num) → num → bool",
	Equations: []string{
		"∀n:num. ∀A:(num → num → complex). ∀S:set(num). ∀l:num. " +
			"    marked_pivot(n, A, S, l) ⇔ " +
			"    ∃c:(num → complex). " +
			"        c(l) ≠ &0 ∧ " +
			"        (∀k:num. " +
			"            k < n ∧ k ∉ S ⇒ " +
			"            module_sum(complex_add, &0, {i:num | i ≤ l}, λi:num. c(i) * A(i, k)) = &0)",
	},
	Reading: "For independent rows it says that the span of the rows up to l meets " +
		"the coordinate space of the columns of S in one more dimension than the span of " +
		"the rows before l: a marked combination ends at the row l in the basis of the rows.",
})}

// SymbolLengthDef — the total logarithmic length of the pattern of the symbol
// s of the double window: the sum over the leaves and the labels of the
// length of its mark.
var SymbolLengthDef = symbolLengthDefThm{family.Define(registry.DefEntry{
	Name:  "SymbolLengthDef",
	Key:   "prop_57d64c6a3fd732c5",
	Const: "symbol_length",
	Type:  "double_window → num → real",
	Equations: []string{
		"∀𝒲:double_window. ∀s:num. " +
			"    symbol_length(𝒲, s) = " +
			"    real_sum(0 .. window_far_leaves(𝒲.offset), " +
			"        λl:num. Σ_{g∈nf_group(𝒲.host).carrier} window_mark_length(𝒲, s, l, g))",
	},
	Reading: "It is zero for the blank symbol 0 and for every symbol above 2. The symbol " +
		"1 marks the near band on the leaf 0 and the symbol 2 the far band on every far leaf.",
})}

// WordDigitDef — the letter at the position p ≥ 1 of the word number k of an
// array with n(q) letters at the position q: the digit of k in the mixed
// radix n(1), n(2), ….
var WordDigitDef = wordDigitDefThm{family.Define(registry.DefEntry{
	Name:  "WordDigitDef",
	Key:   "prop_9e554867cb42ea89",
	Const: "word_digit",
	Type:  "(num → num) → num → num → num",
	Equations: []string{
		"∀n:(num → num). ∀p k:num. " +
			"    word_digit(n, p, k) = rem(div(k, nat_product({q:num | 1 ≤ q ∧ q < p}, λq:num. n(q))), n(p))",
	},
	Reading: "The letters of a position are numbered from zero. The rows of the tensor " +
		"product of the matrices of the positions are numbered in the same way as the words.",
})}

// TensorWordsDef — the number of words of an array with G positions and n(q)
// letters at the position q.
var TensorWordsDef = tensorWordsDefThm{family.Define(registry.DefEntry{
	Name:  "TensorWordsDef",
	Key:   "prop_5c73494b3d85c198",
	Const: "tensor_words",
	Type:  "num → (num → num) → num",
	Equations: []string{
		"∀G:num. ∀n:(num → num). tensor_words(G, n) = nat_product(1 .. G, λq:num. n(q))",
	},
})}

// TensorCoefficientDef — the coefficient at the word ν of the tensor row j of
// the matrices m of an array with G positions: the product over the positions
// of the entry of the matrix of the position at the digits of j and ν.
var TensorCoefficientDef = tensorCoefficientDefThm{family.Define(registry.DefEntry{
	Name:  "TensorCoefficientDef",
	Key:   "prop_8a1f9c12781cca8d",
	Const: "tensor_coefficient",
	Type:  "num → (num → num) → (num → num → num → complex) → num → num → complex",
	Deps:  []registry.EntryLike{WordDigitDef},
	Equations: []string{
		"∀G:num. ∀n:(num → num). ∀m:(num → num → num → complex). ∀j ν:num. " +
			"    tensor_coefficient(G, n, m, j, ν) = " +
			"    complex_product(1 .. G, λp:num. m(p, word_digit(n, p, j), word_digit(n, p, ν)))",
	},
	Reading: "The matrix of a position has its rows in order and its columns at the " +
		"letters of the position. Changing the matrix of one position changes the rows of " +
		"the test on the letters of that position and keeps the mixing of the other positions.",
})}

// TensorLetterDef — the letters of the taps of a tensor test at the prefix
// level L: for a tensor row j, the letter of the combination of the outputs
// of the packets with the coefficients of the row; and after the rows, for
// each word, the letter of the output of its packet modulo the prefix modulus.
var TensorLetterDef = tensorLetterDefThm{family.Define(registry.DefEntry{
	Name:  "TensorLetterDef",
	Key:   "prop_ff21a25b63f12754",
	Const: "tensor_letter",
	Type: "field_ops(complex) → " +
		"num → " +
		"set(num) → " +
		"(num → num) → " +
		"num → " +
		"(num → num → num → complex) → " +
		"num → " +
		"(num → num → complex) → " +
		"num",
	Deps: []registry.EntryLike{TensorWordsDef, TensorCoefficientDef},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀G:num. " +
			"∀F:set(num). " +
			"∀n:(num → num). " +
			"∀L:num. " +
			"∀m:(num → num → num → complex). " +
			"    tensor_letter(E, G, F, n, L, m) = " +
			"    λj:num. λv:(num → num → complex). " +
			"        COND(j < tensor_words(G, n), " +
			"            literal_code(E, " +
			"                calibration_batch(G), " +
			"                λi:num. " +
			"                    module_sum(complex_add, " +
			"                        &0, " +
			"                        {ν:num | ν < tensor_words(G, n)}, " +
			"                        λν:num. tensor_coefficient(G, n, m, j, ν) * v(ν, i))), " +
			"            residue_code(E, " +
			"                calibration_batch(G), " +
			"                prefix_modulus(F, L), " +
			"                v(j - tensor_words(G, n))))",
	},
	Reading: "The taps of the rows are literal and come first, in the order of the rows; " +
		"the prefix taps follow, in the order of the words. Every coordinate of a batch is read.",
})}

// TensorTopDef — the depths of the taps of a tensor test: the depth w(j) for
// the tensor row j and the prefix top for every prefix tap.
var TensorTopDef = tensorTopDefThm{family.Define(registry.DefEntry{
	Name:  "TensorTopDef",
	Key:   "prop_a7064946280ace2a",
	Const: "tensor_top",
	Type:  "num → (num → num) → (num → real) → num → real",
	Deps:  []registry.EntryLike{TensorWordsDef},
	Equations: []string{
		"∀G:num. ∀n:(num → num). ∀w:(num → real). " +
			"    tensor_top(G, n, w) = λj:num. COND(j < tensor_words(G, n), w(j), calibration_prefix_top(G))",
	},
})}

// TensorCostDef — the cost of a tensor test under the zero-scale cost C: the
// net cost of the taps of the rows at the depths w and of the prefix taps at
// the level L on the packets P of the words, less the capacity of the prefix
// taps of one packet, the degree times the prefix top times the logarithm of
// the prefix modulus.
var TensorCostDef = tensorCostDefThm{family.Define(registry.DefEntry{
	Name:  "TensorCostDef",
	Key:   "prop_849c966183e940",
	Const: "tensor_cost",
	Type: "(window_test → real) → " +
		"field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"set(num) → " +
		"(num → num) → " +
		"(num → tree_packet) → " +
		"num → " +
		"(num → num → num → complex) → " +
		"(num → real) → " +
		"real",
	Deps: []registry.EntryLike{TensorWordsDef, TensorLetterDef, TensorTopDef},
	Equations: []string{
		"∀C:(window_test → real). " +
			"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀n:(num → num). " +
			"∀P:(num → tree_packet). " +
			"∀L:num. " +
			"∀m:(num → num → num → complex). " +
			"∀w:(num → real). " +
			"    tensor_cost(C, E, Θ, x, G, δ, μ, F, n, P, L, m, w) = " +
			"    packet_net_cost(C, " +
			"        E, " +
			"        Θ, " +
			"        x, " +
			"        G, " +
			"        δ, " +
			"        μ, " +
			"        tensor_words(G, n), " +
			"        P, " +
			"        2 * tensor_words(G, n), " +
			"        tensor_letter(E, G, F, n, L, m), " +
			"        tensor_top(G, n, w)) - " +
			"    &nf_degree(E) * calibration_prefix_top(G) * log(&prefix_modulus(F, L))",
	},
	Reading: "It is the cost, for one packet, one coordinate and the mass of the sector of " +
		"the root, of the prior and of the taps of the rows over the backgrounds of the packets, " +
		"less the capacities of the markers and of the prefix taps. The packet of the word " +
		"number ν is P(ν), and the test with its markers is the packet_reading of these taps.",
})}

// TensorAlphabetOnDef — the positions 1, …, G of an array have alphabets:
// at the position q there are n(q) letters, at least one and at most n₀, the
// letter k with the symbol σ(q, k) at most 2, and the letters of Z(q) are
// reserve letters, with the blank symbol.
var TensorAlphabetOnDef = tensorAlphabetOnDefThm{family.Define(registry.DefEntry{
	Name:  "TensorAlphabetOnDef",
	Key:   "prop_d6a84d9e2478e9d4",
	Const: "tensor_alphabet_on",
	Type:  "num → num → (num → num) → (num → num → num) → (num → set(num)) → bool",
	Equations: []string{
		"∀G n₀:num. ∀n:(num → num). ∀σ:(num → num → num). ∀Z:(num → set(num)). " +
			"    tensor_alphabet_on(G, n₀, n, σ, Z) ⇔ " +
			"    ∀q:num. " +
			"        1 ≤ q ∧ q ≤ G ⇒ " +
			"        1 ≤ n(q) ∧ " +
			"        n(q) ≤ n₀ ∧ " +
			"        (∀k:num. k ∈ Z(q) ⇒ k < n(q) ∧ σ(q, k) = 0) ∧ " +
			"        (∀k:num. k < n(q) ⇒ σ(q, k) ≤ 2)",
	},
	Reading: "The symbol 0 is blank, the symbol 1 carries the near mark and the symbol 2 the " +
		"far mark. A reserve letter lowers the residual width of every packet whose word has it.",
})}

// TensorRowsOnDef — the matrices m are admissible at the stage g of an array
// with G positions and n(q) letters at the position q: the matrix of each
// position is square of its number of letters, with integers of E of absolute
// value at most exp(G⁴) at every embedding for entries, it has an inverse
// with integers of E for entries, and beyond the stage it is the identity.
var TensorRowsOnDef = tensorRowsOnDefThm{family.Define(registry.DefEntry{
	Name:  "TensorRowsOnDef",
	Key:   "prop_ae665c46ffd8a609",
	Const: "tensor_rows_on",
	Type:  "field_ops(complex) → num → num → (num → num) → (num → num → num → complex) → bool",
	Equations: []string{
		"∀E:field_ops(complex). ∀G g:num. ∀n:(num → num). ∀m:(num → num → num → complex). " +
			"    tensor_rows_on(E, G, g, n, m) ⇔ " +
			"    ∀q:num. " +
			"        1 ≤ q ∧ q ≤ G ⇒ " +
			"        (∀i k:num. i < n(q) ∧ k < n(q) ⇒ m(q, i, k) ∈ nf_integers(E).carrier) ∧ " +
			"        (∀i k:num. ∀u:(complex → complex). " +
			"            i < n(q) ∧ k < n(q) ∧ u ∈ nf_embeddings(E) ⇒ |u(m(q, i, k))| ≤ exp(&G ^ 4)) ∧ " +
			"        (∃J:(num → num → complex). " +
			"            (∀i k:num. i < n(q) ∧ k < n(q) ⇒ J(i, k) ∈ nf_integers(E).carrier) ∧ " +
			"            (∀i k:num. " +
			"                i < n(q) ∧ k < n(q) ⇒ " +
			"                module_sum(complex_add, &0, {t:num | t < n(q)}, λt:num. m(q, i, t) * J(t, k)) = " +
			"                COND(i = k, complex_of_real(&1), complex_of_real(&0)))) ∧ " +
			"        (g < q ⇒ " +
			"            (∀i k:num. " +
			"                i < n(q) ∧ k < n(q) ⇒ " +
			"                m(q, i, k) = COND(i = k, complex_of_real(&1), complex_of_real(&0))))",
	},
	Reading: "The entry m(q, i, k) stands at the row i and at the letter k of the position q. " +
		"The tensor product of the matrices is applied to the column of the outputs of the packets.",
})}

// TensorRiseOnDef — the increments h are admissible at the stage g, with the
// bound h₀: at each position they lie between zero and h₀, do not increase
// along the rows, and vanish beyond the stage.
var TensorRiseOnDef = tensorRiseOnDefThm{family.Define(registry.DefEntry{
	Name:  "TensorRiseOnDef",
	Key:   "prop_234a0d88578404ff",
	Const: "tensor_rise_on",
	Type:  "num → num → (num → num) → real → (num → num → real) → bool",
	Equations: []string{
		"∀G g:num. ∀n:(num → num). ∀h₀:real. ∀h:(num → num → real). " +
			"    tensor_rise_on(G, g, n, h₀, h) ⇔ " +
			"    ∀q:num. " +
			"        1 ≤ q ∧ q ≤ G ⇒ " +
			"        (∀l:num. l < n(q) ⇒ &0 ≤ h(q, l) ∧ h(q, l) ≤ h₀) ∧ " +
			"        (∀l i:num. l ≤ i ∧ i < n(q) ⇒ h(q, i) ≤ h(q, l)) ∧ " +
			"        (g < q ⇒ (∀l:num. l < n(q) ⇒ h(q, l) = &0))",
	},
})}

// TensorDepthDef — the depths of the tensor rows with the common depth a and
// the increments h: the row j is tapped through a plus the sum over the
// positions of the increment of its digit.
var TensorDepthDef = tensorDepthDefThm{family.Define(registry.DefEntry{
	Name:  "TensorDepthDef",
	Key:   "prop_88ef2c792b983d2b",
	Const: "tensor_depth",
	Type:  "num → (num → num) → real → (num → num → real) → num → real",
	Deps:  []registry.EntryLike{WordDigitDef},
	Equations: []string{
		"∀G:num. ∀n:(num → num). ∀a:real. ∀h:(num → num → real). " +
			"    tensor_depth(G, n, a, h) = λj:num. a + real_sum(1 .. G, λq:num. h(q, word_digit(n, q, j)))",
	},
	Reading: "For a row drawn uniformly the increments of the positions are independent, " +
		"so most depths lie within a multiple of the square root of G of their mean.",
})}

// TensorScaleDef — the scale of the letter k of the position q of an array
// built through the stage g: exp(−D) for a reserve letter, D the drop of the
// width at a reserve letter; the exponential of the length of the pattern of
// its symbol over the degree for another letter of a built position; and one
// otherwise.
var TensorScaleDef = tensorScaleDefThm{family.Define(registry.DefEntry{
	Name:  "TensorScaleDef",
	Key:   "prop_9e0f9d257db2ddf6",
	Const: "tensor_scale",
	Type:  "double_window → real → num → (num → num → num) → (num → set(num)) → num → num → real",
	Deps:  []registry.EntryLike{SymbolLengthDef},
	Equations: []string{
		"∀𝒲:double_window. ∀D:real. ∀g:num. ∀σ:(num → num → num). ∀Z:(num → set(num)). " +
			"    tensor_scale(𝒲, D, g, σ, Z) = " +
			"    λq:num. λk:num. " +
			"        COND(k ∈ Z(q), " +
			"            exp(-D), " +
			"            COND(q ≤ g, exp(symbol_length(𝒲, σ(q, k)) / &nf_degree(𝒲.host)), &1))",
	},
	Reading: "It is the part of the size of a packet that its letter at the position " +
		"accounts for, at each embedding: a marked letter of a built level has grown by its pattern.",
})}

// TensorPivotDef — the pivot length of the row l of the position q of an
// array built through the stage g: at a built position, the sum over the two
// marked symbols of the length of the pattern of the symbol where the row is
// a pivot of the letters of the symbol; and zero at a position not built.
var TensorPivotDef = tensorPivotDefThm{family.Define(registry.DefEntry{
	Name:  "TensorPivotDef",
	Key:   "prop_980944d2f77b5242",
	Const: "tensor_pivot",
	Type: "double_window → " +
		"num → " +
		"(num → num) → " +
		"(num → num → num) → " +
		"(num → num → num → complex) → " +
		"num → " +
		"num → " +
		"real",
	Deps: []registry.EntryLike{MarkedPivotDef, SymbolLengthDef},
	Equations: []string{
		"∀𝒲:double_window. ∀g:num. ∀n:(num → num). ∀σ:(num → num → num). ∀m:(num → num → num → complex). " +
			"    tensor_pivot(𝒲, g, n, σ, m) = " +
			"    λq:num. λl:num. " +
			"        COND(q ≤ g, " +
			"            real_sum(1 .. 2, " +
			"                λs:num. " +
			"                    symbol_length(𝒲, s) * " +
			"                    COND(marked_pivot(n(q), m(q), {k:num | k < n(q) ∧ σ(q, k) = s}, l), " +
			"                        &1, " +
			"                        &0)), " +
			"            &0)",
	},
	Reading: "On the near band the letters of the symbol 1 are marked on one layer, and " +
		"on the far band those of the symbol 2 on as many layers as there are far leaves; the " +
		"two bands are disjoint, so the integral over the slots of the number of layers on " +
		"which the row is a pivot is this sum. The markers supply the row a jet on those slots.",
})}

// TensorWidthDef — the predicted width of the tensor row j of an array: the
// degree times the common width W, plus the sum over the positions of the
// logarithmic residual length of the row of its digit in the scaled matrix of
// the position less the pivot length of that row.
var TensorWidthDef = tensorWidthDefThm{family.Define(registry.DefEntry{
	Name:  "TensorWidthDef",
	Key:   "prop_d79dabd62e21d619",
	Const: "tensor_width",
	Type: "double_window → " +
		"num → " +
		"real → " +
		"real → " +
		"num → " +
		"(num → num) → " +
		"(num → num → num) → " +
		"(num → set(num)) → " +
		"(num → num → num → complex) → " +
		"num → " +
		"real",
	Deps: []registry.EntryLike{RowLengthDef, WordDigitDef, TensorScaleDef, TensorPivotDef},
	Equations: []string{
		"∀𝒲:double_window. " +
			"∀G:num. " +
			"∀D W:real. " +
			"∀g:num. " +
			"∀n:(num → num). " +
			"∀σ:(num → num → num). " +
			"∀Z:(num → set(num)). " +
			"∀m:(num → num → num → complex). " +
			"    tensor_width(𝒲, G, D, W, g, n, σ, Z, m) = " +
			"    λj:num. " +
			"        &nf_degree(𝒲.host) * W + " +
			"        real_sum(1 .. G, " +
			"            λq:num. " +
			"                row_length(𝒲.host, " +
			"                    n(q), " +
			"                    m(q), " +
			"                    tensor_scale(𝒲, D, g, σ, Z, q), " +
			"                    word_digit(n, q, j)) - " +
			"                tensor_pivot(𝒲, g, n, σ, m, q, word_digit(n, q, j)))",
	},
	Reading: "The common width is the residual width of a packet without reserve letters " +
		"less the logarithm of the prefix modulus. The width of a row is what one more unit of " +
		"depth of its tap is predicted to cost, for one coordinate and all the embeddings.",
})}

// TensorPredictionDef — the predicted cost of the taps of the tensor rows at
// the depths w: the mean over the rows of the depth times the predicted width.
var TensorPredictionDef = tensorPredictionDefThm{family.Define(registry.DefEntry{
	Name:  "TensorPredictionDef",
	Key:   "prop_7aa9ac42ef2cc492",
	Const: "tensor_prediction",
	Type: "double_window → " +
		"num → " +
		"real → " +
		"real → " +
		"num → " +
		"(num → num) → " +
		"(num → num → num) → " +
		"(num → set(num)) → " +
		"(num → num → num → complex) → " +
		"(num → real) → " +
		"real",
	Deps: []registry.EntryLike{TensorWordsDef, TensorWidthDef},
	Equations: []string{
		"∀𝒲:double_window. " +
			"∀G:num. " +
			"∀D W:real. " +
			"∀g:num. " +
			"∀n:(num → num). " +
			"∀σ:(num → num → num). " +
			"∀Z:(num → set(num)). " +
			"∀m:(num → num → num → complex). " +
			"∀w:(num → real). " +
			"    tensor_prediction(𝒲, G, D, W, g, n, σ, Z, m, w) = " +
			"    (Σ_{j<tensor_words(G, n)} w(j) * tensor_width(𝒲, G, D, W, g, n, σ, Z, m, j)) / " +
			"    &tensor_words(G, n)",
	},
	Reading: "It is affine in the depths, in the normalization of the cost of a tensor test.",
})}

// TensorDiscrepancyDef — the discrepancy of a tensor test at the prefix level
// L: its cost less the predicted cost, the drop of the width at a reserve
// letter being the common denominator of the shares times the logarithm of
// the auxiliary prime, and the common width the width of a raw packet at the
// width index zero less the logarithm of the prefix modulus.
var TensorDiscrepancyDef = tensorDiscrepancyDefThm{family.Define(registry.DefEntry{
	Name:  "TensorDiscrepancyDef",
	Key:   "prop_9b0828df3b23ef3",
	Const: "tensor_discrepancy",
	Type: "(window_test → real) → " +
		"double_window → " +
		"set(real) → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"set(num) → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"(num → num → num) → " +
		"(num → set(num)) → " +
		"(num → tree_packet) → " +
		"num → " +
		"(num → num → num → complex) → " +
		"(num → real) → " +
		"real",
	Deps: []registry.EntryLike{TensorCostDef, TensorPredictionDef},
	Equations: []string{
		"∀C:(window_test → real). " +
			"∀𝒲:double_window. " +
			"∀Θ:set(real). " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀p d a₁ a₂ g:num. " +
			"∀n:(num → num). " +
			"∀σ:(num → num → num). " +
			"∀Z:(num → set(num)). " +
			"∀P:(num → tree_packet). " +
			"∀L:num. " +
			"∀m:(num → num → num → complex). " +
			"∀w:(num → real). " +
			"    tensor_discrepancy(C, 𝒲, Θ, G, δ, μ, F, p, d, a₁, a₂, g, n, σ, Z, P, L, m, w) = " +
			"    tensor_cost(C, 𝒲.host, Θ, 𝒲.offset, G, δ, μ, F, n, P, L, m, w) - " +
			"    tensor_prediction(𝒲, " +
			"        G, " +
			"        &(2 * window_far_leaves(𝒲.offset)) * log(&p), " +
			"        raw_width(G, p, d, raw_modulus(𝒲.offset, F, p, a₁, a₂, 0)) - " +
			"        log(&prefix_modulus(F, L)), " +
			"        g, " +
			"        n, " +
			"        σ, " +
			"        Z, " +
			"        m, " +
			"        w)",
	},
	Reading: "The prediction counts the growth of the packets and the jets the markers supply. A " +
		"sweep of the rows bounds the growth of the discrepancy, and at equal depths it is negligible.",
})}

// TensorArrayOnDef — an array of packets of a schedule, built through the
// stage g: a batch ring, a digit frame with the auxiliary prime p, and
// calibrated periods, a filler partition and a placement with gaps of at
// least 4G that avoid the primes of F and p; alphabets at the positions 1, …,
// G; a candidate κ(q) at each level up to the stage; a raw packet B(i) at
// each width index i up to G; and for each word a packet P(ν) of the tree
// built from the raw packet whose width index is the number of reserve
// letters of the word, through the levels up to the stage, the level q with
// the symbol of the letter of the word at the position q and the candidate
// κ(q).
var TensorArrayOnDef = tensorArrayOnDefThm{family.Define(registry.DefEntry{
	Name:  "TensorArrayOnDef",
	Key:   "prop_a6fca26827e3772a",
	Const: "tensor_array_on",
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
		"num → " +
		"(num → num) → " +
		"(num → num → num) → " +
		"(num → set(num)) → " +
		"(num → num) → " +
		"(num → tree_packet) → " +
		"(num → tree_packet) → " +
		"bool",
	Deps: []registry.EntryLike{WordDigitDef, TensorWordsDef, TensorAlphabetOnDef},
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
			"∀n₀ g:num. " +
			"∀n:(num → num). " +
			"∀σ:(num → num → num). " +
			"∀Z:(num → set(num)). " +
			"∀κ:(num → num). " +
			"∀B P:(num → tree_packet). " +
			"    tensor_array_on(𝒲, Θ, G, F, p, d, a₁, a₂, δ, μ, R, T, Λ, Y, n₀, g, n, σ, Z, κ, B, P) ⇔ " +
			"    batch_ring_on(𝒲.host, Θ, 𝒲.offset, G, δ, μ) ∧ " +
			"    digit_frame(𝒲.host, 𝒲.offset, G, F, p, d, a₁, a₂, δ) ∧ " +
			"    calibrated_periods(𝒲.host, G, F ∪ {p}, R) ∧ " +
			"    filler_partition(𝒲, G, R, F ∪ {p}, T) ∧ " +
			"    band_placement(𝒲, G, R, T, Λ, Y) ∧ " +
			"    &4 * &G ≤ Λ ∧ " +
			"    g ≤ G ∧ " +
			"    tensor_alphabet_on(G, n₀, n, σ, Z) ∧ " +
			"    (∀q:num. 1 ≤ q ∧ q ≤ g ⇒ 1 ≤ κ(q) ∧ κ(q) ≤ G ^ 2) ∧ " +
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
			"            B(i))) ∧ " +
			"    (∀ν:num. " +
			"        ν < tensor_words(G, n) ⇒ " +
			"        tree_packet_on(𝒲.host, 𝒲.offset, G, P(ν)) ∧ " +
			"        packet_built(𝒲, " +
			"            G, " +
			"            R, " +
			"            T, " +
			"            Y, " +
			"            λq:num. σ(q, word_digit(n, q, ν)), " +
			"            κ, " +
			"            g, " +
			"            B(card({q:num | 1 ≤ q ∧ q ≤ G ∧ word_digit(n, q, ν) ∈ Z(q)})), " +
			"            P(ν)))",
	},
	Reading: "One packet for each word, on independent variables. The residual width of " +
		"a packet counts the reserve letters of its word at all the positions, built or not, " +
		"so it does not change as levels are built. Packets of words with the same symbols up " +
		"to the stage and the same number of reserve letters are built from one raw packet.",
})}

// TensorRowDef — the value of the tensor row j of an array of packets: at an
// assignment of the collection, the combination of the outputs of the packets
// of the words with the coefficients of the row, a vector of a batch of
// integers.
var TensorRowDef = tensorRowDefThm{family.Define(registry.DefEntry{
	Name:  "TensorRowDef",
	Key:   "prop_134b77659944693",
	Const: "tensor_row",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"(num → num) → " +
		"(num → tree_packet) → " +
		"(num → num → num → complex) → " +
		"num → " +
		"(num → num) → " +
		"num → " +
		"complex",
	Deps: []registry.EntryLike{TensorWordsDef, TensorCoefficientDef},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀n:(num → num). " +
			"∀P:(num → tree_packet). " +
			"∀m:(num → num → num → complex). " +
			"∀j:num. " +
			"    tensor_row(E, Θ, x, G, δ, μ, n, P, m, j) = " +
			"    λy:(num → num). λi:num. " +
			"        module_sum(complex_add, " +
			"            &0, " +
			"            {ν:num | ν < tensor_words(G, n)}, " +
			"            λν:num. " +
			"                tensor_coefficient(G, n, m, j, ν) * pile_output(E, Θ, x, G, δ, μ, P, ν, y, i))",
	},
	Reading: "It reads the variables of the collection alone, so it is also a value of every " +
		"context obtained from the collection by attaching readings, whose variables come after.",
})}

// TensorTestDef — the tensor test at the prefix level L with the depths w:
// the collection of the packets of the words with their markers at the marker
// top, the literal taps of the tensor rows at their depths, and the prefix
// taps of the outputs through the prefix top.
var TensorTestDef = tensorTestDefThm{family.Define(registry.DefEntry{
	Name:  "TensorTestDef",
	Key:   "prop_27ac5253ac882685",
	Const: "tensor_test",
	Type: "field_ops(complex) → " +
		"set(real) → " +
		"real → " +
		"num → " +
		"complex → " +
		"(num → num → num → complex) → " +
		"set(num) → " +
		"(num → num) → " +
		"(num → tree_packet) → " +
		"num → " +
		"(num → num → num → complex) → " +
		"(num → real) → " +
		"window_test",
	Deps: []registry.EntryLike{TensorWordsDef, TensorLetterDef, TensorTopDef},
	Equations: []string{
		"∀E:field_ops(complex). " +
			"∀Θ:set(real). " +
			"∀x:real. " +
			"∀G:num. " +
			"∀δ:complex. " +
			"∀μ:(num → num → num → complex). " +
			"∀F:set(num). " +
			"∀n:(num → num). " +
			"∀P:(num → tree_packet). " +
			"∀L:num. " +
			"∀m:(num → num → num → complex). " +
			"∀w:(num → real). " +
			"    tensor_test(E, Θ, x, G, δ, μ, F, n, P, L, m, w) = " +
			"    packet_reading(E, " +
			"        Θ, " +
			"        x, " +
			"        G, " +
			"        δ, " +
			"        μ, " +
			"        tensor_words(G, n), " +
			"        P, " +
			"        calibration_marker_top(G), " +
			"        2 * tensor_words(G, n), " +
			"        tensor_letter(E, G, F, n, L, m), " +
			"        tensor_top(G, n, w))",
	},
	Reading: "The cost of a tensor test is the cost of this test less that of its " +
		"background and less the capacities of its markers and of its prefix taps, for one " +
		"packet. In a limit system of positive scale its markers are readings attached to its body.",
})}
