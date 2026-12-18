// family.go — the tensor_reveal family manifest: the registry handle every member file adds to, and
// the chapter's table.

package tensor_reveal

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	_ "github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed tensor_reveal.cnf.pb
var familyCNF []byte

// family reads algebraic_closure's table, whose «closureEmbedding» carries a field into its
// algebraic closure, and declares the terms the chapter's statements share: the words of a tensor on
// the sites J, the labels and label tensor with the signal z copied onto T, the padded n-th powers
// the reveal compares, and the lift of a tensor's coefficients along a ring map.
var family = registry.NewFamily("vector/tensor/tensor_reveal", familyCNF).WithCoerceDomain(
	RealDomain).WithOuterAbbrev(algebraic_closure.ChapterAbbrev).WithAbbrev(Abbrev{
	// The words of X on the sites J: a label of X at each site of J and the padding label off J.
	{Name: "words", Text: "λX:site_tensor(A, B). indexed_functions(J, λs:B. λi:num. 0, X.labels)"},
	// The labels V with the code of the signal z appended at the sites of T, and their label tensor.
	{Name: "copiedLabels", Text: "signal_copy(E, V, z, T)"},
	{Name: "copiedTensor", Text: "label_tensor(R, E, «copiedLabels»)"},
	// The sites where some row of V has a nonzero label.
	{Name: "originalSupport", Text: "{s:(num → real) | ∃e:num. e ∈ E ∧ V(s, e) ≠ (λi:num. 0)}"},
	// The n-th powers of the copied and the original label tensor, padded with numbered diagonals:
	// the one on S with dⁿ labels, d the number of signal values, and the one on T with
	// dⁿ·(2·card(T) + 1) labels.
	{Name: "poweredAlphabetSize", Text: "card(image(z, E)) ^ n"},
	{Name: "borrowedOverhead", Text: "2 * card(T) + 1"},
	{Name: "paddedCopiedPower", Text: "site_product(R, " +
		"    site_power(R, «copiedTensor», n), " +
		"    site_diagonal(R, S, number_labels(«poweredAlphabetSize»)))"},
	{Name: "paddedOriginalPower", Text: "site_product(R, " +
		"    site_power(R, label_tensor(R, E, V), n), " +
		"    site_diagonal(R, T, number_labels(«poweredAlphabetSize» * «borrowedOverhead»)))"},
	// The tensor X with each coefficient carried along the ring map ι.
	{Name: "coefficientLift", Text: "λι:(A → C). λX:site_tensor(A, B). " +
		"    site_tensor_of(X.labels, λw:(B → num → num). ι(X.coeff(w)))"},
})
