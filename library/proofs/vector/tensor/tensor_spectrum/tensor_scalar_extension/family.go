package tensor_scalar_extension

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/spectral_comparison"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed tensor_scalar_extension.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements spell the words and the
// tensors on the sites of tensor_restriction, and its proofs the topology
// of the spectrum of spectral_comparison; it reads that chapter's table,
// which carries tensor_restriction's. Its own table names the restriction
// matrices, the counts of words, and the lift of coefficients along a map
// of scalars.
var family = registry.NewFamily(
	"vector/tensor/tensor_spectrum/tensor_scalar_extension", familyCNF).WithCoerceDomain(
	RealDomain).WithOuterAbbrev(spectral_comparison.ChapterAbbrev).WithAbbrev(Abbrev{
	// The weight of the matrices M from the word z to the word y: the product over the sites of their entries.
	{Name: "Weight", Text: "λR:ring_ops(A). " +
		"λJ:set(B). " +
		"λM:(B → (num → num) → (num → num) → A). " +
		"λy:(B → num → num). " +
		"λz:(B → num → num). " +
		"    module_sum(R.mul, R.one, J, λs:B. M(s, y(s), z(s)))"},
	// The coefficient at the word y of U carried by the matrices M: the weighted sum of U's coefficients.
	{Name: "MatrixCoeff", Text: "λR:ring_ops(A). " +
		"λJ:set(B). " +
		"λU:site_tensor(A, B). " +
		"λM:(B → (num → num) → (num → num) → A). " +
		"λy:(B → num → num). " +
		"    module_sum(R.add, " +
		"        R.zero, " +
		"        «Words»(J, U.labels), " +
		"        λz:(B → num → num). R.mul(«Weight»(R, J, M, y, z), U.coeff(z)))"},
	// The tables of counts below N of the words of W, zero off W.
	{Name: "Counts", Text: "λW:set(B → num → num). λN:num. " +
		"    indexed_functions(W, λw:(B → num → num). 0, λw:(B → num → num). {k:num | k < N})"},
	// The tensor T with its coefficients carried along the map i of scalars.
	{Name: "Lift", Text: "λi:(A → C). λT:site_tensor(A, B). " +
		"    site_tensor_of(T.labels, λx:(B → num → num). i(T.coeff(x)))"},
	// The price g of the target ring read back along i at the tensors on J, and zero off them.
	{Name: "Pull", Text: "λR:ring_ops(A). " +
		"λJ:set(B). " +
		"λi:(A → C). " +
		"λg:(site_tensor(C, B) → real). " +
		"λT:site_tensor(A, B). " +
		"    COND(site_tensor_on(R, J, T), g(«Lift»(i, T)), &0)"},
})
