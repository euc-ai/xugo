// family.go — the cone_product family manifest: the registry handle every
// member registers into and the family's recorded CNF cache.

package cone_product

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cone_product.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements write `&` for the embedding of
// the natural numbers into the real line, and its table names the body of a
// context C at an assignment x truncated at the level n; the two parts of an
// assignment of the product of C and D, and the assignment two assignments join
// into; the two factors of a coefficient of the product; the tensors with rear
// taps of the three truncations at the level n and the radius r, and the product
// of C's and D's; and the split of a label of the product's tensor with rear taps.
var family = registry.NewFamily(
	"vector/tensor/cone_value/cone_product", familyCNF).WithCoerceDomain(
	RealDomain).WithAbbrev(Abbrev{
	{Name: "truncated", Text: "λn:num. λx:(num → num). site_truncate(field_ring(K), n, C.body(x))"},
	// The two parts of an assignment x of the product of C and D: x on C's variables, and x read
	// from C.arity on; and the assignment u of C and v of D join into.
	{Name: "left", Text: "λx:(num → num). λi:num. COND(i < C.arity, x(i), 0)"},
	{Name: "right", Text: "λx:(num → num). λi:num. x(C.arity + i)"},
	{Name: "joined", Text: "λu v:(num → num). λi:num. COND(i < C.arity, u(i), v(i - C.arity))"},
	// The two factors of a coefficient of the product of C and D at an assignment x and a choice y
	// of labels: C's at the first part of x and the labels on C's legs, D's at the second part of
	// x and the labels after them.
	{Name: "leftCoeff", Text: "λx:(num → num). λy:(num → num → num). " +
		"    C.body(«left»(x)).coeff(λj:num. COND(j < C.legs, y(j), λk:num. 0))"},
	{Name: "rightCoeff", Text: "λx:(num → num). λy:(num → num → num). " +
		"    D.body(«right»(x)).coeff(λj:num. y(C.legs + j))"},
	// The tensors with rear taps of the product, of C and of D truncated at n, at the radius r, and
	// the product of C's and D's.
	{Name: "backedP", Text: "cone_backed(K, cone_truncate(K, n, cone_product(K, C, D)), r)"},
	{Name: "backedC", Text: "cone_backed(K, cone_truncate(K, n, C), r)"},
	{Name: "backedD", Text: "cone_backed(K, cone_truncate(K, n, D), r)"},
	{Name: "paired", Text: "site_product(field_ring(K), «backedC», «backedD»)"},
	// The split of a label w of the product's tensor with rear taps: its labels on C's legs paired
	// with its letters for C's variables, beside its labels on the legs past C's paired with its
	// letters for the variables past C's, both shifted down to D's numbering. A pair
	// label_pair(u, v) holds u at the even places and v at the odd; a pack label_pack(t) holds the
	// label t(i) of the index i at the places num_pair(i, j).
	{Name: "split", Text: "λw:(num → num). " +
		"    label_pair(label_pair( " +
		"            label_pack(λi:num. COND(i < C.legs, λj:num. w(2 * num_pair(i, j)), λk:num. 0)), " +
		"            label_pack( " +
		"                λi:num. COND(i < C.arity, λj:num. w(2 * num_pair(i, j) + 1), λk:num. 0))), " +
		"        label_pair(label_pack(λi:num. λj:num. w(2 * num_pair(C.legs + i, j))), " +
		"            label_pack(λi:num. λj:num. w(2 * num_pair(C.arity + i, j) + 1))))"},
})
