package tensor_restriction

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed tensor_restriction.cnf.pb
var familyCNF []byte

// family is the family handle. Its table names the terms its statements
// share, and the chapters of vector/tensor/tensor_spectrum that read under
// it spell them too.
var family = registry.NewFamily(
	"vector/tensor/tensor_spectrum/tensor_restriction", familyCNF).WithAbbrev(Abbrev{
	// The words on the sites J with labels L: a label of L(s) at every site s of J, the empty label off J.
	{Name: "Words", Text: "λJ:set(B). λL:(B → set(num → num)). " +
		"    indexed_functions(J, λs:B. λk:num. 0, L)"},
	// The two halves of a label pair, read at its even and at its odd places: of a label of a direct
	// sum, its tag and its payload; of a label of a product, the labels of the two factors.
	{Name: "tag", Text: "λw:(num → num). λk:num. w(2 * k)"},
	{Name: "payload", Text: "λw:(num → num). λk:num. w(2 * k + 1)"},
	// The tags and the payloads of a word, site by site, and a word of a direct sum carrying the tag i
	// at every site of J.
	{Name: "tags", Text: "λx:(B → num → num). λt:B. «tag»(x(t))"},
	{Name: "payloads", Text: "λx:(B → num → num). λt:B. «payload»(x(t))"},
	{Name: "uniformTag", Text: "λJ:set(B). λx:(B → num → num). λi:num. ∀t:B. " +
		"    t ∈ J ⇒ «tag»(x(t)) = number_label(i)"},
	// The word x with its label at the site s replaced by w.
	{Name: "updated", Text: "λx:(B → num → num). λs:B. λw:(num → num). λt:B. COND(t = s, w, x(t))"},
	// The tensors on J, and two of them each a restriction of the other.
	{Name: "tensorDomain", Text: "λR:ring_ops(A). λJ:set(B). " +
		"    {X:site_tensor(A, B) | site_tensor_on(R, J, X)}"},
	{Name: "mutualRestriction", Text: "λR:ring_ops(A). λJ:set(B). λX Y:site_tensor(A, B). " +
		"    site_restriction(R, J, X, Y) ∧ site_restriction(R, J, Y, X)"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
