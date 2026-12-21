package cut_rank

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/tensor_spectrum/tensor_restriction"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed cut_rank.cnf.pb
var familyCNF []byte

// family is the family handle. Its statements spell the words of
// tensor_restriction, and it reads that chapter's table; its own table names
// the splices, the constant words and the minors across a cut, and the parts
// of a word on its two sides.
var family = registry.NewFamily(
	"vector/tensor/tensor_spectrum/cut_rank", familyCNF).WithOuterAbbrev(
	tensor_restriction.ChapterAbbrev).WithAbbrev(Abbrev{
	// The word reading x on the sites of S and y off them, and the minor of T across the cut S at the
	// words x and y.
	{Name: "splice", Text: "λS:set(B). λx y:(B → num → num). λt:B. COND(t ∈ S, x(t), y(t))"},
	{Name: "cutMinor", Text: "λT:site_tensor(A, B). λS:set(B). λx y:(B → num → num). " +
		"    T.coeff(x) * T.coeff(y) - T.coeff(«splice»(S, x, y)) * T.coeff(«splice»(S, y, x))"},
	// The word reading the label u on the sites of S and the default label off them.
	{Name: "constant", Text: "λS:set(B). λu:(num → num). λt:B. COND(t ∈ S, u, λk:num. 0)"},
	// The parts of a word x on the two sides S and J ∖ S of a cut of the sites J: x on that side, the
	// default label elsewhere.
	{Name: "left cut", Text: "λx:(B → num → num). normalize_on(S, λk:num. 0, x)"},
	{Name: "right cut", Text: "λx:(B → num → num). normalize_on(J ∖ S, λk:num. 0, x)"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev); it carries the table of
// tensor_restriction it reads.
var ChapterAbbrev = family.ChapterAbbrev()
