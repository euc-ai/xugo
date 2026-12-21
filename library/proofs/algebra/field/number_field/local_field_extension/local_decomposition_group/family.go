package local_decomposition_group

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/completion_product"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed local_decomposition_group.cnf.pb
var familyCNF []byte

// family reads completion_product's table, and local_field_extension's through it, written over
// the same binders F and E, the number fields, P, a prime of F, and W, a prime of E above P, and
// declares the two groups its statements compare.
var family = registry.NewFamily(
	"algebra/field/number_field/local_field_extension/local_decomposition_group", familyCNF).
	WithOuterAbbrev(completion_product.ChapterAbbrev).WithAbbrev(Abbrev{
	// The Galois group of the completion at W over the image of the lift, and the decomposition
	// group of W in the Galois group of E over F.
	{Name: "Glocal", Text: "adic_group(F, E, P, W)"},
	{Name: "Gglobal", Text: "restrict_group(nf_relative_group(F, E), nf_stabilizer(F, E, W))"},
})
