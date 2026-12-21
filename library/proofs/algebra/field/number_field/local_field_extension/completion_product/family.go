package completion_product

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_field_extension/local_field_extension"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed completion_product.cnf.pb
var familyCNF []byte

// family reads local_field_extension's table, written over the same binders F and E, the number
// fields, P, a prime of F, and W, a prime of E above P, and declares the terms of the local norm
// and trace its statements share.
var family = registry.NewFamily(
	"algebra/field/number_field/local_field_extension/completion_product", familyCNF).
	WithOuterAbbrev(local_field_extension.ChapterAbbrev).WithAbbrev(Abbrev{
	// The completion at W as a module over itself.
	{Name: "regular", Text: "regular_module(«C»)"},
	// The local norm from the completion at W to the completion at P, and the field norm of the
	// completion at W over the image of the lift, which the lift carries it to.
	{Name: "norm", Text: "adic_norm(F, E, P, W)"},
	{Name: "fieldNorm", Text: "field_norm(«C», «baseField»)"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
