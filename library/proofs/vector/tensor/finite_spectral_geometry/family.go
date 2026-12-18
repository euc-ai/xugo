package finite_spectral_geometry

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/tensor/placed_networks"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed finite_spectral_geometry.cnf.pb
var familyCNF []byte

// family reads placed_networks' table, whose «wired» adjoins a wire to a
// tensor on indices, and declares the relabelling of a tensor along a map u
// injective on Y.
var family = registry.NewFamily(
	"vector/tensor/finite_spectral_geometry", familyCNF).WithCoerceDomain(
	RealDomain).WithOuterAbbrev(placed_networks.ChapterAbbrev).WithAbbrev(Abbrev{
	// The word on the sites C that a word z on the sites B pulls back to:
	// z read at u(c) on Y, the zero label off Y.
	{Name: "source word", Text: "λz:(B → num → num). λc:C. COND(c ∈ Y, z(u(c)), λk:num. 0)"},
	// The word on the sites B that a word y on the sites C pushes forward
	// to: y read at the inverse of u on the image of Y, the zero label off it.
	{Name: "selected word", Text: "λy:(C → num → num). λb:B. " +
		"    COND(b ∈ image(u, Y), y(inverse_on(Y, u, b)), λk:num. 0)"},
	// The tensor T on the sites C relabelled to the sites B: the image of a
	// site of Y carries that site's labels and every other site the unit
	// label, and a word that is zero off the image of Y has the coefficient
	// of the word it pulls back to.
	{Name: "relabel tensor", Text: "λT:site_tensor(A, C). " +
		"    site_tensor_of(λb:B. COND(b ∈ image(u, Y), T.labels(inverse_on(Y, u, b)), {λk:num. 0}), " +
		"        λz:(B → num → num). " +
		"            COND(∀b:B. b ∉ image(u, Y) ⇒ z(b) = (λk:num. 0), T.coeff(«source word»(z)), R.zero))"},
})
