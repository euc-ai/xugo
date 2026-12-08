package abelian_torsion

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed abelian_torsion.cnf.pb
var familyCNF []byte

// family is the family handle.
//
// The table names the terms the statements of the fixed-point growth
// theorems share: the fixed points of σ^(ℓ^k) over the binders G, σ and
// l, the difference map x ↦ x⁻¹·σ(x), written σ − 1, and the power x^n in a
// group.
var family = registry.NewFamily("algebra/group/abelian_torsion", familyCNF).WithAbbrev(Abbrev{
	// The points of G fixed by the ℓ^k-th iterate of σ, applied as «fixedPoints»(k).
	{Name: "fixedPoints", Text: "λk:num. {x:A | x ∈ G.carrier ∧ function_iterate(σ, l ^ k, x) = x}"},
	// The difference map x ↦ x⁻¹·f(x), written f − 1, applied as «difference»(G, f).
	{Name: "difference", Text: "λG:group_ops(A). λf:(A→A). λx:A. G.mul(G.inv(x),f(x))"},
	// The power x^n in G, applied as «power»(G, x, n).
	{Name: "power", Text: "λG:group_ops(A). monoid_pow(G.mul,G.one)"},
})

// ChapterAbbrev is the chapter's table as the chapters that read under
// it name it (registry.Family.WithOuterAbbrev).
var ChapterAbbrev = family.ChapterAbbrev()
