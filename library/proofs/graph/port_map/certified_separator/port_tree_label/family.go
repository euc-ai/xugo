package port_tree_label

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed port_tree_label.cnf.pb
var familyCNF []byte

// portDart is a port of the map: a vertex paired with one of its port indices.
type portDart = Prod[Nat, Nat]

// family is the chapter's handle. Its table names the terms the chapter's
// statements share, each written over the binders those statements bind.
var family = registry.NewFamily(
	"graph/port_map/certified_separator/port_tree_label", familyCNF).WithAbbrev(Abbrev{
	// A tree label packs five fields in base B («packed»): the size below B, then the root, the
	// depth and the port, and the subtree total above them. «far»(u, i) is the vertex behind port
	// i of u; a port leads to a child when the vertex behind it has another name, depth one more,
	// and the matching port as its parent port, read from fields δ, π («good») or from a
	// labeling T («child port»).
	{Name: "root", Text: "λx:num. rem(div(x, B), B)"},
	{Name: "depth", Text: "λx:num. rem(div(div(x, B), B), B)"},
	{Name: "port", Text: "λx:num. rem(div(div(div(x, B), B), B), B)"},
	{Name: "total", Text: "λx:num. div(div(div(div(x, B), B), B), B)"},
	{Name: "packed", Text: "c + B * (ρ + B * (δ + B * (π + B * s)))"},
	{Name: "far", Text: "λu i:num. fst(σ((u, i)))"},
	{
		Name: "good",
		Text: "λu i:num. " +
			"    p(«far»(u, i)) ≠ p(u) ∧ δ(«far»(u, i)) = δ(u) + 1 ∧ π(«far»(u, i)) = snd(σ((u, i)))",
	},
	{Name: "child port", Text: "λu i:num. " +
		"    q(«far»(u, i)) ≠ q(u) ∧ " +
		"    «depth»(T(«far»(u, i))) = «depth»(T(u)) + 1 ∧ " +
		"    «port»(T(«far»(u, i))) = snd(σ((u, i)))"},
	{Name: "children", Text: "λu:num. {v:num | v ∈ C ∧ v ≠ r ∧ f(v) = u}"},
})

// ChapterAbbrev is the chapter's table for the chapters that read under it.
var ChapterAbbrev = family.ChapterAbbrev()
