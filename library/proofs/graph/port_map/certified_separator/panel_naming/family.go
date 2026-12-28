package panel_naming

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/panel_certificate"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed panel_naming.cnf.pb
var familyCNF []byte

// portDart is a port of the map: a vertex paired with one of its port indices.
type portDart = Prod[Nat, Nat]

// family is the chapter's handle. It reads the panel check and the fields of a tree label under
// panel_certificate's table, and names the labels behind the four ports of a vertex, the start of
// a port and a labeling that passes the naming test, each written over the binders the chapter's
// statements bind.
var family = registry.NewFamily(
	"graph/port_map/certified_separator/panel_naming", familyCNF).WithOuterAbbrev(
	panel_certificate.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "port labels", Text: "λz:num → num. λv i:num. COND(i < 4, z(fst(σ((v, i)))), 0)"},
	// The naming test (port_name_test) reads, at a vertex labelled x with reverse ports P and labels
	// Z behind its ports, the names behind a port leading one level down (port_child) starting one
	// past the sizes behind the earlier such ports («start»). A labeling y is «named» when every
	// vertex of V passes the test with the ports read as plain functions.
	{Name: "start", Text: "λx:num. λP Z:(num → num). λi:num. " +
		"    1 + nat_sum({j:num | j < i}, λj:num. COND(port_child(B, x, P, Z, j), «total»(Z(j)), 0))"},
	{Name: "named", Text: "λy:(num → num). ∀v:num. " +
		"    v ∈ V ⇒ " +
		"    port_name_test(M, " +
		"        n, " +
		"        B, " +
		"        ρ(v), " +
		"        y(v), " +
		"        λi:num. snd(σ((v, i))), " +
		"        λi:num. ρ(«far»(v, i)), " +
		"        λi:num. y(«far»(v, i)))"},
})
