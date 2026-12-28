package knit_catalog

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed knit_catalog.cnf.pb
var familyCNF []byte

// family is the family handle. It reads the disk compression's chapter table (disk_knit) and names
// the records of a catalog Γ: the new record r, a tag fst(r) = (x, j) with a vertex snd(r) of the
// window of alternative j of x, has the terminal label, the bit and, at port p, the socket that the
// alternative gives that vertex.
var family = registry.NewFamily(
	"graph/port_map/disk_compression/knit_catalog", familyCNF).WithCoerceDomain(
	RealDomain).WithOuterAbbrev(
	disk_knit.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "new terminal", Text: "λr:prod(prod(C, num), num). " +
		"    Γ(fst(fst(r))).terminal(snd(fst(r)), snd(r))"},
	{Name: "new bit", Text: "λr:prod(prod(C, num), num). Γ(fst(fst(r))).bit(snd(fst(r)), snd(r))"},
	{Name: "new socket", Text: "λr:prod(prod(C, num), num). λp:num. " +
		"    Γ(fst(fst(r))).socket(snd(fst(r)), snd(r), p)"},
})
