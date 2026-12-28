package slab_weights

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed slab_weights.cnf.pb
var familyCNF []byte

// The chapter reads the disk compression's table (disk_knit.ChapterAbbrev): the schedule, the kit's
// configurations and the copies of windows. Its own table names the new records of a catalog Γ: the
// new record r, a tag fst(r) = (x, j) with a vertex snd(r) of the window of alternative j of x, has
// the terminal label, the bit, the heat, the table and, at port p, the socket that the alternative
// gives that vertex.
var family = registry.NewFamily(
	"graph/port_map/disk_compression/slab_weights", familyCNF).WithCoerceDomain(
	RealDomain).WithOuterAbbrev(disk_knit.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "new terminal", Text: "λr:prod(prod(C, num), num). " +
		"    Γ(fst(fst(r))).terminal(snd(fst(r)), snd(r))"},
	{Name: "new bit", Text: "λr:prod(prod(C, num), num). Γ(fst(fst(r))).bit(snd(fst(r)), snd(r))"},
	{Name: "new heat", Text: "λr:prod(prod(C, num), num). Γ(fst(fst(r))).heat(snd(fst(r)), snd(r))"},
	{Name: "new table", Text: "λr:prod(prod(C, num), num). Γ(fst(fst(r))).table(snd(fst(r)), snd(r))"},
	{Name: "new socket", Text: "λr:prod(prod(C, num), num). λp:num. " +
		"    Γ(fst(fst(r))).socket(snd(fst(r)), snd(r), p)"},
})
