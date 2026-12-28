package kit_deck

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	_ "github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/knit_catalog"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed kit_deck.cnf.pb
var familyCNF []byte

// family is the family handle. It reads the disk compression's chapter table (disk_knit's) and
// adds the term the statements on the descriptors of a cut deck share, written over the records'
// sockets κ and peer, which reads the part of a record off the first half of a socket: «outer»(j)
// is the number of ports of the record j whose socket joins two parts.
var family = registry.NewFamily(
	"graph/port_map/disk_compression/kit_deck", familyCNF).WithCoerceDomain(
	RealDomain).WithOuterAbbrev(disk_knit.ChapterAbbrev).WithAbbrev(Abbrev{
	{Name: "outer", Text: "λj:A. card({p:num | p < 4 ∧ peer(fst(κ(j, p))) ≠ peer(snd(κ(j, p)))})"},
})
