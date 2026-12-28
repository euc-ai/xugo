package knit_reset

import (
	_ "embed"

	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/graph/port_map/disk_compression/disk_knit"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed knit_reset.cnf.pb
var familyCNF []byte

// family is the family handle. It reads the table of the disk compression's chapters (disk_knit), whose
// «label» and «overhead» bound the vocabulary of a reset deck, and adds its own. «tiles» reads letters of the
// statement that spells it: the set Ω of profiles, the bounds A and B of the panel and separator
// labels, the panel check t, the separator check s, the reading θ of a profile's terminal and the
// reading ν of a panel label's name.
var family = registry.NewFamily(
	"graph/port_map/disk_compression/knit_reset", familyCNF).WithOuterAbbrev(
	disk_knit.ChapterAbbrev).WithAbbrev(Abbrev{
	// The tiles. A tile x is a radius-one environment over labels: its own label x.own and, at each
	// port i, the label x.report(i) it reports and the port x.back(i) behind it. A label is a
	// profile of Ω with a panel label below A and a separator label below B. At each of its four
	// ports the tile reports such a label and a port, and off the ports its own label at port 0. Its
	// own terminal and panel label, with the ports, terminals and panel labels it reports, pass t,
	// and its own name and separator label, with the ports, names and separator labels it reports,
	// pass s.
	{Name: "tiles", Text: "{x:port_environment(tile_label(C)) | " +
		"    x.own.profile ∈ Ω ∧ " +
		"    x.own.panel < A ∧ " +
		"    x.own.separator < B ∧ " +
		"    (∀i:num. " +
		"        i < 4 ⇒ " +
		"        x.report(i).profile ∈ Ω ∧ " +
		"        x.report(i).panel < A ∧ " +
		"        x.report(i).separator < B ∧ " +
		"        x.back(i) < 4) ∧ " +
		"    (∀i:num. ¬(i < 4) ⇒ x.report(i) = x.own ∧ x.back(i) = 0) ∧ " +
		"    port_passes(t, " +
		"        θ(x.own.profile), " +
		"        x.own.panel, " +
		"        x.back, " +
		"        λi:num. θ(x.report(i).profile), " +
		"        λi:num. x.report(i).panel) ∧ " +
		"    port_passes(s, " +
		"        ν(x.own.panel), " +
		"        x.own.separator, " +
		"        x.back, " +
		"        λi:num. ν(x.report(i).panel), " +
		"        λi:num. x.report(i).separator)}"},
})
