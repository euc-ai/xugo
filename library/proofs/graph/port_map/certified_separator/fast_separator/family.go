package fast_separator

import (
	_ "embed"

	"github.com/euc-ai/xugo/library/proofs/graph/port_map/certified_separator/quantile_separator"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed fast_separator.cnf.pb
var familyCNF []byte

// family is the chapter's handle. It reads the entries and records of a label of quantile
// rounds under quantile_separator's table.
var family = registry.NewFamily(
	"graph/port_map/certified_separator/fast_separator", familyCNF).WithOuterAbbrev(
	quantile_separator.ChapterAbbrev)
