package linfinity_space

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/lp_space"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed linfinity_space.cnf.pb
var familyCNF []byte

// family is the family handle; an unanchored numeral `&k` is a real one.
// Its texts read lp_space's table: `«essSupNorm»(Ω, S, μ, f)` is the
// essential supremum of |f| read as a real number, ‖f‖∞.
var family = registry.NewFamily("analysis/linfinity_space", familyCNF).
	WithCoerceDomain(RealDomain).
	WithOuterAbbrev(lp_space.ChapterAbbrev)
