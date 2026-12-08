package lp_quotient

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/lp_space"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed lp_quotient.cnf.pb
var familyCNF []byte

// family is the family handle; an unanchored numeral `&k` is a real one.
// Its texts read lp_space's table: `«absPow»(p, f)` is the function
// x ↦ |f(x)|^p, `«absPowIntegral»(Ω, S, μ, p, f)` its integral in [0, ∞],
// and `«essSupNorm»(Ω, S, μ, f)` the essential supremum of |f| read as a
// real number, ‖f‖∞.
var family = registry.NewFamily("analysis/lp_quotient", familyCNF).
	WithCoerceDomain(RealDomain).
	WithOuterAbbrev(lp_space.ChapterAbbrev)
