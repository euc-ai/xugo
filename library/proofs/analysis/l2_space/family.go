package l2_space

import (
	_ "embed"
	. "github.com/euc-ai/xugo/library/authoring"
	_ "github.com/euc-ai/xugo/library/proofs/analysis/lp_space"
	"github.com/euc-ai/xugo/library/registry"
)

//go:embed l2_space.cnf.pb
var familyCNF []byte

// family is the family handle; an unanchored numeral `&k` is a real one.
// Its table names the exponent-2 layer of Lᵖ the chapter's statements are
// written over, at their Ω, S and μ:
//
//   - `«Functions»`: the square-integrable functions;
//   - `«FunctionModule»`: their module, restricted from the measurable
//     functions;
//   - `«Seminorm»`: the L² seminorm on them.
var family = registry.NewFamily("analysis/l2_space", familyCNF).
	WithCoerceDomain(RealDomain).
	WithAbbrev(Abbrev{
		{Name: "Functions", Text: "lp_functions(Ω, S, μ, &2)"},
		{Name: "FunctionModule", Text: "lp_function_module(Ω, S, μ, &2)"},
		{Name: "Seminorm", Text: "lp_seminorm(Ω, S, μ, &2)"},
	})
