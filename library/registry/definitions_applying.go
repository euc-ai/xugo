package registry

import (
	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
)

// DefinitionsApplying lists, in registration order, the definitions
// whose value applies the constant head: an entry that defines one
// constant by its statement `∀x̄. c(x̄) = head(…)`, the left side c at
// variables, each once. A constant defined so is a name for what head
// builds there — a chapter's power is `monoid_pow` at its multiplication
// — and a reader of head reads it under that name (omega's structure
// ring, which library/serve hands the powers).
func DefinitionsApplying(head string) []*ProofEntry {
	var out []*ProofEntry
	for _, e := range all {
		if len(e.defines) != 1 || e.ServedAsAxiom() {
			continue
		}
		defined, args, rhs, ok := equationSides(e)
		if !ok || defined != e.defines[0] || !distinctVariables(args) {
			continue
		}
		value, _ := ext.MatchesApply(rhs)
		if c, isConst := value.AsConst(); isConst && string(c.Name()) == head {
			out = append(out, e)
		}
	}
	return out
}

// distinctVariables reports whether every term is a variable and no two
// are one.
func distinctVariables(terms []core.Term) bool {
	for i, t := range terms {
		v, ok := t.AsVar()
		if !ok {
			return false
		}
		for _, earlier := range terms[:i] {
			if w, _ := earlier.AsVar(); w.EqualsVar(v) {
				return false
			}
		}
	}
	return true
}
