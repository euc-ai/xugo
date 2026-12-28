package proof

import (
	"context"
	"fmt"
	"slices"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
)

// ByStructure selects, for each judgment the goal states of a
// constructed term, the laws the library declares structural.
func ByStructure(premises ...any) Action {
	return _ByAction{premises: premises, inference: "ByStructure", site: authorCallSite()}
}

// InferredLaw is a named premise with optional positional witnesses.
// Both front ends resolve the name through their ordinary citation path.
type InferredLaw struct {
	Name      string
	Witnesses []core.Term
}

// InferByLaws reads only the conclusion and the explicitly listed premises.
// A plan has no proving authority. By discharges all the laws' guards.
func InferByLaws(mode string, goal core.Term, inputs []core.Term, load ext.LoadConstMeta) ([]InferredLaw, error) {
	// A session may keep several facts under a single conjunction handle.
	// Inspect both branches without changing what By actually installs.
	var facts []core.Term
	for _, h := range inputs {
		facts = append(facts, ext.DecomposesAND(h)...)
	}
	switch mode {
	case "ByIndex":
		return indexLaws(goal, facts)
	case "ByModuleSum":
		return foldLaws(goal, facts, load)
	case "ByStructure":
		return structureLaws(mode, goal, facts)
	default:
		return nil, fmt.Errorf("by: unknown inference %q", mode)
	}
}

// ByInferenceInput shows the selection pass the instance requested by
// At or by_hyps. Only positional witnesses of the stated type are read.
// An implication exposes a possible rule instance, never a proof of its
// consequent. The unmodified premise and all guards still go to By.
func ByInferenceInput(mode string, stated core.Term, witnesses []core.Term) core.Term {
	if !IsByInference(mode) || len(witnesses) == 0 {
		return stated
	}
	t := stated
	for {
		if _, c, ok := ext.MatchesIMPLY(t); ok {
			t = c
			continue
		}
		if len(witnesses) == 0 {
			return ext.BetaCollapse(context.Background(), t)
		}
		q := ext.MatchesFORALL(t)
		w := witnesses[0]
		if q.IsZero() || w == nil || !q.Var().Type().Equals(w.Type()) {
			return stated
		}
		t = q.Body().Substitute(core.MakeTermSubst(q.Var(), w))
		witnesses = witnesses[1:]
	}
}

// IsByInference identifies the macros whose inferred premises are
// recorded but reconstructed, rather than printed, by the emitter.
func IsByInference(mode string) bool {
	switch mode {
	case "ByModuleSum", "ByStructure", "ByIndex", GroupedLaws:
		return true
	}
	return false
}

// ByInferenceAllowsEmpty reports whether the goal alone can supply all
// witnesses, as for the empty fold or a normalized function read under
// the goal's own guard.
func ByInferenceAllowsEmpty(mode string) bool {
	return mode == "ByModuleSum" || mode == "ByIndex"
}

func sameByTerms(a, b []core.Term) bool {
	return slices.EqualFunc(a, b, core.Term.AlphaEquals)
}

// Keep the first occurrence of each instance in derivation order.
type byLawPlan []InferredLaw

func (p *byLawPlan) add(name string, ws ...core.Term) {
	for _, law := range *p {
		if law.Name == name && sameByTerms(law.Witnesses, ws) {
			return
		}
	}
	*p = append(*p, InferredLaw{Name: name, Witnesses: ws})
}

func lawArgs(t core.Term, name string, n int) []core.Term {
	h, args := ext.MatchesApply(t)
	if c, ok := h.AsConst(); ok && string(c.Name()) == name && len(args) == n {
		return args
	}
	return nil
}
