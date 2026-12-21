// predicate_binder_lint_test.go — the predicate-binder spelling gate.
//
// A predicate that declares its subject may stand as the type of the
// variable it is said of, `∀u:vec⟨n⟩(real).`, and the binder then
// states the predicate as the first premise of its run
// (ext/dsl/predicate_binder.go). The term is the one the premise
// spelled out builds, so the parser reads either text and a replay
// cannot tell them apart; the chapter spelling writes the binder, which
// is what every door serves. This gate holds the chapters' own texts to
// it: a statement or a claim whose run of binders is followed first by
// the predicate of one of them, in the binders' order and written short,
// says so in the binder.
//
// A premise the binder cannot carry is none of the gate's: one that
// follows another hypothesis, one that spells the predicate's implicit
// prefix (`vec⟨m⟩(zero, u)`, a statement that needs no structure), one
// above a consequent that is itself an implication, the one conjunct
// under ∃ or in a set-builder.
package gates

import (
	"fmt"
	"sort"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/library/registry"
)

func TestLintPredicateBinders(t *testing.T) {
	table := registry.GetConstMetaManager()
	var predicates []string
	table.RangeConstSyntax(func(name string, s *dsl.ConstSyntax) bool {
		if s.Subject != nil {
			predicates = append(predicates, name)
		}
		return true
	})
	if len(predicates) == 0 {
		t.Fatal("no constant declares a predicate's subject — the registry enumeration broke, the gate is vacuous")
	}
	mentions := func(text string) bool {
		for _, name := range predicates {
			if strings.Contains(text, name+"⟨") || strings.Contains(text, name+"(") {
				return true
			}
		}
		return false
	}
	var findings []string
	read := 0
	walkDSLLiterals(t, mentions, func(l dslLiteral) {
		read++
		spelled, binders := dsl.PredicateBinderSpelling(l.text, table)
		if binders == 0 {
			return
		}
		findings = append(findings, fmt.Sprintf("%s:%d: %d premise(s) say what a binder of the run before them is; write the predicate as the binder's type:\n    %s",
			l.file, l.line, binders, spelled))
	})
	if wholeCorpus(t) && read == 0 {
		t.Fatal("no text naming a predicate that declares its subject was read — the reader broke, the gate is vacuous")
	}
	t.Logf("texts read: %d, over the predicates %v", read, predicates)
	sort.Strings(findings)
	for _, f := range findings {
		t.Error(f)
	}
}
