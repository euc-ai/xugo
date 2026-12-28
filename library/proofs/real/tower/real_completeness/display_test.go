package real_completeness_test

import (
	"slices"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/library/proofs/real/tower/real_completeness"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/library/serve"
	"github.com/euc-ai/xugo/library/serve/testenv"
	"github.com/euc-ai/xugo/prover/proof"
)

// TestDisplayAbbrevsFoldChapterStatements pins the display folds of
// display.go against the statements NaddComplete's lemmas actually
// carry: it builds the member's sections, every corpus entry it reads
// given as a trusted theorem, and reads each section's goal as a session
// or a panic would display it. A lemma text edited so that a fold no
// longer matches fails here.
func TestDisplayAbbrevsFoldChapterStatements(t *testing.T) {
	// The lemmas close their ℕ leaves by Arith, which reads the corpus's
	// ℕ bundle.
	serve.InstallNatBundle()
	member := real_completeness.NaddComplete.Entry()
	env := testenv.MakeT(t)
	env.LibraryResolver = func(name string) (core.Thm, bool) {
		d, ok := registry.ByName(name)
		if !ok {
			d, ok = registry.ByServesAs(name)
		}
		if !ok || d == member {
			return nil, false
		}
		stmt := d.Statement().Prop
		hyps := make([]core.Term, stmt.NumHyps())
		for i := range hyps {
			hyps[i] = stmt.Hyp(i)
		}
		return core.TestThm(stmt.Conclusion(), hyps...), true
	}
	// The recorded refutes replay from the family's store; a lemma text
	// edited since its recording refutes live, so the build still reaches
	// the display check below.
	env.InstallCNFStore(member.Family().CNFStore())
	env.RequireCNFCacheHit = false
	env.Scope = proof.NewProofScope(core.PropKey(member.Key))
	_, graph := member.Build.Fn(env)
	var displays []string
	for root := range graph.SectionIter() {
		displays = append(displays, ext.FormatTerm(root.Goal.Conclusion(), false))
	}

	// Each lemma is found by the folds its whole statement displays: one
	// that no longer folds is found by none.
	lemmas := []struct {
		name  string
		folds []string
	}{
		{"one past the maximum is unattainable", []string{
			"⟦isNumericalMax(P, r_fn)⟧", "⟦isTightBound(P, r_fn)⟧"}},
		{"the upper bound", []string{
			"⟦isTightBound(P, r_fn)⟧", "⟦isSlopeEstimate(r_fn)⟧", "⟦destComputes(r_fn)⟧",
			"⟦isUpperBound(P, mk_nadd(r_fn))⟧"}},
		{"the least upper bound", []string{
			"⟦isNumericalMax(P, r_fn)⟧", "⟦isSlopeEstimate(r_fn)⟧", "⟦destComputes(r_fn)⟧",
			"⟦isUpperBound(P, M₂)⟧"}},
	}
	for _, lemma := range lemmas {
		if !slices.ContainsFunc(displays, func(display string) bool {
			for _, fold := range lemma.folds {
				if !strings.Contains(display, fold) {
					return false
				}
			}
			return true
		}) {
			t.Errorf("no section of NaddComplete displays %s with the folds %v; the sections display:\n%s",
				lemma.name, lemma.folds, strings.Join(displays, "\n"))
		}
	}
}
