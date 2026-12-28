package engine

import (
	"fmt"
	"strings"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/ext/dsl"
)

// digitReadingsLeaf adds to a fresh session a leaf of digit readings of x
// and of k neighbours z0…, each a residue or a quotient by a power of B
// whose sign no hypothesis gives, with a law whose guard is an equation
// of residues the readings do not decide, and returns a By over every
// hypothesis, the law at x. The natural-number decision of that guard
// splits on each divisor and, in each case, asks the side conditions of
// every reading: at k = 30, about 180 readings on 61 hypotheses, it runs
// for most of a minute.
func digitReadingsLeaf(t *testing.T, e *Engine, k int) (sid, gid string, by TacticReq) {
	t.Helper()
	residue := func(v string) string { return fmt.Sprintf("nat_mod(%s, B)", v) }
	second := func(v string) string { return fmt.Sprintf("nat_mod(nat_div(%s, B), B)", v) }
	third := func(v string) string { return fmt.Sprintf("nat_mod(nat_div(%s, B * B), B)", v) }
	rest := func(v string) string { return fmt.Sprintf("nat_div(%s, B * B * B)", v) }
	parts := []string{"Q:num→bool", "B:num", "x:num", third("x") + " < 4"}
	sum := []string{"1"}
	for i := range k {
		z := fmt.Sprintf("z%d", i)
		parts = append(parts, z+":num",
			fmt.Sprintf("%s ≤ %s + 1", second("x"), second(z)),
			fmt.Sprintf("%s = %s + %s", rest(z), rest("x"), third(z)))
		sum = append(sum, residue(z))
	}
	law := fmt.Sprintf("∀v:num. %s = %s ⇒ Q(v)", residue("v"), strings.Join(sum, " + "))
	text := strings.Join(append(parts, law), ", ") + " ⊢ Q(x)"

	info, err := e.CreateSession(t.Context())
	require.NoError(t, err)
	s, err := e.getSession(info.ID)
	require.NoError(t, err)
	parsed := dsl.ParsePropText(text)
	require.Empty(t, parsed.Errors, "%s", text)
	s.mu.Lock()
	gid = s.AddGoal(parsed.Prop)
	s.mu.Unlock()
	cited := byHypContaining(t, e, info.ID, gid, "∀")
	by = TacticReq{Type: "by"}
	for i := range parsed.Prop.NumHyps() {
		hyp := ByHypSpec{HypIndex: &i}
		if i == *cited {
			hyp.Terms = []string{"x"}
		}
		by.ByHyps = append(by.ByHyps, hyp)
	}
	return info.ID, gid, by
}

// TestBy_AFailureDoesNotWaitForArithmeticOnAGuard: a By that fails on a
// guard the context does not supply asks the arithmetic closer whether
// it decides the guard, to word a hint, and has two seconds for that
// (proof's guardAdviceBudget), which the decision reads inside its
// division cases. On a leaf of digit readings, where the decision of the
// guard runs for most of a minute, the By answers with its failure well
// inside the apply's deadline: the guard's line says the hint was not
// found in the time, and the engine records no overrun. A By that waited
// for the decision answered after the deadline, as a close cut off.
func TestBy_AFailureDoesNotWaitForArithmeticOnAGuard(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	var overran []*FaultRecord
	overrunObserver = func(record *FaultRecord) { overran = append(overran, record) }
	t.Cleanup(func() { overrunObserver = nil })

	e := byArithEngine(t)
	sid, gid, by := digitReadingsLeaf(t, e, 30)
	const limit = 20 * time.Second
	require.Less(t, limit, applyDefaultDeadline, "fixture: the bound is inside the apply's own deadline")
	var res *StepResult
	var err error
	elapsed := answersWithin(t, limit, func() {
		res, err = e.ApplyStep(t.Context(), sid, &ApplyStepRequest{GoalID: gid, Tactic: by})
	})
	require.NoError(t, err)
	require.False(t, res.Success)
	require.Nil(t, res.EngineFault)
	require.NotEmpty(t, res.Diagnostics)
	message := res.Diagnostics[len(res.Diagnostics)-1].Message
	assert.Contains(t, message, "CnfRefute failed with premises", "the answer is not the By's failure")
	assert.Contains(t, message, "is still guarded: the context does not supply nat_mod(x, B) = ")
	assert.Contains(t, message, "whether arithmetic decides this guard from the leaf is not said: "+
		"the 2s a failing By has for asking that of its guards ended before this one was decided")
	assert.Empty(t, overran, "the apply ended more than %v past its deadline", overrunRecordAfter)
	t.Logf("answered after %v", elapsed)
}
