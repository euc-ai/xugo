package engine

import (
	"context"
	"fmt"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

// selfFeedingRw is a goal on which an rw by its equation does not end
// in any time a test waits. Hypothesis 0 is f(m) = g((λn. f(n))(m)): its
// right side holds its left side once the redex is reduced, so each pass
// of rw rewrites f(m), the pass's cleanup reduces the redex, and f(m)
// stands in the target again. The passes run to the goal's size, which
// hypothesis 1, a thousand applications deep, puts in the thousands,
// and a pass costs more as the target grows: minutes in all. The first
// pass rewrites in milliseconds, and so does every probe of the goal's
// inspect; the conclusion is a conjunction, so split_conj is one of
// them.
func selfFeedingRw() string {
	wide := "m"
	for range 1000 {
		wide = "g(" + wide + ")"
	}
	return "f:A→A, g:A→A, m:A, P:A→bool, Q:A→bool, f(m) = g((λn:A. f(n))(m)), P(" + wide + ") ⊢ Q(f(m)) ∧ Q(m)"
}

// selfFeedingRwSession is a session of e holding selfFeedingRw, with the
// index of the equation among the goal's hypotheses.
func selfFeedingRwSession(t *testing.T, e *Engine) (sid, gid string, eq int) {
	t.Helper()
	info, err := e.CreateSession(t.Context())
	require.NoError(t, err)
	s, err := e.getSession(info.ID)
	require.NoError(t, err)
	parsed := dsl.ParsePropText(selfFeedingRw())
	require.Empty(t, parsed.Errors)
	s.mu.Lock()
	gid = s.AddGoal(parsed.Prop)
	s.mu.Unlock()
	eq = -1
	for i := range parsed.Prop.NumHyps() {
		if _, _, isEq := ext.MatchesEQ(parsed.Prop.Hyp(i)); isEq {
			eq = i
		}
	}
	require.GreaterOrEqual(t, eq, 0, "fixture: the equation is a hypothesis")
	return info.ID, gid, eq
}

// answersWithin runs call and fails the test if it has not returned
// limit after it started (the call then goes on in the background,
// holding its session, which no other test uses).
func answersWithin(t *testing.T, limit time.Duration, call func()) time.Duration {
	t.Helper()
	done := make(chan struct{})
	start := time.Now()
	go func() {
		defer close(done)
		call()
	}()
	select {
	case <-done:
		return time.Since(start)
	case <-time.After(limit):
		t.Fatalf("no answer %v after the call started", limit)
		return 0
	}
}

// TestInspect_AProbeThatDoesNotEndIsCutOffAndMarkedUnverified: inspect
// runs each of its clocked probes under the probe budget, so a goal one
// of whose probes does not end is answered at the budget, the session
// released. The cut probe's fact is in the answer, marked unverified
// with the budget it was cut at; every other fact stands. The probe
// here is arith's, on a conclusion whose decision takes minutes
// (slowArithFiring).
func TestInspect_AProbeThatDoesNotEndIsCutOffAndMarkedUnverified(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	e := byArithEngine(t)
	sid, gid := byDeadlineGoal(t, e, slowArithFiring())
	// One leaf of the decision is tenths of a second at the deadline, and
	// the ring_nf probe after it is cut at the same budget; the slack is
	// for those and a loaded machine. An inspect with no budget fails on
	// it.
	const slack = 15 * time.Second

	arithFact := func(res *InspectResult) StructuralFact {
		t.Helper()
		for _, fact := range res.StructuralFacts {
			if fact.Kind == "arith" {
				return fact
			}
		}
		t.Fatalf("the arith fact is left out: %+v", res.StructuralFacts)
		return StructuralFact{}
	}

	t.Run("at the request's budget_ms", func(t *testing.T) {
		const budget = 300 * time.Millisecond
		var res *InspectResult
		var err error
		elapsed := answersWithin(t, budget+slack, func() {
			res, err = e.Inspect(t.Context(), sid, &InspectRequest{GoalID: gid, BudgetMs: int(budget.Milliseconds())})
		})
		require.NoError(t, err)
		fact := arithFact(res)
		assert.Contains(t, fact.Unverified, "cut off at inspect's 300 ms probe budget")
		assert.Contains(t, fact.Unverified, "neither verified nor ruled out")
		assert.GreaterOrEqual(t, elapsed, budget, "the probe ran to its budget")
		var verified []string
		for _, f := range res.StructuralFacts {
			if f.Unverified == "" {
				verified = append(verified, f.Kind)
			}
		}
		assert.Contains(t, verified, "split_conj", "the facts whose probes answered stand: %v", verified)
		assert.Len(t, res.Goals, 1, "the goal is served with the facts")
	})

	t.Run("at the default probe budget", func(t *testing.T) {
		var res *InspectResult
		var err error
		answersWithin(t, time.Duration(ProbeDefaultBudgetMs)*time.Millisecond+slack, func() {
			res, err = e.Inspect(t.Context(), sid, &InspectRequest{GoalID: gid})
		})
		require.NoError(t, err)
		assert.Contains(t, arithFact(res).Unverified, fmt.Sprintf("cut off at inspect's %d ms probe budget", ProbeDefaultBudgetMs))
	})

	t.Run("a request that goes away cuts the probe off", func(t *testing.T) {
		ctx, cancel := context.WithCancel(t.Context())
		time.AfterFunc(200*time.Millisecond, cancel)
		var res *InspectResult
		var err error
		answersWithin(t, slack, func() {
			res, err = e.Inspect(ctx, sid, &InspectRequest{GoalID: gid, BudgetMs: 600_000})
		})
		require.NoError(t, err)
		assert.Contains(t, arithFact(res).Unverified, "the request's context is done")
	})

	t.Run("the session takes its next command", func(t *testing.T) {
		first := 0
		res, err := e.Probe(t.Context(), sid, &ProbeRequest{GoalID: gid, Tactic: TacticReq{Type: "clear", HypIndex: &first}})
		require.NoError(t, err)
		assert.NotEqual(t, ProbeUnknown, res.Outcome, "diagnostic: %s", res.Diagnostic)
	})
}

// TestInspect_AnRwFactIsSettledAtTheFirstRewrite: whether an rw applies
// is known once its rule has rewritten one target, so inspect's rw probe
// stops there and the fact is verified. The equation of selfFeedingRw
// rewrites at once and its fixpoint runs for minutes: an inspect whose
// probe ran the fixpoint answered at its probe budget, ten minutes here,
// with the fact unverified.
func TestInspect_AnRwFactIsSettledAtTheFirstRewrite(t *testing.T) {
	e := newEngine(testEnv())
	sid, gid, eq := selfFeedingRwSession(t, e)
	var res *InspectResult
	var err error
	elapsed := answersWithin(t, 15*time.Second, func() {
		res, err = e.Inspect(t.Context(), sid, &InspectRequest{GoalID: gid, BudgetMs: 600_000})
	})
	require.NoError(t, err)
	var rw *StructuralFact
	for i := range res.StructuralFacts {
		if fact := &res.StructuralFacts[i]; fact.Kind == "rw" && fact.Params["hyp_index"] == fmt.Sprint(eq) {
			rw = fact
		}
	}
	require.NotNil(t, rw, "the rw fact of hypothesis %d is listed: %+v", eq, res.StructuralFacts)
	assert.Empty(t, rw.Unverified, "the first rewrite settles it")
	assert.Equal(t, "false", rw.Params["flip"], "the written direction rewrites")
	t.Logf("inspect answered after %v", elapsed)
}

// TestRw_ARunThatDoesNotEndIsCutOffNotFailed: a `probe` and an `apply`
// of an rw that does not end in its budget answer that it was cut off.
// The probe is unknown(timeout), where a tactic that did not apply is
// fail; the apply fails with the cut-off and no repair hint, commits
// nothing, records no fault and leaves the session taking moves.
func TestRw_ARunThatDoesNotEndIsCutOffNotFailed(t *testing.T) {
	store := t.TempDir()
	e := newEngine(testEnv(), WithFaultStore(filepath.Join(store, "faults")))
	sid, gid, eq := selfFeedingRwSession(t, e)
	const budget = 300 * time.Millisecond
	const slack = 15 * time.Second
	rw := TacticReq{Type: "rw", HypIndex: &eq}

	var probed *ProbeResult
	var err error
	answersWithin(t, budget+slack, func() {
		probed, err = e.Probe(t.Context(), sid, &ProbeRequest{GoalID: gid, BudgetMs: int(budget.Milliseconds()), Tactic: rw})
	})
	require.NoError(t, err)
	assert.Equal(t, ProbeUnknown, probed.Outcome, "diagnostic: %s", probed.Diagnostic)
	assert.Equal(t, ProbeReasonTimeout, probed.Reason)
	assert.Contains(t, probed.Diagnostic, "rw was cut off inside rw")
	assert.Nil(t, probed.EngineFault)

	var applied *StepResult
	answersWithin(t, budget+slack, func() {
		applied, err = e.ApplyStep(t.Context(), sid, &ApplyStepRequest{GoalID: gid, BudgetMs: int(budget.Milliseconds()), Tactic: rw})
	})
	require.NoError(t, err)
	require.False(t, applied.Success)
	require.Len(t, applied.Diagnostics, 1)
	assert.Contains(t, applied.Diagnostics[0].Message, "rw was cut off inside rw")
	assert.Contains(t, applied.Diagnostics[0].Message, "no evidence that the tactic does not apply")
	assert.Empty(t, applied.Diagnostics[0].RepairHints, "a cut-off run has nothing to repair")
	assert.Nil(t, applied.EngineFault)

	state, err := e.InspectState(t.Context(), sid)
	require.NoError(t, err)
	require.Len(t, state.Goals, 1)
	assert.Equal(t, gid, state.Goals[0].ID, "the goal is as it was")
	records, err := ListFaults(filepath.Join(store, "faults"))
	require.NoError(t, err)
	assert.Empty(t, records, "a cut-off at its budget is no fault and no overrun")
}

// TestOverrun_ARunThatEndsWellPastItsDeadlineIsRecorded: a run that
// ends later than overrunRecordAfter past its deadline is written to
// the fault store as an overrun, with the request and the goal, and
// `faults` lists it open. The session is not locked. The threshold is
// lowered to nothing here, so the instant a cut takes past its deadline
// stands in for the seconds a unit that reads no clock would take. The
// run is a probe of inspect, which the inspect left at its deadline: the
// record is written when the run has ended, after the inspect answered.
func TestOverrun_ARunThatEndsWellPastItsDeadlineIsRecorded(t *testing.T) {
	kept := overrunRecordAfter
	overrunRecordAfter = 0
	t.Cleanup(func() { overrunRecordAfter = kept })
	var mu sync.Mutex
	var observed []*FaultRecord
	overrunObserver = func(record *FaultRecord) {
		mu.Lock()
		defer mu.Unlock()
		observed = append(observed, record)
	}
	t.Cleanup(func() { overrunObserver = nil })
	seen := func() int {
		mu.Lock()
		defer mu.Unlock()
		return len(observed)
	}

	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	store := filepath.Join(t.TempDir(), "faults")
	e := byArithEngine(t, WithFaultStore(store))
	sid, gid := byDeadlineGoal(t, e, slowArithFiring())
	const budget = 200 * time.Millisecond

	var err error
	answersWithin(t, budget+15*time.Second, func() {
		_, err = e.Inspect(t.Context(), sid, &InspectRequest{GoalID: gid, BudgetMs: int(budget.Milliseconds())})
	})
	require.NoError(t, err)
	// The arith probe is left at its deadline and ends at its next poll;
	// its record is written then.
	var view *FaultsView
	var row *FaultRow
	require.Eventually(t, func() bool {
		view, err = ViewFaults(store, false)
		if err != nil {
			return false
		}
		for i := range view.Faults {
			if strings.Contains(view.Faults[i].Panic, "the arith probe of inspect") {
				row = &view.Faults[i]
			}
		}
		return row != nil
	}, 30*time.Second, 10*time.Millisecond, "the listing names the probe")
	require.Positive(t, seen(), "the record was handed to the observer")
	assert.Equal(t, "inspect", row.Command)
	assert.Equal(t, sid, row.Session)
	assert.Equal(t, gid, row.GoalID)

	record, err := ReadFault(store, row.ID)
	require.NoError(t, err)
	require.NotNil(t, record.Overrun)
	// A cut within a millisecond of the deadline is 0 ms late.
	assert.Equal(t, record.Overrun.LateMs, row.OverrunMs, "the listing says how late the run ended")
	assert.True(t, record.Overrun.CutOff)
	assert.True(t, record.Overrun.LeftRunning, "the inspect did not wait for the run")
	assert.Equal(t, int(budget.Milliseconds()), record.Overrun.BudgetMs)
	assert.Contains(t, record.Stack, "prover/solver/omega.", "the stack is the cut's")
	require.NotNil(t, record.Goal)
	assert.NotEmpty(t, record.Goal.Blob, "the goal is on record for a test to rebuild")

	first := 0
	res, err := e.Probe(t.Context(), sid, &ProbeRequest{GoalID: gid, Tactic: TacticReq{Type: "clear", HypIndex: &first}})
	require.NoError(t, err, "an overrun locks no session")
	assert.NotEqual(t, ProbeUnknown, res.Outcome)
}
