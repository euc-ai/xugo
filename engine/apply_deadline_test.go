package engine

import (
	"context"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/prover/proof"
)

// lowerApplyDefaultDeadline sets the default deadline of an apply for
// the test.
func lowerApplyDefaultDeadline(t *testing.T, d time.Duration) {
	t.Helper()
	kept := applyDefaultDeadline
	applyDefaultDeadline = d
	t.Cleanup(func() { applyDefaultDeadline = kept })
}

// TestApply_NoBudgetRunsUnderTheDefaultDeadline: an apply with no
// budget_ms, and a batch-apply, runs under the default deadline, which
// reaches inside the normalization that keys a refute as a request's
// budget does. On a leaf whose key takes nine seconds,
// with the default lowered to one, an apply of `auto`, an apply of a
// raw `by` over every hypothesis and a batch of `auto` each answer at
// the deadline as a run cut off inside the normalization, the
// diagnostic naming the default deadline, and the engine records no
// overrun. Under no deadline the same runs spent the nine seconds of
// the key before their search began.
func TestApply_NoBudgetRunsUnderTheDefaultDeadline(t *testing.T) {
	if testing.Short() {
		t.Skip("a nine-second normalization, cut at the deadline")
	}
	var overran []*FaultRecord
	overrunObserver = func(record *FaultRecord) { overran = append(overran, record) }
	t.Cleanup(func() { overrunObserver = nil })
	const deadline, slack = time.Second, 4 * time.Second
	lowerApplyDefaultDeadline(t, deadline)

	e := newEngine(testEnv())
	sid, gid := wideRefuteLeaf(t, e, 32, 300)
	hyps := make([]ByHypSpec, 332)
	for i := range hyps {
		hyps[i] = ByHypSpec{HypIndex: &i}
	}
	apply := func(tactic TacticReq) func(t *testing.T) *StepResult {
		return func(t *testing.T) *StepResult {
			res, err := e.ApplyStep(t.Context(), sid, &ApplyStepRequest{GoalID: gid, Tactic: tactic})
			require.NoError(t, err)
			return res
		}
	}
	batch := func(tactic TacticReq) func(t *testing.T) *StepResult {
		return func(t *testing.T) *StepResult {
			res, err := e.BatchApply(t.Context(), sid, &BatchApplyRequest{
				GoalID: gid, Tactics: []TacticReq{tactic}, Mode: FirstSuccess})
			require.NoError(t, err)
			require.Len(t, res.Results, 1)
			assert.Equal(t, -1, res.WinnerIndex)
			return &res.Results[0]
		}
	}

	const applyNote = "sent no budget_ms, so the run had the default deadline of 1s"
	const batchNote = "A batch names no budget, so its tactics had the default deadline of 1s between them"
	for _, row := range []struct {
		name string
		run  func(t *testing.T) *StepResult
		note string
	}{
		{"apply of auto", apply(TacticReq{Type: "auto"}), applyNote},
		{"apply of by", apply(TacticReq{Type: "by", ByHyps: hyps, ByShape: &ByShapeReq{Raw: true}}), applyNote},
		{"batch-apply of auto", batch(TacticReq{Type: "auto"}), batchNote},
	} {
		t.Run(row.name, func(t *testing.T) {
			var res *StepResult
			elapsed := answersWithin(t, deadline+slack, func() { res = row.run(t) })
			require.False(t, res.Success)
			require.Nil(t, res.EngineFault)
			require.NotEmpty(t, res.Diagnostics)
			message := res.Diagnostics[len(res.Diagnostics)-1].Message
			assert.Contains(t, message, "was cut off inside the pre-CNF normalization of the sequent")
			assert.Contains(t, message, row.note)
			t.Logf("answered after %v", elapsed)
		})
	}

	assert.Empty(t, overran, "a run ended more than %v past its deadline", overrunRecordAfter)
}

// TestApplyDefaultDeadline_IsInsideACallersWait: the default deadline
// ends a run before its caller stops waiting for the command, so the
// answer that says what ended the run is the one the caller reads. The
// shortest wait a caller is taught is the 45 s a prover's client gives
// a risky apply (`curl --max-time 45` in the prover file); an agent's
// shell sets a command aside at two minutes.
func TestApplyDefaultDeadline_IsInsideACallersWait(t *testing.T) {
	const proverClientWait = 45 * time.Second
	assert.Less(t, applyDefaultDeadline, proverClientWait)
}

// TestBatchApply_ItsTacticsShareTheDefaultDeadline: a batch-apply has
// one default deadline for its tactics, and a tactic whose turn comes
// after it has passed is not run. On the leaf whose key takes nine
// seconds, with the default lowered to one, a batch of three tactics
// answers at the deadline in either mode: the first is cut off inside
// the normalization, its diagnostic naming the batch's deadline, the
// other two say they were not run and in which tactic the deadline
// passed, and the batch has no winner.
func TestBatchApply_ItsTacticsShareTheDefaultDeadline(t *testing.T) {
	if testing.Short() {
		t.Skip("a nine-second normalization, cut at the deadline")
	}
	var overran []*FaultRecord
	overrunObserver = func(record *FaultRecord) { overran = append(overran, record) }
	t.Cleanup(func() { overrunObserver = nil })
	const deadline, slack = time.Second, 4 * time.Second
	lowerApplyDefaultDeadline(t, deadline)

	e := newEngine(testEnv())
	sid, gid := wideRefuteLeaf(t, e, 32, 300)
	hyps := make([]ByHypSpec, 332)
	for i := range hyps {
		hyps[i] = ByHypSpec{HypIndex: &i}
	}
	tactics := []TacticReq{
		{Type: "auto"},
		{Type: "by", ByHyps: hyps, ByShape: &ByShapeReq{Raw: true}},
		{Type: "auto"},
	}
	for _, mode := range []BatchMode{FirstSuccess, CompareAll} {
		t.Run(string(mode), func(t *testing.T) {
			var res *BatchApplyResult
			elapsed := answersWithin(t, deadline+slack, func() {
				var err error
				res, err = e.BatchApply(t.Context(), sid, &BatchApplyRequest{GoalID: gid, Tactics: tactics, Mode: mode})
				require.NoError(t, err)
			})
			require.Len(t, res.Results, len(tactics))
			assert.Equal(t, -1, res.WinnerIndex)
			message := func(i int) string {
				require.False(t, res.Results[i].Success)
				require.Nil(t, res.Results[i].EngineFault)
				require.NotEmpty(t, res.Results[i].Diagnostics)
				return res.Results[i].Diagnostics[len(res.Results[i].Diagnostics)-1].Message
			}
			assert.Contains(t, message(0), "was cut off inside the pre-CNF normalization of the sequent")
			assert.Contains(t, message(0), "A batch names no budget, so its tactics had the default deadline of 1s between them")
			for _, i := range []int{1, 2} {
				assert.Contains(t, message(i), "not run: the default deadline of 1s")
				assert.Contains(t, message(i), "passed in tactic 0 of the batch")
			}
			t.Logf("answered after %v", elapsed)
		})
	}
	assert.Empty(t, overran, "a run ended more than %v past its deadline", overrunRecordAfter)
}

// TestApply_ABudgetReplacesTheDefaultDeadline: an apply that sends
// budget_ms runs under that budget and not under the default deadline.
// With the default lowered to a nanosecond, which no close ends inside,
// a `by` over a chain of three equations is ended with no budget, the
// diagnostic naming the default deadline, and closes its goal under a
// budget of its own.
func TestApply_ABudgetReplacesTheDefaultDeadline(t *testing.T) {
	lowerApplyDefaultDeadline(t, time.Nanosecond)
	ctx := context.Background()
	env := testEnv()
	env.ProofService.CNFStore = proof.NewMemoryCNFStore()
	e := newEngine(env)
	info, err := e.CreateSession(ctx)
	require.NoError(t, err)
	s, err := e.getSession(info.ID)
	require.NoError(t, err)
	parsed := dsl.ParsePropText("f:num→num, g:num→num, h:num→num, k:num→num, a:num, b:num, c:num, d:num, " +
		"f(a) = g(b), g(b) = h(c), h(c) = k(d) ⊢ f(a) = k(d)")
	require.Empty(t, parsed.Errors)
	s.mu.Lock()
	gid := s.AddGoal(parsed.Prop)
	s.mu.Unlock()
	zero, one, two := 0, 1, 2
	by := TacticReq{Type: "by", ByHyps: []ByHypSpec{{HypIndex: &zero}, {HypIndex: &one}, {HypIndex: &two}}}

	res, err := e.ApplyStep(ctx, info.ID, &ApplyStepRequest{GoalID: gid, Tactic: by})
	require.NoError(t, err)
	require.False(t, res.Success, "the default deadline, a nanosecond, ends the apply with no budget")
	require.NotEmpty(t, res.Diagnostics)
	assert.Contains(t, res.Diagnostics[len(res.Diagnostics)-1].Message, "the default deadline of 1ns")

	res, err = e.ApplyStep(ctx, info.ID, &ApplyStepRequest{GoalID: gid, Tactic: by, BudgetMs: 3000})
	require.NoError(t, err)
	require.True(t, res.Success, "diagnostics: %+v", res.Diagnostics)
	assert.Equal(t, "close", res.Effect)
	for _, d := range res.Diagnostics {
		assert.NotContains(t, d.Message, "default deadline")
	}
}

// TestResume_ReplaysUnderNoDeadline: a session replaying its lineage
// re-issues its applies under no deadline, the default one included: a
// replay a deadline ended would be a divergence. The lineage of
// buildLineageSession, whose applies sent no budget_ms, resumes whole
// with the default lowered to a nanosecond.
func TestResume_ReplaysUnderNoDeadline(t *testing.T) {
	store := proof.NewMemoryCNFStore()
	dir := t.TempDir()
	sid, _ := buildLineageSession(t, lineageEngine(store, dir))

	lowerApplyDefaultDeadline(t, time.Nanosecond)
	res, err := lineageEngine(store, dir).ResumeSession(context.Background(), sid)
	require.NoError(t, err)
	if res.Diverged != nil {
		t.Fatalf("resume diverged at event %d (%s): %s", res.Diverged.Seq, res.Diverged.Kind, res.Diverged.Error)
	}
	assert.Equal(t, res.Events, res.Replayed)
}
