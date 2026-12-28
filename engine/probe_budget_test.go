package engine

import (
	"context"
	"sync/atomic"
	"testing"
	"time"

	"github.com/euc-ai/xugo/utils"
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

// _EndedRun is what a budget's ended is told of a run it left.
type _EndedRun struct {
	what     string
	deadline time.Time
	end      time.Time
	stack    string
	fault    *utils.Fault
}

// leavingBudget is a budget of d whose runs left at their deadlines are
// counted in left and reported on ended.
func leavingBudget(ctx context.Context, d time.Duration) (b _ProbeBudget, left *atomic.Int32, ended chan _EndedRun) {
	left = new(atomic.Int32)
	ended = make(chan _EndedRun, 1)
	b = _ProbeBudget{ctx: ctx, budget: d, left: left,
		ended: func(what string, deadline, end time.Time, stack string, fault *utils.Fault) {
			ended <- _EndedRun{what, deadline, end, stack, fault}
		}}
	return b, left, ended
}

// TestProbeBudget_AnswersAtTheDeadlineAndLeavesTheRun: a probe whose run
// reads no clock is answered at its deadline, unverified, and the run is
// left: counted while it goes on, and reported with its end once it has
// ended, by an answer nobody reads, by a cut, or by a fault. A run that
// held the pass until it ended fails on the first timer.
func TestProbeBudget_AnswersAtTheDeadlineAndLeavesTheRun(t *testing.T) {
	const budget = 50 * time.Millisecond
	// The slack is for a loaded machine; the run is held far longer.
	const slack = 5 * time.Second
	for _, row := range []struct {
		name string
		// end is how the run ends once it is released.
		end   func()
		check func(t *testing.T, run _EndedRun)
	}{
		{"the run answers late", func() {}, func(t *testing.T, run _EndedRun) {
			assert.Empty(t, run.stack)
			assert.Nil(t, run.fault)
		}},
		{"the run is cut at its next poll", func() { panic(utils.Cut{Where: "at a poll", Cause: context.DeadlineExceeded}) },
			func(t *testing.T, run _EndedRun) {
				assert.Contains(t, run.stack, "runProbe", "the stack is the cut's")
				assert.Nil(t, run.fault)
			}},
		{"the run breaks", func() { panic("broken invariant") }, func(t *testing.T, run _EndedRun) {
			require.NotNil(t, run.fault)
			assert.Equal(t, "broken invariant", run.fault.Value)
			assert.Contains(t, run.fault.Stack, "runProbe", "the fault carries the run's stack")
		}},
	} {
		t.Run(row.name, func(t *testing.T) {
			b, left, ended := leavingBudget(t.Context(), budget)
			release := make(chan struct{})
			started := time.Now()
			applies, cut := b.under("the slow probe", func(context.Context) bool {
				<-release
				row.end()
				return true
			})
			elapsed := time.Since(started)
			assert.False(t, applies)
			assert.Contains(t, cut, "cut off at inspect's 50 ms probe budget")
			assert.Contains(t, cut, "with its run in flight")
			assert.Contains(t, cut, "neither verified nor ruled out")
			assert.GreaterOrEqual(t, elapsed, budget, "the probe had its budget")
			assert.Less(t, elapsed, budget+slack, "the answer did not wait for the run")
			assert.EqualValues(t, 1, left.Load(), "the run is counted while it goes on")

			held := 200 * time.Millisecond
			time.Sleep(held)
			close(release)
			select {
			case run := <-ended:
				assert.Equal(t, "the slow probe", run.what)
				assert.GreaterOrEqual(t, run.end.Sub(run.deadline), held, "the end is the run's own")
				row.check(t, run)
			case <-time.After(slack):
				t.Fatal("the run's end was not reported")
			}
			assert.Eventually(t, func() bool { return left.Load() == 0 }, slack, time.Millisecond, "the run is no longer counted")
		})
	}
}

// TestProbeBudget_ARunThatEndsInTimeIsRead: a run that ends inside its
// budget is read as it ended and nothing is left: its answer, its cut as
// the reason the fact is unverified, its panic raised again on the pass
// as the fault it is, with the run's own stack.
func TestProbeBudget_ARunThatEndsInTimeIsRead(t *testing.T) {
	b, left, ended := leavingBudget(t.Context(), time.Minute)

	applies, cut := b.under("the quick probe", func(context.Context) bool { return true })
	assert.True(t, applies)
	assert.Empty(t, cut)

	applies, cut = b.under("the quick probe", func(context.Context) bool {
		panic(utils.Cut{Where: "inside its work", Cause: context.Canceled})
	})
	assert.False(t, applies)
	assert.Contains(t, cut, "inside its work")

	func() {
		defer func() {
			fault, ok := utils.AsFault(recover())
			require.True(t, ok, "a panic that is no cut is raised again as a fault")
			assert.Equal(t, "broken invariant", fault.Value)
			assert.Contains(t, fault.Stack, "runProbe", "with the stack of the run")
		}()
		b.under("the breaking probe", func(context.Context) bool { panic("broken invariant") })
	}()

	assert.EqualValues(t, 0, left.Load())
	select {
	case run := <-ended:
		t.Fatalf("a run that ended in time was reported as left: %+v", run)
	default:
	}
}

// TestProbeBudget_NoProbeIsStartedOverRunsLeft: with probeRunsLeftMax
// runs left and still running a probe is not started, and its fact is
// unverified for that reason: a run left holds a processor until its
// next poll.
func TestProbeBudget_NoProbeIsStartedOverRunsLeft(t *testing.T) {
	b, left, _ := leavingBudget(t.Context(), time.Minute)
	left.Store(probeRunsLeftMax)
	ran := false
	applies, cut := b.under("the probe", func(context.Context) bool { ran = true; return true })
	assert.False(t, ran, "the probe was started")
	assert.False(t, applies)
	assert.Contains(t, cut, "the probe was not run")
	assert.Contains(t, cut, "neither verified nor ruled out")

	left.Store(probeRunsLeftMax - 1)
	applies, cut = b.under("the probe", func(context.Context) bool { ran = true; return true })
	assert.True(t, ran)
	assert.True(t, applies)
	assert.Empty(t, cut)
}

// TestProbeBudget_NoBudgetRunsToTheEnd: a probe with no deadline of its
// own runs on the pass's goroutine to its end, as collectStructuralMoves
// runs it.
func TestProbeBudget_NoBudgetRunsToTheEnd(t *testing.T) {
	held := 100 * time.Millisecond
	started := time.Now()
	applies, cut := unbudgeted.under("the probe", func(context.Context) bool {
		time.Sleep(held)
		return true
	})
	assert.True(t, applies)
	assert.Empty(t, cut)
	assert.GreaterOrEqual(t, time.Since(started), held)
}
