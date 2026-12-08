// read_latency_test.go — how long a session's read commands take over
// the whole corpus, in a process that has answered nothing before.

package gates

import (
	"context"
	"os"
	"os/exec"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/engine"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/utils/wallclock"
)

// readLatencyBudget bounds the first and repeated calls after the
// engine's start. Each run uses a fresh process, so no earlier test
// has computed the corpus's keys or warmed a request's caches.
const readLatencyBudget = 100 * time.Millisecond

// TestReadLatency_AgentPrimitives checks inspect, probe and retrieve
// after the start of an engine in a fresh process. The corpus's
// statements are prepared outside the request budget, as they are for
// the server; the readings walk may overlap it.
func TestReadLatency_AgentPrimitives(t *testing.T) {
	wallclock.SkipOnSlowMachine(t)
	if os.Getenv("XUGO_TEST_READ_LATENCY_CHILD") == "" {
		cmd := exec.CommandContext(t.Context(), os.Args[0], "-test.run=^TestReadLatency_AgentPrimitives$", "-test.v", "-test.timeout=1m")
		cmd.Env = append(os.Environ(), "XUGO_TEST_READ_LATENCY_CHILD=1")
		out, err := cmd.CombinedOutput()
		t.Logf("%s", out)
		require.NoError(t, err, "read latency in a fresh process")
		return
	}
	e := sessionEngine()
	ctx := context.Background()

	info, err := e.CreateSession(ctx)
	require.NoError(t, err)
	s, err := e.GetSession(info.ID)
	require.NoError(t, err)

	// A goal an agent would plausibly inspect: it holds a constant of
	// its own (`F`) under a tautology's shape, so the structural facts
	// and the retrieve groups that read constants both have something
	// to do.
	ind := core.MakeCompositeType(core.MakeMetaType("ind", 0))
	x := ext.Var("x", ind)
	metaF := core.MakeConstMeta("F", core.MakeFun(ind, core.TypeBool()))
	F := ext.Const(metaF, core.MakeFun(ind, core.TypeBool()))
	goalID := s.AddGoal(prop.MakeProp(ext.ForAll(x)(F.Apply(x).Imply(F.Apply(x)))))

	timeBudget(t, "inspect cold", func() {
		_, err := e.Inspect(ctx, info.ID, &engine.InspectRequest{GoalID: goalID})
		require.NoError(t, err)
	})
	timeBudget(t, "inspect warm", func() {
		_, err := e.Inspect(ctx, info.ID, &engine.InspectRequest{GoalID: goalID})
		require.NoError(t, err)
	})

	timeBudget(t, "probe(auto)", func() {
		_, err := e.Probe(ctx, info.ID, &engine.ProbeRequest{
			GoalID:   goalID,
			Tactic:   engine.TacticReq{Type: "auto"},
			BudgetMs: 200,
		})
		require.NoError(t, err)
	})

	// A structural probe: strip_quant on a ∀-headed goal.
	timeBudget(t, "probe(strip_quant)", func() {
		_, err := e.Probe(ctx, info.ID, &engine.ProbeRequest{
			GoalID:   goalID,
			Tactic:   engine.TacticReq{Type: "strip_quant"},
			BudgetMs: 200,
		})
		require.NoError(t, err)
	})

	timeBudget(t, "retrieve(goal) cold", func() {
		_, err := e.Retrieve(ctx, info.ID, &engine.RetrieveRequest{
			Mode: engine.RetrieveByGoal, GoalID: goalID, BudgetMs: 1000,
		})
		require.NoError(t, err)
	})
	timeBudget(t, "retrieve(goal) warm", func() {
		_, err := e.Retrieve(ctx, info.ID, &engine.RetrieveRequest{
			Mode: engine.RetrieveByGoal, GoalID: goalID, BudgetMs: 1000,
		})
		require.NoError(t, err)
	})

	timeBudget(t, "retrieve(consts)", func() {
		_, err := e.Retrieve(ctx, info.ID, &engine.RetrieveRequest{
			Mode: engine.RetrieveByConsts, Consts: []string{"F"}, MaxPerGroup: 10,
		})
		require.NoError(t, err)
	})

	timeBudget(t, "retrieve(name_pattern)", func() {
		_, err := e.Retrieve(ctx, info.ID, &engine.RetrieveRequest{
			Mode: engine.RetrieveByName, NamePattern: "Assoc", MaxPerGroup: 10,
		})
		require.NoError(t, err)
	})
	timeBudget(t, "retrieve(name_pattern) warm", func() {
		_, err := e.Retrieve(ctx, info.ID, &engine.RetrieveRequest{
			Mode: engine.RetrieveByName, NamePattern: "Assoc", MaxPerGroup: 10,
		})
		require.NoError(t, err)
	})
}

// timeBudget runs fn and fails the test if it takes longer than
// readLatencyBudget.
func timeBudget(t *testing.T, label string, fn func()) {
	t.Helper()
	start := time.Now()
	fn()
	elapsed := time.Since(start)
	if elapsed > readLatencyBudget {
		t.Errorf("%s took %v, exceeds budget %v", label, elapsed, readLatencyBudget)
	} else {
		t.Logf("%s: %v", label, elapsed)
	}
}
