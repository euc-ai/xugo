// apply_close_arith_door_test.go — the apply rung's arithmetic door
// (closeByArith) decides an antecedent or leaves it as it found it: the
// rungs after it run on the same bare leaf. An antecedent whose leaf the
// decider only simplifies is then closed by the head that applies to
// it; before, the door committed the simplification on the leaf and the
// head's commit ran on a node that already held a ministep.
package proof

import (
	"context"
	"testing"

	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/utils"
	"github.com/stretchr/testify/require"
)

// The head `n + 1 ≤ n + 1 ∧ (∀i. i ≤ n + 1 ∧ ¬(i = n + 1) ⇒ P(i)) ⇒ Q`
// applies to the goal Q. Its first antecedent the decider decides; the
// second opens to the leaf `i ≤ n + 1, ¬(i = n + 1), … ⊢ P(i)`, where
// the decider only folds the `n + 1 ≤ n + 1` inside the resident head
// (P(i) is not arithmetic), and which the resident `∀i. P(i)` closes.
func TestApplyClose_ArithDoorThatOnlySimplifiesLeavesTheLeafToTheHeads(t *testing.T) {
	res := dsl.ParsePropTextInScope("(∀i:num. P(i)) ⇒ (n + 1 ≤ n + 1 ∧ (∀i:num. i ≤ n + 1 ∧ ¬(i = n + 1) ⇒ P(i)) ⇒ Q) ⇒ Q", lawScope())
	require.Empty(t, res.Errors, "%v", res.Errors)
	sec := NewScript(makeStepTestEnv()).Section(res.Prop)
	sec.Do(StripImp())
	sec.Do(StripImp())
	var claims []*GoalStackNode
	closed, miss := applyClose(sec, &claims, nil, rungOpts{depth: antecedentApplies, arith: true, ctx: t.Context(), discharge: context.Background()})
	require.True(t, closed, "the head applies and the context closes its antecedent: %s", miss)
	require.True(t, sec.Proved())
}

// TestApplyClose_ArithDoorIsCutOffByTheDoorsContext: the rung and the
// decision its arithmetic door runs on an antecedent poll the door's
// context. The head `n ≤ m ⇒ Q` applies to the goal Q, and its
// antecedent is not in the context as written: the decider proves it
// from `n + 1 ≤ m`. Under a context that is done the rung is cut off
// before it plans, and the door's decision, reached on the antecedent
// alone, raises its utils.Cut inside the decision; either way the leaf
// is left as it was, open and with no step committed. Under a context
// that never ends, and under context.Background(), which is never done,
// the rung closes the leaf. A door that decided under no context closed
// it in each case, however long the decision ran.
func TestApplyClose_ArithDoorIsCutOffByTheDoorsContext(t *testing.T) {
	leaf := func(text string, strips int) *GoalStackNode {
		res := dsl.ParsePropTextInScope(text, lawScope())
		require.Empty(t, res.Errors, "%v", res.Errors)
		sec := NewScript(makeStepTestEnv()).Section(res.Prop)
		for range strips {
			sec.Do(StripImp())
		}
		return sec.UnsolvedLeaves()[0]
	}
	const stmt = "n + 1 ≤ m ⇒ (n ≤ m ⇒ Q) ⇒ Q"
	rung := func(ctx context.Context) rungOpts {
		return rungOpts{depth: antecedentApplies, arith: true, ctx: ctx, discharge: context.Background()}
	}
	cutOf := func(run func()) (utils.Cut, bool) {
		raised := func() (r any) {
			defer func() { r = recover() }()
			run()
			return nil
		}()
		return utils.AsCut(raised)
	}

	done, cancel := context.WithCancel(t.Context())
	cancel()
	n := leaf(stmt, 2)
	var claims []*GoalStackNode
	cut, isCut := cutOf(func() { applyClose(n, &claims, nil, rung(done)) })
	require.True(t, isCut, "the rung under a done context ran to its end")
	require.Contains(t, cut.Where, "the apply rung")
	require.ErrorIs(t, cut.Cause, context.Canceled)
	require.False(t, n.Proved())
	require.Empty(t, n.Children(), "a cut rung commits nothing on the leaf")

	// The door's decision on the antecedent, the leaf `n + 1 ≤ m ⊢ n ≤ m`.
	ante := leaf("n + 1 ≤ m ⇒ n ≤ m", 1)
	cut, isCut = cutOf(func() { closeByArith(done, ante, nil) })
	require.True(t, isCut, "the decision under a done context ran to its end")
	require.Contains(t, cut.Where, "inside an arith decision")
	require.ErrorIs(t, cut.Cause, context.Canceled)
	require.False(t, ante.Proved())
	require.Empty(t, ante.Children(), "a cut trial commits nothing on the leaf")

	for name, ctx := range map[string]context.Context{"a context that never ends": t.Context(), "context.Background()": context.Background()} {
		n := leaf(stmt, 2)
		closed, miss := applyClose(n, &claims, nil, rung(ctx))
		require.True(t, closed, "%s: the decider supplies the antecedent: %s", name, miss)
		require.True(t, n.Proved(), name)
	}
}
