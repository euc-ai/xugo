package proof

import (
	"testing"

	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/stretchr/testify/require"
)

// TestDischargeStepVerbs: the verbs an emitted member replays a guard
// discharge's recorded steps with are the steps the discharge runs
// (proveResident), and each runs on a leaf by itself: the split of a
// resident conjunction leaves its two conjuncts, the membership reading
// a set-builder's condition at the point.
func TestDischargeStepVerbs(t *testing.T) {
	require.IsType(t, _SplitHypConj{}, SplitHypConj())
	require.IsType(t, _MembershipRead{}, MembershipRead())
	require.IsType(t, _RecordRead{}, RecordRead())
	require.IsType(t, _NumeralRead{}, NumeralRead())

	leaf := func(text string, step Step) Prop {
		res := dsl.ParsePropTextInScope(text, comprehensionScope())
		require.Empty(t, res.Errors, "%v", res.Errors)
		sec := NewScript(makeStepTestEnv()).Section(res.Prop)
		sec.Do(StripImp())
		sec.Do(step)
		open := sec.UnsolvedLeaves()
		require.Len(t, open, 1, "%s leaves one leaf", step)
		return open[0].Goal
	}
	holds := func(goal Prop, text string) bool {
		res := dsl.ParsePropTextInScope(text, comprehensionScope())
		require.Empty(t, res.Errors, "%v", res.Errors)
		return goal.AnyHyp(res.Prop.Conclusion().AlphaEquals)
	}

	split := leaf("P(a) ∧ K(n) ⇒ Q", SplitHypConj())
	require.True(t, holds(split, "P(a)") && holds(split, "K(n)"), "%s", prop.PrintProp(split))
	require.False(t, holds(split, "P(a) ∧ K(n)"), "%s", prop.PrintProp(split))

	read := leaf("a ∈ {p:num | P(p)} ⇒ Q", MembershipRead())
	require.True(t, holds(read, "P(a)"), "%s", prop.PrintProp(read))
}
