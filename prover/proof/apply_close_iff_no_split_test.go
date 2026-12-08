package proof

import (
	"sync"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/prover/tactic"
)

// The apply rung ends an ⇔ reading by splitting the head into the branch
// where both sides hold and the branch where neither does, and that
// split declines an ⇔ whose two branches are one (_SplitHypIff): one
// whose sides are one statement, and one a branch of which the leaf
// already is. The reading the dry run validated stands all the same —
// the other side is supplied, the goal is read off the side — and the
// commit closes the leaf without the split: on the side where the leaf
// holds it, by the contradiction where the leaf holds the other side
// beside its denial.

var (
	iffNoSplitOnce  sync.Once
	iffNoSplitMetas map[string]core.ConstTermMeta
)

// iffNoSplitVocabulary is the set-builder vocabulary with a record
// zz_mk_s packing a set of numbers and a number, and its projection
// zz_s_set — minted once, so the cases and the record equation spell one
// constant.
func iffNoSplitVocabulary() map[string]core.ConstTermMeta {
	iffNoSplitOnce.Do(func() {
		num := ext.NumType
		set := core.MakeFun(num, core.TypeBool())
		value := core.MakeFun(num, num, core.TypeBool())
		metas := map[string]core.ConstTermMeta{}
		for name, m := range setBuilderVocabulary() {
			metas[name] = m
		}
		metas["zz_mk_s"] = core.MakeConstMeta("zz_mk_s", core.MakeFun(set, num, value))
		metas["zz_s_set"] = core.MakeConstMeta("zz_s_set", core.MakeFun(value, set))
		iffNoSplitMetas = metas
	})
	return iffNoSplitMetas
}

func iffNoSplitScope() *dsl.ParseScope {
	num := ext.NumType
	set := core.MakeFun(num, core.TypeBool())
	return &dsl.ParseScope{
		Vars:       map[string]core.HolType{"O": set, "Q": set, "W": set, "L": core.TypeBool(), "x": num, "y": num},
		ConstMetas: iffNoSplitVocabulary(),
	}
}

// installSetRecord installs zz_s_set's projection equation as a record
// equation for the test's duration.
func installSetRecord(t *testing.T) {
	res := dsl.ParsePropTextInScope("∀S:(num → bool). ∀n:num. zz_s_set(zz_mk_s(S, n)) = S", iffNoSplitScope())
	require.Empty(t, res.Errors, "%v", res.Errors)
	equation := core.TestThm(res.Prop.Conclusion())
	tactic.InstallRecordNormal([]tactic.RecordEquation{{
		Head: "zz_s_set", Constructor: "zz_mk_s", Entry: "zz_s_set_mk", Statement: res.Prop,
	}}, nil, func(string) *prop.PropWrapper { return prop.WrapProp(equation) })
	t.Cleanup(func() { tactic.InstallRecordNormal(nil, nil, nil) })
}

func TestApplyClose_AnIffTheSplitDeclinesIsReadWithoutIt(t *testing.T) {
	installSetRecord(t)
	for _, c := range []struct {
		why, text string
		strips    int
	}{
		// The bridge of a membership, `x ∈ {s | O(s) ∧ Q(s)} ⇔ O(x) ∧ Q(x)`,
		// is what a law stating the membership in a packed value's part is
		// handed over as (the instance normal form). The antecedent Q(x) is
		// closed as a goal on a leaf read at its memberships, where the
		// bridge is `O(x) ∧ Q(x) ⇔ O(x) ∧ Q(x)`; its other side is supplied
		// by the fact the author spelled at the projection, and is the side.
		{"the two sides one statement once the antecedent's leaf is read",
			"(Q(x) ⇒ W(x)) ⇒ (x ∈ {s:num | O(s) ∧ Q(s)} ⇔ O(x) ∧ Q(x)) ⇒ " +
				"x ∈ zz_s_set(zz_mk_s({s:num | O(s) ∧ Q(s)}, y)) ⇒ W(x)", 3},
		{"the side the goal is a conjunct of already in the context",
			"(L ⇔ O(x) ∧ Q(x)) ⇒ L ⇒ O(x) ∧ Q(x) ⇒ Q(x)", 3},
		{"the other side in the context beside both denials",
			"(L ⇔ O(x) ∧ Q(x)) ⇒ L ⇒ ¬L ⇒ ¬(O(x) ∧ Q(x)) ⇒ Q(x)", 4},
	} {
		t.Run(c.why, func(t *testing.T) {
			res := dsl.ParsePropTextInScope(c.text, iffNoSplitScope())
			require.Empty(t, res.Errors, "%v", res.Errors)
			sec := NewScript(makeStepTestEnv()).Section(res.Prop)
			for range c.strips {
				sec.Do(StripImp())
			}
			var claims []*GoalStackNode
			closed, miss := applyClose(sec, &claims, nil, newRungOpts(t.Context(), antecedentApplies))
			require.True(t, closed, "%s", miss)
			require.True(t, sec.Proved(), "the leaf is closed")
			require.NotContains(t, describeTree(sec), "SplitHypIff", "the ⇔ is not split:\n%s", describeTree(sec))
		})
	}
}
