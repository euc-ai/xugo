// macro_auto_door_test.go — the auto/AutoExpand door's conditioning
// ladder, pinned on the same in-memory store and fixture as the By
// stage (step_by_ground_test.go) and the raw set_tac door.
//
// The auto door's LIVE rung order is bare-first (see closeAutoLeaf's
// rung-order note: auto's ctx deadline is shared across a whole search
// cascade, and no measured wall is the auto door's), so its
// conditioned path is dormant live until a leaf appears where the bare
// refute fails and conditioning succeeds. What the door GUARANTEES,
// and what these tests pin:
//
//  1. LIVE: bare keeps first claim — the fixture (whose bare refute
//     closes) records NO plan and NO conditioned key: recording
//     behavior is byte-identical to the pre-door loop.
//  2. STRICT REPLAY of a conditioned recording: when the store carries
//     a plan + conditioned certificate for a leaf (recorded by the
//     conditioned path — the By/set_tac doors share the same
//     bare-leaf-keyed plan table), the macro's replay consumes them
//     mechanically: probe MISS → conditioning by plan → certificate
//     hit, zero live search.
//  3. Pre-door rows replay untouched: a certificate recorded by
//     the HISTORICAL loop (pipeline + bare per-leaf refute) still
//     closes at strict replay through rung 1's cache-only probe.
//  4. A leaf the conditioning stage SPLITS — the Basic() after its
//     denote takes a disjunctive hypothesis to its cases — is closed
//     when the refuter closes every case, and declined when one stays
//     open; a strict replay closes it from the plan and the cases'
//     certificates.
//  5. The pass that commits the conditioned attempt on the real leaf
//     closes each leaf by the theorem the probe pass found for it, and
//     runs no refute of its own for a leaf the probe closed.
package proof

import (
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/ext/prop"
)

func TestAutoDoor_LiveBareFirstRecordsNoPlan(t *testing.T) {
	goal := groundFixture(t)
	st := newGroundByStore()

	rec := groundTestEnv(t)
	st.wire(rec, true)
	n := CreateGoalStack(goal)
	require.True(t, rec.AutoExpand().Apply(n), "live AutoExpand must close")
	require.True(t, n.Proved())
	require.Empty(t, st.Plans(),
		"bare-first: a leaf the bare refute closes must record no plan")
	require.NotEmpty(t, st.Proofs(), "the bare refutation persisted its certificate")

	// And the recording replays via rung 1 exactly like a pre-door row.
	strict := groundTestEnv(t)
	st.wire(strict, true)
	strict.RequireCNFCacheHit = true
	n2 := CreateGoalStack(goal)
	require.True(t, strict.AutoExpand().Apply(n2),
		"strict replay must close from the bare-keyed certificate")
	require.True(t, n2.Proved())
}

func TestAutoDoor_StrictReplayConsumesConditionedRecording(t *testing.T) {
	goal := groundFixture(t)
	st := newGroundByStore()

	// Record through the conditioned path directly (the door's dormant
	// live rung — exercised here so the strict consumption stays
	// pinned; the plan table is door-shared, so a By or raw-set_tac
	// recording of the same leaf produces the same artifacts).
	rec := groundTestEnv(t)
	st.wire(rec, true)
	probe := CreateGoalStack(goal)
	ok, changed := autoConditionedRefute(rec, t.Context(), probe, nil)
	require.True(t, ok, "the conditioned close must succeed on the fixture")
	require.True(t, changed, "grounding (the manual's S4) must have instantiated the wide ∀-hyp")
	require.Len(t, st.Plans(), 1, "the grounding persisted its plan under the bare leaf key")
	require.NotEmpty(t, st.Proofs(), "the conditioned refutation persisted its certificate")

	// Strict replay through the whole macro: probe MISS → conditioned
	// (plan applies, certificate hits) — zero live search.
	strict := groundTestEnv(t)
	st.wire(strict, true)
	strict.RequireCNFCacheHit = true
	n := CreateGoalStack(goal)
	require.True(t, strict.AutoExpand().Apply(n),
		"strict replay must close from the recorded plan + conditioned certificate")
	require.True(t, n.Proved())
}

func TestAutoDoor_BareRecordedRowReplaysUntouched(t *testing.T) {
	goal := groundFixture(t)
	st := newGroundByStore()

	// Record a BARE row: the pre-refute pipeline, then one bare live
	// refute per residual leaf.
	rec := groundTestEnv(t)
	st.wire(rec, true)
	n := CreateGoalStack(goal)
	autoExpandPipeline(n, t.Context())
	for leaf := range n.unsolvedLeavesIter() {
		require.True(t, leaf.runStep(_CNFRefute{env: rec, ctx: t.Context()}),
			"the bare refute closes live (the refuter instantiates the wide ∀ mid-search)")
	}
	require.True(t, n.Proved())
	require.Empty(t, st.Plans(), "a bare close records no plan entry")
	require.NotEmpty(t, st.Proofs(), "the bare refutation persisted its certificate")

	strict := groundTestEnv(t)
	st.wire(strict, true)
	strict.RequireCNFCacheHit = true
	n2 := CreateGoalStack(goal)
	require.True(t, strict.AutoExpand().Apply(n2),
		"the laddered macro must replay the bare-keyed certificate via the rung-1 probe")
	require.True(t, n2.Proved())
}

// autoSplitScope is the vocabulary of the leaves below. P, K, h, fin, a
// and q spell the two leaves built for the conditioned attempt; IF, J,
// S, L, Z, y, o, one and zero spell a leaf of a chapter on indexed
// products, the chapter's constants standing as variables of their
// types.
func autoSplitScope() *dsl.ParseScope {
	num := ext.NumType
	fn := core.MakeFun(num, num)
	family := core.MakeFun(num, fn)
	set := func(of core.HolType) core.HolType { return core.MakeFun(of, core.TypeBool()) }
	return &dsl.ParseScope{
		Vars: map[string]core.HolType{
			"P":   set(num),
			"K":   core.MakeFun(fn, set(num)),
			"h":   fn,
			"fin": set(set(num)),
			"a":   num,
			"q":   core.TypeBool(),

			"IF":   core.MakeFun(set(num), core.MakeFun(family, core.MakeFun(core.MakeFun(num, set(fn)), set(family)))),
			"J":    set(num),
			"S":    set(num),
			"L":    set(fn),
			"Z":    set(fn),
			"y":    family,
			"o":    num,
			"one":  TypeInd,
			"zero": TypeInd,
		},
		ConstMetas: setBuilderVocabulary(),
	}
}

func autoSplitLeaf(t *testing.T, conclusion string, hyps ...string) Prop {
	t.Helper()
	parse := func(text string) core.Term {
		res := dsl.ParsePropTextInScope(text, autoSplitScope())
		require.Empty(t, res.Errors, "%s: %v", text, res.Errors)
		return res.Prop.Conclusion()
	}
	terms := make([]core.Term, len(hyps))
	for i, h := range hyps {
		terms[i] = parse(h)
	}
	return prop.MakeProp(parse(conclusion), terms...)
}

// autoSplitEnv is a test environment whose const-meta service serves the
// set-builder's constants: a plan the stage persists spells set_member,
// and reading the plan back resolves the constant by name.
func autoSplitEnv() *ProverEnv {
	env := makeStepTestEnv()
	for _, meta := range setBuilderVocabulary() {
		_, _ = env.ProofService.LoadOrStoreConstMeta(meta)
	}
	return env
}

// The parts of the two leaves built for the conditioned attempt. The
// set-builder is what the stage denotes, so its Basic() runs and splits
// the disjunction the leaf carries into its cases. A case that is
// autoSplitWitness closes by the law at the witness, which the refuter
// reaches and Basic() does not.
const (
	autoSplitLaw     = "∀x:num. P(x) ⇒ K(h, x)"
	autoSplitDenoted = "fin({x:num | P(x)})"
	autoSplitWitness = "∃z:num. P(h(z)) ∧ ¬K(h, h(z))"
)

// refutedLeaves counts the leaves under n that the refuter closed.
func refutedLeaves(n *GoalStackNode) int {
	count := 0
	for _, node := range n.preorderTraverse() {
		if _, ok := node.miniStep.(_CNFRefute); ok && node.Proved() {
			count++
		}
	}
	return count
}

// TestAutoConditionedRefute_ClosesEveryLeafOfASplit: the conditioned
// attempt on a leaf its stage splits in two refutes both cases, and its
// answer is the root closed.
func TestAutoConditionedRefute_ClosesEveryLeafOfASplit(t *testing.T) {
	goal := autoSplitLeaf(t, "q", autoSplitLaw,
		"("+autoSplitWitness+") ∨ (∃z:num. P(h(h(z))) ∧ ¬K(h, h(h(z))))", autoSplitDenoted)
	root := CreateGoalStack(goal)
	ok, changed := autoConditionedRefute(makeStepTestEnv(), t.Context(), root, nil)
	require.True(t, changed, "the stage denotes the set-builder")
	require.True(t, ok, "the refuter closes both cases; open:\n%s", openLeaves(root))
	require.True(t, root.Proved(), "the attempt's yes is the root closed; open:\n%s", openLeaves(root))
	require.Equal(t, 2, refutedLeaves(root), "each case is a leaf of its own")
}

// TestAutoConditionedRefute_DeclinesWhereALeafOfASplitStaysOpen: the
// refuter closes the cases the witness is in and not the one left with
// `P(a)` alone, and the attempt declines the leaf.
func TestAutoConditionedRefute_DeclinesWhereALeafOfASplitStaysOpen(t *testing.T) {
	goal := autoSplitLeaf(t, "q", autoSplitLaw, "("+autoSplitWitness+") ∨ P(a)", autoSplitDenoted)
	root := CreateGoalStack(goal)
	ok, _ := autoConditionedRefute(makeStepTestEnv(), t.Context(), root, nil)
	require.NotZero(t, refutedLeaves(root), "the refuter closed the cases ahead of the one it declines")
	require.Len(t, byWorkingLeaves(root, nil), 1, "open:\n%s", openLeaves(root))
	require.False(t, ok, "one case of the split is open")
	require.False(t, root.Proved())
}

// TestAutoConditionedRefute_CommitsByTheProbesTheorems: the pass that
// commits a probe's steps closes each leaf by the theorem the probe
// found for it, in an environment whose refuter is given no time;
// without the probe's table the same pass closes no case.
func TestAutoConditionedRefute_CommitsByTheProbesTheorems(t *testing.T) {
	goal := autoSplitLeaf(t, "q", autoSplitLaw,
		"("+autoSplitWitness+") ∨ (∃z:num. P(h(h(z))) ∧ ¬K(h, h(h(z))))", autoSplitDenoted)
	probed := newProbedRefutes()
	ok, _ := autoConditionedRefute(makeStepTestEnv(), t.Context(), CreateGoalStack(goal), probed)
	require.True(t, ok, "the probe closes both cases")

	noTime := makeStepTestEnv()
	noTime.CnfRefuterTimeout = time.Nanosecond
	ok, _ = autoConditionedRefute(noTime, t.Context(), CreateGoalStack(goal), nil)
	require.False(t, ok, "a refuter with no time closes no case by itself")

	root := CreateGoalStack(goal)
	ok, _ = autoConditionedRefute(noTime, t.Context(), root, probed)
	require.True(t, ok, "the probe's theorems close both cases; open:\n%s", openLeaves(root))
	require.True(t, root.Proved())
	require.Equal(t, 2, refutedLeaves(root), "each case is a leaf of its own")
}

// TestAutoDoor_ClosesALeafItsConditioningSplits: a leaf the bare refute
// does not close and the conditioned attempt does, case by case. The
// stage grounds the ∀-hypothesis at the leaf's functions, denotes, and
// its Basic() splits each instance `a ∈ L ⇒ …` in two; the door closes
// the leaf when the refuter has closed every case, and a strict replay
// closes it from the plan and the certificates of the cases.
func TestAutoDoor_ClosesALeafItsConditioningSplits(t *testing.T) {
	const product = "IF(J, λs:num. λk:num. o, λs:num. COND(s ∈ S, L, Z))"
	goal := autoSplitLeaf(t,
		"COND(∃l:(num → num). l ∈ L ∧ y = (λs:num. COND(s ∈ S, l, λk:num. o)), one, zero) = zero",
		"y ∉ "+product,
		"∀l:(num → num). l ∈ L ⇒ (λs:num. COND(s ∈ S, l, λk:num. o)) ∈ "+product)
	st := newGroundByStore()

	rec := autoSplitEnv()
	st.wire(rec, true)
	n := CreateGoalStack(goal)
	require.True(t, rec.AutoExpand().Apply(n), "the door closes the leaf; open:\n%s", openLeaves(n))
	require.True(t, n.Proved())
	require.Greater(t, refutedLeaves(n), 1, "the conditioned attempt closed the leaf as the cases of a split")
	require.Len(t, st.Plans(), 1, "the grounding persisted its plan under the bare leaf key")

	strict := autoSplitEnv()
	st.wire(strict, true)
	strict.RequireCNFCacheHit = true
	n2 := CreateGoalStack(goal)
	require.True(t, strict.AutoExpand().Apply(n2),
		"strict replay closes from the recorded plan and the certificate of each case")
	require.True(t, n2.Proved())
	require.Equal(t, refutedLeaves(n), refutedLeaves(n2))
}
