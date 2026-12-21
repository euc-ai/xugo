// retrieve_readings_test.go — the readings group of a session's
// `retrieve`: the laws of the corpus's structures a goal meets through
// a projection, read at a fact the goal holds or at an instance entry,
// each reported with the chain, the premise, and the spelling a `by`
// closes the goal with.

package gates

import (
	"context"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/engine"
	"github.com/euc-ai/xugo/library/registry"
)

// A ring homomorphism preserves zero through its additive group
// homomorphism projection and the group homomorphism's MapOne law.
const ringHomomorphismZeroLeaf = "R:ring_ops(A), S:ring_ops(B), f:(A → B) ⊢ ring_homomorphism(R, S, f) ⇒ f(R.zero) = S.zero"

// wholeGroupBudgetMs is the budget of a retrieve whose test reads the
// readings group to its end and asserts that it is not truncated: many
// times what the scan takes, so that the clock cuts it on no machine
// the tests run on.
const wholeGroupBudgetMs = 60000

// retrieveGroups are the groups retrieve answers the goal with, by the
// name each is listed under.
func retrieveGroups(t *testing.T, e *engine.Engine, sid, gid string) map[string]engine.RetrieveGroup {
	t.Helper()
	res, err := e.Retrieve(context.Background(), sid, &engine.RetrieveRequest{Mode: engine.RetrieveByGoal, GoalID: gid, BudgetMs: 10000})
	require.NoError(t, err)
	groups := map[string]engine.RetrieveGroup{}
	for _, g := range res.Groups {
		groups[g.MatchedVia] = g
	}
	return groups
}

// readingHit is the hit in g on law read through the chain.
func readingHit(t *testing.T, g engine.RetrieveGroup, law string, through ...string) engine.RetrieveEntry {
	t.Helper()
	for _, re := range g.Entries {
		if re.Entry == law && re.Reading != nil && assert.ObjectsAreEqual(through, re.Reading.Through) {
			return re
		}
	}
	t.Fatalf("%s through %v not among the readings: %+v", law, through, g.Entries)
	return engine.RetrieveEntry{}
}

// byReading applies a session `by` whose one premise is the law read
// at the instance.
func byReading(t *testing.T, e *engine.Engine, sid, gid, law string, at *engine.ReadAtSpec) *engine.StepResult {
	t.Helper()
	res, err := e.ApplyStep(context.Background(), sid, &engine.ApplyStepRequest{
		GoalID: gid,
		Tactic: engine.TacticReq{Type: "by", WithLemmas: []engine.LemmaWithSpec{{Key: law, ReadAt: at}}},
	})
	require.NoError(t, err)
	return res
}

// TestRetrieveReadings_LawThroughProjectionAtAResidentFact: with the
// homomorphism's fact a hypothesis of the goal, `f(R.zero) = S.zero` is
// met by the group law read through the ring's projection, reported in
// the readings group after the members, with the chain, the fact as its
// premise, and both spellings of the value — the session's `read_at`
// naming the hypothesis by index. The cap is above the number of
// readings the goal meets, so the group is complete.
func TestRetrieveReadings_LawThroughProjectionAtAResidentFact(t *testing.T) {
	e := sessionEngine()
	registry.ProjectedFromInstances() // derived off the request path; the test waits for them
	sid, gid := sessionLeaf(t, e, ringHomomorphismZeroLeaf, "strip_imp")
	res, err := e.Retrieve(context.Background(), sid, &engine.RetrieveRequest{Mode: engine.RetrieveByGoal, GoalID: gid, BudgetMs: wholeGroupBudgetMs, MaxPerGroup: 50})
	require.NoError(t, err)
	groups := map[string]engine.RetrieveGroup{}
	for _, g := range res.Groups {
		groups[g.MatchedVia] = g
	}
	assert.Equal(t, retrieveCorpusReadings, res.Groups[len(res.Groups)-1].MatchedVia, "the readings group comes after the members: %+v", res.Groups)

	g, ok := groups[retrieveCorpusReadings]
	require.True(t, ok, "a readings group: %v", groups)
	assert.False(t, g.Truncated)
	hit := readingHit(t, g, "group_homomorphism.MapOne", "ring_homomorphism.AdditiveHomomorphism")
	law, _ := registry.ByName("group_homomorphism.MapOne")
	assert.Equal(t, string(law.Statement().Key()), hit.Key, "the key is the law's own")
	assert.Equal(t, "algebra/group/group_homomorphism", hit.Family)
	assert.Equal(t, corpusMatchApply, hit.Match)
	assert.False(t, hit.Card)
	assert.Equal(t, "∀f:ring_homomorphism(A, B). f(R.zero) = S.zero", hit.Statement, "the reading folds through the root chapter's structure binder")
	require.Len(t, hit.Premises, 1)
	assert.Equal(t, premiseResident, hit.Premises[0].Status)
	assert.Equal(t, "ring_homomorphism(R, S, f)", hit.Premises[0].Statement)
	assert.Equal(t, "group_homomorphism.MapOne.Read(ring_homomorphism.AdditiveHomomorphism.Read(ResidentHyp("+
		"ring_homomorphism(R, S, f))))", hit.Reading.Go)
	zero := 0
	assert.Equal(t, &engine.ReadAtSpec{Key: "ring_homomorphism.AdditiveHomomorphism", ReadAt: &engine.ReadAtSpec{HypIndex: &zero}}, hit.Reading.ReadAt)

	// ring_homomorphism.MapZero states the goal: it is the corpus group's
	// exact hit, and the corpus group lists no reading.
	corpus, ok := groups[retrieveCorpus]
	require.True(t, ok, "a corpus group: %v", groups)
	exact := false
	for _, re := range corpus.Entries {
		assert.Nil(t, re.Reading, "%+v", re)
		if re.Match == corpusMatchExact {
			assert.Equal(t, "ring_homomorphism.MapZero", re.Entry, "%+v", re)
			exact = true
		}
	}
	assert.True(t, exact, "MapZero among the exact hits: %+v", corpus.Entries)

	// The spelling the group reports is the premise `by` takes: it
	// closes the goal.
	step := byReading(t, e, sid, gid, hit.Entry, hit.Reading.ReadAt)
	require.True(t, step.Success, "diagnostics: %+v", step.Diagnostics)
	assert.Equal(t, 0, step.State.NumOpen)
}

// TestRetrieveReadings_FactHeldOnlyOpenedLeavesTheSessionSpellingOut:
// the goal as added, its hypothesis still an implication, holds the
// fact only once opened; the reading applies, its premise is resident
// in the opened form, and `read_at` is not given, since no index of
// the goal names the fact yet.
func TestRetrieveReadings_FactHeldOnlyOpenedLeavesTheSessionSpellingOut(t *testing.T) {
	e := sessionEngine()
	registry.ProjectedFromInstances() // derived off the request path; the test waits for them
	sid, gid := sessionLeaf(t, e, ringHomomorphismZeroLeaf)
	groups := retrieveGroups(t, e, sid, gid)
	hit := readingHit(t, groups[retrieveCorpusReadings], "group_homomorphism.MapOne", "ring_homomorphism.AdditiveHomomorphism")
	require.Len(t, hit.Premises, 1)
	assert.Equal(t, premiseResident, hit.Premises[0].Status)
	assert.Nil(t, hit.Reading.ReadAt)
	assert.Contains(t, hit.Reading.Go, ".Read(ResidentHyp(")
}

// TestRetrieveReadings_AtAnInstanceEntry: the monoid's commutativity
// read through the ring's multiplicative monoid, at the real ring's
// instance entry — `comm_monoid.Comm.Read(comm_ring.MulMonoid.Read(
// real_ring.CommRing))` — meets `x * y = y * x` on ℝ, the instance
// offered by the corpus's facts, and the session spelling names the
// entry.
func TestRetrieveReadings_AtAnInstanceEntry(t *testing.T) {
	e := sessionEngine()
	registry.ProjectedFromInstances() // derived off the request path; the test waits for them
	sid, gid := sessionLeaf(t, e, "x:real, y:real ⊢ x * y = y * x")
	groups := retrieveGroups(t, e, sid, gid)
	hit := readingHit(t, groups[retrieveCorpusReadings], "comm_monoid.Comm", "comm_ring.MulMonoid")
	require.Len(t, hit.Premises, 1)
	assert.Equal(t, premiseEntry, hit.Premises[0].Status)
	assert.Equal(t, "real_ring.CommRing", hit.Premises[0].Entry)
	assert.Equal(t, "comm_monoid.Comm.Read(comm_ring.MulMonoid.Read(real_ring.CommRing))", hit.Reading.Go)
	assert.Equal(t, &engine.ReadAtSpec{Key: "comm_ring.MulMonoid", ReadAt: &engine.ReadAtSpec{Key: "real_ring.CommRing"}}, hit.Reading.ReadAt)

	step := byReading(t, e, sid, gid, hit.Entry, hit.Reading.ReadAt)
	require.True(t, step.Success, "diagnostics: %+v", step.Diagnostics)
	assert.Equal(t, 0, step.State.NumOpen)
}

// TestRetrieveReadings_AReadingThatStatesAFact: a law whose every
// binder its structure fact pins states a fact outright at it. The
// group is abelian, read at the ring's additive group, and `a ring's
// additive group is a group` is that reading: no binder, no
// antecedent, its only premise the ring's fact.
func TestRetrieveReadings_AReadingThatStatesAFact(t *testing.T) {
	e := sessionEngine()
	registry.ProjectedFromInstances() // derived off the request path; the test waits for them
	sid, gid := sessionLeaf(t, e, "R:ring_ops(A) ⊢ comm_ring_on(R) ⇒ group_on(additive_group(R))", "strip_imp")
	groups := retrieveGroups(t, e, sid, gid)
	hit := readingHit(t, groups[retrieveCorpusReadings], "abelian_group.GroupOn", "comm_ring.AddGroupOn")
	assert.Empty(t, hit.Witnesses)
	require.Len(t, hit.Premises, 1)
	assert.Equal(t, premiseResident, hit.Premises[0].Status)
	assert.Equal(t, "comm_ring_on(R)", hit.Premises[0].Statement)

	step := byReading(t, e, sid, gid, hit.Entry, hit.Reading.ReadAt)
	require.True(t, step.Success, "diagnostics: %+v", step.Diagnostics)
	assert.Equal(t, 0, step.State.NumOpen)
}

// TestRetrieveReadings_AReadingWithNoAntecedent: the ring's `1 ^ n =
// 1`, read at the commutative ring's ring, is `∀n. R.one ^ n = R.one`
// — a law with a binder and no antecedent, at the goal's own type
// letter, which is the instance it is read at. The monoid's `e ^ n =
// e` read at the ring's multiplicative monoid states the same, and the
// view lists the statement once.
func TestRetrieveReadings_AReadingWithNoAntecedent(t *testing.T) {
	e := sessionEngine()
	registry.ProjectedFromInstances() // derived off the request path; the test waits for them
	sid, gid := sessionLeaf(t, e, "R:ring_ops(A), n:num ⊢ comm_ring_on(R) ⇒ monoid_pow(R.mul, R.one, R.one, n) = R.one", "strip_imp")
	groups := retrieveGroups(t, e, sid, gid)
	hit := readingHit(t, groups[retrieveCorpusReadings], "ring.OnePowOn", "comm_ring.RingOn")
	require.Len(t, hit.Premises, 1)
	assert.Equal(t, premiseResident, hit.Premises[0].Status)
	require.Len(t, hit.Witnesses, 1)
	assert.Equal(t, "n", hit.Witnesses[0].Term)

	step := byReading(t, e, sid, gid, hit.Entry, hit.Reading.ReadAt)
	require.True(t, step.Success, "diagnostics: %+v", step.Diagnostics)
	assert.Equal(t, 0, step.State.NumOpen)
}

// TestRetrieveReadings_OneStatementOnce: the ring's additive monoid is
// read directly, and again through its additive group; and the right
// unit law of that group states what the monoid's does. The goal `x +
// 0 = x` in a ring meets each statement once, at a shortest chain.
func TestRetrieveReadings_OneStatementOnce(t *testing.T) {
	e := sessionEngine()
	registry.ProjectedFromInstances() // derived off the request path; the test waits for them
	sid, gid := sessionLeaf(t, e, "R:ring_ops(A), x:A ⊢ comm_ring_on(R) ∧ x ∈ R.carrier ⇒ R.add(x, R.zero) = x", "strip_imp")
	res, err := e.Retrieve(context.Background(), sid, &engine.RetrieveRequest{Mode: engine.RetrieveByGoal, GoalID: gid, BudgetMs: wholeGroupBudgetMs, MaxPerGroup: 200})
	require.NoError(t, err)
	var g engine.RetrieveGroup
	for _, group := range res.Groups {
		if group.MatchedVia == retrieveCorpusReadings {
			g = group
		}
	}
	require.NotEmpty(t, g.Entries)
	assert.False(t, g.Truncated)
	stated := map[string]engine.RetrieveEntry{}
	for _, re := range g.Entries {
		if earlier, twice := stated[re.Statement]; twice {
			t.Errorf("%s is stated by %s through %v and by %s through %v", re.Statement, earlier.Entry, earlier.Reading.Through, re.Entry, re.Reading.Through)
		}
		stated[re.Statement] = re
	}
	unit := readingHit(t, g, "comm_monoid.RightIdentityOn", "comm_ring.AddMonoidOn")
	for _, p := range unit.Premises {
		assert.NotContains(t, []string{premiseOpen, premiseCard}, p.Status, "every premise of the unit law is supplied: %+v", unit.Premises)
	}
	for _, re := range g.Entries {
		if re.Entry == "group.RightIdentityOn" {
			assert.NotEqual(t, []string{"comm_ring.AddGroupOn", "abelian_group.GroupOn"}, re.Reading.Through,
				"the right unit law of the ring's additive group states what its monoid's does, a chain further")
		}
	}
}
