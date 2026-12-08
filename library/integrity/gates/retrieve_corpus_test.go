// retrieve_corpus_test.go — what a session's `retrieve` answers from
// the corpus's own chapters: the members that apply to a goal stated
// over their structures, with the witnesses the goal pins and the
// premise `by` would name, and no group where no member answers. The
// laws a goal meets through a projection are in
// retrieve_readings_test.go.

package gates

import (
	"context"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/engine"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/library/serve"
)

// The wire vocabulary of retrieve's corpus groups, as a client reads
// it: the group a hit is listed in, how the hit matched, and what
// supplies a premise.
const (
	retrieveCorpus         = "corpus"
	retrieveCorpusReadings = "corpus_readings"
	corpusMatchExact       = "exact"
	corpusMatchApply       = "apply"
	premiseResident        = "resident"
	premiseEntry           = "entry"
	premiseOpen            = "open"
	premiseCard            = "card"
)

// sessionEngine is an engine as a serve starts one (cmd/xugo): the
// bundles installed, a prover env over the corpus's constants that
// holds its induction principles and its entries by key, and the
// corpus's statements read.
func sessionEngine() *engine.Engine {
	installBundles()
	env := serve.NewSeedEnv()
	serve.RegisterAll(env)
	return engine.NewEngine(env)
}

// sessionLeaf adds statement to a fresh session of e, read at the
// session's statement door, applies strips to it one after another,
// and returns the session's id and the residual leaf's goal id.
func sessionLeaf(t *testing.T, e *engine.Engine, statement string, strips ...string) (sid, gid string) {
	t.Helper()
	ctx := context.Background()
	info, err := e.CreateSession(ctx)
	require.NoError(t, err)
	s, err := e.GetSession(info.ID)
	require.NoError(t, err)
	parsed := dsl.ParsePropTextAtDoor(statement, s.StatementDoorScope())
	require.Empty(t, parsed.Errors, "the statement door reads %s", statement)
	gid = s.AddGoal(parsed.Prop)
	for _, tactic := range strips {
		res, err := e.ApplyStep(ctx, info.ID, &engine.ApplyStepRequest{GoalID: gid, Tactic: engine.TacticReq{Type: tactic}})
		require.NoError(t, err, "apply %s", tactic)
		require.Len(t, res.Produced, 1, tactic)
		gid = res.Produced[0].GoalID
	}
	return info.ID, gid
}

// corpusHit is the hit on entry in the corpus group, the first of the
// groups.
func corpusHit(t *testing.T, res *engine.RetrieveResult, entry string) engine.RetrieveEntry {
	t.Helper()
	require.NotEmpty(t, res.Groups, "no groups at all")
	g := res.Groups[0]
	require.Equal(t, retrieveCorpus, g.MatchedVia, "the corpus group comes first")
	for _, re := range g.Entries {
		if re.Entry == entry {
			return re
		}
	}
	t.Fatalf("%s not among the corpus hits: %+v", entry, g.Entries)
	return engine.RetrieveEntry{}
}

// TestRetrieve_AnswersFromTheCorpus: retrieve reads the corpus alone —
// a goal no member states or applies to, and no reading meets, gets no
// groups, and no error.
func TestRetrieve_AnswersFromTheCorpus(t *testing.T) {
	e := sessionEngine()
	ctx := context.Background()
	info, err := e.CreateSession(ctx)
	require.NoError(t, err)
	s, err := e.GetSession(info.ID)
	require.NoError(t, err)
	// Not a tautology, which normalization closes on its own and no
	// member is credited for.
	p := ext.Var("p", core.TypeBool())
	q := ext.Var("q", core.TypeBool())
	goalID := s.AddGoal(prop.MakeProp(p.Imply(q)))

	// The instance entries' facts are derived off the request path; a
	// request before they are there reports the readings group
	// truncated and empty, so the test waits for them.
	registry.ProjectedFromInstances()
	res, err := e.Retrieve(ctx, info.ID, &engine.RetrieveRequest{Mode: engine.RetrieveByGoal, GoalID: goalID})
	require.NoError(t, err, "retrieve reads the corpus")
	assert.Empty(t, res.Groups, "nothing in the corpus answers p ⇒ q")
}

// TestRetrieveCorpus_AntecedentPinnedFromTheCorpus: a law whose
// structure binder the goal spells only through its fields reads with
// the bare fact a member states — the premise `by` would name. The
// dot product's additivity is stated for any commutative ring R, and
// at ℝ, where the goal spells the real operations, R is pinned to the
// record of the ring instance real_ring states, whose fields those
// operations are. The law is read at R in the instance normal form,
// whose record equations the bundles' install holds.
func TestRetrieveCorpus_AntecedentPinnedFromTheCorpus(t *testing.T) {
	law, ok := registry.ByName("dot.AddLeft")
	require.True(t, ok)
	instance, ok := registry.ByName("real_ring.CommRing")
	require.True(t, ok)
	dot, ok := registry.FamilyByName("vector/dot")
	require.True(t, ok)

	e := sessionEngine()
	info, err := e.CreateSession(context.Background())
	require.NoError(t, err)
	s, err := e.GetSession(info.ID)
	require.NoError(t, err)
	goal := dot.ParseScript(serve.NewSeedEnv()).MakePropText(
		"∀n:num. ∀u v w:(num → real). dot⟨n⟩(real_add, real_mul, vec_add(real_add, u, v), w) = " +
			"real_add(dot⟨n⟩(real_add, real_mul, u, w), dot⟨n⟩(real_add, real_mul, v, w))")
	gid := s.AddGoal(goal)
	res, err := e.Retrieve(context.Background(), info.ID, &engine.RetrieveRequest{Mode: engine.RetrieveByGoal, GoalID: gid})
	require.NoError(t, err)

	hit := corpusHit(t, res, law.Name)
	assert.Equal(t, corpusMatchApply, hit.Match)
	pinned := map[string]string{}
	for _, w := range hit.Witnesses {
		pinned[w.Binder] = w.Term
	}
	assert.Equal(t, map[string]string{"R": "real_ring", "n": "n", "u": "u", "v": "v", "w": "w"}, pinned)
	require.Len(t, hit.Premises, 1)
	assert.Equal(t, premiseEntry, hit.Premises[0].Status)
	assert.Equal(t, instance.Name, hit.Premises[0].Entry)
	assert.Equal(t, law.Name, res.Groups[0].Entries[0].Entry, "nothing outranks the law: %+v", res.Groups[0].Entries)
}

// TestRetrieveCorpus_InstanceOfferedByAStructureFact: a law whose
// conclusion spells no constant the goal shares — the monoid's
// commutativity, `op(x, y) = op(y, x)`, against `x * y = y * x` on ℝ,
// where only the operation's slot stands against real_mul — has no
// type instance to read off the goal; the corpus's structure facts
// offer it, and the plan reads the law at the carrier the instance
// fixes, the instance the premise `by` would name. The ring's own
// absorption law reads the same way at `&0 * x = &0`, its record R the
// instance's.
func TestRetrieveCorpus_InstanceOfferedByAStructureFact(t *testing.T) {
	e := sessionEngine()
	for _, row := range []struct {
		goal, law, instance string
		witnesses           map[string]string
	}{
		{"x:real, y:real ⊢ x * y = y * x", "comm_monoid.Comm", "real_ring.MulMonoid",
			map[string]string{"op": "real_mul", "e": "&1", "x": "x", "y": "y"}},
		{"x:real ⊢ &0 * x = &0", "comm_ring.MulLeftZero", "real_ring.CommRing",
			map[string]string{"R": "real_ring", "x": "x"}},
	} {
		sid, gid := sessionLeaf(t, e, row.goal)
		res, err := e.Retrieve(context.Background(), sid, &engine.RetrieveRequest{Mode: engine.RetrieveByGoal, GoalID: gid, BudgetMs: 10000, MaxPerGroup: 50})
		require.NoError(t, err)
		hit := corpusHit(t, res, row.law)
		assert.Equal(t, corpusMatchApply, hit.Match, row.goal)
		pinned := map[string]string{}
		for _, w := range hit.Witnesses {
			pinned[w.Binder] = w.Term
		}
		assert.Equal(t, row.witnesses, pinned, row.goal)
		require.Len(t, hit.Premises, 1, row.goal)
		assert.Equal(t, premiseEntry, hit.Premises[0].Status)
		assert.Equal(t, row.instance, hit.Premises[0].Entry)
	}
}
