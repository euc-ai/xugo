package engine

import (
	"context"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// TestRetrieveReadings_NegativeControl: a goal that holds no structure
// fact, and that no law read at an instance entry meets — the transfer
// fixture's — answers with the corpus group alone, no readings group.
// Before the instance entries' facts are derived the group is reported
// truncated and empty, and the request does not wait.
func TestRetrieveReadings_NegativeControl(t *testing.T) {
	law := retrieveCorpusFixture().law
	e := lineageEngine(proof.NewMemoryCNFStore(), t.TempDir())
	info, err := e.CreateSession(context.Background())
	require.NoError(t, err)
	const goal = "p:bool → bool, q:bool → bool, c:bool, ∀x:bool. p(x) ⇒ q(x), q(¬c) ⊢ p(¬c)"
	registry.ProjectedFromInstances()
	res := retrieveGoal(t, e, info.ID, goal)
	require.Len(t, res.Groups, 1, "the corpus group alone: %+v", res.Groups)
	assert.Equal(t, retrieveCorpus, res.Groups[0].MatchedVia)
	corpusHit(t, res, law.Name)

	// A fixture that is no structure law changes nothing a reading
	// reads.
	stub := func(*proof.ProverEnv) (proof.Thm, *proof.Proof) { return nil, nil }
	fam := registry.NewFamily("zz_retrieve_readings_moves", nil)
	fam.Add(registry.ProofEntry{
		Name: "Plain", Build: registry.BuildSpec{Headline: "∀P:(bool → bool). ∀a:bool. P(a) ⇒ P(a) ∨ P(a)", Fn: stub},
	})
	res = retrieveGoal(t, e, info.ID, goal)
	require.Len(t, res.Groups, 1, "%+v", res.Groups)

	// A structure and its law move what the instance entries project
	// to, which is derived again in the background from the next
	// request: that request answers at once, its readings group marked
	// truncated and empty, and one after the derivation answers as
	// above.
	point := fam.DefineStructure(registry.DefEntry{
		Name: "Point", Const: "zz_rrm_point", Type: "A → bool",
		Equations: []string{"∀e:A. zz_rrm_point(e) ⇔ e = e"},
	})
	trivial, err := point.Statement("e = e").Text()
	require.NoError(t, err)
	fam.Add(registry.ProofEntry{Name: "Trivial", Build: registry.BuildSpec{Headline: trivial, Fn: stub}})
	res = retrieveGoal(t, e, info.ID, goal)
	require.Len(t, res.Groups, 2, "%+v", res.Groups)
	assert.Equal(t, retrieveCorpusReadings, res.Groups[1].MatchedVia)
	assert.True(t, res.Groups[1].Truncated)
	assert.Empty(t, res.Groups[1].Entries)
	registry.ProjectedFromInstances()
	res = retrieveGoal(t, e, info.ID, goal)
	require.Len(t, res.Groups, 1, "%+v", res.Groups)
}
