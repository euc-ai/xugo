package gates

import (
	"encoding/json"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/library/registry"

	"github.com/stretchr/testify/require"
)

func TestProofLinkInventoryRequiresExactRestoration(t *testing.T) {
	parent := linkInventory{Digest: "same", Omitted: map[string]string{"a.One": "x/a", "b.Two": "x/b"}}
	full := map[string]bool{"x/a": true}
	worker := linkInventory{Digest: "same", Omitted: map[string]string{"b.Two": "x/b"}}
	require.NoError(t, parent.check(worker, full))
	changed := worker
	changed.Stated = []core.PropKey{"wrong"}
	require.Error(t, parent.check(changed, full))
	require.Error(t, parent.check(parent, full))
	require.Error(t, parent.check(linkInventory{Digest: "same"}, full))
	require.Error(t, parent.check(linkInventory{Digest: "stale", Omitted: worker.Omitted}, full))
	require.Error(t, parent.check(linkInventory{Digest: "same", Omitted: map[string]string{"b.Two": "x/a"}}, full))
}

func TestSourceVerdictRequiresOneRegeneratedProgramPerProof(t *testing.T) {
	want := map[string]string{"a.One": "key"}
	start := `{"entry":"a.One","key":"key","state":"started"}` + "\n"
	ok := `{"entry":"a.One","key":"key","state":"ok","roots":1,"bytes":7}` + "\n"
	fail := `{"entry":"a.One","key":"key","state":"fail"}` + "\n"
	for _, tail := range []string{ok, fail} {
		got, err := replayVerdicts([]byte(start+tail), want)
		require.NoError(t, err)
		require.Equal(t, "key", got["a.One"].Key)
	}
	missing := `{"entry":"a.One","key":"key","state":"ok"}`
	for _, log := range []string{"", start, start + missing, ok, start + start, start + ok + ok, start + ok + fail, start + "{"} {
		_, err := replayVerdicts([]byte(log), want)
		require.Error(t, err, log)
	}
	for _, wrong := range []map[string]string{{"b.Two": "key"}, {"a.One": "old"}, {"a.One": "key", "b.Two": "two"}} {
		_, err := replayVerdicts([]byte(start+ok), wrong)
		require.Error(t, err)
	}
}

func TestStatementIndexChecksEveryCandidate(t *testing.T) {
	member, ok := registry.ByName("list.AppendAssoc")
	require.True(t, ok)
	other, ok := registry.ByName("nat_arith.AddSym")
	require.True(t, ok)
	stmt := member.Statement().Prop
	key := stmt.AlphaKey()
	// Put a different statement in the same bucket. The last entry
	// has no statement cell and would panic if the lookup read it.
	lookup := indexedStatements([]*registry.ProofEntry{other, member, {}}, []core.PropKey{key, key, "unused"})
	require.Equal(t, []*registry.ProofEntry{member}, lookup(stmt))
	require.True(t, lookup.contains(stmt))
	require.False(t, exceptSelf(lookup.contains, stmt)(stmt))
	require.False(t, indexedStatements([]*registry.ProofEntry{other}, []core.PropKey{key}).contains(stmt))
}

func TestStatementIndexBoundToInventory(t *testing.T) {
	// Exercise the transport with one real key. The other entries share
	// an unused bucket so the test needs no full-corpus statement pass.
	entries := registry.All()
	require.Greater(t, len(entries), 1)
	keys := make([]core.PropKey, len(entries))
	for i := range keys {
		keys[i] = "unused"
	}
	stmt := entries[0].Statement().Prop
	keys[0] = stmt.AlphaKey()
	digest := registryDigest(keys)
	encode := func(keys []core.PropKey) []byte {
		data, err := json.Marshal(linkInventory{Digest: digest, Stated: keys})
		require.NoError(t, err)
		return data
	}
	data := encode(keys)
	lookup, err := readStatementIndex(data, digest)
	require.NoError(t, err)
	require.Equal(t, []*registry.ProofEntry{entries[0]}, lookup(stmt))
	_, err = readStatementIndex(data, "stale")
	require.Error(t, err)
	_, err = readStatementIndex(data[:len(data)/2], digest)
	require.Error(t, err)
	_, err = readStatementIndex(encode(keys[1:]), digest)
	require.Error(t, err)
	keys[0], keys[1] = keys[1], keys[0]
	_, err = readStatementIndex(encode(keys), digest)
	require.Error(t, err)
}
