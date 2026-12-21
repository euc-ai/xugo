package gates

import (
	"encoding/json"
	"fmt"
	"os"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/library/registry"
)

// The force boundary and the certificate checks must see the same
// statements. The latter also need the identity of each matching entry.
type statementLookup func(core.Prop) []*registry.ProofEntry

func (lookup statementLookup) contains(p core.Prop) bool {
	return len(lookup(p)) != 0
}

func familyStatements(t *testing.T) statementLookup {
	t.Helper()
	if *indexPath == "" && *indexDigest == "" {
		return fullStatements()
	}
	data, err := os.ReadFile(*indexPath)
	if err != nil {
		t.Fatal(err)
	}
	lookup, err := readStatementIndex(data, *indexDigest)
	if err != nil {
		t.Fatal(err)
	}
	return lookup
}

// The expected digest comes from the parent after the worker has
// independently read and checked every statement. Recompute it against
// this process's native registrations before using the ordered keys.
func readStatementIndex(data []byte, want string) (statementLookup, error) {
	var inv struct {
		Digest string
		Stated []core.PropKey
	}
	if err := json.Unmarshal(data, &inv); err != nil {
		return nil, fmt.Errorf("reading statement index: %w", err)
	}
	entries := registry.All()
	if len(inv.Stated) != len(entries) {
		return nil, fmt.Errorf("statement index covers %d of %d registrations", len(inv.Stated), len(entries))
	}
	if want == "" || inv.Digest != want || registryDigest(inv.Stated) != want {
		return nil, fmt.Errorf("statement index does not match verified inventory %q", want)
	}
	return indexedStatements(entries, inv.Stated), nil
}

// Alpha keys of the stated propositions select candidates. Distinct
// statements can share a key, so compare every candidate in its bucket.
func indexedStatements(entries []*registry.ProofEntry, keys []core.PropKey) statementLookup {
	buckets := make(map[core.PropKey][]*registry.ProofEntry, len(entries))
	for i, e := range entries {
		buckets[keys[i]] = append(buckets[keys[i]], e)
	}
	return func(p core.Prop) []*registry.ProofEntry {
		var matches []*registry.ProofEntry
		for _, e := range buckets[p.AlphaKey()] {
			if e.Statement().Prop.AlphaEquals(p) {
				matches = append(matches, e)
			}
		}
		return matches
	}
}
