package registry

import (
	"testing"

	"github.com/euc-ai/xugo/prover/proof"
	"github.com/stretchr/testify/require"
	"google.golang.org/protobuf/proto"
)

func TestVerifiedRecords(t *testing.T) {
	encode := func(names ...string) []byte {
		b, err := proto.Marshal(&proof.CNFCache{
			RecordedMembers:    []string{"a"},
			MemberDeps:         map[string]*proof.EntryList{"a": {Names: names}},
			MemberCapabilities: map[string]*proof.CapabilityList{"a": {}},
			MemberUnfolds:      map[string]*proof.EntryList{"a": {Names: []string{"d"}}},
		})
		require.NoError(t, err)
		return b
	}
	blob := append(encode("first"), 0x48, 1) // unknown field
	blob = append(blob, encode("z", "b")...)
	view := decodeRecords(blob)
	require.Empty(t, view.RecordedMembers)
	require.Equal(t, []string{"z", "b"}, view.MemberDeps["a"].Names)
	f := &Family{CNF: blob}
	f.PreloadVerifiedRecords()
	require.Equal(t, []string{"b", "z"}, f.RecordedDeps()["a"])
	require.Contains(t, f.RecordedCapabilities(), "a")
	require.NotContains(t, f.RecordedCapabilities(), "b")
	require.Equal(t, []string{"d"}, f.RecordedUnfolds()["a"])
	store := f.CNFStore()
	require.NotNil(t, store)
	f.AdoptCNF(encode("new"))
	require.Equal(t, []string{"new"}, f.RecordedDeps()["a"])
	require.NotSame(t, store, f.CNFStore())
	f.AdoptCNF(nil)
	f.PreloadVerifiedRecords()
	require.Empty(t, f.RecordedDeps())
	require.Nil(t, f.CNFStore())
	for _, bad := range [][]byte{{0}, {0x0a, 2, 0}, {0x2a, 1, 0xff}} {
		require.Panics(t, func() { decodeRecords(bad) })
	}
	// A malformed nested certificate must fail the inventory decode
	// even though the field length itself is valid.
	f.AdoptCNF([]byte{0x0a, 1, 0xff})
	require.Panics(t, func() { f.RecordedDeps() })
	require.Panics(t, func() { f.CNFStore() })
}
