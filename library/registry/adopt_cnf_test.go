package registry

import (
	"testing"

	"github.com/stretchr/testify/require"
	"google.golang.org/protobuf/proto"

	"github.com/euc-ai/xugo/prover/proof"
)

// A family's member records are read from the blob it holds, and
// AdoptCNF replaces that blob: the records read after it are the
// adopted blob's.
func TestAdoptCNF_RecordsAreReadFromTheAdoptedBlob(t *testing.T) {
	blob := func(deps ...string) []byte {
		b, err := proto.Marshal(&proof.CNFCache{
			MemberDeps:         map[string]*proof.EntryList{"zz_adopt.Member": {Names: deps}},
			MemberCapabilities: map[string]*proof.CapabilityList{"zz_adopt.Member": {Names: deps}},
		})
		require.NoError(t, err)
		return b
	}
	f := &Family{Name: "zz_adopt", CNF: blob("zz_adopt.First")}
	require.Equal(t, []string{"zz_adopt.First"}, f.RecordedDeps()["zz_adopt.Member"])
	require.Equal(t, []string{"zz_adopt.First"}, f.RecordedCapabilities()["zz_adopt.Member"])
	require.NotNil(t, f.CNFStore())

	f.AdoptCNF(blob("zz_adopt.First", "zz_adopt.Second"))
	require.Equal(t, []string{"zz_adopt.First", "zz_adopt.Second"}, f.RecordedDeps()["zz_adopt.Member"])
	require.Equal(t, []string{"zz_adopt.First", "zz_adopt.Second"}, f.RecordedCapabilities()["zz_adopt.Member"])

	f.AdoptCNF(nil)
	require.Empty(t, f.RecordedDeps())
	require.Nil(t, f.CNFStore())
}
