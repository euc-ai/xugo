package authoring

import (
	"testing"

	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
	"github.com/stretchr/testify/require"
)

// zzWrapper stands for a chapter's generated theorem wrapper: a name for
// the entry it wraps, with no statement of its own.
type zzWrapper struct{ entry *registry.ProofEntry }

func (w zzWrapper) Entry() *registry.ProofEntry { return w.entry }
func (w zzWrapper) DepName() string             { return w.entry.Name }

// A wrapper is read as the entry it wraps, in the law's place and in an
// instance's: the reading is the one its entries give. proof.Read alone
// keeps the wrapper, and its reading is another value.
func TestRead_AWrapperIsReadAsTheEntryItWraps(t *testing.T) {
	law := &registry.ProofEntry{Name: "zz_read.Law"}
	instance := &registry.ProofEntry{Name: "zz_read.Instance"}
	second := &registry.ProofEntry{Name: "zz_read.Second"}
	want := proof.Read(law, instance)

	require.Equal(t, want, Read(zzWrapper{law}, instance))
	require.Equal(t, want, Read(law, zzWrapper{instance}))
	require.Equal(t, want, Read(zzWrapper{law}, zzWrapper{instance}))
	require.Equal(t, proof.Read(law, instance, second), Read(zzWrapper{law}, instance, zzWrapper{second}))

	require.NotEqual(t, want, proof.Read(zzWrapper{law}, instance))
}
