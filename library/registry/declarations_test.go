package registry

import (
	"testing"

	"github.com/stretchr/testify/require"
)

func TestOmittedProofCannotBeServedAsAxiom(t *testing.T) {
	f := NewFamily("zz_declarations", nil)
	spec := BuildSpec{Headline: "∀a:bool. a ⇒ a", declaration: true}
	e := f.Add(ProofEntry{Name: "Member", Build: spec})
	require.True(t, e.ProofOmitted())
	require.True(t, e.DepsRecorded())
	require.False(t, e.ServedAsAxiom())
	require.NotNil(t, e.UncachedStatement().Prop)
	require.PanicsWithValue(t, "proof registry: "+e.Name+" has no body in this binary; link the worker for "+f.Name,
		func() { e.Build.Fn(nil) })
	require.Panics(t, func() { f.Add(ProofEntry{Name: "Bad", Build: spec, Deps: []EntryLike{e}}) })
	spec.Fn = statementStub.Fn
	require.Panics(t, func() { f.Add(ProofEntry{Name: "Ambiguous", Build: spec}) })
}
