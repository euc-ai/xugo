package serve

import (
	"testing"

	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/prover/proof"
	"github.com/euc-ai/xugo/prover/solver/omega"
	"github.com/stretchr/testify/require"
)

// TestStructureBundle_PowerDefinitions: the structure ring is handed
// every definition whose value is a monoid power — the polynomials'
// among them — and none is a root of the capability: a proof depends on
// one by its own cite, where a step reads a power through it.
func TestStructureBundle_PowerDefinitions(t *testing.T) {
	InstallNatBundle()
	InstallStructureRingBundle()
	t.Cleanup(func() {
		omega.SetStructureRingLaws(nil)
		omega.SetStructureInstances(nil)
		omega.SetModulusLaws(nil)
		omega.SetNatLemmaBundle(nil)
	})
	laws := omega.InstalledStructureRingLaws()
	require.NotNil(t, laws)
	var names []string
	for _, d := range laws.PowerDefinitions {
		names = append(names, d.Entry)
	}
	t.Logf("power definitions: %v", names)
	require.Contains(t, names, polynomial.PolynomialPowDef.Entry().Name)
	capability, ok := proof.DependencyCapabilitySnapshot()[proof.CapabilityArithStructure]
	require.True(t, ok)
	for _, key := range entryKeys(polynomial.PolynomialPowDef) {
		require.NotContains(t, capability.Roots, key, "the polynomials' power is a root of the capability")
	}
}
