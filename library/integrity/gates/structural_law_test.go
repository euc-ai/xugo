package gates

import (
	"testing"

	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

// TestStructuralEntriesAreRules checks what a chapter may declare a
// structural law (registry.ProofEntry.Structural): a proved theorem
// whose statement reads as a rule, that is, a conclusion judging a
// constructed term, with every bound variable in it, and whose
// antecedents with the same predicate judge parts of that term.
func TestStructuralEntriesAreRules(t *testing.T) {
	perFamily := map[string]int{}
	for _, e := range registry.All() {
		if !e.Structural {
			continue
		}
		perFamily[e.Family().Name]++
		if e.ServedAsAxiom() {
			t.Errorf("%s: a card or the postulate is no structural law — a rule rests on a proof", e.Name)
			continue
		}
		fault, declared := proof.StructuralLawFault(e.Name)
		if !declared {
			t.Errorf("%s: marked Structural but not declared to the prover", e.Name)
			continue
		}
		if fault != nil {
			t.Errorf("%s: %v", e.Name, fault)
		}
	}
	for fam, n := range perFamily {
		t.Logf("structural laws: %s declares %d", fam, n)
	}
}
