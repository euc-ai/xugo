/**
 * File: proof_validator.go
 *
 * The check a built proof passes before its state keeps it and the search's
 * cache shares it.
 */

package refuter

import (
	"fmt"
)

// validate checks the theorem of a built proof against the proof's state:
// it is refuted, and each of its hypotheses is an initial clause of the
// state, an original clause or an assumed one and not both, with the body
// of that clause.
// This method assumes that the caller holds the lock on the proof.
func (v *_ProofContext) validate(proof *_Proof) error {
	clauseThm := proof.clauseThm
	if clauseThm == nil || !clauseThm.IsRefuted() {
		return fmt.Errorf("proof theorem is not refuted")
	}

	for h := range clauseThm.HypClauseIter() {
		initClause := v.findInitClause(h)
		if initClause == nil {
			return fmt.Errorf("hypothesis is not an initial clause: %v", h)
		}
		if v.isOrigInitClause(h) && v.isAssumptionClause(h) {
			return fmt.Errorf("hypothesis is both an original clause and an assumed one: %v", h)
		}
		if !h.Term().AlphaEquals(initClause.Term()) {
			return fmt.Errorf("hypothesis body does not match initial clause body")
		}
	}

	return nil
}
