/**
 * File: proof_builder.go
 *
 * The proof builder fills a state's proof from the root the search hands
 * setProof: it takes the root's theorem to one whose hypotheses are all
 * initial clauses of the state, by the state's own deduction records, and
 * keeps the steps it takes.
 */

package refuter

import (
	"slices"

	"github.com/euc-ai/xugo/utils"
)

// _ProofContext provides the necessary context for building proofs.
// It abstracts away the details of the refutation state.
type _ProofContext struct {
	isOrigInitClause   func(*Clause) bool
	isAssumptionClause func(*Clause) bool
	isInitClause       func(*Clause) bool
	findInitClause     func(*Clause) *Clause
	lookUpDeduceStep   func(*Clause) *_DeduceStep
}

// _ProofBuilder builds a state's proof from a root.
type _ProofBuilder struct {
	// Context for determining clause types
	_ProofContext

	// The proof being built
	proof *_Proof
}

// newProofBuilder creates a new ProofBuilder with the given context.
func newProofBuilder(
	ctx _ProofContext,
	proof *_Proof,
) *_ProofBuilder {
	return &_ProofBuilder{
		_ProofContext: ctx,
		proof:         proof,
	}
}

// build fills the proof from the given root.
// This method assumes that the caller holds the lock on b.proof.
func (b *_ProofBuilder) build(root _ProofRoot) {
	if b.proof.root != nil {
		Assert(b.proof.clauseThm != nil)
		return
	}

	// Take the root, and the theorem the derivation starts from
	b.initializeRoot(root)

	// Take that theorem to the state's initial clauses, by the state's own
	// records
	b.computeFinalThm()

	// Align hypotheses with initial clauses
	b.alignHypotheses()
}

// initializeRoot gives the proof its root and the theorem computeFinalThm
// starts from. A step the state deduced and a merge it made are roots
// themselves, and their theorems the start. A cached proof gives its root,
// its final theorem as the start, and the steps that reach that theorem
// from the root's own.
func (b *_ProofBuilder) initializeRoot(root _ProofRoot) {
	switch root := root.(type) {
	case *_DeduceStep:
		b.proof.root = root
		b.proof.clauseThm = root.clauseThm
	case *_MergeStep:
		b.proof.root = root
		b.proof.clauseThm = root.clauseThm
	case *_ProofCache:
		b.proof.root, b.proof.replay, b.proof.clauseThm = root.proof.finished()
	default:
		panic("Unknown proof root type")
	}
}

// alignHypotheses aligns the final theorem's hypotheses with the exact initial clauses.
func (b *_ProofBuilder) alignHypotheses() {
	if b.proof.clauseThm == nil {
		return
	}

	// Align hypotheses with exact initial clauses from the context
	b.proof.clauseThm = b.proof.clauseThm.AlignHyps(b.findInitClause)
}

// computeFinalThm takes the theorem the proof was initialized with to the
// theorem whose hypotheses are all initial clauses of the state, and adds
// the steps it takes to the proof's replay. The starting theorem is a
// deduce root's step, a merge root's merged theorem, or the final theorem
// of a cached proof.
//
// A hypothesis that is not initial is discharged by the state's own
// record of it, and by nothing else. The state has one: the hypotheses of
// a step it found and of a merge it made are clauses it holds, and a
// cached proof is served to it only where it holds every hypothesis of
// the proof's theorem (checkCache). Its records rest on its records and
// its initial clauses alone, each written after the ones it rests on, so
// the derivation ends at initial clauses. A cached proof's steps are kept
// as they are and none is read for a hypothesis: they are the derivations
// of other states, from clauses those states were given.
func (b *_ProofBuilder) computeFinalThm() {
	currentThm := b.proof.clauseThm
	Assert(currentThm != nil && currentThm.IsRefuted())

	appearedThms := make(utils.Set[PropKey])
	var steps []*ClauseThm
	for {
		thmKey := currentThm.AlphaKey()
		if appearedThms.Has(thmKey) {
			panic("Cycle detected in proof derivation")
		}
		appearedThms.Add(thmKey)

		var step *_DeduceStep
		for h := range currentThm.HypClauseIter() {
			if !b.isInitClause(h) {
				step = b.lookUpDeduceStep(h)
				Assert(step != nil)
				break
			}
		}
		if step == nil {
			break
		}
		currentThm = currentThm.DeriveHypFrom(step.clauseThm)
		steps = append(steps, step.clauseThm)
	}

	b.proof.clauseThm = currentThm
	// The cached proof's list is shared with the cache: the state's steps
	// go on a copy.
	b.proof.replay = append(slices.Clone(b.proof.replay), steps...)
}
