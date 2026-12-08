/**
 * File: proof.go
 *
 * A refutation state's proof, and the roots a proof is built from.
 *
 * - _Proof: the root, the deduce steps taken from the root's theorem, and
 *   the final theorem they reach
 * - _ProofRoot: what the search hands setProof
 *   - _DeduceStep: a clause theorem the state deduced
 *   - _MergeStep: the merge of the refutations of a division's sub-states
 *   - _ProofCache: a proof a state of the same search has finished
 */

package refuter

import (
	"sync"

	"github.com/euc-ai/xugo/ext/clause"
)

// _Proof is the refutation of one state: the root it starts from, the
// deduce steps that take the root's theorem to the final theorem, and the
// final theorem, whose hypotheses are all initial clauses of the state.
//
// A proof is filled once, by setProof under the write lock, and is not
// modified after that: the search's cache shares it with the other states
// of the search.
type _Proof struct {
	// A deduce step or a merge step. A proof built from a cached one has
	// the cached proof's root.
	root _ProofRoot

	// The final theorem. It's always a refuted thm which conclusion is ⊥.
	clauseThm *ClauseThm

	// The deduce steps that take the root's own theorem to clauseThm, in the
	// order they are applied (ClauseThm.DeriveHypFrom): a deduce root's
	// theorem is its step, a merge root's the merge of its sub-states'
	// theorems. A proof built from a cached one keeps the cached proof's
	// steps and adds its state's after them. The certificate of the proof
	// is written from this list.
	replay []*ClauseThm

	sync.RWMutex
}

func emptyProof() *_Proof { return &_Proof{} }

func (p *_Proof) Root() _ProofRoot {
	p.RLock()
	defer p.RUnlock()
	Assert(p.clauseThm != nil)
	return p.root
}

func (p *_Proof) ClauseThm() *ClauseThm {
	p.RLock()
	defer p.RUnlock()
	return p.clauseThm
}

func (p *_Proof) Replay() []*ClauseThm {
	p.RLock()
	defer p.RUnlock()
	return p.replay
}

// finished returns the root, the steps and the final theorem of a proof
// that has been built. None of the three is modified after the build, so
// the caller reads them holding no lock on the proof.
func (p *_Proof) finished() (_ProofRoot, []*ClauseThm, *ClauseThm) {
	p.RLock()
	defer p.RUnlock()
	Assert(p.root != nil && p.clauseThm != nil)
	return p.root, p.replay, p.clauseThm
}

// _ProofRoot is what a state's proof is built from, as the search hands it
// to setProof: a refuted step the state deduced (*_DeduceStep), the merge of
// its sub-states' refutations (*_MergeStep), or a proof a state of the same
// search has finished (*_ProofCache), whose root and steps the new proof
// takes over.
type _ProofRoot interface{ proofRoot() }

// Deduce step from either factoring or resolution.
type _DeduceStep struct{ clauseThm *ClauseThm }

func makeDeduceStep(clauseThm *ClauseThm) *_DeduceStep {
	Assert(clauseThm != nil && clauseThm.NumHyps() <= 2)
	return &_DeduceStep{clauseThm: clauseThm}
}

func (*_DeduceStep) proofRoot() {}

// _MergeStep is the merge of a division: the refutations of the sub-states,
// one for each divided clause, combined into a refutation of the state that
// divided.
type _MergeStep struct {
	// The theorem produced by merging the sub-states' theorems
	clauseThm *ClauseThm

	// How the clause was divided: the divisible clause, the divided clauses
	// and the merge function
	division *clause.ClauseDivision

	// The refuted state of each divided clause, in the order of
	// division.DividedClauses
	states []*_RefuteState
}

func makeMergeStep(
	clauseThm *ClauseThm,
	division *clause.ClauseDivision,
	states []*_RefuteState) *_MergeStep {
	n := len(division.DividedClauses)
	// For bool ground var split (i.e. b₀ = ⊤ ∨ b₀ = ⊥),
	// RefutingThm has n hyps (no divisible clause hypothesis).
	// For regular clause divisions, RefutingThm has n+1 hyps.
	Assert(
		clauseThm != nil &&
			clauseThm.IsRefuted() &&
			division != nil &&
			len(states) == n &&
			(division.RefutingThm.NumHyps() == n+1 ||
				division.RefutingThm.NumHyps() == n))
	return &_MergeStep{
		clauseThm: clauseThm,
		division:  division,
		states:    states}
}

func (*_MergeStep) proofRoot() {}

// A finished proof, handed to setProof for another state to be built from.
type _ProofCache struct{ proof *_Proof }

func makeProofCache(p *_Proof) *_ProofCache { return &_ProofCache{p} }

func (*_ProofCache) proofRoot() {}
