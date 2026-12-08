package refuter

import (
	"fmt"
	"slices"

	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/clause"
	"github.com/euc-ai/xugo/utils"
)

func describeClauseProto(p *clause.DisjunctClauseProto) string {
	if p == nil {
		return "<nil concl => FClause>"
	}
	return fmt.Sprintf("clause(%d lits, %d univ)", len(p.GetLits()), len(p.GetUniv()))
}

type _ProtoSerializeContext struct {
	isInitClause func(*Clause) bool
	findInit     func(*Clause) *Clause
	pool         *ext.PoolBuilder // shared pool for the whole certificate
}

// proofStateProto serializes one completed refutation state into a self-contained
// certificate for that refuted subproof.
//
// Each proto node represents one finished refuted subproof, as the state's
// proof holds it:
//   - its target theorem is exactly state.proof.ClauseThm()
//   - its base construction is the proof's root: either a local deduce step or
//     a merge over child refuted subproofs
//   - the way from that base theorem to the target theorem is recorded
//     explicitly as replay steps, the proof's own
//
// The reconstructor executes the steps in the order written and searches for
// nothing.
func proofStateProto(state *_RefuteState, pool *ext.PoolBuilder) *RefuteStepProto {
	ctx := _ProtoSerializeContext{
		isInitClause: state.isInitClause,
		findInit:     state.findInitClause,
		pool:         pool,
	}
	return serializeRefuteState(state, ctx)
}

// serializeRefuteState emits the certificate for a single refuted subproof.
//
// A serialized node always records:
// - the exact target hypothesis boundary of the subproof
// - an explicit replay script from the node's base theorem to that target
//
// Then it records one of two base constructions:
//   - Deduce: the root itself is a local refuted deduce step, so the base theorem
//     is reconstructable directly from ClauseThmProto.
//   - Merge: the base theorem is obtained by recursively reconstructing each child
//     subproof, whose theorem lists its divided clause, and then applying
//     division.Merge.
//
// A merge child is serialized from its own _RefuteState, the merge root's
// sub-state: the state carries the exact final theorem of that subproblem,
// and its certificate stands on its own.
func serializeRefuteState(
	state *_RefuteState,
	ctx _ProtoSerializeContext,
) *RefuteStepProto {
	targetThm := state.proof.ClauseThm()
	protoNode := &RefuteStepProto{
		Hyps:   serializeHypClauses(targetThm, ctx.pool),
		Replay: buildReplayProto(state, ctx),
	}

	switch root := state.proof.Root().(type) {
	case *_DeduceStep:
		Assert(root.clauseThm.IsRefuted())
		protoNode.Step = &RefuteStepProto_Deduce{Deduce: &DeduceProofProto{
			LocalStep: clause.SerializeClauseThm(root.clauseThm, ctx.pool),
		}}

	case *_MergeStep:
		dividedClausesProto := make([]*clause.DisjunctClauseProto, len(root.division.DividedClauses))
		for i, c := range root.division.DividedClauses {
			dividedClausesProto[i] = clause.SerializeClause(c, ctx.pool)
		}

		childProofs := make([]*RefuteStepProto, len(root.states))
		for i, childState := range root.states {
			childCtx := _ProtoSerializeContext{
				isInitClause: childState.isInitClause,
				findInit:     childState.findInitClause,
				pool:         ctx.pool,
			}
			childProofs[i] = serializeRefuteState(childState, childCtx)
		}

		protoNode.Step = &RefuteStepProto_Merge{Merge: &MergeProofProto{
			DivisibleClause: clause.SerializeClause(root.division.DivisibleClause, ctx.pool),
			DividedClauses:  dividedClausesProto,
			Children:        childProofs,
		}}

	default:
		panic("Wrong proof root type.")
	}

	return protoNode
}

// serializeHypClauses records only the hypothesis boundary of a theorem.
//
// The target theorem of a refuted subproof may have arbitrarily many hyps, so we
// intentionally serialize just its shape here instead of trying to serialize it
// as a directly reconstructable ClauseThmProto.
func serializeHypClauses(t *ClauseThm, pool *ext.PoolBuilder) []*clause.DisjunctClauseProto {
	hyps := make([]*clause.DisjunctClauseProto, 0, t.NumHyps())
	for h := range t.HypClauseIter() {
		hyps = append(hyps, clause.SerializeClause(h, pool))
	}
	return hyps
}

// buildReplayProto writes the replay script that takes the base theorem of
// this refuted subproof (replayStartTheorem) to its final theorem: the
// deduce steps the proof was built through, in the order the builder
// applied them (_Proof.replay). Each is a Derive(step): DeriveHypFrom
// removes one current hypothesis and puts the step's hypotheses in its
// place.
//
// The script is the proof's own derivation, not one found again here: for
// a proof built from a cached one it is the cached proof's steps and then
// the state's. It is replayed as it is written, and the theorem it reaches
// must have the final theorem's hypotheses, which is asserted. The
// reconstructor will later execute exactly these steps, in order.
func buildReplayProto(
	state *_RefuteState,
	ctx _ProtoSerializeContext,
) []*ReplayStepProto {
	targetThm := state.proof.ClauseThm()
	targetByKey := make(map[ClauseKey]*Clause, targetThm.NumHyps())
	for h := range targetThm.HypClauseIter() {
		targetByKey[h.Key()] = h
	}

	currentThm := replayStartTheorem(state)
	deriveSteps := state.proof.Replay()
	replay := make([]*ReplayStepProto, 0, len(deriveSteps))
	for _, step := range deriveSteps {
		currentThm = currentThm.DeriveHypFrom(step)
		replay = append(replay, &ReplayStepProto{
			Step: &ReplayStepProto_Derive{
				Derive: clause.SerializeClauseThm(step, ctx.pool),
			},
		})
	}

	currentThm = currentThm.AlignHyps(func(c *Clause) *Clause {
		if target := targetByKey[c.Key()]; target != nil {
			return target
		}
		if initClause := ctx.findInit(c); initClause != nil {
			return initClause
		}
		return c
	})

	Assert(currentThm.NumHyps() == targetThm.NumHyps())
	for h := range currentThm.HypClauseIter() {
		Assert(targetByKey[h.Key()] != nil)
	}
	return replay
}

// replayStartTheorem returns the base theorem from which the replay script
// of a refuted subproof starts: the root's own theorem. For a deduce root
// that is its local step. For a merge root it is division.Merge of the
// sub-states' final theorems, each of which lists its divided clause; the
// reconstructor rebuilds it by the same merge from the children's
// certificates, so the base is replayed by sound operations and never
// restored from raw data.
func replayStartTheorem(state *_RefuteState) *ClauseThm {
	switch root := state.proof.Root().(type) {
	case *_DeduceStep:
		Assert(root.clauseThm.IsRefuted())
		return root.clauseThm

	case *_MergeStep:
		childrenThms := make([]*ClauseThm, len(root.states))
		for i, childState := range root.states {
			childThm := childState.proof.ClauseThm()
			dividedClause := root.division.DividedClauses[i]
			Assert(childThm.HasHypClause(dividedClause))
			childrenThms[i] = childThm
		}
		return root.division.Merge(childrenThms)

	default:
		panic("Wrong proof root type.")
	}
}

type _ProtoProofReconstructor struct {
	reader *ext.PoolReader
}

func newProtoProofReconstructor(reader *ext.PoolReader) *_ProtoProofReconstructor {
	return &_ProtoProofReconstructor{reader: reader}
}

// deserializeTargetHyps reconstructs the exact target hypothesis boundary stored
// in proto and returns both:
// - the sorted slice of target clauses
// - a key lookup used during alignment/validation
//
// The stored target is theorem shape information only; it does not itself claim
// that the theorem has been proved. The actual proof comes from replaying the
// base construction plus the explicit replay script.
func deserializeTargetHyps(
	node *RefuteStepProto,
	reader *ext.PoolReader,
) ([]*Clause, map[ClauseKey]*Clause) {
	targetHyps := utils.MapSlice(
		node.Hyps,
		func(h *clause.DisjunctClauseProto) *Clause {
			return clause.DeserializeClause(h, reader)
		},
	)
	slices.SortFunc(targetHyps, func(c0, c1 *Clause) int {
		return c0.Term().Compare(c1.Term())
	})

	targetByKey := make(map[ClauseKey]*Clause, len(targetHyps))
	for _, h := range targetHyps {
		targetByKey[h.Key()] = h
	}
	return targetHyps, targetByKey
}

// theorem reconstructs the exact theorem certified by one proto node.
//
// Reconstruction is deliberately mechanical:
// 1. Rebuild the node's base theorem.
//   - Deduce nodes deserialize their local refuted deduce step.
//   - Merge nodes recursively reconstruct child subproof theorems, each of
//     which lists its divided clause, and apply Merge.
//
// 2. Execute the explicit replay script in order.
//   - Derive steps replay a serialized local deduce theorem.
//   - Weaken steps, which a stored certificate may hold, add back a target
//     hypothesis explicitly.
//     3. Align the resulting hypothesis clauses to the exact target clause objects
//     recorded in proto, then assert exact target-shape equality.
//
// The reconstructor never searches the graph, never does last-wins clause lookup
// and never infers a missing occurrence theorem boundary. All of that choice is
// already baked into the serialized replay script.
func (r *_ProtoProofReconstructor) theorem(node *RefuteStepProto) *ClauseThm {
	targetHyps, targetByKey := deserializeTargetHyps(node, r.reader)

	var currentThm *ClauseThm
	switch step := node.Step.(type) {
	case *RefuteStepProto_Deduce:
		currentThm = clause.DeserializeClauseThm(step.Deduce.LocalStep, r.reader)
		if currentThm == nil {
			panic(fmt.Sprintf("DeserializeClauseThm returned nil for deduce base step "+
				"(%s concl): the recorded inference recipe did not reproduce the thm "+
				"(stale recipe).",
				describeClauseProto(step.Deduce.LocalStep.GetConcl())))
		}

	case *RefuteStepProto_Merge:
		childrenThms := make([]*ClauseThm, len(step.Merge.Children))
		divisibleClause := clause.DeserializeClause(step.Merge.DivisibleClause, r.reader)
		for i, child := range step.Merge.Children {
			dividedClause := clause.DeserializeClause(step.Merge.DividedClauses[i], r.reader)
			childThm := r.theorem(child)
			Assert(childThm.HasHypClause(dividedClause))
			childrenThms[i] = childThm
		}
		division := divisibleClause.Division()
		if division == nil {
			// Bool ground var case split: the divisible clause is a synthetic
			// tautology Or(b, ¬b) that has no component-based division.
			// Reconstruct via BoolVarDivision from the first divided clause.
			lits := clause.DeserializeClause(step.Merge.DividedClauses[0], r.reader).Lits()
			Assert(len(lits) == 1)
			b, ok := lits[0].AsVar()
			Assert(ok && ext.IsBool(b))
			division = clause.BoolVarDivision(b)
		}
		currentThm = division.Merge(childrenThms)

	default:
		panic("Wrong node type.")
	}

	for replayIdx, replayStep := range node.Replay {
		switch step := replayStep.Step.(type) {
		case *ReplayStepProto_Derive:
			derived := clause.DeserializeClauseThm(step.Derive, r.reader)
			if derived == nil {
				panic(fmt.Sprintf("DeserializeClauseThm returned nil at replay[%d] "+
					"(%s concl): the recorded inference recipe did not reproduce the thm "+
					"(stale recipe).",
					replayIdx, describeClauseProto(step.Derive.GetConcl())))
			}
			currentThm = currentThm.DeriveHypFrom(derived)
		case *ReplayStepProto_Weaken:
			currentThm = currentThm.AddHyps(
				clause.DeserializeClause(step.Weaken, r.reader))
		default:
			panic("Wrong replay step type.")
		}
	}

	currentThm = currentThm.AlignHyps(func(c *Clause) *Clause {
		if target := targetByKey[c.Key()]; target != nil {
			return target
		}
		return c
	})

	Assert(currentThm.NumHyps() == len(targetHyps))
	for h := range currentThm.HypClauseIter() {
		Assert(targetByKey[h.Key()] != nil)
	}

	return currentThm
}

// ReconstructCNFProofNode rebuilds the final CNF refutation theorem from the
// root certificate node.
//
// The returned theorem should alpha-equal refuter.refutedCNFClauseThm. All
// proof search has already happened before serialization; reconstruction is just
// trusted replay of the explicit certificate.
func ReconstructCNFProofNode(
	node *RefuteStepProto,
	reader *ext.PoolReader,
) *ClauseThm {
	reconstructor := newProtoProofReconstructor(reader)
	return reconstructor.theorem(node)
}
