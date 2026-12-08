// emit_hypothesis_verbs.go — the Argument verbs that read ONE resident
// fact, rendered from the ministeps they record:
//
//   - a.Unfolded(fact, <c's definition>): an assert whose claim child is one
//     def_expand of c that closes it, the claim what a hypothesis of the
//     assert's goal states once c is opened in it (derive.go Unfolded;
//     the session's `def_expand {const, hyp_index}`);
//   - a.Conjuncts(fact, labels…): a run of asserts down the continuation
//     spine, one per flat conjunct of a resident conjunction in its
//     order — of a membership in a set-builder, its reading's
//     (proof.FactConjuncts) — each claim child a `By(Normalized, fact)`
//     leaf whose one premise is that fact; a conjunct resident when its
//     turn comes has no assert, the verb binding it to the hypothesis
//     that states it (derive.go Conjuncts; the session's
//     `split_conj {hyp_index}`).
//
// Both records are asserts, so the Derive block reads them as its Haves
// (collectAssertStaircase, haveHandleIdents) and renders them as the
// verbs (renderDeriveStatements → renderFactVerb). The fact a verb reads
// is the Go value of the statement that introduced it in the block, a
// Given branch's or a Law door's handle, or the machine spelling
// `ResidentHyp(<statement>)`.
//
// One a.Conjuncts the rendering writes of its own, with no record
// behind it: above a step that splits the conjunction a statement of
// the block stated, so that the conjuncts read below the step are
// values of the block (partsReadOf).

package emit

import (
	"fmt"
	"slices"
	"strings"

	"google.golang.org/protobuf/proto"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/prover/proof"
)

// _UnfoldedFact is what an a.Unfolded record opened: the hypothesis, by
// index in the assert's goal, and the constant's name.
type _UnfoldedFact struct {
	hypIndex  int
	constName string
}

// _ConjunctsRun is an a.Conjuncts record: its asserts in the
// conjunction's order, the conjunction by index in the first assert's
// goal, and the premise of the first claim's By, which names it.
// conjunct[k] is the place in the conjunction of the conjunct steps[k]
// asserts — the index of the fact the verb returns for it — and labels
// every flat conjunct, a resident one that has no assert included: the
// verb takes a label for each.
type _ConjunctsRun struct {
	steps    []*proof.StepProto
	conjunct []int
	hypIndex int
	premise  *proof.ByPremiseProto
	labels   []core.Prop
}

// planHypothesisVerbs finds, in every section, the records of
// a.Unfolded (unfoldedAt) and a.Conjuncts (conjunctsRunAt) before the
// symbol passes run: neither prints the claims it asserts. Rendering
// only: the steps are untouched.
func (e *_Emitter) planHypothesisVerbs() {
	e.unfolded = map[*proof.StepProto]_UnfoldedFact{}
	e.conjuncts = map[*proof.StepProto]*_ConjunctsRun{}
	for _, s := range e.sections {
		e.reader = s.reader
		var visit func(n *msNode)
		visit = func(n *msNode) {
			if n == nil {
				return
			}
			if _, inRun := e.conjuncts[n.step]; !inRun {
				if run := e.conjunctsRunAt(n); run != nil {
					for _, step := range run.steps {
						e.conjuncts[step] = run
					}
				}
			}
			if u, ok := e.unfoldedAt(n); ok {
				e.unfolded[n.step] = u
			}
			for _, c := range n.children {
				visit(c)
			}
		}
		visit(e.foldFinallyTails(e.stepTree(s.detailedSteps)))
	}
}

// statementAssert reports whether n is an assert a Derive block reads
// as a statement of its own: two children, no Finally fold, neither a
// cite of an earlier section nor an obligation of an induction by a
// cited principle (collectAssertStaircase's guards).
func (e *_Emitter) statementAssert(n *msNode) (core.Prop, bool) {
	assert, isAssert := n.step.Step.(*proof.StepProto_Assert)
	if !isAssert || len(n.children) != 2 || n.finallyFold > 0 {
		return nil, false
	}
	if _, cited := e.sectionCites[n.step]; cited || e.byInductions[n.step] != nil || e.byInductionAsserts[n.step] {
		return nil, false
	}
	claim, _ := e.reader.Prop(assert.Assert)
	return claim, claim != nil
}

// unfoldedAt reads the record a.Unfolded makes off n: an assert whose
// claim child is one `def_expand` that closes it, the claim being what
// a hypothesis of the assert's goal states once that constant is opened
// in it (proof.UnfoldedHypothesis). That hypothesis is the fact; the
// first that fits is taken. An assert whose ∃ claim its continuation
// opens at once is an Obtain (obtainStrip), and stays one.
func (e *_Emitter) unfoldedAt(n *msNode) (_UnfoldedFact, bool) {
	claim, ok := e.statementAssert(n)
	if !ok || e.obtainStrip(n) != nil {
		return _UnfoldedFact{}, false
	}
	claimNode := n.children[0]
	unfold, isUnfold := claimNode.step.Step.(*proof.StepProto_DefExpand)
	if !isUnfold || len(claimNode.children) != 0 || claimNode.finallyFold > 0 {
		return _UnfoldedFact{}, false
	}
	ct := e.constAt(unfold.DefExpand)
	goal, _ := e.reader.Prop(n.step.Goal)
	if ct.IsZero() || goal == nil {
		return _UnfoldedFact{}, false
	}
	for i := range goal.NumHyps() {
		hyp := goal.Hyp(i)
		if !prop.ContainsConstName(core.MakeProp(hyp), ct.Name()) {
			continue
		}
		if opened, err := proof.UnfoldedHypothesis(hyp, ct, nil); err == nil && opened.AlphaEquals(claim.Conclusion()) {
			return _UnfoldedFact{hypIndex: i, constName: string(ct.Name())}, true
		}
	}
	return _UnfoldedFact{}, false
}

// conjunctsRunAt reads the record a.Conjuncts makes, starting at n: for
// each flat conjunct of the conjunction n's claim is closed from, in
// the conjunction's order, a conjunctAssert on the continuation of the
// last — or nothing, where the goal at its turn holds the conjunct
// already. n is the run's first assert. nil for anything else, and for
// a run whose last asserted conjunct its continuation opens at once (an
// Obtain).
func (e *_Emitter) conjunctsRunAt(n *msNode) *_ConjunctsRun {
	conjunction, idx, premise, ok := e.conjunctAssert(n)
	if !ok {
		return nil
	}
	parts := proof.FactConjuncts(conjunction)
	if len(parts) < 2 {
		return nil
	}
	run := &_ConjunctsRun{hypIndex: idx, premise: premise}
	// The verb refuses a conjunct that is the conclusion of the goal it
	// runs on, asserted or not: such a record stays the Have it is.
	if opening, _ := e.reader.Prop(n.step.Goal); opening == nil ||
		slices.ContainsFunc(parts, opening.Conclusion().AlphaEquals) {
		return nil
	}
	// at is the node at which the next conjunct's turn comes: n, then the
	// continuation of the assert last read.
	at, last := n, (*msNode)(nil)
	for k, part := range parts {
		run.labels = append(run.labels, core.MakeProp(part))
		if at == nil {
			return nil
		}
		goal, _ := e.reader.Prop(at.step.Goal)
		if goal == nil {
			return nil
		}
		if goal.AnyHyp(part.AlphaEquals) {
			continue
		}
		from, _, _, ok := e.conjunctAssert(at)
		claim, _ := e.statementAssert(at)
		if !ok || !from.AlphaEquals(conjunction) || !claim.Conclusion().AlphaEquals(part) {
			return nil
		}
		run.steps = append(run.steps, at.step)
		run.conjunct = append(run.conjunct, k)
		last, at = at, at.children[1]
	}
	if last == nil || e.obtainStrip(last) != nil {
		return nil
	}
	return run
}

// conjunctAssert reports whether n is one assert of an a.Conjuncts
// record: a statementAssert whose claim child is a `By(Normalized, f)`
// leaf with the one premise f, a resident hypothesis of n's goal,
// ungrounded and unscaled. It returns that hypothesis, its index in n's
// goal, and the premise.
func (e *_Emitter) conjunctAssert(n *msNode) (core.Term, int, *proof.ByPremiseProto, bool) {
	if _, ok := e.statementAssert(n); !ok {
		return nil, 0, nil, false
	}
	claimNode := n.children[0]
	by, isBy := claimNode.step.Step.(*proof.StepProto_By)
	if !isBy || by.By == nil || len(claimNode.children) != 0 || claimNode.finallyFold > 0 {
		return nil, 0, nil, false
	}
	b := by.By
	if b.GetArith() || b.GetSettac() || b.GetChase() || b.GetBroadcast() ||
		b.GetShape() == nil || !proto.Equal(b.GetShape(), &proof.ByShapeProto{}) || len(b.GetPremises()) != 1 {
		return nil, 0, nil, false
	}
	p := b.GetPremises()[0]
	if !namesResidentHypothesis(p) || len(p.GetWitnesses()) > 0 || len(p.GetNamed()) > 0 || p.GetScaled() {
		return nil, 0, nil, false
	}
	install, _ := e.reader.Prop(p.GetInstall())
	goal, _ := e.reader.Prop(n.step.Goal)
	if install == nil || goal == nil {
		return nil, 0, nil, false
	}
	for i := range goal.NumHyps() {
		if goal.Hyp(i).AlphaEquals(install.Conclusion()) {
			return goal.Hyp(i), i, p, true
		}
	}
	return nil, 0, nil, false
}

// factVerbAssert reports whether step is an assert a verb's rendering
// prints no claim of: an a.Unfolded's, or one of an a.Conjuncts run.
func (e *_Emitter) factVerbAssert(step *proof.StepProto) bool {
	_, unfolded := e.unfolded[step]
	return unfolded || e.conjuncts[step] != nil
}

// walkUnfoldedFact registers the vocabulary of the fact an a.Unfolded
// opens, which factExpr prints where no Go value names it.
func (e *_Emitter) walkUnfoldedFact(step *proof.StepProto) {
	u, ok := e.unfolded[step]
	if !ok {
		return
	}
	goal, _ := e.reader.Prop(step.Goal)
	e.walkProp(core.MakeProp(goal.Hyp(u.hypIndex)))
}

// loneUnfolded is a Derive block of one statement for an a.Unfolded
// no other assert follows: the verb has no AssertStep spelling a chapter
// writes, so a run holding one is a block however short.
func (e *_Emitter) loneUnfolded(n *msNode) ([]*msNode, *msNode, bool) {
	if _, ok := e.unfolded[n.step]; !ok || len(n.children) != 2 || n.finallyFold > 0 {
		return nil, nil, false
	}
	return []*msNode{n}, n.children[1], true
}

// hypAddressedByStep is hypAddressedBy with the verbs' records: an
// a.Unfolded addresses the hypothesis it opens, an a.Conjuncts run's
// first assert the conjunction it splits.
func (e *_Emitter) hypAddressedByStep(step *proof.StepProto) (int, bool) {
	if u, ok := e.unfolded[step]; ok {
		return u.hypIndex, true
	}
	if run := e.conjuncts[step]; run != nil && run.steps[0] == step {
		return run.hypIndex, true
	}
	return hypAddressedBy(step)
}

// factVerbHandles completes, for a Derive block holding the verbs, the
// Go values haveHandleIdents bound. The fact a verb reads is a value of
// the block where an earlier statement introduced it: that statement is
// bound (an ident allocated where nothing else used it), and the verb's
// own step is recorded as its use. An a.Conjuncts run's facts are one
// value, the slice the verb returns: the run's first statement is bound
// to `partsN`, and every use of a conjunct names `partsN[k]`.
func (e *_Emitter) factVerbHandles(chain []*msNode, handles []string) {
	fresh := func(base string) string {
		taken := e.declSet()
		for _, id := range e.hypHandleByUse {
			taken[id] = true
		}
		for _, id := range handles {
			taken[id] = true
		}
		e.factHandleCount++
		return e.freshIdent(fmt.Sprintf("%s%d", base, e.factHandleCount), taken)
	}
	for j, node := range chain {
		idx, reads := e.hypAddressedByStep(node.step)
		if !reads || !e.factVerbAssert(node.step) {
			continue
		}
		use := _HypUse{step: node.step}
		if _, named := e.hypHandleByUse[use]; named {
			continue
		}
		goal, _ := e.reader.Prop(node.step.Goal)
		fact := goal.Hyp(idx)
		for i := j - 1; i >= 0; i-- {
			if claim := e.statementClaim(chain[i]); claim == nil || !claim.Conclusion().AlphaEquals(fact) {
				continue
			}
			if handles[i] == "" {
				handles[i] = fresh("fact")
			}
			if e.hypHandleByUse == nil {
				e.hypHandleByUse = map[_HypUse]string{}
			}
			e.hypHandleByUse[use] = handles[i]
			break
		}
	}
	for h := 0; h < len(chain); h++ {
		run := e.conjuncts[chain[h].step]
		if run == nil || run.steps[0] != chain[h].step {
			continue
		}
		bound := false
		for k := range run.steps {
			bound = bound || handles[h+k] != ""
		}
		if !bound {
			continue
		}
		parts := fresh("parts")
		for k := range run.steps {
			if id := handles[h+k]; id != "" {
				for use, named := range e.hypHandleByUse {
					if named == id {
						e.hypHandleByUse[use] = fmt.Sprintf("%s[%d]", parts, run.conjunct[k])
					}
				}
			}
			handles[h+k] = ""
		}
		handles[h] = parts
		h += len(run.steps) - 1
	}
}

// statementClaim is the fact a Derive block's statement leaves resident:
// an Obtain's instance, every other statement's claim.
func (e *_Emitter) statementClaim(n *msNode) core.Prop {
	if strip := e.obtained[n.step]; strip != nil {
		return e.obtainedInstance(strip)
	}
	claim, _ := e.reader.Prop(n.step.Step.(*proof.StepProto_Assert).Assert)
	return claim
}

// renderFactVerb renders a Derive-block statement that is a verb's
// record and reports whether node was one:
//
//	fact2 := b.Unfolded(fact1, CDef)
//	parts3 := b.Conjuncts(h, "<conjunct>", …)
//
// handle is the ident the block bound the statement to, "" for a fact
// nothing later addresses. A Conjuncts run renders at its first assert,
// and its other asserts render nothing. The labels are the conjuncts'
// goal texts — placeholders, as a Have's label is: naming a fact for
// what it means is the author's.
func (e *_Emitter) renderFactVerb(b *strings.Builder, chain []*msNode, node *msNode, handle, recv, inner string) bool {
	bind := ""
	if handle != "" {
		bind = handle + " := "
	}
	if run := e.conjuncts[node.step]; run != nil {
		if run.steps[0] != node.step {
			return true
		}
		at := -1
		for i, n := range chain {
			if n == node {
				at = i
			}
		}
		for k, step := range run.steps {
			if at+k >= len(chain) || chain[at+k].step != step {
				panic(fmt.Sprintf("emit: an a.Conjuncts record split across Derive statements (conjunct %d of %d)", k+1, len(run.steps)))
			}
		}
		labels := make([]string, len(run.labels))
		for k, part := range run.labels {
			labels[k] = fmt.Sprintf("%q", e.goalComment(part))
		}
		fmt.Fprintf(b, "%s%s%s.Conjuncts(%s, %s)\n", inner, bind, recv,
			e.factExpr(node, run.hypIndex, run.premise), strings.Join(labels, ", "))
		return true
	}
	if u, ok := e.unfolded[node.step]; ok {
		fmt.Fprintf(b, "%s%s%s.Unfolded(%s, %s)\n", inner, bind, recv, e.factExpr(node, u.hypIndex, nil), e.definitionExpr(u.constName))
		return true
	}
	return false
}

// factExpr is the Go value of the hypothesis at idx of n's goal, for a
// verb that reads it: the value its use was bound to — the statement of
// the block that introduced it (factVerbHandles), a Given branch's
// handle (renderGivenBranch), or, for a Conjuncts, the Have the
// premise of its first By names (haveHandleIdents) — then a Law door's
// handle, else the machine spelling `ResidentHyp(<statement>)`, whose
// identifiers are marked used here as a resident premise's are.
func (e *_Emitter) factExpr(n *msNode, idx int, premise *proof.ByPremiseProto) string {
	defer e.withBoundHypStep(n.step)()
	if id, ok := e.hypHandleByUse[_HypUse{step: n.step}]; ok {
		return id
	}
	if premise != nil {
		if id, ok := e.hypHandleByUse[_HypUse{premise: premise}]; ok {
			return id
		}
	}
	goal, _ := e.reader.Prop(n.step.Goal)
	hyp := core.MakeProp(goal.Hyp(idx))
	if handle := e.lawHandleFor(hyp); handle != "" {
		return handle
	}
	return e.residentHypExpr(hyp)
}

// _PartsTake is one `ident := a.Conjuncts(fact, …)` the rendering
// writes above a step that splits fact's conjunction (partsReadOf):
// the Have's Go value, the conjuncts, and the slice they are bound to,
// a use of conjunct k `ident[k]`.
type _PartsTake struct {
	fact, ident string
	parts       []core.Term
}

// _PartsPlan is one step that splits a statement's conjunction, with
// what reads the conjuncts below it: the step, the conjuncts, and the
// uses of each conjunct the step left resident on its own.
type _PartsPlan struct {
	at    *msNode
	parts []core.Term
	uses  []_PartUses
}

// _PartUses is the uses of one conjunct below one child of the step
// that split the conjunction, as factUses collects them.
type _PartUses struct {
	part   int
	placed []_PlacedUse
	held   map[*msNode]core.Term
}

// partsReadOf plans the reading of chain[i]'s fact by its parts: one
// plan per step that splits it and has a conjunct read below, none
// where nothing reads it so. The fact is a conjunction, and a step of a
// later statement — an Unfold, whose tidy splits a resident conjunction
// — replaces it by its conjuncts: the Have's handle names nothing past
// that step (HypHandle.resolve), and a use of a conjunct names a
// hypothesis no value of the block stands for. Taken with a.Conjuncts
// while the conjunction is resident, each conjunct is a fact of its own
// that the step leaves in place.
//
// The parts are taken immediately above the step, so that no other
// step of the record runs on a goal the taking changed and the step
// leaves the goal the record holds: the step is the first of its
// statement — the block's Show, the Conjuncts a statement before it, or
// a later Have's proof, which then opens with a block of its own
// (renderPartsTaken). A split deeper in a statement keeps its conjuncts'
// statements. A use is read for a conjunct the step introduced — a
// hypothesis of the goal it left that the goal it ran on did not hold —
// and that stays a hypothesis down to the use; no conjunct is the
// conclusion of the step's goal, which the verb refuses. An a.Conjuncts
// record's own asserts are that verb's.
func (e *_Emitter) partsReadOf(chain []*msNode, tail *msNode, i int) []_PartsPlan {
	if e.conjuncts[chain[i].step] != nil {
		return nil
	}
	claim := e.statementClaim(chain[i])
	if claim == nil {
		return nil
	}
	whole := claim.Conclusion()
	parts := proof.FactConjuncts(whole)
	if len(parts) < 2 {
		return nil
	}
	var plans []_PartsPlan
	for j := i + 1; j <= len(chain); j++ {
		at := tail
		if j < len(chain) {
			if len(chain[j].children) == 0 || e.sectionCitedSteps[chain[j].children[0].step] {
				continue
			}
			at = chain[j].children[0]
		}
		ranOn, _ := e.reader.Prop(at.step.Goal)
		if ranOn == nil || !ranOn.AnyHyp(whole.AlphaEquals) || slices.ContainsFunc(parts, ranOn.Conclusion().AlphaEquals) {
			continue
		}
		plan := _PartsPlan{at: at, parts: parts}
		for _, child := range at.children {
			left, _ := e.reader.Prop(child.step.Goal)
			if left == nil || left.AnyHyp(whole.AlphaEquals) || e.sectionCitedSteps[child.step] {
				continue
			}
			for k, part := range parts {
				if !left.AnyHyp(part.AlphaEquals) || ranOn.AnyHyp(part.AlphaEquals) {
					continue
				}
				if placed, held := e.factUses([]*msNode{child}, part); len(placed) > 0 {
					plan.uses = append(plan.uses, _PartUses{part: k, placed: placed, held: held})
				}
			}
		}
		if len(plan.uses) > 0 {
			plans = append(plans, plan)
		}
	}
	return plans
}

// renderPartsTaken renders the step n, above which facts' parts are
// taken (partsTaken), as the block that takes them before n's steps,
//
//	Derive(func(c *Argument) {
//		parts3 := c.Conjuncts(fact1, "<conjunct>", …)
//		c.Show("<goal>", <n and the steps below it>)
//	}),
//
// The asserts the verb records stand between n and the step above it,
// and nowhere else in the tree.
func (e *_Emitter) renderPartsTaken(b *strings.Builder, s *_SectionEmit, n *msNode, takes []_PartsTake, indent string) {
	if e.partsTakenOpened == nil {
		e.partsTakenOpened = map[*proof.StepProto]bool{}
	}
	e.partsTakenOpened[n.step] = true
	goal, _ := e.reader.Prop(n.step.Goal)
	recv := e.deriveReceiver(e.deriveDepth)
	e.deriveDepth++
	defer func() { e.deriveDepth-- }()
	defer e.standAt(goal)()
	fmt.Fprintf(b, "%sDerive(func(%s *Argument) {\n", indent, recv)
	for _, take := range takes {
		e.renderPartsTake(b, take, recv, indent+"\t")
	}
	fmt.Fprintf(b, "%s\t%s.Show(%q,\n", indent, recv, e.conclusionLabel(goal))
	e.renderStepExpr(b, s, n, indent+"\t\t")
	fmt.Fprintf(b, "%s\t)\n", indent)
	fmt.Fprintf(b, "%s}),\n", indent)
}

// renderPartsTake writes one take as a statement of the block recv
// names, the labels the conjuncts' goal texts, as a recorded
// a.Conjuncts prints them (renderFactVerb).
func (e *_Emitter) renderPartsTake(b *strings.Builder, take _PartsTake, recv, inner string) {
	labels := make([]string, len(take.parts))
	for k, part := range take.parts {
		labels[k] = fmt.Sprintf("%q", e.goalComment(core.MakeProp(part)))
	}
	fmt.Fprintf(b, "%s%s := %s.Conjuncts(%s, %s)\n", inner, take.ident, recv, take.fact, strings.Join(labels, ", "))
}
