package refuter

import (
	"testing"

	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/clause"
	"github.com/euc-ai/xugo/utils"
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

// servedFixture is the states of one search, built by hand: they share
// the search's initial clauses and its cache, and each is given its
// assumptions and the steps it has derived.
type servedFixture struct {
	t     *testing.T
	orig  ClauseMap
	cache *_RefuteCache
}

func newServedFixture(t *testing.T, orig ...*Clause) *servedFixture {
	f := &servedFixture{t: t, orig: make(ClauseMap), cache: &_RefuteCache{}}
	for _, c := range orig {
		f.orig[c.Key()] = c
	}
	return f
}

// atoms are ground atoms `name(a)` over one variable a, as terms.
func atoms(names ...ext.TermName) []*ext.TermWrapper {
	a := Var("a", TypeA)
	out := make([]*ext.TermWrapper, len(names))
	for i, name := range names {
		out[i] = Var(name, MakeFun(TypeA, TypeBool)).Apply(a)
	}
	return out
}

// unit is the clause of one literal, implies the clause `¬from ∨ to`,
// and excludes the clause `¬l ∨ ¬r`.
func unit(l *ext.TermWrapper) *Clause           { return clause.MakeClause(l) }
func implies(from, to *ext.TermWrapper) *Clause { return clause.MakeClause(ext.Or(Not(from), to)) }
func excludes(l, r *ext.TermWrapper) *Clause    { return clause.MakeClause(ext.Or(Not(l), Not(r))) }

// by is the step a unit clause takes through a two-literal clause.
func (f *servedFixture) by(fact, rule *Clause) *ClauseThm {
	f.t.Helper()
	step := fact.Simplifies(rule)
	require.NotNil(f.t, step)
	return step
}

func (f *servedFixture) state(assumed []*Clause, derived ...*ClauseThm) *_RefuteState {
	assumptions := make(ClauseMap)
	for _, c := range assumed {
		assumptions[c.Key()] = c
	}
	records := emptyDeductRecord()
	for _, step := range derived {
		records.write(step)
	}
	return newRefuteState(
		&ext.VarList{},
		f.orig,
		assumptions,
		&_ActiveSet{m: make(ClauseMap)},
		emptyPassiveSet(),
		records,
		&_AttemptRecords{},
		f.cache,
		newClauseWhistle(f.orig),
		&_FaultSlot{},
	)
}

// refutedBy is a state as state builds it, refuted by the contradiction
// of the conclusions of its last two derived steps — or, with one step,
// of that step's conclusion and against.
func (f *servedFixture) refuted(assumed []*Clause, against *Clause, derived ...*ClauseThm) *_RefuteState {
	f.t.Helper()
	s := f.state(assumed, derived...)
	last := derived[len(derived)-1].ConclClause()
	contradiction := against.Contradicts(last)
	require.NotNil(f.t, contradiction)
	require.True(f.t, s.setProof(makeDeduceStep(contradiction)))
	return s
}

// requireCertificate: the certificate written of s's proof replays to
// s's theorem.
func requireCertificate(t *testing.T, s *_RefuteState) {
	t.Helper()
	pool := ext.NewPoolBuilder()
	node := proofStateProto(s, pool)
	replayed := ReconstructCNFProofNode(node, ext.NewPoolReader(pool.Pool(), loadConstMeta))
	require.NotNil(t, replayed)
	require.True(t, replayed.Thm.AlphaEquals(s.refutedThm().Thm),
		"the certificate replays to the state's theorem")
}

// TestCheckCache_AStateGivenAClauseTheServedProofDerivesKeepsTheProofsTheorem:
// over `k ⇒ q, q ∧ x ⇒ ⊥`, a state that assumes k and x refutes by
// deriving q from k. A second state, given q as well, is served that
// proof. The proof is its theorem: the second state's refutation rests
// on k, as the first's does, and not on the q it happens to be given,
// which the proof derives by a step of the first state's.
func TestCheckCache_AStateGivenAClauseTheServedProofDerivesKeepsTheProofsTheorem(t *testing.T) {
	a := atoms("k", "q", "x")
	k, q, x := a[0], a[1], a[2]
	kImpQ, qxF := implies(k, q), excludes(q, x)
	f := newServedFixture(t, kImpQ, qxF)
	qFromK := f.by(unit(k), kImpQ)
	notQ := f.by(unit(x), qxF)

	first := f.refuted([]*Clause{unit(k), unit(x)}, qFromK.ConclClause(), qFromK, notQ)
	require.True(t, first.refutedThm().HasHypClause(unit(k)))

	given := f.state([]*Clause{unit(k), unit(x), unit(q)})
	given.checkCache(t.Context(), make(chan struct{}, 1))
	require.Nil(t, given.fault.recorded())
	require.True(t, given.isRefuted(), "the first state's proof is served: its hypotheses are all given here")
	assert.True(t, given.refutedThm().Thm.AlphaEquals(first.refutedThm().Thm),
		"the served proof's theorem is the state's")
	assert.Equal(t, first.proof.Replay(), given.proof.Replay(), "and its steps are the proof's, with none added")
	requireCertificate(t, given)
}

// TestCheckCache_AStateThatDerivesTheClauseAnotherWayIsNotLedThroughTheProof:
// the same search, and a third state that is given x and m, derives q
// from m (`m ⇒ q`), and holds no k. Every proof in the cache rests on
// k, so none is served to it, and its builder is asked for nothing. A
// proof handed on under a theorem that stops at q would be served to
// this state, and a builder reading the proof's own step for q would
// arrive at k.
func TestCheckCache_AStateThatDerivesTheClauseAnotherWayIsNotLedThroughTheProof(t *testing.T) {
	a := atoms("k", "q", "x", "m")
	k, q, x, m := a[0], a[1], a[2], a[3]
	kImpQ, qxF, mImpQ := implies(k, q), excludes(q, x), implies(m, q)
	f := newServedFixture(t, kImpQ, qxF, mImpQ)
	qFromK := f.by(unit(k), kImpQ)
	notQ := f.by(unit(x), qxF)

	f.refuted([]*Clause{unit(k), unit(x)}, qFromK.ConclClause(), qFromK, notQ)
	given := f.state([]*Clause{unit(k), unit(x), unit(q)})
	given.checkCache(t.Context(), make(chan struct{}, 1))
	require.True(t, given.isRefuted())

	derives := f.state([]*Clause{unit(x), unit(m)}, f.by(unit(m), mImpQ))
	derives.checkCache(t.Context(), make(chan struct{}, 1))
	assert.Nil(t, derives.fault.recorded(), "no proof is built for the state, and none breaks")
	assert.False(t, derives.isRefuted(), "no cached proof rests on what the state holds")
}

// TestCheckCache_AServedProofsHypothesisIsDischargedByTheStatesOwnRecord:
// a state that derives k from m (`m ⇒ k`) is served the proof that
// rests on k. Its refutation rests on m: k is discharged by the state's
// record, after the proof's own steps, and the certificate written of
// the proof replays to that theorem.
func TestCheckCache_AServedProofsHypothesisIsDischargedByTheStatesOwnRecord(t *testing.T) {
	a := atoms("k", "q", "x", "m")
	k, q, x, m := a[0], a[1], a[2], a[3]
	kImpQ, qxF, mImpK := implies(k, q), excludes(q, x), implies(m, k)
	f := newServedFixture(t, kImpQ, qxF, mImpK)
	qFromK := f.by(unit(k), kImpQ)
	notQ := f.by(unit(x), qxF)
	first := f.refuted([]*Clause{unit(k), unit(x)}, qFromK.ConclClause(), qFromK, notQ)

	kFromM := f.by(unit(m), mImpK)
	derivesK := f.state([]*Clause{unit(x), unit(m)}, kFromM)
	found := make(chan struct{}, 1)
	derivesK.checkCache(t.Context(), found)

	require.Nil(t, derivesK.fault.recorded())
	require.True(t, derivesK.isRefuted(), "the proof is served: k is derived here, the rest given")
	assert.Len(t, found, 1, "and the search is told")
	thm := derivesK.refutedThm()
	assert.True(t, thm.AllHypClause(derivesK.isInitClause))
	assert.True(t, thm.HasHypClause(unit(m)))
	assert.True(t, thm.HasHypClause(mImpK))
	assert.False(t, thm.HasHypClause(unit(k)))
	assert.Equal(t, append(first.proof.Replay(), kFromM), derivesK.proof.Replay(),
		"the proof's steps, then the state's")
	requireCertificate(t, derivesK)
}

// mergedFixture is a state that assumes h and refutes by dividing
// `p ∨ r`, its proof in the search's cache, and a state the proof is
// served to.
//
// The sub-state that assumes p derives r from it (`p ⇒ r`) and refutes
// on h (`r ∧ h ⇒ ⊥`). The sub-state that assumes r refutes on the
// initial clause y: with back, it derives p from r (`r ⇒ p`) and uses
// `p ∧ y ⇒ ⊥`; without, it uses `r ∧ y ⇒ ⊥`. The merged theorem lists
// h and neither p nor r.
//
// The served state assumes n, and derives r from it (`n ⇒ r`) and h
// from r (`r ⇒ h`): it holds h by its own records, which rest on n.
type mergedFixture struct {
	*servedFixture
	divider, served *_RefuteState
	n, nImpR, rImpH *Clause
	p               *Clause
}

func newMergedFixture(t *testing.T, back bool) *mergedFixture {
	t.Helper()
	a := atoms("h", "p", "r", "y", "n")
	h, p, r, y, n := a[0], a[1], a[2], a[3], a[4]
	divisible := clause.MakeClause(ext.Or(p, r))
	pImpR, rImpP := implies(p, r), implies(r, p)
	rhF, pyF, ryF := excludes(r, h), excludes(p, y), excludes(r, y)
	nImpR, rImpH := implies(n, r), implies(r, h)
	f := newServedFixture(t, divisible, pImpR, rImpP, rhF, pyF, ryF, unit(y), nImpR, rImpH)

	division := divisible.Division()
	require.NotNil(t, division)
	require.Len(t, division.DividedClauses, 2)
	require.True(t, division.DividedClauses[0].Equivalent(unit(p)))
	require.True(t, division.DividedClauses[1].Equivalent(unit(r)))

	rFromP := f.by(unit(p), pImpR)
	underP := f.refuted([]*Clause{unit(h), unit(p)}, unit(h), rFromP, f.by(rFromP.ConclClause(), rhF))

	var underR *_RefuteState
	if back {
		pFromR := f.by(unit(r), rImpP)
		underR = f.refuted([]*Clause{unit(h), unit(r)}, unit(y), pFromR, f.by(pFromR.ConclClause(), pyF))
	} else {
		underR = f.refuted([]*Clause{unit(h), unit(r)}, unit(y), f.by(unit(r), ryF))
	}

	divider := f.state([]*Clause{unit(h)})
	require.Equal(t, succeed, divider.merge(t.Context(), division, []*_RefuteState{underP, underR}))
	merged := divider.refutedThm()
	require.True(t, merged.HasHypClause(unit(h)))
	require.False(t, merged.HasHypClause(unit(p)))
	require.False(t, merged.HasHypClause(unit(r)))

	rFromN := f.by(unit(n), nImpR)
	served := f.state([]*Clause{unit(n)}, rFromN, f.by(rFromN.ConclClause(), rImpH))
	return &mergedFixture{servedFixture: f, divider: divider, served: served,
		n: unit(n), nImpR: nImpR, rImpH: rImpH, p: unit(p)}
}

// requireServedOnItsOwnRecords: the divider's proof is one checkCache
// serves to the state that derives h, and built for that state it gives
// a refutation that rests on n by the state's own two steps, with a
// certificate that replays. The proof is handed to the state as
// checkCache hands it: the cache holds the sub-states' proofs too, and
// which of the proofs a state can be served it meets first is not fixed.
func (f *mergedFixture) requireServedOnItsOwnRecords() {
	t := f.t
	t.Helper()
	require.True(t, f.divider.refutedThm().AllHypClause(
		utils.Disjunct(f.served.isInitClause, f.served.deductionRecords.has)),
		"the merged proof is one the state is served: h is derived here, the rest initial")

	committed := f.served.setProof(makeProofCache(f.divider.proof))
	require.Nil(t, f.served.fault.recorded(), "the served proof is built with no break")
	require.True(t, committed)
	thm := f.served.refutedThm()
	assert.True(t, thm.AllHypClause(f.served.isInitClause), "the refutation rests on what the state is given")
	assert.True(t, thm.HasHypClause(f.n))
	assert.True(t, thm.HasHypClause(f.nImpR))
	assert.True(t, thm.HasHypClause(f.rImpH))
	assert.False(t, thm.HasHypClause(f.p), "no sub-state's assumption reaches it")
	assert.Len(t, f.served.proof.Replay(), len(f.divider.proof.Replay())+2,
		"the merged proof's steps, then the state's two")
	requireCertificate(t, f.served)
}

// TestSetProof_AMergedProofsSubStateStepIsNotTakenForTheServedStatesClause:
// the served state discharges h by its record, which rests on r, and r
// by its record, which rests on n. The merged proof holds another step
// for r, the one its sub-state took from the p it assumed: a builder
// that took it would be left holding p, which the served state is not
// given and does not derive.
func TestSetProof_AMergedProofsSubStateStepIsNotTakenForTheServedStatesClause(t *testing.T) {
	newMergedFixture(t, false).requireServedOnItsOwnRecords()
}

// TestSetProof_TwoSubStatesStepsAreNotTakenInARing: as above, and the
// second sub-state derives p from the r it assumes. The merged proof
// then holds a step for r from p and a step for p from r, each sound
// under its own sub-state's assumption; a builder that took both would
// go round them for ever.
func TestSetProof_TwoSubStatesStepsAreNotTakenInARing(t *testing.T) {
	newMergedFixture(t, true).requireServedOnItsOwnRecords()
}
