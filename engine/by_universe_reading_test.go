package engine

import (
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

// TestBy_ReadsMembershipInTheWholeType: on the corpus's own constants
// the plain `by` reads a membership in the whole-type set as ⊤ where the
// apply rung compares statements — a goal that is one is closed, a
// hypothesis guarded by one is its consequent, and so is one guarded by
// a membership in a record's carrier that is the whole type. A
// membership in another set and an inclusion in 𝕌 are not read.
func TestBy_ReadsMembershipInTheWholeType(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	one := []string{"strip_quant", "strip_imp"}
	runPlainByRows(t, byArithEngine(t), []plainByRow{
		{"a goal that is a membership in 𝕌", "∀x:real. &0 ≤ x ⇒ x ∈ 𝕌", one, []int{0}, true},
		{"a hypothesis guarded by one", "∀Q:bool. ∀x:real. (x ∈ 𝕌 ⇒ Q) ⇒ Q", one, []int{0}, true},
		{"a guard under a binder", "∀Q:bool. ∀f:num→real. ((∀i:num. f(i) ∈ 𝕌) ⇒ Q) ⇒ Q", one, []int{0}, true},
		{"a guard in a record's carrier that is the whole type", "∀Q:bool. ∀c:int. (c ∈ ring_carrier(int_ring) ⇒ Q) ⇒ Q", one, []int{0}, true},

		{"a membership in another set", "∀Q:bool. ∀s:set(real). ∀x:real. (x ∈ s ⇒ Q) ⇒ Q", one, []int{0}, false},
		{"an inclusion in 𝕌", "∀Q:bool. ∀s:set(real). (s ⊆ 𝕌 ⇒ Q) ⇒ Q", one, []int{0}, false},
	})
}

// TestBy_ACarrierLawAtTheWholeTypeNeedsNoFact: a law of a commutative
// ring on its carrier, read at the ring of the reals, guards its points
// by `x ∈ 𝕌`. Cited bare with no fact for those guards it applies to the
// goal, keyless, at the rung reading 𝕌; with set_basic.InUniv listed the
// `by` closes as it did, by another route; and Raw, which has no rung,
// does not close.
func TestBy_ACarrierLawAtTheWholeTypeNeedsNoFact(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	e := byArithEngine(t)
	sid, gid := bareArithLeaf(t, e, "∀a b:real. a * b = b * a")
	law := LemmaWithSpec{Key: "comm_ring.MulCommOn", ReadAt: &ReadAtSpec{Key: "real_ring.CommRingOn"}}
	const reading = "reading memberships in 𝕌 at the apply rung"

	res, err := e.Probe(t.Context(), sid, &ProbeRequest{GoalID: gid, Tactic: TacticReq{Type: "by", WithLemmas: []LemmaWithSpec{law}}})
	require.NoError(t, err)
	require.Equal(t, ProbeSuccess, res.Outcome, "the law alone: %s", res.Diagnostic)
	assert.Contains(t, res.ByCloser, reading)
	assert.Contains(t, res.Records, "Records nothing", "the close is keyless; records: %q", res.Records)

	res, err = e.Probe(t.Context(), sid, &ProbeRequest{GoalID: gid, Tactic: TacticReq{Type: "by",
		WithLemmas: []LemmaWithSpec{law, {Key: "set_basic.InUniv"}}}})
	require.NoError(t, err)
	require.Equal(t, ProbeSuccess, res.Outcome, "with the fact listed: %s", res.Diagnostic)
	assert.NotContains(t, res.ByCloser, reading, "a listed fact supplies the guards as it always did")

	res, err = e.Probe(t.Context(), sid, &ProbeRequest{GoalID: gid, Tactic: TacticReq{Type: "by",
		WithLemmas: []LemmaWithSpec{law}, ByShape: &ByShapeReq{Raw: true}}})
	require.NoError(t, err)
	assert.NotEqual(t, ProbeSuccess, res.Outcome, "Raw runs the bare spelling and no rung")
}

// TestBy_ACarrierLawAtItsWitnessesHandsTheRefuterItsConsequent: the
// reading is the apply rung's, and the refuter is handed its leaf as
// written. A carrier law the refuter has to chain is cited at its
// witnesses: its install takes the stated form with the guards read ⊤,
// and the refuter closes on the equation, on one certificate. Cited
// bare, the law reaches the refuter as a clause guarded by `x ∈ 𝕌`,
// which it does not read, and the failure says so.
func TestBy_ACarrierLawAtItsWitnessesHandsTheRefuterItsConsequent(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	e := byArithEngine(t)
	sid, gid := bareArithLeaf(t, e, "∀a b c:int. a * b = c ⇒ b * a = c", "strip_quant", "strip_imp")
	hyp := 0
	bare := LemmaWithSpec{Key: "comm_ring.MulCommOn", ReadAt: &ReadAtSpec{Key: "int_ring.CommRingOn"}}
	witnessed := bare
	witnessed.TermSpecialize = map[string]string{"x": "a₀", "y": "b₀"}

	res, err := e.Probe(t.Context(), sid, &ProbeRequest{GoalID: gid, Tactic: TacticReq{Type: "by",
		ByHyps: []ByHypSpec{{HypIndex: &hyp}}, WithLemmas: []LemmaWithSpec{witnessed}}})
	require.NoError(t, err)
	require.Equal(t, ProbeSuccess, res.Outcome, "the law at its witnesses: %s", res.Diagnostic)
	assert.Contains(t, res.ByCloser, "reading memberships in 𝕌 at the apply rung")
	assert.Contains(t, res.Records, "Records 1 key", "the refuter closes on the instance; records: %q", res.Records)

	res, err = e.Probe(t.Context(), sid, &ProbeRequest{GoalID: gid, Tactic: TacticReq{Type: "by",
		ByHyps: []ByHypSpec{{HypIndex: &hyp}}, WithLemmas: []LemmaWithSpec{bare}}})
	require.NoError(t, err)
	require.Equal(t, ProbeFail, res.Outcome, "the law cited bare reaches the refuter guarded")
	assert.Contains(t, res.Diagnostic, "guarded by a membership in 𝕌", "the failure names what the closer was handed: %s", res.Diagnostic)
}
