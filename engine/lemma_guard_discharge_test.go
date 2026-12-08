package engine

import (
	"context"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

// A witnessed `lemma` step is the Go `Cite(dep, w…)`: it grounds the
// fact at the tuple and discharges the guards of the instance where the
// context supplies them by assumption. The session records that
// discharge, and the member emitted from the record replays.

// guardedCite proves stmt in a session bound to family: the strips, the
// witnessed cite of key at table, then the close.
type guardedCite struct {
	name, family, stmt string
	strips             []string
	key                string
	table              map[string]string
	// installed is the hypothesis the cite leaves.
	installed string
	// witness is the term the goal's ∃ is closed at, "" for none; the
	// goal is then closed by `by` over every hypothesis, arith where
	// arith is set.
	witness string
	arith   bool
}

func (c guardedCite) prove(t *testing.T) (*Engine, *Session, *StepResult) {
	t.Helper()
	e, s := boundSession(t, c.family)
	addStructureGoal(t, s, c.stmt)
	for _, strip := range c.strips {
		applyOnSoleGoal(t, e, s.ID, TacticReq{Type: strip})
	}
	cited := applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "lemma", LemmaKey: c.key, TermSpecialize: c.table})
	c.close(t, e, s)
	return e, s, cited
}

// addStructureGoal is addTextGoal reading a structure's components
// (`F.carrier`).
func addStructureGoal(t *testing.T, s *Session, text string) string {
	t.Helper()
	parsed := dsl.ParsePropTextInScope(text, &dsl.ParseScope{
		ConstResolver: envConstResolver(s.env), StrictResolution: true, FreshenMetaLetters: true,
		Syntax: constSyntax(),
	})
	require.Empty(t, parsed.Errors, "goal %q", text)
	return s.AddGoal(parsed.Prop)
}

// close closes the session's one open goal of section 0: at the witness
// where there is one, then by `by` over every hypothesis.
func (c guardedCite) close(t *testing.T, e *Engine, s *Session) {
	t.Helper()
	if c.witness != "" {
		applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "witness", Const: c.witness})
	}
	state, err := e.InspectState(context.Background(), s.ID)
	require.NoError(t, err)
	require.Len(t, state.Goals, 1)
	var hyps []ByHypSpec
	for i := range state.Goals[0].Hypotheses {
		hyps = append(hyps, hyp(i))
	}
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "by", Arith: c.arith, ByHyps: hyps})
	require.True(t, s.sections[0].root.Proved())
}

const transitivityAtTuple = "Cite(nat_order.LessEqTrans, a, b, c)"

func TestLemmaTermSpecialize_DischargesResidentGuards(t *testing.T) {
	leTrans := map[string]string{"m": "a₀", "n": "b₀", "p": "c₀"}
	rows := []struct {
		guardedCite
		pkg, member string
		// cite is the rendering of the cite.
		cite string
		// phantoms is the scratch package's alias of the type phantom the
		// member's signature names, "" for none.
		phantoms string
	}{
		{guardedCite{
			name: "a conjunction two facts hold", family: "nat_num/nat_order",
			stmt:   "∀a b c:num. a ≤ b ⇒ b ≤ c ⇒ a ≤ c + 1",
			strips: []string{"strip_quant", "strip_imp", "strip_imp"},
			key:    "nat_order.LessEqTrans", table: leTrans, installed: "a₀ ≤ c₀", arith: true,
		}, "zzguardtwofacts", "ZzGuardTwoFacts", transitivityAtTuple, ""},
		{guardedCite{
			name: "a conjunction one fact holds", family: "nat_num/nat_order",
			stmt:   "∀a b c:num. a ≤ b ∧ b ≤ c ⇒ a ≤ c + 1",
			strips: []string{"strip_quant", "strip_imp"},
			key:    "nat_order.LessEqTrans", table: leTrans, installed: "a₀ ≤ c₀", arith: true,
		}, "zzguardonefact", "ZzGuardOneFact", transitivityAtTuple, ""},
		{guardedCite{
			// Each side of the guard is a conjunct of one wider fact.
			name: "conjuncts of a wider fact", family: "nat_num/nat_order",
			stmt:   "∀a b c d:num. a ≤ b ∧ c ≤ d ∧ b ≤ c ⇒ a ≤ c + 1",
			strips: []string{"strip_quant", "strip_imp"},
			key:    "nat_order.LessEqTrans", table: leTrans, installed: "a₀ ≤ c₀", arith: true,
		}, "zzguardwiderfact", "ZzGuardWiderFact", transitivityAtTuple, ""},
		{guardedCite{
			// The law is stated at a structure, `∀F:field_on(A). ∀x. x ∈
			// F.carrier ∧ x ≠ F.zero ⇒ …`: its instance has two guards,
			// the structure fact and the conjunction, held as three facts.
			name: "a structure fact and a conjunction", family: "algebra/field/field",
			stmt: "∀F:field_ops(A). ∀x:A. field_on(F) ⇒ x ∈ F.carrier ⇒ x ≠ F.zero ⇒ " +
				"∃z:A. F.mul(x, z) = F.one",
			strips: []string{"strip_quant", "strip_imp", "strip_imp", "strip_imp"},
			key:    "field.MulRightInverseOn", table: map[string]string{"F": "F₀", "x": "x₀"},
			installed: "x₀ * F₀.inv(x₀) = F₀.one", witness: "F₀.inv(x₀)",
		}, "zzguardstructure", "ZzGuardStructure", "Cite(field.MulRightInverseOn, ", `

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
)

type FieldOps[X TypePhantom] = field.FieldOps[X]
`},
	}
	for _, r := range rows {
		t.Run(r.name, func(t *testing.T) {
			e, s, cited := r.prove(t)
			require.Len(t, cited.NewHyps, 1, "the cite leaves one hypothesis")
			assert.Equal(t, r.installed, cited.NewHyps[0].Term, "the guards the context holds are discharged")
			src := emitInto(t, e, s, r.pkg, r.member)
			assert.Contains(t, src, r.cite, "--- source: ---\n%s", src)
			for _, banned := range []string{"SplitHypImply", "Specialize(", "SpecializeResident(", "⇒"} {
				assert.NotContains(t, bodyOf(src), banned, "the discharge is the cite's own\n--- source: ---\n%s", src)
			}
			if r.phantoms != "" {
				replayEmittedWithPhantoms(t, r.pkg, r.member, src, "package "+r.pkg+r.phantoms)
				return
			}
			replayEmitted(t, r.pkg, r.member, src)
		})
	}
}

// bodyOf is the member's closure, the text after its statement.
func bodyOf(src string) string {
	if i := strings.Index(src, "func("); i >= 0 {
		return src[i:]
	}
	return src
}

// A guard the context does not hold stays in the instance, as it does
// under the Go verb: nothing is proved for the author.
func TestLemmaTermSpecialize_KeepsAGuardTheContextLacks(t *testing.T) {
	e, s := boundSession(t, "nat_num/nat_order")
	addTextGoal(t, s, "∀a b c:num. a ≤ b ⇒ b + 1 ≤ c ⇒ a ≤ c + 1")
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_imp"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_imp"})
	cited := applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "lemma", LemmaKey: "nat_order.LessEqTrans",
		TermSpecialize: map[string]string{"m": "a₀", "n": "b₀", "p": "c₀"}})
	require.Len(t, cited.NewHyps, 1)
	assert.Equal(t, "a₀ ≤ b₀ ∧ b₀ ≤ c₀ ⇒ a₀ ≤ c₀", cited.NewHyps[0].Term, "no hypothesis states `b₀ ≤ c₀`")
	guardedCite{arith: true}.close(t, e, s)
	src := emitInto(t, e, s, "zzguardlacking", "ZzGuardLacking")
	assert.Contains(t, src, transitivityAtTuple, "--- source: ---\n%s", src)
	replayEmitted(t, "zzguardlacking", "ZzGuardLacking", src)
}

// A bare cite grounded by a later `instantiate` is two steps of the
// session, and `instantiate` discharges nothing: rendered as the one
// witnessed cite it would stand, at replay, without the guards the
// record still holds. The pair keeps its own rendering.
func TestEmitSection_InstantiateAfterACiteIsNoWitnessedCite(t *testing.T) {
	e, s := boundSession(t, "nat_num/nat_order")
	addTextGoal(t, s, "∀a b c:num. a ≤ b ⇒ b ≤ c ⇒ a ≤ c + 1")
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_imp"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_imp"})
	cited := applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "lemma", LemmaKey: "nat_order.LessEqTrans"})
	require.Len(t, cited.NewHyps, 1)
	grounded := applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "instantiate", HypIndex: &cited.NewHyps[0].Index,
		Terms: []string{"a₀", "b₀", "c₀"}})
	require.Len(t, grounded.NewHyps, 1)
	assert.Equal(t, "a₀ ≤ b₀ ∧ b₀ ≤ c₀ ⇒ a₀ ≤ c₀", grounded.NewHyps[0].Term)
	guardedCite{arith: true}.close(t, e, s)
	src := emitInto(t, e, s, "zzguardinstantiate", "ZzGuardInstantiate")
	assert.NotContains(t, src, transitivityAtTuple, "--- source: ---\n%s", src)
	assert.Contains(t, src, "SpecializeResident(At(ResidentHyp(", "a grounding with no discharge names the fact it grounds\n--- source: ---\n%s", src)
	assert.NotContains(t, src, "GroundHyp", "GroundHyp would discharge the guards the record still holds\n--- source: ---\n%s", src)
	replayEmitted(t, "zzguardinstantiate", "ZzGuardInstantiate", src)
}

// A consequent the context already holds leaves nothing new: the modus
// ponens has the one branch, and the proof goes on from the context as
// it stood.
func TestLemmaTermSpecialize_ConsequentAlreadyHeld(t *testing.T) {
	e, s := boundSession(t, "nat_num/nat_order")
	addTextGoal(t, s, "∀a b c:num. a ≤ b ⇒ b ≤ c ⇒ a ≤ c ⇒ a ≤ c + 1")
	for _, strip := range []string{"strip_quant", "strip_imp", "strip_imp", "strip_imp"} {
		applyOnSoleGoal(t, e, s.ID, TacticReq{Type: strip})
	}
	cited := applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "lemma", LemmaKey: "nat_order.LessEqTrans",
		TermSpecialize: map[string]string{"m": "a₀", "n": "b₀", "p": "c₀"}})
	assert.Empty(t, cited.NewHyps, "`a₀ ≤ c₀` was a hypothesis already")
	guardedCite{arith: true}.close(t, e, s)
	src := emitInto(t, e, s, "zzguardheld", "ZzGuardHeld")
	assert.Contains(t, src, transitivityAtTuple, "--- source: ---\n%s", src)
	assert.NotContains(t, bodyOf(src), "SplitHypImply", "--- source: ---\n%s", src)
	replayEmitted(t, "zzguardheld", "ZzGuardHeld", src)
}

// A `cite-node` of an earlier section at a tuple is the Go
// `Cite(lemma, w…)` of that section's node, and discharges as it does.
func TestCiteNodeTermSpecialize_DischargesResidentGuards(t *testing.T) {
	const pkg = "zzguardsection"
	e, s := boundSession(t, "nat_num/nat_order")
	addTextGoal(t, s, "∀m n:num. m ≤ n ⇒ m ≤ n + 1")
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "intro"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "arith"})
	require.True(t, s.sections[0].root.Proved(), "section 0 must close")
	addTextGoal(t, s, "∀a b:num. a ≤ b ⇒ a ≤ b + 1 + 1")
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_imp"})
	cited := applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "cite-node", NodeID: closedNodeID(0, s.sections[0].root.Goal),
		TermSpecialize: map[string]string{"m": "a₀", "n": "b₀"}})
	require.Len(t, cited.NewHyps, 1)
	assert.Equal(t, "a₀ ≤ b₀ + 1", cited.NewHyps[0].Term, "the guard `a₀ ≤ b₀` is a hypothesis")
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "arith"})
	require.True(t, s.sections[1].root.Proved(), "section 1 must close")
	out, err := e.EmitSection(&EmitSectionRequest{
		SessionID: s.ID, Section: 1, FuncName: "Build_ZzGuardSection", Family: emitScratchFamily(pkg), IncludePrior: []int{0},
	})
	require.NoError(t, err)
	parsesAsGo(t, out.Go)
	assert.Contains(t, out.Go, "Cite(lemma1, a, b),", "--- source: ---\n%s", out.Go)
	for _, banned := range []string{"SplitHypImply", "Specialize(", "SpecializeResident(", "AssertStep("} {
		assert.NotContains(t, out.Go, banned, "--- source: ---\n%s", out.Go)
	}
	replayEmitted(t, pkg, "ZzGuardSection", out.Go)
}

// A `cite-node` of a section whose statement has type variables does
// not fuse with its grounding: the cite verb's witness form types such
// a statement by its tuple before it installs it, where the session
// installed it as the section states it. The claim stays the cite of the
// section, and the grounding with the discharge the session recorded
// under it is GroundHyp, which grounds the installed hypothesis and
// discharges as the session did. The guard is held as conjuncts of one
// wider fact, which the discharge splits a step at a time: none of its
// steps reaches the member.
func TestCiteNodeTermSpecialize_PolymorphicSectionGroundsByGroundHyp(t *testing.T) {
	const pkg = "zzguardpolymorphic"
	e, s := boundSession(t, "sets/set_order")
	addTextGoal(t, s, "∀s t:set(A). ∀x:A. s ⊆ t ∧ x ∈ s ⇒ x ∈ t")
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_imp"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "by", Settac: true, ByHyps: []ByHypSpec{hyp(0)}})
	require.True(t, s.sections[0].root.Proved(), "section 0 must close")
	addTextGoal(t, s, "∀u v w:set(A). ∀y:A. u ⊆ v ∧ y ∈ u ∧ v ⊆ w ⇒ y ∈ w")
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_imp"})
	cited := applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "cite-node", NodeID: closedNodeID(0, s.sections[0].root.Goal),
		TermSpecialize: map[string]string{"s": "u₀", "t": "v₀", "x": "y₀"}})
	require.Len(t, cited.NewHyps, 1)
	assert.Equal(t, "y₀ ∈ v₀", cited.NewHyps[0].Term, "the guard's conjuncts are conjuncts of the one hypothesis")
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "by", Settac: true, ByHyps: []ByHypSpec{hyp(0), hyp(1)}})
	require.True(t, s.sections[1].root.Proved(), "section 1 must close")
	out, err := e.EmitSection(&EmitSectionRequest{
		SessionID: s.ID, Section: 1, FuncName: "Build_ZzGuardPolymorphic", Family: emitScratchFamily(pkg), IncludePrior: []int{0},
	})
	require.NoError(t, err)
	parsesAsGo(t, out.Go)
	t.Logf("--- emitted member: ---\n%s", out.Go)
	assert.Contains(t, out.Go, "GroundHyp(", "--- source: ---\n%s", out.Go)
	for _, banned := range []string{"SplitHypImply", "SplitHypConj", "SpecializeResident(", "Specialize("} {
		assert.NotContains(t, out.Go, banned, "the discharge is the grounding's own\n--- source: ---\n%s", out.Go)
	}
	replayEmitted(t, pkg, "ZzGuardPolymorphic", out.Go)
}

// A discharge that closes the leaf is the cite's own as well. The guard
// `1 ≤ 2` reads ⊤ at its numerals, so the context supplies it, and the
// context holds its negation: the modus ponens leaves the ¬guard branch
// alone, which closes on the two. The member is the one cite, with
// nothing after it.
func TestCiteNodeTermSpecialize_DischargeClosesTheLeaf(t *testing.T) {
	const pkg = "zzguardcloses"
	e, s := boundSession(t, "nat_num/nat_order")
	addTextGoal(t, s, "∀m n:num. m ≤ n ⇒ m ≤ n + 1")
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "intro"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "arith"})
	require.True(t, s.sections[0].root.Proved(), "section 0 must close")
	addTextGoal(t, s, "∀c:num. ¬(1 ≤ 2) ⇒ c ≤ 0")
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_imp"})
	cited := applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "cite-node", NodeID: closedNodeID(0, s.sections[0].root.Goal),
		TermSpecialize: map[string]string{"m": "1", "n": "2"}})
	assert.Empty(t, cited.NewHyps)
	require.True(t, s.sections[1].root.Proved(), "the discharge closes the goal")
	out, err := e.EmitSection(&EmitSectionRequest{
		SessionID: s.ID, Section: 1, FuncName: "Build_ZzGuardCloses", Family: emitScratchFamily(pkg), IncludePrior: []int{0},
	})
	require.NoError(t, err)
	parsesAsGo(t, out.Go)
	t.Logf("--- emitted member: ---\n%s", out.Go)
	assert.Contains(t, out.Go, `Cite(lemma1, a.TermAs[Nat]("1"), a.TermAs[Nat]("2")),`, "--- source: ---\n%s", out.Go)
	for _, banned := range []string{"SplitHypImply", "Specialize(", "SpecializeResident(", "GroundHyp(", "AssertStep(", "NumeralRead("} {
		assert.NotContains(t, out.Go, banned, "the discharge is the cite's own\n--- source: ---\n%s", out.Go)
	}
	replayEmitted(t, pkg, "ZzGuardCloses", out.Go)
}

// A law read at a structure hypothesis and cited at a tuple is the Go
// `Cite(Law.Read(h), w…)`, and discharges as it does: the reading's
// instance is guarded by the point's membership, which is a hypothesis.
func TestLemmaReadAtTermSpecialize_DischargesResidentGuards(t *testing.T) {
	const pkg = "zzguardreading"
	e, s := boundSession(t, "algebra/ring/comm_ring")
	addStructureGoal(t, s, "∀R:ring_ops(A). ∀c:A. comm_ring_on(R) ⇒ c ∈ R.carrier ⇒ R.add(R.neg(c), c) ∈ R.carrier")
	for _, strip := range []string{"strip_quant", "strip_imp", "strip_imp"} {
		applyOnSoleGoal(t, e, s.ID, TacticReq{Type: strip})
	}
	ring := hypIndexPrinting(t, e, s.ID, "comm_ring_on(R₀)")
	cited := applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "lemma", LemmaKey: "comm_ring.NegIn",
		ReadAt: &ReadAtSpec{HypIndex: &ring}, TermSpecialize: map[string]string{"x": "c₀"}})
	require.Len(t, cited.NewHyps, 1)
	assert.Equal(t, "-c₀ ∈ R₀.carrier", cited.NewHyps[0].Term, "the guard `c₀ ∈ R₀.carrier` is a hypothesis")
	state, err := e.InspectState(context.Background(), s.ID)
	require.NoError(t, err)
	var hyps []ByHypSpec
	for i := range state.Goals[0].Hypotheses {
		hyps = append(hyps, hyp(i))
	}
	ring = hypIndexPrinting(t, e, s.ID, "comm_ring_on(R₀)")
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "by", ByHyps: hyps,
		WithLemmas: []LemmaWithSpec{{Key: "comm_ring.AddIn", ReadAt: &ReadAtSpec{HypIndex: &ring}}}})
	require.True(t, s.sections[0].root.Proved())
	src := emitInto(t, e, s, pkg, "ZzGuardReading")
	assert.Contains(t, src, "Cite(comm_ring.NegIn.Read(", "--- source: ---\n%s", src)
	for _, banned := range []string{"SplitHypImply", "Specialize(", "SpecializeResident("} {
		assert.NotContains(t, bodyOf(src), banned, "--- source: ---\n%s", src)
	}
	replayEmittedWithPhantoms(t, pkg, "ZzGuardReading", src, "package "+pkg+`

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
)

type RingOps[X TypePhantom] = module_record.RingOps[X]
`)
}
