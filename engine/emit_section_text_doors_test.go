package engine

import (
	"fmt"
	"regexp"
	"slices"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

// initialSegmentTable names the initial segment of ℕ below the binder n.
var initialSegmentTable = dsl.Abbrev{{Name: "S", Text: "{m:num | m < n}"}}

// stateUnder adds text as a section of s, read under table over the
// binders n and s; own is whether the section declares the table.
func stateUnder(t *testing.T, s *Session, table dsl.Abbrev, text string, own bool) {
	t.Helper()
	parsed, err := dsl.ParseAbbreviations(table)
	require.NoError(t, err)
	scope := s.StatementDoorScope()
	scope.Abbreviations = parsed
	scope.AbbreviationBinders = map[string]bool{"n": true, "s": true}
	read := dsl.ParsePropTextInScope(text, scope)
	require.Empty(t, read.Errors, "goal %q", text)
	var declared *dsl.AbbreviationTable
	if own {
		declared = parsed
	}
	_, err = s.AddGoalWith(read.Prop, declared)
	require.NoError(t, err)
}

// twoTypedSkolemSession is a session whose two sections each strip a
// binder s, at set(A) and at set(num): the member the two render as
// holds the Skolem s₀ at both types, so no declaration of the member
// registers the name. Section 1 states `«S» ⊆ s ⇒ («S» ∪ «S») ∪ «S» ⊆
// s ∩ «S»` under the table S ≔ {m | m < n} and establishes two facts on
// the way, `«S» ⊆ s₀ ∩ «S»` — citing section 0 — and `«S» ∪ «S» ⊆ s₀ ∩
// «S»`: claims over its closure's own binders.
func twoTypedSkolemSession(t *testing.T) (*Engine, *Session) {
	t.Helper()
	e, s := boundSession(t, "sets/set_order")
	// Section 0 strips its ∀s in a branch, so no closure binds that s₀.
	const lemma = "∀p:bool. (p ⇒ p) ∧ (∀s:set(A). s ⊆ s)"
	addStatement(t, s, lemma)
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "split_conj"})
	applyTo(t, e, s, func(g core.Prop) bool { return ext.MatchesFORALL(g.Conclusion()).IsZero() }, TacticReq{Type: "auto"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "by", WithLemmas: []LemmaWithSpec{
		{Key: "set_order.SubsetRefl", TermSpecialize: map[string]string{"s": "s₀"}}}})
	require.True(t, s.sections[0].root.Proved())

	stateUnder(t, s, initialSegmentTable, "∀n:num. ∀s:set(num). «S» ⊆ s ⇒ («S» ∪ «S») ∪ «S» ⊆ s ∩ «S»", true)
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_imp"})
	// Two facts on the way, so the proof is a run of Haves.
	hyps := func(n int) func(core.Prop) bool { return func(g core.Prop) bool { return g.NumHyps() == n } }
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "assert", ClaimText: "«S» ⊆ s₀ ∩ «S»"})
	applyTo(t, e, s, hyps(1), TacticReq{Type: "by",
		ByHyps: []ByHypSpec{hyp(0)},
		WithLemmas: []LemmaWithSpec{
			{Text: lemma},
			{Key: "set_order.SubsetInter"},
		}})
	first := "{m | m < n₀} ⊆ (s₀ ∩"
	applyTo(t, e, s, hyps(2), TacticReq{Type: "assert", ClaimText: "«S» ∪ «S» ⊆ s₀ ∩ «S»"})
	applyTo(t, e, s, hyps(2), TacticReq{Type: "by",
		ByHyps:     []ByHypSpec{hyp(*hypAt(t, e, s, hyps(2), first))},
		WithLemmas: []LemmaWithSpec{{Key: "set_order.UnionSubset"}}})
	applyTo(t, e, s, hyps(3), TacticReq{Type: "by",
		ByHyps:     []ByHypSpec{hyp(*hypAt(t, e, s, hyps(3), first)), hyp(*hypAt(t, e, s, hyps(3), "({m | m < n₀} ∪"))},
		WithLemmas: []LemmaWithSpec{{Key: "set_order.UnionSubset"}}})
	require.True(t, s.sections[1].root.Proved())
	return e, s
}

// spelledAbbreviations is the names src spells as «Name», a name cut
// by a label's cap left out.
func spelledAbbreviations(src string) []string {
	var names []string
	for _, m := range regexp.MustCompile(`«([^«»…]+)»`).FindAllStringSubmatch(src, -1) {
		names = append(names, m[1])
	}
	return names
}

// TestEmitSection_AClaimOverItsClosuresBindersReadsAtTheClaimDoor: a
// claim whose variables are the binders its closure bound is the text
// the block's claim door reads — the binders under their own names, the
// member's abbreviations folded — though the member holds a binder's
// Skolem at two types and can register neither: the door reads a
// binder's name as the Skolem its closure fixed, whatever the script
// registers.
func TestEmitSection_AClaimOverItsClosuresBindersReadsAtTheClaimDoor(t *testing.T) {
	e, s := twoTypedSkolemSession(t)
	out, err := e.EmitSection(&EmitSectionRequest{SessionID: s.ID, Section: 1, IncludePrior: []int{0}, FuncName: "Build_ZzClaimDoorProbe"})
	require.NoError(t, err)
	parsesAsGo(t, out.Go)
	src := out.Go
	assert.Contains(t, src, "\"«S» ⊆ s ∩ «S»\",\n", "the claim is the claim door's text\n--- source: ---\n%s", src)
	assert.NotContains(t, src, "MakePropText(", "no claim is parsed at the Script's door\n--- source: ---\n%s", src)
	assert.False(t, strings.Contains(src, "{m:num | m < n₀}"), "no text spells the entry out\n--- source: ---\n%s", src)
	replayEmittedInFamily(t, "sets/set_order", "ZzClaimDoorProbe", out)
}

// TestEmitSection_AMemberDeclaresTheEntriesItsLabelsSpell: a label and
// a context comment fold the session's tables as a text does, and the
// member declares every entry its file spells. «U» names a term only an
// asserted claim holds, and that claim is parsed at the Script's door,
// which reads no entry written over a binder: no parsed text spells
// «U», the labels do, and the member's table declares it for them.
func TestEmitSection_AMemberDeclaresTheEntriesItsLabelsSpell(t *testing.T) {
	e, s := boundSession(t, "sets/set_order")
	table := append(slices.Clone(initialSegmentTable), dsl.Abbreviation{Name: "U", Text: "«S» ∪ s"})
	stateUnder(t, s, table, "∀n:num. ∀s:set(num). «S» ⊆ s ⇒ «S» ⊆ s ∩ «S»", true)
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_imp"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "assert", ClaimText: "«U» ⊆ s₀"})
	hyps := func(n int) func(core.Prop) bool { return func(g core.Prop) bool { return g.NumHyps() == n } }
	applyTo(t, e, s, hyps(1), TacticReq{Type: "by", ByHyps: []ByHypSpec{hyp(0)},
		WithLemmas: []LemmaWithSpec{{Key: "set_order.UnionSubset"}, {Key: "set_order.SubsetRefl"}}})
	applyTo(t, e, s, hyps(2), TacticReq{Type: "by",
		ByHyps:     []ByHypSpec{hyp(*hypAt(t, e, s, hyps(2), "{m | m < n₀} ⊆ s₀"))},
		WithLemmas: []LemmaWithSpec{{Key: "set_order.SubsetInter"}, {Key: "set_order.SubsetRefl"}}})

	out := emitSoleResult(t, e, s, "Build_ZzLabelTableProbe")
	src := out.Go
	assert.Contains(t, src, "\"claim: «U» ⊆ s\"", "the label folds the entry\n--- source: ---\n%s", src)
	assert.Contains(t, src, "AssertStep(ctx.MakePropText(\"{m:num | m < n₀} ∪ s₀ ⊆ s₀\")", "the Script's door spells it out\n--- source: ---\n%s", src)
	for _, name := range append(spelledAbbreviations(src), "S", "U") {
		assert.Contains(t, src, fmt.Sprintf("{Name: %q,", name), "the file spells «%s» and declares it\n--- source: ---\n%s", name, src)
	}
	replayEmittedInFamily(t, "sets/set_order", "ZzLabelTableProbe", out)
}

// TestEmitSection_AWitnessOverABlocksOwnVariableIsItsText: a witness —
// the term an ∃ is proved at, the term a premise is grounded at — is
// the text a chapter writes where the Argument its step runs under
// reads it. The variable t₀ is one an Obtain of the block opened, which
// the verb declares for the rest of the block, though the member holds
// the name at two types — section 0 strips a ∀t at set(A) in a branch —
// and so registers it at neither: the witnesses over t₀ are texts all
// the same, no Go expression spelling ∩ as a constant applied.
func TestEmitSection_AWitnessOverABlocksOwnVariableIsItsText(t *testing.T) {
	e, s := boundSession(t, "sets/set_order")
	const lemma = "∀p:bool. (p ⇒ p) ∧ (∀t:set(A). t ⊆ t)"
	addStatement(t, s, lemma)
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "split_conj"})
	applyTo(t, e, s, func(g core.Prop) bool { return ext.MatchesFORALL(g.Conclusion()).IsZero() }, TacticReq{Type: "auto"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "by", WithLemmas: []LemmaWithSpec{
		{Key: "set_order.SubsetRefl", TermSpecialize: map[string]string{"s": "t₀"}}}})
	require.True(t, s.sections[0].root.Proved())

	stateUnder(t, s, initialSegmentTable, "∀n:num. (∃t:set(num). t ⊆ «S») ⇒ ∃u:set(num). u ⊆ «S» ∧ u ⊆ u", true)
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_imp"})
	hyps := func(n int) func(core.Prop) bool { return func(g core.Prop) bool { return g.NumHyps() == n } }
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "assert", ClaimText: "∃t:set(num). t ⊆ t ∧ t ⊆ «S»"})
	applyTo(t, e, s, hyps(1), TacticReq{Type: "by", ByHyps: []ByHypSpec{hyp(0)}, WithLemmas: []LemmaWithSpec{{Text: lemma}}})
	applyTo(t, e, s, hyps(2), TacticReq{Type: "strip_quant", HypIndex: hypAt(t, e, s, hyps(2), "∃t.((t ⊆ t) ∧")})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "witness", Const: "t₀ ∩ t₀"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "by",
		ByHyps: []ByHypSpec{hyp(*hypAt(t, e, s, sole, "(t₀ ⊆ t₀) ∧"))},
		WithLemmas: []LemmaWithSpec{
			{Key: "set_order.InterSubset", TermSpecialize: map[string]string{"s": "t₀", "t": "t₀"}},
			{Key: "set_order.SubsetTrans", TermSpecialize: map[string]string{"s": "t₀ ∩ t₀", "t": "t₀", "u": "«S»"}},
			{Key: "set_order.SubsetRefl", TermSpecialize: map[string]string{"s": "t₀ ∩ t₀"}},
		}})
	require.True(t, s.sections[1].root.Proved())

	out, err := e.EmitSection(&EmitSectionRequest{SessionID: s.ID, Section: 1, IncludePrior: []int{0}, FuncName: "Build_ZzWitnessTextProbe"})
	require.NoError(t, err)
	parsesAsGo(t, out.Go)
	src := out.Go
	assert.Contains(t, src, `Witness(a.TermAs[Set[Nat]]("t₀ ∩ t₀"))`, "the ∃'s witness is its text\n--- source: ---\n%s", src)
	assert.Equal(t, 3, strings.Count(src, `a.TermAs[Set[Nat]]("t₀ ∩ t₀")`), "each witness over t₀ is its text\n--- source: ---\n%s", src)
	assert.NotContains(t, src, ".Apply(", "no term is spelled as a Go expression\n--- source: ---\n%s", src)
	replayEmittedInFamily(t, "sets/set_order", "ZzWitnessTextProbe", out)
}

// TestEmitSection_AClaimAtItsDoorSpellsTheBundlesOperators: the block's
// claim door reads its goal's hypotheses under the binders' names as
// under the Skolems' — `group_on(G₀)` binds `*` for a claim spelling G —
// so a claim over the closure's bundle is written with the chapter's
// operators, as its label is, and not with the constant applied. A
// claim that binds a variable of its own is written the same way: its
// binder at the chapter's type, no connective bracketed beyond need.
func TestEmitSection_AClaimAtItsDoorSpellsTheBundlesOperators(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus")
	}
	e, s := boundSession(t, "algebra/group/group")
	addStatement(t, s, "∀G:group_on(A). ∀x y z:A. x ∈ G.carrier ∧ y ∈ G.carrier ∧ z ∈ G.carrier ⇒ "+
		"((x * y) * z) * x ∈ G.carrier")
	for _, step := range []string{"strip_quant", "strip_imp", "strip_quant", "strip_imp"} {
		applyOnSoleGoal(t, e, s.ID, TacticReq{Type: step})
	}
	stated := soleGoal(t, e, s.ID).Statement.NumHyps()
	hyps := func(n int) func(core.Prop) bool { return func(g core.Prop) bool { return g.NumHyps() == stated+n } }
	// closes the goal keep accepts by the law at the group and every
	// other hypothesis.
	closes := func(keep func(core.Prop) bool) {
		goal := openGoalWhere(t, e, s, keep).Statement
		var facts []ByHypSpec
		for i := range goal.NumHyps() {
			if !strings.HasPrefix(ext.PrintTerm(goal.Hyp(i)), "group_on(") {
				facts = append(facts, hyp(i))
			}
		}
		applyTo(t, e, s, keep, TacticReq{Type: "by", ByHyps: facts, WithLemmas: []LemmaWithSpec{
			{Key: "group.MulIn", ReadAt: &ReadAtSpec{HypIndex: hypAt(t, e, s, keep, "group_on(")}}}})
	}
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "assert", ClaimText: "x₀ * y₀ ∈ G₀.carrier"})
	closes(hyps(0))
	applyTo(t, e, s, hyps(1), TacticReq{Type: "assert", ClaimText: "(x₀ * y₀) * z₀ ∈ G₀.carrier"})
	closes(hyps(1))
	applyTo(t, e, s, hyps(2), TacticReq{Type: "assert", ClaimText: "∀w:A. w ∈ G₀.carrier ⇒ w * x₀ ∈ G₀.carrier"})
	closes(hyps(2))
	closes(hyps(3))

	out := emitSoleResult(t, e, s, "Build_ZzClaimOperatorsProbe")
	src := out.Go
	assert.Contains(t, src, "\"x * y ∈ G.carrier\",\n\t\t\t\t\"x * y ∈ G.carrier\",\n", "the claim reads as its label\n--- source: ---\n%s", src)
	assert.Contains(t, src, "\"x * y * z ∈ G.carrier\",\n\t\t\t\t\"x * y * z ∈ G.carrier\",\n", "--- source: ---\n%s", src)
	assert.Contains(t, src, "\"∀w. w ∈ G.carrier ⇒ w * x ∈ G.carrier\",\n\t\t\t\t\"∀w:A. w ∈ G.carrier ⇒ w * x ∈ G.carrier\",\n",
		"the claim that binds a variable reads as its label, the binder typed\n--- source: ---\n%s", src)
	assert.NotContains(t, src, "group_mul(", "no claim spells the operator as its constant\n--- source: ---\n%s", src)
	assert.NotContains(t, src, ":var:", "no claim spells a binder as the kernel prints it\n--- source: ---\n%s", src)
	replayEmittedInFamily(t, "algebra/group/group", "ZzClaimOperatorsProbe", out)
}

// TestEmitSection_AClaimOverAVariableAPlainStripFixedReadsAtItsDoor: a
// strip run as a step of a branch fixes a variable no verb declares,
// and the member holds its name t₀ at two types — section 0 strips a ∀t
// at set(A) — so no declaration of the member registers it either. The
// block opened below the strip states it in its goal, and its doors
// read their goal's variables: the claims over t₀ are the claim door's
// texts, folded, and the witness over it a term text, where each was a
// ctx.MakePropText call passing the variable and a Go expression.
func TestEmitSection_AClaimOverAVariableAPlainStripFixedReadsAtItsDoor(t *testing.T) {
	e, s := boundSession(t, "sets/set_order")
	const lemma = "∀p:bool. (p ⇒ p) ∧ (∀t:set(A). t ⊆ t)"
	addStatement(t, s, lemma)
	universal := func(g core.Prop) bool { return !ext.MatchesFORALL(g.Conclusion()).IsZero() }
	closed := func(g core.Prop) bool { return !universal(g) }
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "split_conj"})
	applyTo(t, e, s, closed, TacticReq{Type: "auto"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "by", WithLemmas: []LemmaWithSpec{
		{Key: "set_order.SubsetRefl", TermSpecialize: map[string]string{"s": "t₀"}}}})
	require.True(t, s.sections[0].root.Proved())

	stateUnder(t, s, initialSegmentTable,
		"∀n:num. «S» ⊆ «S» ∧ (∀t:set(num). t ⊆ «S» ⇒ ((t ∪ t) ∪ t) ∪ t ⊆ «S»)", true)
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "split_conj"})
	applyTo(t, e, s, closed, TacticReq{Type: "by", WithLemmas: []LemmaWithSpec{{Text: lemma}}})
	// The branch strips its own ∀t and ⇒, then states two facts.
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_quant"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "strip_imp"})
	hyps := func(n int) func(core.Prop) bool { return func(g core.Prop) bool { return g.NumHyps() == n } }
	union := func(keep func(core.Prop) bool, facts []ByHypSpec, left string) {
		applyTo(t, e, s, keep, TacticReq{Type: "by", ByHyps: facts, WithLemmas: []LemmaWithSpec{
			{Key: "set_order.UnionSubset", TermSpecialize: map[string]string{"s": left, "t": "t₀", "u": "«S»"}}}})
	}
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "assert", ClaimText: "t₀ ∪ t₀ ⊆ «S»"})
	union(hyps(1), []ByHypSpec{hyp(0)}, "t₀")
	applyTo(t, e, s, hyps(2), TacticReq{Type: "assert", ClaimText: "(t₀ ∪ t₀) ∪ t₀ ⊆ «S»"})
	union(hyps(2), []ByHypSpec{hyp(0), hyp(1)}, "t₀ ∪ t₀")
	union(hyps(3), []ByHypSpec{hyp(0), hyp(1), hyp(2)}, "(t₀ ∪ t₀) ∪ t₀")
	require.True(t, s.sections[1].root.Proved())

	out, err := e.EmitSection(&EmitSectionRequest{SessionID: s.ID, Section: 1, IncludePrior: []int{0}, FuncName: "Build_ZzGoalVariableProbe"})
	require.NoError(t, err)
	parsesAsGo(t, out.Go)
	src := out.Go
	assert.Contains(t, src, "\"t₀ ∪ t₀ ⊆ «S»\",\n", "the claim is the claim door's text\n--- source: ---\n%s", src)
	assert.Contains(t, src, "\"t₀ ∪ t₀ ∪ t₀ ⊆ «S»\",\n", "--- source: ---\n%s", src)
	assert.NotRegexp(t, `\.(Have|Obtain)\([^\n]*\n[^\n]*\n\s*ctx\.MakePropText\(`, src, "no claim passes its variable to the Script's door\n--- source: ---\n%s", src)
	assert.Regexp(t, `\w\.TermAs\[Set\[Nat\]\]\("t₀ ∪ t₀"\)`, src, "the witness over t₀ is its text\n--- source: ---\n%s", src)
	assert.NotContains(t, src, ".Apply(", "no term is spelled as a Go expression\n--- source: ---\n%s", src)
	replayEmittedInFamily(t, "sets/set_order", "ZzGoalVariableProbe", out)
}
