// by_universe_reading_test.go — the apply rung reads a membership in the
// whole-type set as ⊤ in the rungs a By's ladder runs with that reading
// (_ByStep.universe; rungOpts.universe): a goal `x ∈ 𝕌` is closed, a
// guard `x ∈ 𝕌` asks for no supplier, a hypothesis guarded by one is its
// consequent — the three alike. The rungs come after the By as written,
// so a By that closes without the reading closes by the steps it closed
// by and on the rows it recorded; and no other door of the rung reads
// 𝕌.
package proof

import (
	"context"
	"fmt"
	"slices"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/stretchr/testify/require"
)

// universeScope is the vocabulary of the tests on a membership in the
// whole type: predicates of a number, a function, a set, points and
// truth values, over guardSupplyVocabulary, whose `set_member` and
// `universe` carry their definitions.
func universeScope() *dsl.ParseScope {
	num := ext.NumType
	return &dsl.ParseScope{
		Vars: map[string]core.HolType{
			"P":   core.MakeFun(num, core.TypeBool()),
			"K":   core.MakeFun(num, num, core.TypeBool()),
			"phi": core.MakeFun(num, num),
			"s":   core.MakeFun(num, core.TypeBool()),
			"a":   num, "b": num, "n": num,
			"Q": core.TypeBool(),
		},
		ConstMetas: guardSupplyVocabulary(),
	}
}

// universeLeaf is the leaf text states in scope, its leading antecedents
// assumed.
func universeLeaf(t *testing.T, scope *dsl.ParseScope, text string, antecedents int) *GoalStackNode {
	t.Helper()
	res := dsl.ParsePropTextInScope(text, scope)
	require.Empty(t, res.Errors, "%s: %v", text, res.Errors)
	sec := NewScript(makeStepTestEnv()).Section(res.Prop)
	for range antecedents {
		sec.Do(StripImp())
	}
	leaves := sec.UnsolvedLeaves()
	require.Len(t, leaves, 1)
	return leaves[0]
}

// universeLadderFailure is the failure of a By over the resident
// hypotheses of the leaf text states in scope, run through the whole
// ladder with the closer picks; "" where it closes.
func universeLadderFailure(t *testing.T, scope *dsl.ParseScope, text string, antecedents int, closer func(*_ByStep)) (failure string) {
	t.Helper()
	leaf := universeLeaf(t, scope, text, antecedents).Goal
	step := residentByStep(makeStepTestEnv(), t.Context(), leaf)
	closer(&step)
	defer func() {
		if r := recover(); r != nil {
			failure = fmt.Sprint(r)
		}
	}()
	step.apply(leaf)
	return ""
}

// asWritten leaves the By the refuter's, as its facts state it.
func asWritten(*_ByStep) {}

// A plain By reads a membership in the whole type as ⊤ where it compares
// statements: a goal that is one is closed, a guard that is one asks for
// no supplier, a hypothesis that denies one closes the leaf, and a law
// whose guards are memberships in 𝕌 applies with none of them supplied.
func TestBy_ReadsAMembershipInTheWholeTypeOnTheRung(t *testing.T) {
	for _, row := range []struct {
		name, text  string
		antecedents int
	}{
		{"a goal that is a membership in 𝕌", "Q ⇒ a ∈ 𝕌", 1},
		{"a goal that is a conjunction of them", "Q ⇒ a ∈ 𝕌 ∧ phi(n) ∈ 𝕌", 1},
		{"a goal under a binder", "Q ⇒ ∀i:num. phi(i) ∈ 𝕌", 1},
		{"a hypothesis guarded by one", "(a ∈ 𝕌 ⇒ Q) ⇒ Q", 1},
		{"a conjunctive guard one side of which is one", "P(n) ⇒ (a ∈ 𝕌 ∧ P(n) ⇒ Q) ⇒ Q", 2},
		{"a guard under a binder", "((∀i:num. phi(i) ∈ 𝕌) ⇒ Q) ⇒ Q", 1},
		{"a hypothesis that denies one", "a ∉ 𝕌 ⇒ Q", 1},
		{"a law whose guards are memberships in 𝕌", "(∀x y:num. x ∈ 𝕌 ∧ y ∈ 𝕌 ⇒ K(x, y)) ⇒ K(a, n)", 1},
		{"a law one of whose guards the context holds", "P(a) ⇒ (∀x y:num. P(x) ∧ y ∈ 𝕌 ⇒ K(x, y)) ⇒ K(a, n)", 2},
		{"a consequent that is the goal beside one", "P(n) ⇒ (P(n) ⇒ a ∈ 𝕌 ∧ K(n, n)) ⇒ K(n, n)", 2},
		{"a guard that is one beside a comparison of numerals", "(0 < 2 ∧ a ∈ 𝕌 ⇒ Q) ⇒ Q", 1},
	} {
		require.Empty(t, universeLadderFailure(t, universeScope(), row.text, row.antecedents, asWritten), row.name)
	}
}

// A hypothesis that is a membership in 𝕌 says nothing: beside a head
// that needs nothing of it the By closes as it would without it, and it
// supplies no goal.
func TestBy_AHypothesisInTheWholeTypeSuppliesNothing(t *testing.T) {
	require.Empty(t, universeLadderFailure(t, universeScope(), "a ∈ 𝕌 ⇒ P(n) ⇒ (P(n) ⇒ Q) ⇒ Q", 3, asWritten))
	require.NotEmpty(t, universeLadderFailure(t, universeScope(), "a ∈ 𝕌 ⇒ Q", 1, asWritten))
	require.NotEmpty(t, universeLadderFailure(t, universeScope(), "a ∈ 𝕌 ⇒ P(a)", 1, asWritten))
}

// What is read is the membership in 𝕌 alone. A membership in another
// set, an inclusion in 𝕌 and an equation with 𝕌 are not read, and the
// failure still names the guard.
func TestBy_ReadsNoOtherStatementAboutTheWholeType(t *testing.T) {
	for _, row := range []struct{ name, text string }{
		{"a membership in another set", "(a ∈ s ⇒ Q) ⇒ Q"},
		{"an inclusion in 𝕌", "(s ⊆ 𝕌 ⇒ Q) ⇒ Q"},
		{"an equation with 𝕌", "(s = 𝕌 ⇒ Q) ⇒ Q"},
	} {
		failure := universeLadderFailure(t, universeScope(), row.text, 1, asWritten)
		require.Contains(t, failure, "still guarded", "%s: the By must fail on the guard: %s", row.name, failure)
	}
}

// The reading rests on the definitions of set_member and universe: a
// membership spelled with the surface constants a parse falls back to,
// which carry none, is not read.
func TestBy_AMembershipWithoutItsDefinitionsIsNotRead(t *testing.T) {
	surface := &dsl.ParseScope{Vars: universeScope().Vars}
	failure := universeLadderFailure(t, surface, "(a ∈ 𝕌 ⇒ Q) ⇒ Q", 1, asWritten)
	require.Contains(t, failure, "still guarded", "the By must fail on the guard: %s", failure)
}

// The universe rungs are the refuter's By's and the arithmetic closer's.
// Raw runs the bare spelling once, with no conditioning stage and so no
// rung.
func TestBy_RawReadsNoMembershipInTheWholeType(t *testing.T) {
	raw := func(step *_ByStep) { step.shape = &ByShape{raw: true} }
	require.NotEmpty(t, universeLadderFailure(t, universeScope(), "(a ∈ 𝕌 ⇒ Q) ⇒ Q", 1, raw))
	require.Empty(t, universeLadderFailure(t, universeScope(), "a ∈ 𝕌 ⇒ (a ∈ 𝕌 ⇒ Q) ⇒ Q", 2, raw),
		"a listed fact supplies the guard as it always did")
}

// The reading is one for the three places the rung reads a statement —
// the goal, a hypothesis of the context, the antecedent of a head — and
// it is the door's: the rung at a door that does not read 𝕌 declines
// each of them, and closes what the context supplies as it states it.
func TestApplyClose_TheUniverseReadingIsTheDoors(t *testing.T) {
	rung := func(universe bool) rungOpts {
		return rungOpts{depth: antecedentApplies, ctx: t.Context(), discharge: context.Background(), plain: true, universe: universe}
	}
	closes := func(text string, antecedents int, universe bool) bool {
		t.Helper()
		leaf := universeLeaf(t, universeScope(), text, antecedents)
		var claims []*GoalStackNode
		closed, _ := applyClose(leaf, &claims, nil, rung(universe))
		require.Equal(t, closed, leaf.Proved(), "%s: the rung reports the leaf it left", text)
		return closed
	}
	for _, row := range []struct {
		name, text  string
		antecedents int
	}{
		{"the goal", "Q ⇒ a ∈ 𝕌", 1},
		{"a hypothesis of the context", "(a ∈ 𝕌 ⇒ Q) ⇒ Q", 1},
		{"a hypothesis that denies one", "a ∉ 𝕌 ⇒ Q", 1},
		{"the antecedent of a head", "(∀x y:num. x ∈ 𝕌 ∧ y ∈ 𝕌 ⇒ K(x, y)) ⇒ K(a, n)", 1},
		{"the antecedent of a head, under a binder", "(∀x:num. (∀i:num. K(i, x) ⇒ phi(i) ∈ 𝕌) ⇒ P(x)) ⇒ P(a)", 1},
	} {
		require.True(t, closes(row.text, row.antecedents, true), "%s, at a door that reads 𝕌", row.name)
		require.False(t, closes(row.text, row.antecedents, false), "%s, at a door that does not", row.name)
	}
	require.True(t, closes("a ∈ 𝕌 ⇒ (a ∈ 𝕌 ⇒ Q) ⇒ Q", 2, false), "a guard the context states is supplied at either door")
	require.False(t, closes("(a ∈ s ⇒ Q) ⇒ Q", 1, true), "a membership in another set is not read at a door that reads 𝕌")
}

// On the spine a fact's guard is discharged from the context alone, and
// the spine's door does not read 𝕌: a guard `a ∈ 𝕌` the context does not
// state stays where it was written, so the hypothesis a later step reads
// is the one it read before the reading.
func TestDischargeGuards_TheSpineReadsNoMembershipInTheWholeType(t *testing.T) {
	leaf := universeLeaf(t, universeScope(), "(a ∈ 𝕌 ⇒ Q) ⇒ P(n)", 1)
	guarded := leaf.Goal.Hyp(0)
	node, instance := dischargeGuards(leaf, guarded, false, newRungOpts(t.Context(), 0), nil)
	require.True(t, instance.AlphaEquals(guarded), "the instance keeps its guard: %s", ext.PrintTerm(instance))
	require.Same(t, leaf, node)
	require.Empty(t, leaf.Children(), "and nothing is stepped")
}

// The rung notes, for the ladder, a membership in 𝕌 that a statement it
// reads spells — in the goal, a hypothesis or a head, at a door that
// does not read it — and notes nothing on a leaf that spells none.
func TestApplyClose_NotesAMembershipInTheWholeTypeInSight(t *testing.T) {
	noted := func(text string, antecedents int) bool {
		t.Helper()
		leaf := universeLeaf(t, universeScope(), text, antecedents)
		sight := false
		var claims []*GoalStackNode
		applyClose(leaf, &claims, nil, rungOpts{depth: antecedentApplies, ctx: t.Context(), discharge: context.Background(),
			plain: true, sight: &sight})
		return sight
	}
	require.True(t, noted("a ∈ 𝕌", 0), "a goal with no hypothesis")
	require.True(t, noted("Q ⇒ a ∈ 𝕌", 1), "the goal")
	require.True(t, noted("(a ∈ 𝕌 ⇒ Q) ⇒ P(n)", 1), "a hypothesis")
	require.True(t, noted("(∀x:num. x ∈ 𝕌 ⇒ P(x)) ⇒ P(a)", 1), "the antecedent of a head")
	require.False(t, noted("(a ∈ s ⇒ Q) ⇒ P(n)", 1), "a membership in another set")
	require.False(t, noted("P(n) ⇒ (P(n) ⇒ Q) ⇒ Q", 2), "no membership at all")
}

// universeLaw's instance at a point has the guard that the point is in
// 𝕌: a premise the universe reading discharges on any leaf.
const universeLaw = "∀y:num. y ∈ 𝕌 ⇒ zz_gs_ok(y)"

// universeLawAt is universeLaw as a By's premise: cited at a, or bare.
func universeLawAt(t *testing.T, bare bool) ByPremiseSpec {
	t.Helper()
	spec := ByPremiseSpec{Install: prop.MakeProp(parseGuardSupply(t, universeLaw)), Describe: "every point of the whole type satisfies zz_gs_ok"}
	if !bare {
		spec.Witnesses = []core.Term{guardSupplyTerm(t, "a")}
	}
	return spec
}

// A law cited at its witnesses whose instance's guard is a membership in
// 𝕌 takes its stated form, and a law cited bare applies to the goal with
// that guard unsupplied: the By closes with no refutation and no plan,
// and replays from an empty store. A guard under a binder, `∀i. h(i) ∈ 𝕌`,
// reads the same.
func TestBy_ALawReadAtTheWholeTypeClosesKeyless(t *testing.T) {
	insert := "∀b:num. ∀u:(num → bool). b ∈ 𝕌 ∧ zz_gs_finite(u) ⇒ zz_gs_finite(zz_gs_insert(b, u))"
	requireKeyless(t, "a membership in 𝕌 beside a resident guard, the law at its witnesses",
		runGuardSupply(t, []string{"zz_gs_finite(t)"}, "zz_gs_finite(zz_gs_insert(a, t))", residentAt(0), lawAt(insert, "a", "t")))
	requireKeyless(t, "the same law cited bare",
		runGuardSupply(t, []string{"zz_gs_finite(t)"}, "zz_gs_finite(zz_gs_insert(a, t))", residentAt(0), lawAt(insert)))
	sum := "∀u:(num → bool). ∀h:(num → num). (∀i:num. h(i) ∈ 𝕌) ∧ zz_gs_finite(u) ⇒ zz_gs_ok(zz_gs_sum(u, h))"
	requireKeyless(t, "a guard under a binder, the law at its witnesses",
		runGuardSupply(t, []string{"zz_gs_finite(t)"}, "zz_gs_ok(zz_gs_sum(t, phi))", residentAt(0), lawAt(sum, "t", "phi")))
	requireKeyless(t, "a guard under a binder, the law cited bare",
		runGuardSupply(t, []string{"zz_gs_finite(t)"}, "zz_gs_ok(zz_gs_sum(t, phi))", residentAt(0), lawAt(sum)))
}

// gsUniverseChain is a chain of two equations and a goal that needs a
// third, which universeEquation states at r behind the guard `r ∈ 𝕌`:
//
//	phi(a) = g(n),  g(n) = zz_gs_smul(r, r)  ⊢  phi(a) = zz_gs_dim
//
// No shaping closes the chain, so a By over it reaches the refuter, and
// the refuter does not discharge the guard.
func gsUniverseChain(t *testing.T) Prop {
	t.Helper()
	var hyps []core.Term
	for _, h := range []string{"phi(a) = g(n)", "g(n) = zz_gs_smul(r, r)"} {
		hyps = append(hyps, parseGuardSupply(t, h))
	}
	return prop.MakeProp(parseGuardSupply(t, "phi(a) = zz_gs_dim"), hyps...)
}

// universeEquation is the law gsUniverseChain's close needs at r.
const universeEquation = "∀y:num. y ∈ 𝕌 ⇒ zz_gs_smul(y, y) = zz_gs_dim"

// A recording records what its replay does. Where the reading closes the
// leaf, the live By closes at the probe reading 𝕌 with no certificate,
// and its strict replay at the universe rung from an empty store. Where
// the refuter closes the By as written after the reading fired on a
// probe, neither names the reading. Where the close needs both — the
// law's guard read ⊤ at its install, and the refuter for the chain — the
// live By closes at its last rung on one certificate, and the strict
// replay there on that row. The reading is a use of no capability.
func TestBy_ARecordingsUniverseCloseIsItsReplays(t *testing.T) {
	installTestArith()
	equation := ByPremiseSpec{Install: prop.MakeProp(parseGuardSupply(t, universeEquation)),
		Witnesses: []core.Term{guardSupplyTerm(t, "r")}, Describe: "the square of a point of the whole type is zz_gs_dim"}
	for _, row := range []struct {
		name     string
		sequent  Prop
		law      ByPremiseSpec
		route    string
		universe bool
		keys     int
	}{
		{"the reading closes", prop.MakeProp(parseGuardSupply(t, "zz_gs_ok(a)")), universeLawAt(t, false), "apply/conditioning", true, 0},
		{"the refuter closes the By as written", gsChain(t), universeLawAt(t, false), "cnf live refute", false, 1},
		{"the refuter closes once the reading has discharged a guard", gsUniverseChain(t), equation, "cnf live refute", true, 1},
	} {
		t.Run(row.name, func(t *testing.T) {
			spec := residentBySpec(row.sequent)
			spec.Premises = append(spec.Premises, row.law)
			store := newGroundByStore()

			closed, routes, recorded := numeralLadder(t, row.sequent, spec, store, false, false, "prop_universe_recording")
			require.True(t, closed, "the live By closes")
			require.Contains(t, routes, row.route)
			require.Equal(t, row.universe, containsRoute(routes, byUniverseRoute), "the close names the reading where it closed by it: %s", routes)
			require.Len(t, store.Proofs(), row.keys)
			require.Empty(t, recorded, "the reading is a use of no capability")

			closed, routes, replayed := numeralLadder(t, row.sequent, spec, store, true, false, "prop_universe_replay")
			require.True(t, closed, "the strict replay closes on what the recording wrote")
			require.Equal(t, row.universe, containsRoute(routes, byUniverseRoute), "at the rung the recording closed at: %s", routes)
			require.Equal(t, recorded, replayed, "the replay uses what the recording recorded")
		})
	}
}

// containsRoute reports whether routes, a close's routes as the By
// reports them, names route.
func containsRoute(routes, route string) bool {
	return slices.Contains(strings.Split(routes, ", "), route)
}

// gsUniverseGuardedChain is gsChain with its conclusion the guard of
// universeLaw at a: the chain's end gives `a ∈ 𝕌`, which the law needs
// for the goal zz_gs_ok(a). The apply rung does not supply the guard
// from the chain and the refuter does, so the By as written closes at
// the conditioned rung, on a certificate; the universe reading reads the
// guard ⊤ and closes the leaf alone.
func gsUniverseGuardedChain(t *testing.T) Prop {
	t.Helper()
	var hyps []core.Term
	for _, h := range []string{"phi(a) = g(n)", "g(n) = phi(r)", "phi(r) = g(x)", "phi(a) = g(x) ⇒ a ∈ 𝕌"} {
		hyps = append(hyps, parseGuardSupply(t, h))
	}
	return prop.MakeProp(parseGuardSupply(t, "zz_gs_ok(a)"), hyps...)
}

// conditionedAsWritten closes the By spec states on sequent at the
// conditioned rung as written, live on store, and nowhere else: what a
// recording made before the rung read 𝕌 wrote for a By that reaches the
// refuter. The premises are the ladder's (ApplyByStep): a named law
// carries its clause form.
func conditionedAsWritten(t *testing.T, sequent Prop, spec BySpec, store *groundByStore) {
	t.Helper()
	env := numeralLadderEnv(t, store, false)
	premises := make([]byPremise, len(spec.Premises))
	for i, p := range spec.Premises {
		premises[i] = byPremise{install: p.Install, witnesses: p.Witnesses, resident: p.Resident, describe: p.Describe}
		if !p.Resident {
			premises[i].clause = p.Install
			if nl := InstallForm(p.Install.AsProp()); nl != nil {
				premises[i].clause = nl
			}
		}
	}
	step := _ByStep{premises: premises, env: env, ctx: t.Context(), spine: CreateGoalStack(sequent),
		condition: true, s4: &byS4State{}}
	require.NotNil(t, step.applyInner(sequent), "fixture: the By as written closes at the conditioned rung")
}

// A live run closes on the rows the store holds for the By as written
// where the reading alone would close the leaf, as its strict replay
// does: the member recorded again reads the rows it recorded, by the
// steps it closed by. On an empty store the reading's close is the By's,
// live and under the replay alike.
func TestBy_ALiveRunOnRecordedRowsReadsNoMembershipInTheWholeType(t *testing.T) {
	for _, row := range []struct {
		name  string
		bare  bool
		plans int
	}{
		{"a certificate of the conditioned leaf", false, 0},
		{"a plan and the conditioned leaf's certificate", true, 1},
	} {
		t.Run(row.name, func(t *testing.T) {
			sequent := gsUniverseGuardedChain(t)
			spec := residentBySpec(sequent)
			spec.Premises = append(spec.Premises, universeLawAt(t, row.bare))

			store := newGroundByStore()
			conditionedAsWritten(t, sequent, spec, store)
			require.Len(t, store.Proofs(), 1, "fixture: the By as written closes at the refuter")
			require.Len(t, store.Plans(), row.plans)

			closed, routes, _ := numeralLadder(t, sequent, spec, store, false, false, "prop_universe_rows_again")
			require.True(t, closed, "the live run on the recorded rows closes")
			require.Equal(t, "cnf cached certificate", routes, "on the rows, and not by the reading")
			require.Len(t, store.Proofs(), 1, "and writes no certificate")
			require.Len(t, store.Plans(), row.plans, "and no plan")

			closed, routes, _ = numeralLadder(t, sequent, spec, store, true, false, "prop_universe_rows_replay")
			require.True(t, closed, "the strict replay closes on the same rows")
			require.Equal(t, "cnf cached certificate", routes)

			empty := newGroundByStore()
			closed, routes, _ = numeralLadder(t, sequent, spec, empty, false, false, "prop_universe_rows_fresh")
			require.True(t, closed, "on an empty store the live By closes")
			require.True(t, containsRoute(routes, byUniverseRoute), "by the reading: %s", routes)
			require.Empty(t, empty.Proofs(), "which costs no certificate")
			require.Empty(t, empty.Plans(), "and no plan")
			closed, routes, _ = numeralLadder(t, sequent, spec, empty, true, false, "prop_universe_rows_fresh_replay")
			require.True(t, closed, "and its strict replay closes, from the empty store")
			require.True(t, containsRoute(routes, byUniverseRoute), "at the universe rung: %s", routes)
		})
	}
}

// The facts come first: a guard a listed fact states is supplied by that
// fact, and the universe reading is not asked — so a proof written
// before the reading, which listed the fact because it had to, closes at
// the rung it closed at.
func TestBy_AListedFactSuppliesItsGuardWithoutTheUniverseReading(t *testing.T) {
	for _, row := range []struct {
		name, text  string
		antecedents int
	}{
		{"the guard listed as written", "a ∈ 𝕌 ⇒ (a ∈ 𝕌 ⇒ Q) ⇒ Q", 2},
		{"a conjunctive guard listed conjunct by conjunct", "a ∈ 𝕌 ⇒ P(n) ⇒ (a ∈ 𝕌 ∧ P(n) ⇒ Q) ⇒ Q", 3},
		{"a law's guard supplied by a law listed with it", "(∀x:num. x ∈ 𝕌) ⇒ (∀x y:num. x ∈ 𝕌 ∧ y ∈ 𝕌 ⇒ K(x, y)) ⇒ K(a, n)", 2},
	} {
		sequent := universeLeaf(t, universeScope(), row.text, row.antecedents).Goal
		for _, strict := range []bool{false, true} {
			closed, routes, _ := numeralLadder(t, sequent, residentBySpec(sequent), newGroundByStore(), strict, false,
				core.PropKey("prop_universe_listed"))
			require.True(t, closed, "%s (strict %t)", row.name, strict)
			require.False(t, containsRoute(routes, byUniverseRoute), "%s (strict %t): the listed fact supplies the guard: %s", row.name, strict, routes)
		}
	}
}

// A By no rung closes whose last rung read a membership in 𝕌 reports
// that rung's failure: a guard the reading discharged is not listed, the
// part of it the context does not supply is, and the failure says which
// rung it is of — and, where the closer was handed a premise guarded by
// such a membership, that the closer does not read it. A By with no
// such membership in sight has no universe rung to report, live.
func TestBy_AFailureListsNoGuardTheUniverseReadingDischarged(t *testing.T) {
	failure := universeLadderFailure(t, universeScope(), "(a ∈ 𝕌 ∧ P(n) ⇒ Q) ⇒ Q", 1, asWritten)
	require.Contains(t, failure, byUniverseNote)
	require.Contains(t, failure, "the context does not supply P(n)", "the part of the guard the context lacks is listed: %s", failure)
	require.NotContains(t, failure, "the context does not supply a ∈ 𝕌", "the part the reading discharged is not: %s", failure)
	require.Contains(t, failure, "but its antecedent P(n) is not in the context", "and the rung's miss names that part alone: %s", failure)

	// The closer is handed its leaf as written: where the close needs it to
	// use a premise guarded by a membership in 𝕌, the By fails, and the
	// failure says how the By hands the closer the consequent.
	const chained = "phi(a) = n ⇒ (a ∈ 𝕌 ⇒ phi(a) = phi(b)) ⇒ phi(b) = n"
	failure = universeLadderFailure(t, universeScope(), chained, 2, asWritten)
	require.Contains(t, failure, byUniverseNote)
	require.Contains(t, failure, "1 premise(s) of this leaf are guarded by a membership in 𝕌", "the failure names the guarded premise: %s", failure)
	require.NotContains(t, failure, "the context does not supply a ∈ 𝕌")
	require.Empty(t, universeLadderFailure(t, universeScope(), "a ∈ 𝕌 ⇒ "+chained, 3, asWritten), "with the fact listed the refuter uses the premise")

	unread := universeLadderFailure(t, universeScope(), "(P(n) ⇒ Q) ⇒ Q", 1, asWritten)
	require.Contains(t, unread, "the context does not supply P(n)")
	require.NotContains(t, unread, byUniverseNote, "a By with no membership in 𝕌 in sight runs no universe rung: %s", unread)
}

// The arithmetic closer's By reads a membership in 𝕌 in its last rung: a
// law cited at its witnesses whose guard is one takes its stated form
// there, and the closer decides the goal from the equation it states.
// The closer itself does not read the guard: as written the instance
// stays a clause it decides nothing from.
func TestByArith_ReadsAGuardInTheWholeType(t *testing.T) {
	installTestArith()
	sequent := prop.MakeProp(parseGuardSupply(t, "zz_gs_smul(a, a) + 1 = a + 2"))
	spec := BySpec{Arith: true, Premises: []ByPremiseSpec{{
		Install:   prop.MakeProp(parseGuardSupply(t, "∀y:num. y ∈ 𝕌 ⇒ zz_gs_smul(y, y) = y + 1")),
		Witnesses: []core.Term{guardSupplyTerm(t, "a")}, Describe: "the square of a point of the whole type is its successor"}}}
	for _, strict := range []bool{false, true} {
		closed, routes, _ := numeralLadder(t, sequent, spec, newGroundByStore(), strict, false, "prop_universe_arith")
		require.True(t, closed, "the arithmetic closer's By closes (strict %t)", strict)
		require.True(t, containsRoute(routes, byUniverseRoute), "at its universe rung (strict %t): %s", strict, routes)
	}

	other := spec
	other.Premises = []ByPremiseSpec{{
		Install:   prop.MakeProp(parseGuardSupply(t, "∀y:num. y ∈ {p:num | zz_gs_ok(p)} ⇒ zz_gs_smul(y, y) = y + 1")),
		Witnesses: []core.Term{guardSupplyTerm(t, "a")}, Describe: "the square of a point of a set is its successor"}}
	closed, _, _ := numeralLadder(t, sequent, other, newGroundByStore(), false, false, "prop_universe_arith_other")
	require.False(t, closed, "a guard in another set is not read")
}
