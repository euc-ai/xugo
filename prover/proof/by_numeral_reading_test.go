package proof

import (
	"fmt"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/stretchr/testify/require"
)

// byLadderFailure is the failure of a plain By over the resident
// hypotheses of the leaf text states, its leading antecedents assumed,
// run through the whole ladder — the conditioned rung, where the apply
// rung runs, included — in the proof scope is of; "" where it closes.
func byLadderFailure(t *testing.T, scope *ProofScope, text string, antecedents int) (failure string) {
	t.Helper()
	return ladderFailure(t, scope, text, antecedents, func(*_ByStep) {})
}

// ladderFailure is byLadderFailure of the By closer picks: the set
// driver's, the arithmetic closer's.
func ladderFailure(t *testing.T, scope *ProofScope, text string, antecedents int, closer func(*_ByStep)) (failure string) {
	t.Helper()
	res := dsl.ParsePropTextInScope(text, lawScope())
	require.Empty(t, res.Errors, "%v", res.Errors)
	sec := NewScript(makeStepTestEnv()).Section(res.Prop)
	for range antecedents {
		sec.Do(StripImp())
	}
	leaves := sec.UnsolvedLeaves()
	require.Len(t, leaves, 1)
	leaf := leaves[0].Goal
	step := residentByStep(makeStepTestEnv(), t.Context(), leaf)
	step.scope = scope
	closer(&step)
	defer func() {
		if r := recover(); r != nil {
			failure = fmt.Sprint(r)
		}
	}()
	step.apply(leaf)
	return ""
}

// A plain By reads a statement at its numerals where it compares
// statements: a guard that reads ⊤ asks for no supplier, a goal that
// reads ⊤ is closed, a hypothesis that reads ⊥ closes the leaf, and two
// statements one numeral term apart are one.
func TestBy_ReadsNumeralsOnTheRung(t *testing.T) {
	for _, row := range []struct {
		name, text  string
		antecedents int
	}{
		{"a guard that is a comparison of numerals", "(0 < 2 ⇒ Q) ⇒ Q", 1},
		{"a disequation of numerals as a guard", "(4 ≠ 0 ⇒ Q) ⇒ Q", 1},
		{"an equation of numerals as a guard", "(1 + 1 = 2 ⇒ Q) ⇒ Q", 1},
		{"a conjunctive guard one side of which is a comparison of numerals", "P(n) ⇒ (0 < 2 ∧ P(n) ⇒ Q) ⇒ Q", 2},
		{"a goal that is a comparison of numerals", "Q ⇒ 0 < 2", 1},
		{"a goal resident up to a numeral term", "P(0 + 1) ⇒ P(1)", 1},
		{"a guard resident up to a numeral term", "P(3) ⇒ (P(2 + 1) ⇒ Q) ⇒ Q", 2},
		{"a consequent that is the goal up to a numeral term", "P(n) ⇒ (P(n) ⇒ K(2 + 1)) ⇒ K(3)", 2},
		{"a law read at a numeral, its guards and its conclusion at sums",
			"P(3) ⇒ (P(2 + 1) ∧ 1 ≤ 2 + 1 ⇒ K(2 + 1)) ⇒ K(3)", 2},
		{"a hypothesis that is a false comparison of numerals", "2 < 0 ⇒ Q", 1},
		{"a disjunction one side of which is a false comparison of numerals", "(8 = 0 ∨ Q) ⇒ Q", 1},
		{"a quantified guard whose body is a comparison of numerals", "((∀i:num. P(i) ⇒ 0 ≤ 0) ⇒ Q) ⇒ Q", 1},
	} {
		require.Empty(t, byLadderFailure(t, nil, row.text, row.antecedents), row.name)
	}
}

// What names a variable is not read: a reflexive bound, a bound a law
// gives, a consequence of a resident bound stay the arithmetic closer's
// or a cited law's, and the failure still says so.
func TestBy_ReadsNoArithmeticOfVariables(t *testing.T) {
	for _, row := range []struct {
		name, text  string
		antecedents int
	}{
		{"a reflexive bound", "(n + 1 ≤ n + 1 ⇒ Q) ⇒ Q", 1},
		{"a bound a law gives", "(0 ≤ n ⇒ Q) ⇒ Q", 1},
		{"a consequence of a resident bound", "n + 1 < 3 ⇒ (n < 3 ⇒ Q) ⇒ Q", 2},
	} {
		failure := byLadderFailure(t, nil, row.text, row.antecedents)
		require.Contains(t, failure, "still guarded", "%s: the By must fail on the guard: %s", row.name, failure)
		require.Contains(t, failure, "arithmetic decides this guard", row.name)
	}
}

// The reading's rungs are the refuter's By's. The set driver's By has
// none and reads no numeral: its rung is run once, with no By as written
// tried before it.
func TestBy_TheSetDriverReadsNoNumeral(t *testing.T) {
	settac := func(step *_ByStep) { step.settac = true }
	require.NotEmpty(t, ladderFailure(t, nil, "(0 < 2 ⇒ Q) ⇒ Q", 1, settac))
	require.NotEmpty(t, ladderFailure(t, nil, "P(0 + 1) ⇒ P(1)", 1, settac))
	require.Empty(t, ladderFailure(t, nil, "0 < 2 ⇒ (0 < 2 ⇒ Q) ⇒ Q", 2, settac), "a listed fact supplies the guard as it always did")
}

// The match as spelled comes first: a law stated at `m + 1`, cited bare,
// is pinned from a goal spelled `2 + 1` as it was before the reading.
func TestBy_ALawAtASumIsPinnedFromTheGoalAsSpelled(t *testing.T) {
	require.Empty(t, byLadderFailure(t, nil, "P(2) ⇒ (∀m:num. P(m) ⇒ K(m + 1)) ⇒ K(2 + 1)", 2))
}

// The reading is the rung's: the leaf the refuter is handed keeps every
// hypothesis as written. A numeral fact the author listed is what the
// refuter uses once its own substitution has made the comparison — it
// does not compute — so a close that needs `3 ≠ 0` after `e = 3` closes
// with the fact listed, and the fact is not read away.
func TestBy_TheRefutersLeafKeepsAListedNumeralFact(t *testing.T) {
	require.Empty(t, byLadderFailure(t, nil, "f(0) = 3 ⇒ 3 ≠ 0 ⇒ (∀i:num. i ≠ 0 ⇒ P(i)) ⇒ P(f(0))", 3))
}

// On the spine a fact's guard is discharged from the context alone, and
// a guard that reads ⊤ needs none of it: the instance is brought down to
// its consequent with no fact listed.
func TestDischargeGuards_AGuardThatReadsTrueNeedsNoSupplier(t *testing.T) {
	res := dsl.ParsePropTextInScope("(0 < 2 ∧ 1 ≤ 2 + 1 ⇒ Q) ⇒ S", lawScope())
	require.Empty(t, res.Errors, "%v", res.Errors)
	sec := NewScript(makeStepTestEnv()).Section(res.Prop)
	sec.Do(StripImp())
	leaves := sec.UnsolvedLeaves()
	require.Len(t, leaves, 1)
	leaf := leaves[0]
	node, instance := dischargeGuards(leaf, leaf.Goal.Hyp(0), false, newRungOpts(t.Context(), 0), nil)
	require.Equal(t, "Q", ext.PrintTerm(instance), "the instance is its consequent once the guard is discharged")
	require.True(t, node.Goal.AnyHyp(instance.AlphaEquals), "and the consequent is resident")
}

// A law cited at its witnesses whose instance's guard is a comparison of
// numerals, or is resident up to a numeral term, takes its stated form:
// the By closes with no refutation and no plan, and replays from an
// empty store. Before the reading the first fell to its clause form on
// the guard `0 < 2`, and the second on a size `2 + 1` beside a resident
// size 3 — a law stated at `n + 1` and read at 2, against a goal spelled
// at 3.
func TestBy_AWitnessedLawReadAtANumeralClosesKeyless(t *testing.T) {
	requireKeyless(t, "a comparison of numerals beside a resident guard",
		runGuardSupply(t, []string{"zz_gs_finite(t)"}, "zz_gs_finite(zz_gs_insert(a, t))", residentAt(0),
			lawAt("∀b:num. ∀u:(num → bool). 0 < 2 ∧ zz_gs_finite(u) ⇒ zz_gs_finite(zz_gs_insert(b, u))", "a", "t")))
	requireKeyless(t, "a law stated at n + 1, read at 2",
		runGuardSupply(t, []string{"zz_gs_has_size(t, 3)"}, "zz_gs_ok(3)", residentAt(0),
			lawAt("∀n:num. ∀u:(num → bool). zz_gs_has_size(u, n + 1) ∧ 1 ≤ n + 1 ⇒ zz_gs_ok(n + 1)", "2", "t")))
}

// A fact in hand discharges its guards from the facts listed with it,
// and a guard that is a comparison of numerals from none: the instance
// comes down to its consequent with nothing listed. A fact that states
// that guard, listed, is not one the instance does not need — a proof
// written before the reading listed it because it had to, and it still
// states a guard of the instance.
func TestFactInHand_ANumeralGuardNeedsNoFactAndToleratesOne(t *testing.T) {
	ctx := NewScript(makeStepTestEnv())
	const statement = "∀P R:num → bool. ∀u:num. (∀x. 0 < 2 ⇒ P(x) ∧ R(x)) ⇒ R(u) ∧ P(u)"
	unlisted := provesInHand(t, func() *GoalStackNode {
		return ctx.Theorem(statement,
			func(a *Argument, P, R *ext.Expr[natSet], u *ext.Expr[ext.Nat], both Fact) {
				parts := a.Conjuncts(both.At(u), "P at u", "R at u")
				a.Show("both parts", By(parts[1], parts[0]))
			})
	})
	require.True(t, unlisted != nil && unlisted.Proved())
	listed := provesInHand(t, func() *GoalStackNode {
		return ctx.Theorem(statement,
			func(a *Argument, P, R *ext.Expr[natSet], u *ext.Expr[ext.Nat], both Fact) {
				positive := a.Have("two is positive", "0 < 2", ByArith())
				parts := a.Conjuncts(GroupPremises(positive, both.At(u)), "P at u", "R at u")
				a.Show("both parts", By(parts[1], parts[0]))
			})
	})
	require.True(t, listed != nil && listed.Proved())
}

// The numerals are evaluated by the theorems of the arithmetic bundles,
// so a proof those rest on reads none: under a scope whose policy
// withholds ℕ's bundle the By is the By it was. A proof that may use the
// bundle has the reading, and a reading that closed something is on its
// record as a use of the bundle.
func TestBy_TheNumeralReadingFollowsTheProofsPolicy(t *testing.T) {
	installTestArith()
	const guarded = "(0 < 2 ⇒ Q) ⇒ Q"

	withheld := NewProofScope(scopeTestNatBlocked)
	require.False(t, withheld.ArithPolicy().Nat, "fixture: the scope's target is in ℕ's bundle's foundation")
	failure := byLadderFailure(t, withheld, guarded, 1)
	require.Contains(t, failure, "still guarded", "a proof ℕ's bundle rests on reads no numeral: %s", failure)
	require.Empty(t, withheld.Used(), "and records no use of it")

	allowed := NewProofScope(core.PropKey("prop_numeral_reading_free"))
	require.True(t, allowed.ArithPolicy().Nat, "fixture: the scope may use ℕ's bundle")
	require.Empty(t, byLadderFailure(t, allowed, guarded, 1))
	require.Equal(t, []string{CapabilityArithNat}, allowed.Used(), "the reading is a use of ℕ's bundle and of no other")

	unread := NewProofScope(core.PropKey("prop_numeral_reading_unread"))
	require.Empty(t, byLadderFailure(t, unread, "Q ⇒ (Q ⇒ S) ⇒ S", 2))
	require.Empty(t, unread.Used(), "a By that read no numeral records no use")
}

// The facts come first: a guard a listed fact states is supplied by that
// fact, as written or conjunct by conjunct, and the numeral reading is
// not asked — so a proof written before the reading closes by the steps
// it closed by, and records no use of the bundle.
func TestBy_AListedNumeralFactSuppliesItsGuardWithoutTheReading(t *testing.T) {
	installTestArith()
	for _, row := range []struct {
		name, text  string
		antecedents int
	}{
		{"the guard listed as written", "0 < 2 ⇒ (0 < 2 ⇒ Q) ⇒ Q", 2},
		{"a conjunctive guard listed conjunct by conjunct", "0 < 2 ⇒ P(n) ⇒ (0 < 2 ∧ P(n) ⇒ Q) ⇒ Q", 3},
	} {
		scope := NewProofScope(core.PropKey("prop_numeral_reading_listed_" + row.name))
		require.Empty(t, byLadderFailure(t, scope, row.text, row.antecedents), row.name)
		require.Empty(t, scope.Used(), "%s: the listed fact supplies the guard, and no bundle is used", row.name)
	}
}

// numeralLaw's instance at 2 has the guard 0 < 2, which the numeral
// reading reads ⊤: a premise that makes the reading fire on any leaf.
const numeralLaw = "∀n:num. 0 < n ⇒ zz_gs_ok(n)"

// numeralLawAtTwo is numeralLaw as a By's premise, cited at 2.
func numeralLawAtTwo(t *testing.T) ByPremiseSpec {
	t.Helper()
	return ByPremiseSpec{Install: prop.MakeProp(parseGuardSupply(t, numeralLaw)),
		Witnesses: []core.Term{guardSupplyTerm(t, "2")}, Describe: "positive arguments satisfy zz_gs_ok"}
}

// guardSupplyTerm reads text in the guard-supply vocabulary.
func guardSupplyTerm(t *testing.T, text string) core.Term {
	t.Helper()
	res := dsl.ParseTermTextInScope(text, nil, guardSupplyScope(), nil)
	require.Empty(t, res.Errors, "%s: %v", text, res.Errors)
	return res.Term
}

// The probe reading numerals is the one rung a live ladder runs and a
// strict replay does not, so what it uses is the proof's only where the
// ladder keeps its close. On zz_gs_good(2) the reading fires — the law's
// guard at 2 reads ⊤ — and the leaf still needs the refuter, which the
// probe bars; on zz_gs_ok(2) the reading closes the leaf. The probe's
// attempt run on the proof's own scope notes ℕ's bundle either way; the
// probe notes it on a trial, which it hands back with a close, and the
// proof's record holds nothing until the ladder accepts the trial of a
// close it keeps.
func TestBy_TheNumeralProbeHoldsItsUseOnATrial(t *testing.T) {
	installTestArith()
	law := numeralLawAtTwo(t)
	for _, row := range []struct {
		goal   string
		closes bool
	}{{"zz_gs_ok(2)", true}, {"zz_gs_good(2)", false}} {
		t.Run(row.goal, func(t *testing.T) {
			leaf := prop.MakeProp(parseGuardSupply(t, row.goal))
			over := func(target core.PropKey) _ByStep {
				step := residentByStep(makeStepTestEnv(), t.Context(), leaf)
				step.premises = []byPremise{{install: law.Install, witnesses: law.Witnesses, describe: law.Describe}}
				step.scope = NewProofScope(target)
				return step
			}

			unheld := over("prop_numeral_probe_unheld").keylessRung()
			unheld.numerals = true
			sg, _ := unheld.attempt(leaf)
			require.Equal(t, row.closes, sg != nil, "fixture: the probe's attempt closes exactly the leaf the reading closes")
			require.Equal(t, []string{CapabilityArithNat}, unheld.scope.Used(), "the reading fires on the probe's attempt")

			probe := over("prop_numeral_probe")
			sg, trial := probe.probeReading(leaf)
			require.Equal(t, row.closes, sg != nil)
			require.Empty(t, probe.scope.Used(), "the probe leaves no use on the proof, closed or not")
			if !row.closes {
				require.Nil(t, trial, "and a probe that does not close hands back no trial to accept")
				return
			}
			require.Equal(t, []string{CapabilityArithNat}, trial.Used(), "the trial of a close holds the use")
			probe.scope.acceptTrial(trial)
			require.Equal(t, []string{CapabilityArithNat}, probe.scope.Used(), "which is the proof's once the trial is accepted")
		})
	}
}

// numeralLadder runs the By spec states on sequent through the whole
// ladder, in a scope of target, on store: live, writing what the close
// records, or under a strict replay, reading only that; under the
// recorder's economy audit where audit is set. It returns whether the
// By closed, the routes of the close, and the capabilities the scope
// recorded.
func numeralLadder(t *testing.T, sequent Prop, spec BySpec, store *groundByStore, strict, audit bool,
	target core.PropKey) (closed bool, routes string, used []string) {
	t.Helper()
	env := numeralLadderEnv(t, store, strict)
	if audit {
		env.ByAuditReport = func(string) {}
	}
	scope := NewProofScope(target)
	n := CreateGoalStack(sequent)
	n.SetProofScope(scope)
	spec.Closed = func(r string) { routes = r }
	func() {
		defer func() {
			if r := recover(); r != nil {
				closed = false
			}
		}()
		closed = ApplyByStep(n, env, t.Context(), spec)
	}()
	return closed, routes, scope.Used()
}

// numeralLadderEnv is the env numeralLadder runs a By in: on store, live
// or under a strict replay.
func numeralLadderEnv(t *testing.T, store *groundByStore, strict bool) *ProverEnv {
	t.Helper()
	env := groundTestEnv(t)
	// A stored certificate decodes its constants through the env's
	// metas: the vocabulary's, a numeral's digits, and ℕ's order.
	for _, m := range guardSupplyVocabulary() {
		env.ProofService.LoadOrStoreConstMeta(m)
	}
	for _, m := range []core.ConstTermMeta{ext.ZeroMeta, ext.Bit0Meta, ext.Bit1Meta, dsl.NatLtMeta} {
		env.ProofService.LoadOrStoreConstMeta(m)
	}
	store.wire(env, true)
	env.RequireCNFCacheHit = strict
	return env
}

// numeralAttemptUses is what the attempt of the rung reading numerals
// notes on a scope of its own, for the By over sequent's hypotheses and
// numeralLawAtTwo run strictly on store, which the attempt does not
// close.
func numeralAttemptUses(t *testing.T, sequent Prop, store *groundByStore) []string {
	t.Helper()
	step := residentByStep(numeralLadderEnv(t, store, true), t.Context(), sequent)
	law := numeralLawAtTwo(t)
	step.premises = append(step.premises, byPremise{install: law.Install, witnesses: law.Witnesses, describe: law.Describe})
	step.scope = NewProofScope("prop_numeral_rung_attempt")
	step.numerals, step.condition, step.s4 = true, true, &byS4State{}
	sg, _ := step.attempt(sequent)
	require.Nil(t, sg, "fixture: the attempt does not close")
	return step.scope.Used()
}

// gsChain is a chain of three equations no shaping closes, so a By over
// it reaches the refuter (threeLinkChain, at num).
func gsChain(t *testing.T) Prop {
	t.Helper()
	var hyps []core.Term
	for _, h := range []string{"phi(a) = g(n)", "g(n) = phi(r)", "phi(r) = g(x)"} {
		hyps = append(hyps, parseGuardSupply(t, h))
	}
	return prop.MakeProp(parseGuardSupply(t, "phi(a) = g(x)"), hyps...)
}

// A recording records the uses its replay makes. The live ladder runs
// the probe reading numerals after the rungs as written, and a strict
// replay does not: where the probe closes, the replay closes at the
// conditioned rung reading numerals, and both use ℕ's bundle; where the
// probe reads the law's guard and stops at the refuter, which closes the
// chain at the conditioned rung as written, neither uses it.
func TestBy_ARecordingsNumeralUseIsItsReplays(t *testing.T) {
	installTestArith()
	for _, row := range []struct {
		name    string
		sequent Prop
		route   string
		keys    int
		used    []string
	}{
		{"the reading closes", prop.MakeProp(parseGuardSupply(t, "zz_gs_ok(2)")), byNumeralRoute, 0, []string{CapabilityArithNat}},
		{"the refuter closes after the reading fired", gsChain(t), "cnf live refute", 1, []string{}},
	} {
		t.Run(row.name, func(t *testing.T) {
			spec := residentBySpec(row.sequent)
			spec.Premises = append(spec.Premises, numeralLawAtTwo(t))
			store := newGroundByStore()

			closed, routes, recorded := numeralLadder(t, row.sequent, spec, store, false, false, "prop_numeral_recording")
			require.True(t, closed, "the live By closes")
			require.Contains(t, routes, row.route)
			require.Len(t, store.Proofs(), row.keys)
			require.Equal(t, row.used, recorded, "what the recording records")

			closed, _, replayed := numeralLadder(t, row.sequent, spec, store, true, false, "prop_numeral_replay")
			require.True(t, closed, "the strict replay closes on what the recording wrote")
			require.Equal(t, recorded, replayed, "the replay uses what the recording recorded")
		})
	}
}

// The recorder's economy audit runs the By again after its close, once
// without each shape element. The By below closes by its DenotedAs
// shaping, keyless; the audit's run without it reads the law's guard at
// its numerals and fails, as the attempt of the rung reading numerals
// shows for the same By on the same rows. That run is no part of the
// proof: the recording uses nothing, as its replay does. Nor does a
// ladder's own rung reading numerals leave a use where it fails: its
// attempt runs on a trial scope.
func TestBy_AnAuditProbeLeavesNoUseOnTheProof(t *testing.T) {
	installTestArith()
	sequent := gsChain(t)
	spec := residentBySpec(sequent)
	spec.Premises = append(spec.Premises, numeralLawAtTwo(t))
	unshaped := spec
	spec.Shapes = []ByShape{DenotedAs("w", ext.WrapTerm(guardSupplyTerm(t, "phi(r)")))}
	store := newGroundByStore()

	closed, routes, recorded := numeralLadder(t, sequent, spec, store, false, true, "prop_audit_recording")
	require.True(t, closed, "the recorder's By closes")
	require.Equal(t, "shaping", routes, "by its shaping, keyless")
	require.Empty(t, store.Proofs())

	closed, _, probed := numeralLadder(t, sequent, unshaped, store, true, false, "prop_audit_probe")
	require.False(t, closed, "fixture: without the shaping the By does not close on the recorded rows")
	require.Equal(t, []string{CapabilityArithNat}, numeralAttemptUses(t, sequent, store),
		"fixture: and its rung reading numerals reads the law's guard at its numerals")
	require.Empty(t, probed, "a rung that fails leaves no use on the proof's record")

	require.Empty(t, recorded, "the audit's run without the shaping leaves no use on the proof")
	closed, _, replayed := numeralLadder(t, sequent, spec, store, true, false, "prop_audit_replay")
	require.True(t, closed, "the strict replay closes")
	require.Empty(t, replayed, "and uses nothing")
}

// gsGuardedChain is gsChain with its conclusion a guard: the chain's end
// gives `0 < 2`, which numeralLaw needs at 2 for the goal zz_gs_ok(2).
// The apply rung does not supply the guard from the chain and the
// refuter does, so a By over it that reads no numeral closes at the
// conditioned rung, on a certificate; the numeral reading reads the
// guard ⊤ and closes the leaf alone. With membership set, the chain's
// first link is stated as a membership in a set-builder, which the
// conditioning stage reads and the bare leaf keeps: the conditioned
// leaf's certificate is then under a key the bare leaf does not have.
func gsGuardedChain(t *testing.T, membership bool) Prop {
	t.Helper()
	first := "phi(a) = g(n)"
	if membership {
		first = "a ∈ {y:num | phi(y) = g(n)}"
	}
	var hyps []core.Term
	for _, h := range []string{first, "g(n) = phi(r)", "phi(r) = g(x)", "phi(a) = g(x) ⇒ 0 < 2"} {
		hyps = append(hyps, parseGuardSupply(t, h))
	}
	return prop.MakeProp(parseGuardSupply(t, "zz_gs_ok(2)"), hyps...)
}

// A live run closes on the rows the store holds for the By as written
// where the reading alone would close the leaf, as its strict replay
// does. The By below was recorded by a proof that read no numeral: it
// closed at the refuter, on a certificate, and where the law is cited
// bare on the plan that grounds it. A proof that reads numerals, run
// live on the store that holds those rows — the member recorded again —
// closes on them and uses no arithmetic bundle, which is what its strict
// replay does; a run that kept the reading's close would record a use
// the replay never makes. On an empty store the reading's close is the
// By's, live and under the replay alike.
func TestBy_ALiveRunOnRecordedRowsReadsNoNumeral(t *testing.T) {
	installTestArith()
	require.False(t, NewProofScope(scopeTestNatBlocked).ArithPolicy().Nat, "fixture: the recording proof reads no numeral")
	for _, row := range []struct {
		name             string
		membership, bare bool
		plans            int
	}{
		{"a certificate the bare leaf is asked", false, false, 0},
		{"a certificate of the conditioned leaf alone", true, false, 0},
		{"a plan and the conditioned leaf's certificate", false, true, 1},
	} {
		t.Run(row.name, func(t *testing.T) {
			sequent := gsGuardedChain(t, row.membership)
			spec := residentBySpec(sequent)
			law := numeralLawAtTwo(t)
			if row.bare {
				law.Witnesses = nil
			}
			spec.Premises = append(spec.Premises, law)

			store := newGroundByStore()
			closed, routes, used := numeralLadder(t, sequent, spec, store, false, false, scopeTestNatBlocked)
			require.True(t, closed, "the By as written closes")
			require.Contains(t, routes, "cnf live refute", "at the refuter")
			require.Empty(t, used)
			require.Len(t, store.Proofs(), 1)
			require.Len(t, store.Plans(), row.plans)

			closed, routes, again := numeralLadder(t, sequent, spec, store, false, false, "prop_recorded_rows_again")
			require.True(t, closed, "the live run on the recorded rows closes")
			require.Equal(t, "cnf cached certificate", routes, "on the rows, and not by the reading")
			require.Empty(t, again, "so it uses no arithmetic bundle")
			require.Len(t, store.Proofs(), 1, "and writes no certificate")
			require.Len(t, store.Plans(), row.plans, "and no plan")

			closed, _, replayed := numeralLadder(t, sequent, spec, store, true, false, "prop_recorded_rows_replay")
			require.True(t, closed, "the strict replay closes on the same rows")
			require.Equal(t, again, replayed, "the live run uses what its replay uses")

			empty := newGroundByStore()
			closed, routes, fresh := numeralLadder(t, sequent, spec, empty, false, false, "prop_recorded_rows_fresh")
			require.True(t, closed, "on an empty store the live By closes")
			require.Contains(t, routes, byNumeralRoute, "by the reading")
			require.Empty(t, empty.Proofs(), "which costs no certificate")
			require.Empty(t, empty.Plans(), "and no plan")
			require.Equal(t, []string{CapabilityArithNat}, fresh, "and is a use of ℕ's bundle")
			closed, _, replayed = numeralLadder(t, sequent, spec, empty, true, false, "prop_recorded_rows_fresh_replay")
			require.True(t, closed, "and its strict replay closes, from the empty store")
			require.Equal(t, fresh, replayed, "using what the live run used")
		})
	}
}
