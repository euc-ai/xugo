// universe_reading.go — the reading of a membership in the whole-type
// set: `x ∈ 𝕌` is ⊤, whatever x is, and the truth constant that leaves is
// folded out of what holds it — `a ∈ 𝕌 ∧ P(a)` is `P(a)`,
// `a ∈ 𝕌 ⇒ R` is `R`, `∀i. f(i) ∈ 𝕌` is ⊤, `a ∉ 𝕌` is ⊥. A law of a
// structure on a carrier guards its points by membership in the carrier,
// and read at an instance whose carrier is the whole type those guards
// are memberships in 𝕌, which say nothing of the point.
//
// It rests on two definitions and no theorem: set_member's, `x ∈ s` is
// `s(x)`, and universe's, 𝕌 is `λx. ⊤` — the unfolding the set driver
// reaches the same ⊤ by (set_tac_membership.go). The constants are read
// where they carry their definitions (the registry's metas); a surface
// constant without one is not read.
//
// What is read is the membership alone: an inclusion `s ⊆ 𝕌`, an
// equation `s = 𝕌` and 𝕌 applied at a point are left as written.
//
// One function has two faces, as the numeral reading has
// (omega.NumeralReading): UniverseBridge is the kernel's `⊢ t = t'`, and
// UniverseNormal its right side. The apply rung compares statements in
// this reading where a By's ladder runs it with the reading (prover/proof,
// rungReader), and UniverseReadTactic is its step on a leaf.

package tactic

import (
	"fmt"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/prover/solver/omega"
)

// universeName is the name set_basic mints the whole-type set under.
const universeName core.TermName = "universe"

// matchUniverseMembership reads t as `x ∈ 𝕌`, set_member and universe
// each carrying its definition: the two constants, the point, and the
// set as t spells it — 𝕌, or its η-long form `λy. 𝕌(y)`, which a term
// read back from a βη normal form spells.
func matchUniverseMembership(t core.Term) (member, universe core.ConstTerm, point, set core.Term, ok bool) {
	head, args := ext.MatchesApply(t)
	member, isConst := head.AsConst()
	if !isConst || member.Name() != setMemberName || len(args) != 2 || member.DefThm().IsZero() {
		return member, universe, nil, nil, false
	}
	whole := args[1]
	if abs, isAbs := whole.AsAbsTerm(); isAbs {
		app, isApp := abs.Body().AsAppliedTerm()
		if !isApp || !app.Arg().Equals(abs.Var()) {
			return member, universe, nil, nil, false
		}
		whole = app.Fun()
	}
	universe, isConst = whole.AsConst()
	if !isConst || universe.Name() != universeName || universe.DefThm().IsZero() {
		return member, universe, nil, nil, false
	}
	return member, universe, args[0], args[1], true
}

// universeMembershipBridge is the bridge of one atom:
//
//	⊢ x ∈ 𝕌 = 𝕌(x)    set_member's definition, β
//	        = ⊤       universe's definition, β
//
// nil where t is not such an atom.
func universeMembershipBridge(t core.Term) *prop.PropWrapper {
	member, universe, point, set, ok := matchUniverseMembership(t)
	if !ok {
		return nil
	}
	applied := prop.WrapProp(member.DefThm()).RightApply(point).RightApply(set).RewriteConclRhs(prop.DeepBeta)
	// The β-reduction may have reduced the point too: the second step
	// starts from the point as the first left it.
	_, at := ext.MatchesApply(prop.Rhs(applied))
	if len(at) != 1 {
		panic(fmt.Sprintf("universe reading: set_member's definition at %s reads %s, which is not 𝕌 at the point (engine invariant)",
			ext.PrintTerm(t), ext.PrintTerm(prop.Rhs(applied))))
	}
	whole := prop.WrapProp(universe.DefThm()).RightApply(at[0]).RewriteConclRhs(prop.DeepBeta)
	bridge := applied.EqTrans(whole)
	if bridge.NumHyps() != 0 || !prop.Rhs(bridge).Equals(T) {
		panic(fmt.Sprintf("universe reading: the definitions read %s as %s, not as ⊤ (engine invariant)",
			ext.PrintTerm(t), ext.PrintTerm(prop.Rhs(bridge))))
	}
	return bridge
}

// universeRewrite is the reading as a deep rewrite: every membership in
// 𝕌 read ⊤, and the truth constants folded out of the connectives, the
// CONDs and the quantifiers around them.
var universeRewrite = prop.DeepRewrite(universeMembershipBridge, omega.TruthConstantFold)

// SpellsUniverseMembership reports whether t holds what the reading
// reads: a membership in 𝕌 whose two constants carry their definitions,
// at its top or anywhere inside. It is the reading's test of whether
// there is anything to do, made without the kernel.
func SpellsUniverseMembership(t core.Term) bool {
	if !t.HasName(universeName) {
		return false
	}
	if _, _, _, _, ok := matchUniverseMembership(t); ok {
		return true
	}
	switch x := t.Core().(type) {
	case core.AppliedTerm:
		return SpellsUniverseMembership(x.Fun()) || SpellsUniverseMembership(x.Arg())
	case core.AbsTerm:
		return SpellsUniverseMembership(x.Body())
	}
	return false
}

// UniverseBridge is the kernel's reading: `⊢ t = t'` with t' the reading
// of t, nil where t spells no membership in 𝕌.
func UniverseBridge(t core.Term) *prop.PropWrapper {
	if !SpellsUniverseMembership(t) {
		return nil
	}
	return universeRewrite(t)
}

// UniverseNormal is t with its memberships in 𝕌 read: the right side of
// UniverseBridge, t itself where nothing is read.
func UniverseNormal(t core.Term) core.Term {
	if w := UniverseBridge(t); w != nil {
		return prop.Rhs(w)
	}
	return t
}

// UniverseReadTactic reads a goal at its memberships in 𝕌, the
// conclusion and every hypothesis through the kernel's equation. A goal
// whose conclusion reads ⊤, or one of whose hypotheses reads ⊥, is
// closed by the reading; otherwise one child, the goal read; nil where
// the goal spells nothing the reading reads.
func UniverseReadTactic(goal Prop) *SubGoals {
	if w := UniverseBridge(goal.Conclusion()); w != nil && prop.Rhs(w).Equals(T) {
		return MakeEmptySubGoals(goal, w.EqSym().EqMP(prop.DerivesTrue))
	}
	for h := range goal.HypIter() {
		if w := UniverseBridge(h); w != nil && prop.Rhs(w).Equals(F) {
			return MakeEmptySubGoals(goal, w.EqMP(prop.Assume(h)))
		}
	}
	return rewritePropWith(goal, UniverseBridge)
}
