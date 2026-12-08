package engine

import (
	"strings"
	"testing"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

// A leaf that holds one statement twice up to the normal form — its goal
// is one of its hypotheses in another spelling, or one hypothesis is the
// negation of another — is closed on that identity: no search, no key.
// The fixture is a fact whose body holds a quantifier applying two
// function binders, restated with one conjunction regrouped. The
// refuter reads the restatement negated and does not finish. Every
// caller of the refuter closes this way, the set driver among them.

const statedTwiceBinders = "∀k S:set(X). ∀s:num. ∀w:(Y → bool). ∀C1:((num → X) → bool). ∀m:((num → X) → X → X). " +
	"∀I U V:((num → X) → set(X)). ∀ev:((num → X) → Y → bool). ∀r:(X → X → bool). "

// statedTwiceFact is the fixture's fact, its last guard grouped or flat.
func statedTwiceFact(grouped bool) string {
	guard := "C1(ρ) ∧ (∀z:X. z ∈ S ⇒ m(ρ, z) ∈ I(ρ))"
	if grouped {
		guard = "(" + guard + ")"
	}
	return "∃d:num. ∃σ:(num → X). ∃φ:Y. s ≤ d ∧ (∀j:num. σ(j) ∈ k) ∧ w(φ) ∧ " +
		"(∀ρ:(num → X). (∀j:num. ρ(j) ∈ k) ∧ (∀j:num. s ≤ j ∧ j < d ⇒ r(ρ(j), σ(j))) ∧ " + guard +
		" ⇒ (ev(ρ, φ) ⇔ U(ρ) ⊆ V(ρ)))"
}

func TestBy_ALeafThatStatesOneFactTwice(t *testing.T) {
	if testing.Short() {
		t.Skip("needs the corpus and the production bundles")
	}
	for _, row := range []struct {
		name, stmt  string
		strips      []string
		hyps        []int
		settac      bool
		pkg, member string
	}{
		{"the goal is a hypothesis regrouped",
			statedTwiceBinders + "(" + statedTwiceFact(true) + ") ⇒ (" + statedTwiceFact(false) + ")",
			[]string{"strip_quant", "strip_imp"}, []int{0}, false,
			"zzstatedtwicegoal", "ZzStatedTwiceGoal"},
		{"a hypothesis is the negation of another, regrouped",
			statedTwiceBinders + "(" + statedTwiceFact(true) + ") ⇒ ¬(" + statedTwiceFact(false) + ") ⇒ ⊥",
			[]string{"strip_quant", "strip_imp", "strip_imp"}, []int{0, 1}, false,
			"zzstatedtwicehyps", "ZzStatedTwiceHyps"},
		// The set driver unfolds the union to its membership and hands
		// the refuter a residual that is the fact with its conjuncts
		// regrouped.
		{"the set driver's residual is a hypothesis regrouped",
			"∀T:set(set(X)). ∀x:X. ∀G:(set(X) → num → bool). (∃u:set(X). u ∈ T ∧ x ∈ u ∧ (∃e:num. G(u, e))) ⇒ " +
				"x ∈ ⋃{u:set(X) | u ∈ T ∧ (∃e:num. G(u, e))}",
			[]string{"strip_quant", "strip_imp"}, []int{0}, true,
			"zzstatedtwicesets", "ZzStatedTwiceSets"},
	} {
		t.Run(row.name, func(t *testing.T) {
			e, s := boundSession(t, "sets/set_basic")
			addTextGoal(t, s, row.stmt)
			for _, strip := range row.strips {
				applyOnSoleGoal(t, e, s.ID, TacticReq{Type: strip})
			}
			var hyps []ByHypSpec
			for _, i := range row.hyps {
				hyps = append(hyps, hyp(i))
			}
			res := applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "by", Settac: row.settac, ByHyps: hyps})
			var said []string
			for _, d := range res.Diagnostics {
				said = append(said, d.Message)
			}
			text := strings.Join(said, "\n")
			assert.Contains(t, text, "one statement twice up to the normal form (no key)")
			assert.Contains(t, text, "Records nothing")
			require.True(t, s.sections[0].root.Proved())
			replayEmitted(t, row.pkg, row.member, emitInto(t, e, s, row.pkg, row.member))
		})
	}
}
