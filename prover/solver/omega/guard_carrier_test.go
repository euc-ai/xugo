package omega

import (
	"slices"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/prop"
)

// A ℕ COND on a real condition whose inner condition the outer one's
// atom settles (guard_carrier.go): with `y ≤ x`,
//
//	COND(x < z, a, b) = COND(x < z, COND(z ≤ y, c, a), b)
//
// holds, and the branch `x < z`, `z ≤ y` is refuted at ℝ alone, of which
// ℕ's provers read nothing.

// guardCarrierCase is that statement's hypotheses and goal.
func guardCarrierCase() (hyps []Term, goal Term) {
	x, y, z := realVar("x"), realVar("y"), realVar("z")
	a, b, c := numVar("a"), numVar("b"), numVar("c")
	inner := ext.Cond(realLeT(z, y), c, a).Core()
	return []Term{realLeT(y, x)},
		eqT(ext.Cond(realLtT(x, z), a, b).Core(), ext.Cond(realLtT(x, z), inner, b).Core())
}

// TestGuardCarrier_NatCondOnRealCondition: ℕ's chain alone leaves the
// statement open, the unified decider closes it on the hypothesis given,
// and declines without that hypothesis, the statement being false at
// x < z ≤ y.
func TestGuardCarrier_NatCondOnRealCondition(t *testing.T) {
	installTestBundle(t)
	SetRealLemmaBundle(&RealLemmaBundle{})
	t.Cleanup(func() { SetRealLemmaBundle(nil) })
	hyps, goal := guardCarrierCase()

	if _, ok := proveDecAtom(slices.Values(hyps), goal); ok {
		t.Error("ℕ's chain alone closed the statement: this test no longer shows what the reading adds")
	}
	w := ArithDecideWithHyps(hyps)(goal)
	if w == nil || !prop.Rhs(w).AlphaEquals(prop.T) {
		t.Fatalf("the statement is not decided true: %v", w)
	}
	for h := range w.HypIter() {
		if !slices.ContainsFunc(hyps, h.AlphaEquals) {
			t.Errorf("the decision rests on %v, which is no hypothesis given", h)
		}
	}
	if w := ArithDecideWithHyps(nil)(goal); w != nil && prop.Rhs(w).AlphaEquals(prop.T) {
		t.Error("the statement is decided true with no hypothesis: it is false at x < z ≤ y")
	}
}

// TestGuardCarrier_Next: a real atom's comparisons to settle are met in
// the order its CONDs stand and each condition spells its atoms; one a
// hypothesis states or denies is passed over, and so is one that is no
// comparison of another carrier, and a COND under a binder; a real COND
// that a hypothesis holds is in sight after the atom's own, a ℕ COND
// that a hypothesis holds is not.
func TestGuardCarrier_Next(t *testing.T) {
	installTestBundle(t)
	SetRealLemmaBundle(&RealLemmaBundle{})
	t.Cleanup(func() { SetRealLemmaBundle(nil) })
	i, k := numVar("i"), numVar("k")
	x, y := realVar("x"), realVar("y")
	p := ext.Var("p", core.TypeBool())
	own := realLtT(x, y)
	// COND(p ∧ ¬(x < y ∨ k = i), x, COND(i < k, y, x)) ≤ y
	inner := ext.Cond(lt(i, k), y, x).Core()
	cond := ext.Cond(ext.Apply(prop.AND, p, not(or(own, eqT(k, i)))), x, inner).Core()
	goal := realLeT(cond, y)

	g := guardReading{own: realDomain, carriers: UnscopedArithPolicy().guardCarriers(realDomain, nil)}
	for _, step := range []struct {
		name string
		hyps []Term
		want Term
	}{
		{"the first ℕ atom of the outer condition", nil, eqT(k, i)},
		{"past an atom a hypothesis states", []Term{eqT(k, i)}, lt(i, k)},
		{"past an atom a hypothesis denies", []Term{not(eqT(k, i))}, lt(i, k)},
	} {
		a, _, inGoal, ok := g.next(step.hyps, goal)
		if !ok || !inGoal || !a.AlphaEquals(step.want) {
			t.Errorf("%s: next = %v (in the goal %v, %v), want %v", step.name, a, inGoal, ok, step.want)
		}
	}
	if a, _, _, ok := g.next([]Term{eqT(k, i), not(lt(i, k))}, goal); ok {
		t.Errorf("every ℕ atom is settled, and next = %v: p and the real comparison are not this reading's", a)
	}
	// A COND under a binder is not read: its atom names the bound variable.
	bound := ext.ForAll(k)(goal).Core()
	if a, _, _, ok := g.next(nil, bound); ok {
		t.Errorf("next = %v under the binder of k", a)
	}
	// A COND of the carrier that a hypothesis holds is read after the
	// goal's, and one of another carrier that a hypothesis holds is not.
	pinned := eqT(x, cond)
	if a, _, inGoal, ok := g.next([]Term{pinned}, realLeT(x, y)); !ok || inGoal || !a.AlphaEquals(eqT(k, i)) {
		t.Errorf("next = %v (in the goal %v, %v) for a COND a hypothesis holds, want %v of the hypothesis", a, inGoal, ok, eqT(k, i))
	}
	natCond := ext.Cond(lt(i, k), i, k).Core()
	if a, _, _, ok := g.next([]Term{eqT(i, natCond)}, realLeT(x, y)); ok {
		t.Errorf("next = %v from a ℕ COND a hypothesis holds: a real atom reads no such COND", a)
	}
}
