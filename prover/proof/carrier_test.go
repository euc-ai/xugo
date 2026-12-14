package proof

import (
	"testing"

	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/on"
	"github.com/stretchr/testify/require"
)

// Argument.Carrier: a carrier phantom's letter declared to stand for a
// term of the statement, where the statement binds no variable of that
// name — the set a family assigns to an index, or a record's field.

// natFamily is a family of sets of naturals, indexed by a natural.
type natFamily = ext.Fun[ext.Nat, natSet]

// carrierGoal: a point of the set S(j), and a property every point of
// S(j) has; the property at the point.
const carrierGoal = "∀S:num → (num → bool). ∀i j q:num. ∀R:num → bool. " +
	"q ∈ S(j) ⇒ (∀x. x ∈ S(j) ⇒ R(x)) ⇒ R(q)"

type carrierBody func(a *Argument, q *ext.Expr[ext.Nat], qIn, holds Fact)

func carrierTheorem(ctx *Script, body carrierBody) *GoalStackNode {
	return ctx.Theorem(carrierGoal,
		func(a *Argument, S *ext.Expr[natFamily], i, j, q *ext.Expr[ext.Nat], R *ext.Expr[natSet], qIn, holds Fact) {
			body(a, q, qIn, holds)
		})
}

// The letter names no binder: a typed member of it is refused until the
// letter is declared, and pairs once it stands for the set S(j).
func TestCarrier_ALetterStandsForATerm(t *testing.T) {
	ctx := NewScript(makeStepTestEnv())
	sec := provesInHand(t, func() *GoalStackNode {
		return carrierTheorem(ctx, func(a *Argument, q *ext.Expr[ext.Nat], qIn, holds Fact) {
			requirePanicContains(t, "the carrier letter c is not a binder in scope", func() {
				a.MemberOf[on.C](q, qIn)
			})
			a.Carrier[on.C]("S(j)")
			m := a.MemberOf[on.C](q, qIn)
			a.Show("the property at the point", By(holds, m))
		})
	})
	require.True(t, sec != nil && sec.Proved())
}

// A member of the declared letter lies in the declared set: a point of
// another set is refused, naming both.
func TestCarrier_AMemberOfAnotherSetIsRefused(t *testing.T) {
	ctx := NewScript(makeStepTestEnv())
	sec := provesInHand(t, func() *GoalStackNode {
		return carrierTheorem(ctx, func(a *Argument, q *ext.Expr[ext.Nat], qIn, holds Fact) {
			a.Carrier[on.C]("S(i)")
			requirePanicContains(t, "but the carrier c names is", func() {
				a.MemberOf[on.C](q, qIn)
			})
			a.Show("the property at the point", By(holds, qIn))
		})
	})
	require.True(t, sec != nil && sec.Proved())
}

// The declaration holds in the blocks the declaring block opens; the
// same term again declares nothing, another term is refused, and so is
// on.Any.
func TestCarrier_ScopeAndRefusals(t *testing.T) {
	ctx := NewScript(makeStepTestEnv())
	sec := provesInHand(t, func() *GoalStackNode {
		return carrierTheorem(ctx, func(a *Argument, q *ext.Expr[ext.Nat], qIn, holds Fact) {
			a.Carrier[on.C]("S(j)")
			a.Carrier[on.C]("S(j)")
			requirePanicContains(t, "stands for", func() { a.Carrier[on.C]("S(i)") })
			requirePanicContains(t, "names no carrier letter", func() { a.Carrier[on.Any]("S(i)") })
			at := a.Have("the point and the property at it", "q ∈ S(j) ∧ R(q)", Derive(func(b *Argument) {
				m := b.MemberOf[on.C](q, qIn)
				b.Show("from the member", By(holds, m))
			}))
			a.Show("the property at the point", By(at))
		})
	})
	require.True(t, sec != nil && sec.Proved())
}

// A letter that names a binder in scope is its binder's: declaring it
// is refused.
func TestCarrier_ABinderLetterIsRefused(t *testing.T) {
	ctx := NewScript(makeStepTestEnv())
	sec := provesInHand(t, func() *GoalStackNode {
		return ctx.Theorem("∀c:(num → bool). ∀q:num. ∀R:num → bool. q ∈ c ⇒ (∀x. x ∈ c ⇒ R(x)) ⇒ R(q)",
			func(a *Argument, c *ext.Expr[natSet], q *ext.Expr[ext.Nat], R *ext.Expr[natSet], qIn, holds Fact) {
				requirePanicContains(t, "names a binder in scope", func() { a.Carrier[on.C]("c") })
				a.Show("the property at the point", By(holds, a.MemberOf[on.C](q, qIn)))
			})
	})
	require.True(t, sec != nil && sec.Proved())
}
