package refuter

import (
	"context"
	"fmt"
	"testing"

	"github.com/stretchr/testify/assert"
	"go.uber.org/goleak"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/utils"
)

// cutoffGoal states, at element type ty, that a sequence which is an
// n-vector for some n vanishes from some index on, from vec's defining
// law — vec read opaque, a variable of the goal:
//
//	∀zero n u. vec(zero, n, u) ⇔ ∀i. n ≤ i ⇒ u(i) = zero,  ∃n. vec(z, n, Q)
//	⊢ ∃M. ∀h. M ≤ h ⇒ Q(h) = z
//
// At a function type the law's equality is read pointwise,
// zero(ẋ) = u(i, ẋ), with the law's own variables at the heads.
func cutoffGoal(ty string) Prop {
	text := fmt.Sprintf("∀vec:(%[1]s → num → (num → %[1]s) → bool). ∀z:%[1]s. ∀Q:(num → %[1]s). "+
		"(∀zero:%[1]s. ∀n:num. ∀u:(num → %[1]s). vec(zero, n, u) ⇔ (∀i:num. n ≤ i ⇒ u(i) = zero)) ⇒ "+
		"(∃n:num. vec(z, n, Q)) ⇒ "+
		"(∃M:num. ∀h:num. M ≤ h ⇒ Q(h) = z)", ty)
	return TestProp(dsl.MustParseProp(text).Conclusion())
}

// TestRefute_PointwiseEqualityOverAnEndofunctionArgument: the refutation
// takes three resolutions at every element type. Where the pointwise
// argument ẋ has a type τ → τ — sequences of polynomials, (num → num) → A,
// the shape polynomial_ring(polynomial_algebra_ring(R, S)) has — the
// unifiers of the law's literal against the goal's do not end, and the
// refuter reaches its refutation only because that one unification
// stops at the unifier's work budget instead of running to the
// refuter's deadline (ext/unify). The types whose argument is a base
// type, or maps to another type, are the controls.
func TestRefute_PointwiseEqualityOverAnEndofunctionArgument(t *testing.T) {
	defer goleak.VerifyNone(t)
	for _, ty := range []string{"B", "(B → A)", "((num → B) → A)", "((num → num) → A)", "((B → B) → A)"} {
		t.Run(ty, func(t *testing.T) {
			var cache utils.Map[core.TermKey, Prop]
			ctx, cancel := context.WithTimeout(t.Context(), _PROVE_BUDGET)
			defer cancel()
			r := CreateRefuter(t.Context(), cutoffGoal(ty), &cache)
			r.Prove(ctx)
			assert.True(t, r.Refuted(), "element type %s", ty)
		})
	}
}
