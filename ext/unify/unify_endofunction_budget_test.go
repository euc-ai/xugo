package unify

import (
	"context"
	"testing"
	"time"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
)

// endofunctionPair is the pair the CNF refuter meets when a law states an
// equality at a function type, read pointwise with the law's own
// variables at the heads — `zero(ẋ) = u(i, ẋ)`, from
// `vec⟨n⟩(zero, u) ⇔ ∀i. n ≤ i ⇒ u(i) = zero` — against a ground
// instance of it, `z₀(ƒ₃(k)) = Q₀(ƒ₀(k), ƒ₃(k))`, with ẋ of type x.
// zero, u, i, ẋ and k are instantiable.
func endofunctionPair(x core.HolType) (Term, Term, func(core.TermName) bool) {
	num := core.MakeCompositeType(core.MakeMetaType("num", 0))
	a := core.TypeA()
	zero := core.Var("zero", MakeFun(x, a))
	u := core.Var("u", MakeFun(num, x, a))
	i := core.Var("i", num)
	xd := core.Var("ẋ", x)
	k := core.Var("k", num)
	z0 := core.Var("z₀", MakeFun(x, a))
	q0 := core.Var("Q₀", MakeFun(num, x, a))
	f0 := core.Var("ƒ₀", MakeFun(num, num))
	f3 := core.Var("ƒ₃", MakeFun(num, x))
	s := core.Eq(Apply(zero, xd), Apply(u, i, xd))
	t := core.Eq(Apply(z0, Apply(f3, k)), Apply(q0, Apply(f0, k), Apply(f3, k)))
	ground := func(n core.TermName) bool {
		switch n {
		case "z₀", "Q₀", "ƒ₀", "ƒ₃":
			return true
		}
		return false
	}
	return s, t, ground
}

// A flexible head over an argument of type τ → τ has unifiers without
// end — the projections through the argument compose at every level —
// so the search ends only at its bound. That bound is the work budget
// whether or not the caller's context carries a deadline: under a long
// deadline the search stops where it stops without one, with the same
// answer, and does not run to the deadline. At an argument of base type
// the same pair has finitely many unifiers, the first-order one among
// them, under either context.
func TestUnify_SearchWithoutEndStopsAtTheBudgetUnderADeadline(t *testing.T) {
	num := core.MakeCompositeType(core.MakeMetaType("num", 0))
	b := ext.TypeB
	for _, c := range []struct {
		name   string
		x      core.HolType
		finite bool
	}{
		{"ẋ : B", b, true},
		{"ẋ : B → B", MakeFun(b, b), false},
		{"ẋ : num → num", MakeFun(num, num), false},
	} {
		t.Run(c.name, func(t *testing.T) {
			s, u, ground := endofunctionPair(c.x)
			unbounded := UnifyTerms(context.Background(), s, u, ground)

			const deadline = 60 * time.Second
			ctx, cancel := context.WithTimeout(context.Background(), deadline)
			defer cancel()
			start := time.Now()
			bounded := UnifyTerms(ctx, s, u, ground)
			elapsed := time.Since(start)

			assert.Less(t, elapsed, deadline/4, "the search ran toward the caller's deadline")
			require.Equal(t, len(unbounded), len(bounded), "a deadline the search does not reach changes its answer")
			if c.finite {
				require.NotEmpty(t, bounded, "the first-order unifier zero ↦ z₀, ẋ ↦ ƒ₃(k) is among the answers")
			}
		})
	}
}
