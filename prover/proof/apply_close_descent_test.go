// apply_close_descent_test.go — the apply rung's structural descent
// over a large function body: the closure laws of a predicate on
// functions, `C(f) ∧ C(g) ⇒ C(λx. f(x) + g(x))` and its like, close
// `C(λx. E)` by one apply per operator of E. The work is one plan per
// operator node, and the descent polls its door's context.
package proof

import (
	"context"
	"fmt"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/utils"
)

// descentScope is a parse scope with a predicate zz_desc_c on functions
// of a number, three two-place operations on numbers, two functions f
// and g and a number c.
func descentScope() *dsl.ParseScope {
	num := ext.NumType
	numFn := core.MakeFun(num, num)
	op := core.MakeFun(num, core.MakeFun(num, num))
	return &dsl.ParseScope{
		Vars: map[string]core.HolType{"f": numFn, "g": numFn, "c": num},
		ConstMetas: map[string]core.ConstTermMeta{
			"zz_desc_c":   core.MakeConstMeta("zz_desc_c", core.MakeFun(numFn, core.TypeBool())),
			"zz_desc_add": core.MakeConstMeta("zz_desc_add", op),
			"zz_desc_sub": core.MakeConstMeta("zz_desc_sub", op),
			"zz_desc_mul": core.MakeConstMeta("zz_desc_mul", op),
		},
	}
}

// descentBodies are the bodies e1 … e6 of the measured goal, each built
// from the ones before: 3, 1, 5, 11, 29 and 71 operators.
func descentBodies() []string {
	add := func(a, b string) string { return "zz_desc_add(" + a + ", " + b + ")" }
	sub := func(a, b string) string { return "zz_desc_sub(" + a + ", " + b + ")" }
	mul := func(a, b string) string { return "zz_desc_mul(" + a + ", " + b + ")" }
	e1 := add(mul("f(x)", "g(x)"), mul("c", "f(x)"))
	e2 := sub("f(x)", "g(x)")
	e3 := mul(e1, e2)
	e4 := add(e3, mul(e2, e1))
	e5 := sub(mul(e4, e3), e4)
	e6 := add(mul(e5, e5), e4)
	return []string{e1, e2, e3, e4, e5, e6}
}

// descentLeaf is the leaf `C(f), C(g) ⊢ C(λx. body)` and the closure
// laws of C as the stated forms of named premises.
func descentLeaf(t *testing.T, body string) (Prop, []applyHead) {
	t.Helper()
	scope := descentScope()
	parse := func(text string) core.Term {
		res := dsl.ParsePropTextInScope(text, scope)
		require.Empty(t, res.Errors, "%s: %v", text, res.Errors)
		return res.Prop.Conclusion()
	}
	var heads []applyHead
	for _, op := range []string{"add", "sub", "mul"} {
		law := fmt.Sprintf("∀f g:(num → num). zz_desc_c(f) ∧ zz_desc_c(g) ⇒ zz_desc_c(λx:num. zz_desc_%s(f(x), g(x)))", op)
		heads = append(heads, applyHead{stated: prop.MakeProp(parse(law)), describe: "closure under " + op})
	}
	heads = append(heads, applyHead{stated: prop.MakeProp(parse("∀k:num. zz_desc_c(λx:num. k)")), describe: "a constant"})
	goal := prop.MakeProp(parse("zz_desc_c(λx:num. "+body+")"), parse("zz_desc_c(f)"), parse("zz_desc_c(g)"))
	return goal, heads
}

// operators counts the applications of the three operations in body.
func descentOperators(body string) int {
	n := 0
	for i := 0; i+len("zz_desc_") <= len(body); i++ {
		if body[i:i+len("zz_desc_")] == "zz_desc_" {
			n++
		}
	}
	return n
}

// The descent plans each operator node of the body a bounded number of
// times: the work is linear in the body, however deep it nests.
func TestApplyClose_DescentWorkIsLinearInTheBody(t *testing.T) {
	bodies := descentBodies()
	for i, body := range bodies {
		goal, heads := descentLeaf(t, body)
		sec := NewScript(makeStepTestEnv()).Section(goal)
		var claims []*GoalStackNode
		var work rungWork
		closed, miss := applyClose(sec, &claims, heads, rungOpts{depth: antecedentApplies, work: &work, ctx: t.Context(), discharge: context.Background()})
		require.True(t, closed, "e%d: %s", i+1, miss)
		require.Empty(t, byWorkingLeaves(sec, claims), "e%d: closed up to the heads' claims", i+1)
		ops := descentOperators(body)
		t.Logf("e%d: %d operators, %d plans, %d goals, %d reclosed", i+1, ops, work.plans, work.goals, work.reclosed)
		require.LessOrEqual(t, work.plans, descentPlansPerOperator*ops,
			"e%d: %d plans for %d operators", i+1, work.plans, ops)
		require.Zero(t, work.reclosed, "e%d: the commit adopts every close of its dry run", i+1)
	}
}

// descentPlansPerOperator bounds the plans the descent spends on one
// operator node of the body.
const descentPlansPerOperator = 8

// The descent polls its door's context before each plan and each
// antecedent it sets out to close: under a context that ends after a
// number of polls it is cut off at the next one, and the leaf is as it
// was, with nothing committed on it.
func TestApplyClose_DescentStopsAtTheDeadline(t *testing.T) {
	bodies := descentBodies()
	goal, heads := descentLeaf(t, bodies[len(bodies)-1])
	for _, polls := range []int{0, 1, 40, 200} {
		sec := NewScript(makeStepTestEnv()).Section(goal)
		ctx := &endsAfterPolls{Context: t.Context(), left: polls, open: make(chan struct{}), closed: make(chan struct{})}
		close(ctx.closed)
		var claims []*GoalStackNode
		var work rungWork
		raised := func() (r any) {
			defer func() { r = recover() }()
			applyClose(sec, &claims, heads, rungOpts{depth: antecedentApplies, ctx: ctx, work: &work, discharge: context.Background()})
			return nil
		}()
		cut, isCut := utils.AsCut(raised)
		require.True(t, isCut, "%d polls: the descent ran to its end under a context that was done (%d plans)", polls, work.plans)
		require.Contains(t, cut.Where, "the apply rung")
		require.ErrorIs(t, cut.Cause, context.Canceled)
		require.Equal(t, polls, work.plans+work.goals, "%d polls: the descent went on past the poll that found its context done", polls)
		require.False(t, sec.Proved())
		require.Empty(t, sec.Children(), "%d polls: a cut descent commits nothing on the leaf", polls)
	}
}

// endsAfterPolls is a context that is done from its left-th poll on: a
// deadline placed by the work the descent has done.
type endsAfterPolls struct {
	context.Context
	left         int
	open, closed chan struct{}
}

func (c *endsAfterPolls) Done() <-chan struct{} {
	if c.left == 0 {
		return c.closed
	}
	c.left--
	return c.open
}

func (c *endsAfterPolls) Err() error {
	if c.left == 0 {
		return context.Canceled
	}
	return nil
}
