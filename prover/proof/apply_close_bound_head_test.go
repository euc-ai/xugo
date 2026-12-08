// apply_close_bound_head_test.go — the apply rung's head match reads a
// function binder at a point through the binding the match has already
// given it: a law whose conclusion states a function and its value,
// the product rule's `D(λx. f(x) * g(x), c, l * g(c) + f(c) * m)`,
// applies where g is an abstraction that is no partial application.
// Measured: real_derivative.DerivativeMul cited bare at
// `λt. real_pow(x - t, n + 1)` left the rung without a match and closed
// at the refuter, where the same cite at `λt. x - t` closed on the rung.
package proof

import (
	"strings"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/ext/prop"
)

// boundHeadScope is a parse scope with a predicate zz_bh_d of a
// function, a point and a value, four two-place operations on numbers,
// a function f and the numbers the goals below spell.
func boundHeadScope() *dsl.ParseScope {
	num := ext.NumType
	numFn := core.MakeFun(num, num)
	op := core.MakeFun(num, core.MakeFun(num, num))
	return &dsl.ParseScope{
		Vars: map[string]core.HolType{"f": numFn, "a": num, "k": num, "n": num, "y": num, "l": num, "m": num},
		ConstMetas: map[string]core.ConstTermMeta{
			"zz_bh_d":   core.MakeConstMeta("zz_bh_d", core.MakeFun(numFn, core.MakeFun(num, core.MakeFun(num, core.TypeBool())))),
			"zz_bh_add": core.MakeConstMeta("zz_bh_add", op),
			"zz_bh_sub": core.MakeConstMeta("zz_bh_sub", op),
			"zz_bh_mul": core.MakeConstMeta("zz_bh_mul", op),
			"zz_bh_pow": core.MakeConstMeta("zz_bh_pow", op),
		},
	}
}

// The product rule as a named premise's stated form closes the goal at
// every second factor: one that η-reduces to a partial application, the
// shape the match read before, and the abstractions that do not.
func TestApplyClose_BoundHeadReadAtAPoint(t *testing.T) {
	scope := boundHeadScope()
	parse := func(text string) core.Term {
		res := dsl.ParsePropTextInScope(text, scope)
		require.Empty(t, res.Errors, "%s: %v", text, res.Errors)
		return res.Prop.Conclusion()
	}
	law := prop.MakeProp(parse("∀f g:(num → num). ∀c l m:num. zz_bh_d(f, c, l) ∧ zz_bh_d(g, c, m) ⇒ " +
		"zz_bh_d(λx:num. zz_bh_mul(f(x), g(x)), c, zz_bh_add(zz_bh_mul(l, g(c)), zz_bh_mul(f(c), m)))"))
	heads := []applyHead{{stated: law, describe: "the product rule"}}
	for name, factor := range map[string]string{
		"a partial application":   "zz_bh_sub(a, T)",
		"a power of a difference": "zz_bh_pow(zz_bh_sub(a, T), n)",
		"a power of the variable": "zz_bh_pow(T, n)",
		"a product":               "zz_bh_mul(zz_bh_sub(a, T), k)",
		"the variable twice":      "zz_bh_mul(T, T)",
		"a constant":              "zz_bh_pow(k, n)",
	} {
		t.Run(name, func(t *testing.T) {
			at := func(point string) string { return strings.ReplaceAll(factor, "T", point) }
			goal := prop.MakeProp(
				parse("zz_bh_d(λt:num. zz_bh_mul(f(t), "+at("t")+"), y, zz_bh_add(zz_bh_mul(l, "+at("y")+"), zz_bh_mul(f(y), m)))"),
				parse("zz_bh_d(f, y, l)"),
				parse("zz_bh_d(λt:num. "+at("t")+", y, m)"))
			sec := NewScript(makeStepTestEnv()).Section(goal)
			var claims []*GoalStackNode
			closed, miss := applyClose(sec, &claims, heads, newRungOpts(t.Context(), antecedentApplies))
			require.True(t, closed, "the product rule at λt. %s: %s", at("t"), miss)
			require.Empty(t, byWorkingLeaves(sec, claims), "closed up to the head's claim")
		})
	}
	// The value the goal spells is not the factor at the point: the
	// head does not apply.
	t.Run("another value", func(t *testing.T) {
		goal := prop.MakeProp(
			parse("zz_bh_d(λt:num. zz_bh_mul(f(t), zz_bh_pow(t, n)), y, zz_bh_add(zz_bh_mul(l, zz_bh_pow(a, n)), zz_bh_mul(f(y), m)))"),
			parse("zz_bh_d(f, y, l)"),
			parse("zz_bh_d(λt:num. zz_bh_pow(t, n), y, m)"))
		sec := NewScript(makeStepTestEnv()).Section(goal)
		var claims []*GoalStackNode
		closed, _ := applyClose(sec, &claims, heads, newRungOpts(t.Context(), antecedentApplies))
		require.False(t, closed, "the goal's value is the factor at another point")
	})
}
