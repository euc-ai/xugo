// goal_variables_door_test.go — a block's claim and term doors read the
// variables of the block's goal (Argument.goalVariables): one a strip
// run as a plain step fixed, which no verb declared in the script's
// scope, is read as the goal holds it.

package proof

import (
	"fmt"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/stretchr/testify/require"
)

// strippedVariable is the one variable of a's goal that is none of
// known: what a plain strip fixed.
func strippedVariable(t *testing.T, a *Argument, known ...string) core.VarTerm {
	t.Helper()
	var fixed []core.VarTerm
	for _, v := range sequentVariables(a.Goal()) {
		named := false
		for _, name := range known {
			named = named || string(v.Name()) == name
		}
		if !named && (len(fixed) == 0 || !fixed[0].Equals(v)) {
			fixed = append(fixed, v)
		}
	}
	require.Len(t, fixed, 1, "one variable the strip fixed")
	return fixed[0]
}

// TestGoalVariables_AClaimAndATermSpellWhatAPlainStripFixed: after
// `a.Do(StripQuant())` the goal holds a variable the script's scope
// does not declare. A claim and a term of the block spell it all the
// same, at the goal's type, and the doors declare nothing: the scope
// holds the name no more after them than before.
//
//	⊢ ∀k. R(k) ∧ Q(k) ⇒ Q(k)
func TestGoalVariables_AClaimAndATermSpellWhatAPlainStripFixed(t *testing.T) {
	ctx := NewScript(makeStepTestEnv())
	R := ctx.Var("R", MakeFun(numType, TypeBool))
	Q := ctx.Var("Q", MakeFun(numType, TypeBool))
	k := Var("k", numType)

	sec := ctx.Section(MakeProp(ForAll(k)(R.Apply(k).And(Q.Apply(k)).Imply(Q.Apply(k)))))
	sec.Do(Derive(func(a *Argument) {
		a.Do(StripQuant())
		fixed := strippedVariable(t, a, "R", "Q")
		name := string(fixed.Name())
		_, declared := ctx.ParseScope.Vars[name]
		require.False(t, declared, "a plain strip declares nothing")

		require.True(t, a.Term(name).Core().Equals(fixed), "the term door reads the goal's variable")
		h := a.Assume()
		a.Have("the first conjunct at the stripped variable", "R("+name+")", By(h))
		require.True(t, a.Goal().AnyHyp(R.Apply(fixed).Core().Equals), "the claim door reads the goal's variable")
		a.Show("the other conjunct closes the goal", By(h))

		_, declared = ctx.ParseScope.Vars[name]
		require.False(t, declared, "the doors read the goal's variable and declare none")
	}))
	require.True(t, sec.Proved(), "the block did not close")
}

// TestGoalVariables_ADeclaredNameKeepsItsDeclaration: a name the scope
// declares is read as declared, at whatever type — here a variable of
// another type the script registered — so a claim spelling the name at
// the goal's type is refused as before.
func TestGoalVariables_ADeclaredNameKeepsItsDeclaration(t *testing.T) {
	ctx := NewScript(makeStepTestEnv())
	R := ctx.Var("R", MakeFun(numType, TypeBool))
	Q := ctx.Var("Q", MakeFun(numType, TypeBool))
	k := Var("k", numType)

	sec := ctx.Section(MakeProp(ForAll(k)(R.Apply(k).And(Q.Apply(k)).Imply(Q.Apply(k)))))
	require.Panics(t, func() {
		sec.Do(Derive(func(a *Argument) {
			a.Do(StripQuant())
			fixed := strippedVariable(t, a, "R", "Q")
			ctx.Var(string(fixed.Name()), TypeBool)
			h := a.Assume()
			a.Have("the first conjunct", "R("+string(fixed.Name())+")", By(h))
		}))
	}, "the script's declaration at bool is the name's, and R takes a num")
}

// TestGoalVariables_ANameHeldAtTwoTypesIsNoOnesToRead: a goal holding
// one name at two types has no one variable of that name, so a claim
// spelling it finds it undeclared, as before.
func TestGoalVariables_ANameHeldAtTwoTypesIsNoOnesToRead(t *testing.T) {
	ctx := NewScript(makeStepTestEnv())
	R := ctx.Var("R", MakeFun(numType, TypeBool))
	B := ctx.Var("B", MakeFun(TypeBool, TypeBool))
	kn, kb := Var("k", numType), Var("k", TypeBool)

	defer func() {
		r := recover()
		require.NotNil(t, r, "the claim over the twice-held name must panic")
		require.Contains(t, fmt.Sprint(r), "undeclared free [k:")
	}()
	sec := ctx.Section(MakeProp(R.Apply(kn).Core(), R.Apply(kn).Core(), B.Apply(kb).Core()))
	sec.Do(Derive(func(a *Argument) {
		a.Have("the hypothesis restated", "R(k)", By(a.Hyp(R.Apply(kn).Core())))
	}))
}
