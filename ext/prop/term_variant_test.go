package prop

import (
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

// requireVariant asserts that p is a variant of q under a renaming that
// takes p to q, and returns the renaming.
func requireVariant(t *testing.T, p, q Prop) []TermSubst {
	t.Helper()
	renaming, ok := IsTermVariantOf(p, q)
	require.True(t, ok, "a variant")
	assert.True(t, core.PropTermInst(p, renaming...).AlphaEquals(q), "p under the renaming is q")
	return renaming
}

// TestIsTermVariantOf: two sequents are variants where a bijection of
// their free variables, each to one of its own type, makes them α-equal;
// the renaming is returned without its fixed points.
func TestIsTermVariantOf(t *testing.T) {
	x, y, z := Var("x", TypeInd), Var("y", TypeInd), Var("z", TypeInd)
	P := Var("P", MakeFun(TypeInd, TypeBool))
	Q := Var("Q", MakeFun(TypeInd, TypeBool))
	R := Var("R", MakeFun(TypeInd, TypeInd, TypeBool))

	t.Run("an α-equal pair has the empty renaming", func(t *testing.T) {
		p := testProp(Q.Apply(x), P.Apply(x))
		assert.Empty(t, requireVariant(t, p, testProp(Q.Apply(x), P.Apply(x))))
		assert.Empty(t, requireVariant(t, testProp(ForAll(x)(P.Apply(x))), testProp(ForAll(y)(P.Apply(y)))),
			"bound variables are renamed as α-equality renames them")
	})

	t.Run("one free variable renamed", func(t *testing.T) {
		renaming := requireVariant(t, testProp(Q.Apply(x), P.Apply(x)), testProp(Q.Apply(y), P.Apply(y)))
		require.Len(t, renaming, 1)
		assert.True(t, renaming[0].VarTerm.Equals(x.Core()))
		assert.True(t, renaming[0].Term.Equals(y.Core()))
	})

	t.Run("two free variables exchanged", func(t *testing.T) {
		assert.Len(t, requireVariant(t, testProp(R.Apply(x, y), P.Apply(x)), testProp(R.Apply(y, x), P.Apply(y))), 2)
	})

	t.Run("a free variable is renamed under a binder of the other's name", func(t *testing.T) {
		p := testProp(ForAll(y)(R.Apply(y, x)))
		q := testProp(ForAll(x)(R.Apply(x, y)))
		assert.Len(t, requireVariant(t, p, q), 1)
	})

	t.Run("a renaming is a bijection", func(t *testing.T) {
		_, ok := IsTermVariantOf(testProp(R.Apply(x, y)), testProp(R.Apply(z, z)))
		assert.False(t, ok, "two variables are not taken to one")
		_, ok = IsTermVariantOf(testProp(R.Apply(z, z)), testProp(R.Apply(x, y)))
		assert.False(t, ok, "one variable is not taken to two")
	})

	t.Run("a free variable is not taken to a bound one", func(t *testing.T) {
		_, ok := IsTermVariantOf(testProp(ForAll(y)(R.Apply(y, x))), testProp(ForAll(y)(R.Apply(y, y))))
		assert.False(t, ok)
	})

	t.Run("a variable keeps its type", func(t *testing.T) {
		b := Var("b", TypeBool)
		S := Var("S", MakeFun(TypeBool, TypeBool))
		_, ok := IsTermVariantOf(testProp(P.Apply(x)), testProp(S.Apply(b)))
		assert.False(t, ok)
	})

	t.Run("other terms are not variants", func(t *testing.T) {
		_, ok := IsTermVariantOf(testProp(P.Apply(x)), testProp(Not(P.Apply(x))))
		assert.False(t, ok, "another shape")
		_, ok = IsTermVariantOf(testProp(Q.Apply(x), P.Apply(x)), testProp(Q.Apply(x)))
		assert.False(t, ok, "another number of hypotheses")
		_, ok = IsTermVariantOf(testProp(x.Eq(x), T), testProp(x.Eq(x), F))
		assert.False(t, ok, "another constant")
	})
}

// TestIsTermVariantOf_RenamingMovesAHypothesis: a sequent keeps its
// hypotheses in an order that reads a free variable's name, so a renaming
// can move one, and the two sequents' hypotheses then pair off at other
// positions than their own. The pair is a variant all the same.
func TestIsTermVariantOf_RenamingMovesAHypothesis(t *testing.T) {
	a, m, z := Var("a", TypeInd), Var("m", TypeInd), Var("z", TypeInd)
	P := Var("P", MakeFun(TypeInd, TypeBool))
	Q := Var("Q", MakeFun(TypeInd, TypeBool))

	p := testProp(F, P.Apply(a), P.Apply(m), Q.Apply(a))
	q := testProp(F, P.Apply(z), P.Apply(m), Q.Apply(z))
	// The fixture: P(a) stands before P(m) and P(z) after it, and pairing
	// the hypotheses in place takes a to m and m to z, which Q(a) against
	// Q(z) refuses.
	require.True(t, p.Hyp(0).Equals(P.Apply(a).Core()) && q.Hyp(0).Equals(P.Apply(m).Core()),
		"the renaming moves the hypothesis")
	inPlace := _FreeRenaming{to: map[core.TermKey]VarTerm{}, from: map[core.TermKey]VarTerm{}}
	matched := true
	for i := 0; matched && i < p.NumHyps(); i++ {
		matched = inPlace.match(p.Hyp(i), q.Hyp(i), nil)
	}
	require.False(t, matched, "the hypotheses do not pair off in place")

	renaming := requireVariant(t, p, q)
	require.Len(t, renaming, 1)
	assert.True(t, renaming[0].VarTerm.Equals(a.Core()) && renaming[0].Term.Equals(z.Core()), "a is taken to z")

	w := Var("w", TypeInd)
	_, ok := IsTermVariantOf(p, testProp(F, P.Apply(z), P.Apply(m), Q.Apply(w)))
	assert.False(t, ok, "three variables against two, in one skeleton")
}

// TestBridgeNormalize_MeetsUnderARenaming: two sequents that are one up
// to a renaming of their free variables are bridged where they stand,
// with no step of the pipeline run, and two that become so after a step
// are bridged there; the result is the second in the first's form, proved
// where the second is.
func TestBridgeNormalize_MeetsUnderARenaming(t *testing.T) {
	x, y := Var("x", TypeInd), Var("y", TypeInd)
	P := Var("P", MakeFun(TypeInd, TypeBool))
	Q := Var("Q", MakeFun(TypeInd, TypeBool))
	R := Var("R", MakeFun(TypeInd, TypeBool))

	t.Run("as given", func(t *testing.T) {
		a := testProp(Q.Apply(x), P.Apply(x))
		b := testThm(Q.Apply(y), P.Apply(y))
		bridged, steps := bridgeNormalize(a, b)
		require.NotNil(t, bridged)
		assert.Zero(t, steps, "no step of the pipeline runs")
		assertPropAlphaEqual(t, bridged, a)
		assert.True(t, bridged.Proved(), "the instance of a theorem is a theorem")
	})

	t.Run("after a step", func(t *testing.T) {
		// The conclusions are two spellings of one implication, which the
		// local simplification of the conclusion brings together; the
		// free variable stands in a hypothesis, so no step closes it
		// before the last.
		a := testProp(P.Apply(x).Imply(Q.Apply(x)), R.Apply(x))
		b := testThm(Not(P.Apply(y)).Or(Q.Apply(y)), R.Apply(y))
		_, variant := IsTermVariantOf(b, a)
		require.False(t, variant, "the fixture's two sequents are not variants as given")
		bridged, steps := bridgeNormalize(a, b)
		require.NotNil(t, bridged)
		assert.Equal(t, 2, steps, "they meet once the conclusion is simplified")
		assertPropAlphaEqual(t, bridged, a)
		assert.True(t, bridged.Proved())
	})

	t.Run("a renaming bridges nothing the completed run refuses", func(t *testing.T) {
		f := Var("f", MakeFun(TypeInd, TypeInd))
		a := testProp(f.Apply(x).Eq(x), P.Apply(x))
		b := testThm(f.Apply(y).Eq(f.Apply(f.Apply(y))), P.Apply(y))
		bridged, steps := bridgeNormalize(a, b)
		assert.Nil(t, bridged)
		assert.Equal(t, 6, steps, "the whole pipeline ran")
	})
}
