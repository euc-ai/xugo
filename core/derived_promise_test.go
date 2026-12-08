package core

// What a derived promise cell holds: the roots under its derivation and
// what its proved premises assumed, and no theorem in between.

import (
	"context"
	"runtime"
	"testing"
	"weak"

	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

// chainOfEqualities is n unbuilt root promises v0 = v1, v1 = v2, ... over
// fresh boolean variables, so EqTrans chains each to the next.
func chainOfEqualities(n int) []ThmPromise {
	vars := make([]VarTerm, n+1)
	for i := range vars {
		vars[i] = Var("v"+string(rune('a'+i)), TypeBool())
	}
	roots := make([]ThmPromise, n)
	for i := range roots {
		concl := Eq(vars[i], vars[i+1])
		roots[i] = Promise(MakeProp(concl), func(Forcer) ThmCert { return TestThm(concl) })
	}
	return roots
}

// A derived promise holds every root under its derivation once, in the
// order the roots were made, whichever premises the derivation passed
// through, and a rule over premises that stand on the same roots makes no
// new set.
func TestDerivedPromise_HoldsTheRootsUnderItsDerivation(t *testing.T) {
	r := chainOfEqualities(4)
	cells := func(p Prop) []*_PromiseCell { return p.(ThmPromise).roots.members }

	left := EqTrans(r[0], r[1])
	right := EqTrans(r[2], r[3])
	whole := EqTrans(left, right)
	assert.Equal(t, []*_PromiseCell{r[0]._PromiseCell, r[1]._PromiseCell}, cells(left))
	assert.Equal(t, []*_PromiseCell{r[2]._PromiseCell, r[3]._PromiseCell}, cells(right))
	assert.Equal(t, []*_PromiseCell{r[0]._PromiseCell, r[1]._PromiseCell, r[2]._PromiseCell, r[3]._PromiseCell}, cells(whole))

	// Met in another order, and through a premise that already stands on
	// some of them: the same roots, once each, in the roots' own order.
	inside := EqTrans(r[1], r[2])
	again := EqTrans(EqTrans(r[0], inside), r[3])
	assert.Equal(t, cells(whole), cells(again))

	// One premise's roots hold the other's: the set is that premise's own.
	assert.Same(t, whole.(ThmPromise).roots, EqSym(whole).(ThmPromise).roots)
	assert.Same(t, whole.(ThmPromise).roots, EqTrans(whole, EqSym(EqTrans(inside, r[3]))).(ThmPromise).roots)
	assert.Same(t, r[0].alone, EqSym(r[0]).(ThmPromise).roots)
}

// A premise proved when the rule runs is not held: the cell keeps what it
// assumed, and a root settled by then is no root of the cell.
func TestDerivedPromise_KeepsWhatAProvedPremiseAssumed(t *testing.T) {
	r := chainOfEqualities(3)
	ctx := context.Background()
	Force(ctx, r[0]) // settled before the rule: a TestDoor assumption

	derived := EqTrans(EqTrans(r[0], r[1]), r[2]).(ThmPromise)
	assert.Equal(t, []*_PromiseCell{r[1]._PromiseCell, r[2]._PromiseCell}, derived.roots.members)
	assert.Same(t, r[0].result().assumes, derived.assumes)

	cert := Force(ctx, derived)
	require.Len(t, cert.Assumes(), 3)
	eager := EqTrans(EqTrans(r[0], r[1]), r[2])
	require.False(t, IsPromised(eager), "every premise is proved: the rule certifies")
	assert.Equal(t, cert.assumes.members, eager.AsThmCert().assumes.members)
}

// A theorem derived on the way to another is kept by whoever holds it and
// not by the theorem derived from it: with only the last of a chain held,
// every cell between it and the root is collected, and the last still
// forces through the root.
func TestDerivedPromise_KeepsNoTheoremBetweenItAndItsRoots(t *testing.T) {
	built := false
	v := Var("v", TypeBool())
	root := Promise(MakeProp(Eq(v, v)), func(Forcer) ThmCert {
		built = true
		return Refl(v)
	})
	last, between := derivedChain(root, 64)
	runtime.GC()
	runtime.GC()
	for i, cell := range between {
		assert.Nil(t, cell.Value(), "the theorem derived %d steps from the root is still held", i+1)
	}
	assert.False(t, last.Proved())
	assert.True(t, Force(context.Background(), AsThm(last)).AlphaEquals(MakeProp(Eq(v, v))))
	assert.True(t, built, "the last theorem was settled without its root")
}

// derivedChain derives n theorems one from the other, starting at root,
// and one more from the last of them: it returns that one, and a weak
// pointer to the cell of each of the n.
//
//go:noinline
func derivedChain(root ThmPromise, n int) (last Prop, between []weak.Pointer[_PromiseCell]) {
	p := Prop(root)
	for range n {
		p = EqSym(p)
		between = append(between, weak.Make(p.(ThmPromise)._PromiseCell))
	}
	return EqSym(p), between
}

// A theorem derived on the way that someone still holds is not settled by
// the force of the theorem derived from it, and settles when it is asked:
// with what the root turned out to assume, as the later theorem did.
func TestDerivedPromise_ATheoremOnTheWaySettlesWhenAsked(t *testing.T) {
	r := chainOfEqualities(1)
	onTheWay := EqSym(r[0]).(ThmPromise)
	later := EqSym(onTheWay).(ThmPromise)

	cert := Force(context.Background(), later)
	assert.True(t, onTheWay.result().IsZero(), "forcing the later theorem settled the one on the way")
	require.True(t, onTheWay.Proved())
	assert.Equal(t, cert.assumes.members, onTheWay.AsThmCert().assumes.members)
	require.Len(t, cert.Assumes(), 1)
}
