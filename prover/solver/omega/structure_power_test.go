package omega

// A structure ring's power under a definition's name, over the
// fabricated algebra of structure_ring_test.go: the definition is a
// statement-correct stand-in, and what is under test is that the ring
// reads the named constant as its own power wherever it reads the
// monoid power, and at no other ring.

import (
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/stretchr/testify/require"
)

// namedPowerEntry is the registered name the fabricated definition is
// read by.
const namedPowerEntry = "zz_test.NamedPowDef"

// installFakeNamedPower installs the fabricated laws with one power
// definition, `∀e op x n. zz_named_pow(e, op, x, n) = monoid_pow(op, e,
// x, n)` — the constant's arguments are not in the power's order — and
// returns the constant.
func installFakeNamedPower(t *testing.T) (*fakeAlgebra, core.ConstTerm) {
	t.Helper()
	fa := newFakeAlgebra()
	A := fa.A
	AAA := core.MakeFun(A, core.MakeFun(A, A))
	v := func(name string, ty core.HolType) *ext.TermWrapper { return ext.Var(ext.TermName(name), ty) }
	e, op, x, n := v("e", A), v("op", AAA), v("x", A), v("n", dsl.NumType)
	ty := core.MakeFun(A, core.MakeFun(AAA, core.MakeFun(A, core.MakeFun(dsl.NumType, A))))
	named := core.MakeConstTerm(core.MakeConstMeta("zz_named_pow", ty), ty)
	equation := ext.ForAll(e, op, x, n)(ext.WrapTerm(core.Eq(
		ext.Apply(named, e.Core(), op.Core(), x.Core(), n.Core()),
		ext.Apply(fa.monoidPow, op.Core(), e.Core(), x.Core(), n.Core()))))
	fa.laws.PowerDefinitions = []PowerDefinition{{Entry: namedPowerEntry, Equation: prop.WrapProp(core.TestThm(equation.Core()))}}
	SetStructureRingLaws(fa.laws)
	SetStructureInstances(nil)
	t.Cleanup(func() { SetStructureRingLaws(nil); SetStructureInstances(nil) })
	return fa, named
}

// TestStructureRing_NamedPower: the named constant at the ring's one and
// multiplication is the ring's power — multiplied out at a literal
// exponent, in the goal and in a context equation, one unknown with the
// monoid power it names at the same literal — and at another operation
// it is an atom.
func TestStructureRing_NamedPower(t *testing.T) {
	fa, named := installFakeNamedPower(t)
	w := fa.abstract()
	x, y := w.x("x"), w.x("y")
	pow := func(a core.Term, k uint64) core.Term { return ext.Apply(named, w.one, w.mul, a, Numeral(k)) }
	ring := []Term{w.S}
	require.True(t, structureDecides(t, ring, core.Eq(pow(x, 1), x)))
	require.True(t, structureDecides(t, ring, core.Eq(pow(x, 0), w.one)))
	require.True(t, structureDecides(t, ring, core.Eq(pow(x, 3), w.t(pow(x, 2), x))))
	require.True(t, structureDecides(t, ring, core.Eq(pow(x, 2), w.pw(x, 2))), "the name and the power it names")
	require.True(t, structureDecides(t, ring, core.Eq(w.d(pow(w.p(x, y), 2), w.t(w.p(x, y), w.p(x, y))), w.zero)),
		"under a subtraction")
	require.True(t, structureDecides(t, []Term{w.S, core.Eq(w.p(pow(x, 2), x), y)}, core.Eq(w.p(x, w.t(x, x)), y)),
		"in a context equation")
	require.True(t, IsStructureRingContent(ring, core.Eq(pow(x, 1), x)), "the name is the ring's operation")
	// A base that carries a subtraction: the power is the product it
	// denotes whatever its base (Domain.powLiteral), under the name as
	// under monoid_pow, and the signed normalizer multiplies it out.
	difference := w.d(x, y)
	require.True(t, structureDecides(t, ring, core.Eq(w.pw(difference, 2), w.t(difference, difference))))
	require.True(t, structureDecides(t, ring, core.Eq(pow(difference, 2), w.t(difference, difference))),
		"the name of the power of a difference")
	expansion := w.d(w.p(w.t(x, x), w.t(y, y)), w.p(w.t(x, y), w.t(x, y)))
	require.True(t, structureDecides(t, ring, core.Eq(pow(difference, 2), expansion)), "multiplied out")

	// The same constant at the ring's addition names the power of another
	// operation: nothing of this ring, though the equation is true of it.
	additive := ext.Apply(named, w.zero, w.add, x, Numeral(1))
	require.False(t, structureDecides(t, ring, core.Eq(additive, x)))
}

// TestStructureRing_NamedPowerOnACarrier: on a carrier set a named power
// lies in the carrier by its base, at a literal exponent and at a
// variable one, and with no membership for the base the ring declines.
func TestStructureRing_NamedPowerOnACarrier(t *testing.T) {
	fa, named := installFakeNamedPower(t)
	w := fa.abstract()
	x := w.x("x")
	n := ext.Var("n", dsl.NumType).Core()
	pow := func(a, k core.Term) core.Term { return ext.Apply(named, w.one, w.mul, a, k) }
	square := core.Eq(pow(x, Numeral(2)), w.t(x, x))
	require.True(t, structureDecides(t, []Term{w.SOn, w.in(x)}, square))
	require.False(t, structureDecides(t, []Term{w.SOn}, square))
	commuted := core.Eq(w.t(pow(x, n), x), w.t(x, pow(x, n)))
	require.True(t, structureDecides(t, []Term{w.SOn, w.in(x)}, commuted), "the atom's membership is its base's")
	require.False(t, structureDecides(t, []Term{w.SOn}, commuted))

	bound := BindStructureRing(fa.laws, nil, prop.Assume(w.SOn), prop.Assume(w.in(x)))
	member, ok := bound.Member(pow(x, n))
	require.True(t, ok)
	require.True(t, member.Conclusion().AlphaEquals(w.in(pow(x, n))))
}

// TestStructureRing_NamedPowerReadsItsDefinition: a proof reads the
// definition through its own reader, once for the ring, where a step
// reads a power through it — and not where no named power is read.
func TestStructureRing_NamedPowerReadsItsDefinition(t *testing.T) {
	fa, named := installFakeNamedPower(t)
	w := fa.abstract()
	x := w.x("x")
	var read []string
	reader := &LibraryReader{Read: func(entry string) *prop.PropWrapper {
		read = append(read, entry)
		require.Equal(t, namedPowerEntry, entry)
		return fa.laws.PowerDefinitions[0].Equation
	}}
	policy := ArithPolicy{Nat: true, Structure: true, StructureInstances: true, Stop: t.Context()}
	decide := func(goal Term) bool {
		d := NewArithCtxWithPolicy([]Term{w.S}, policy, reader).Decide(goal)
		return d != nil && prop.Rhs(d).Equals(prop.T)
	}
	require.True(t, decide(core.Eq(w.pw(x, 2), w.t(x, x))))
	require.Empty(t, read, "the monoid power is read through no definition")
	require.True(t, decide(core.Eq(ext.Apply(named, w.one, w.mul, x, Numeral(2)), w.t(x, x))))
	require.True(t, decide(core.Eq(ext.Apply(named, w.one, w.mul, x, Numeral(3)), w.t(x, w.t(x, x)))))
	require.Equal(t, []string{namedPowerEntry}, read)
}

// TestStructureRing_NamedPowerAtAField: the field's power law, stated of
// the monoid power, is read at a named power: one that is zero has a
// zero base, so the power of a term that is not zero is not zero.
func TestStructureRing_NamedPowerAtAField(t *testing.T) {
	fa, named := installFakeNamedPower(t)
	w := fa.abstract()
	inv := ext.Var("inv₀", core.MakeFun(fa.A, fa.A)).Core()
	div := ext.Var("div₀", core.MakeFun(fa.A, core.MakeFun(fa.A, fa.A))).Core()
	field := ext.Apply(fa.field, ext.Apply(fa.mkField, w.add, w.zero, w.neg, w.mul, w.one, w.sub, inv, div, w.c))
	x, y := w.x("x"), w.x("y")
	n := ext.Var("n", dsl.NumType).Core()
	power := ext.Apply(named, w.one, w.mul, x, n)
	policy := ArithPolicy{Nat: true, Structure: true, StructureInstances: true, Stop: t.Context()}
	// xⁿ = zero ⊢ x = zero.
	require.True(t, structureDecides(t, []Term{field, w.in(x), core.Eq(power, w.zero)}, core.Eq(x, w.zero)))
	// x ≠ zero ⊢ y / xⁿ · xⁿ = y: the divisor is not zero by its base.
	quotient := core.Eq(w.t(ext.Apply(div, y, power), power), y)
	require.True(t, structureDecides(t, []Term{field, w.in(x), w.in(y), ext.Not(core.Eq(x, w.zero))}, quotient))
	undecided := NewArithCtxWithPolicy([]Term{field, w.in(x), w.in(y)}, policy, nil).Decide(quotient)
	require.True(t, undecided == nil || !prop.Rhs(undecided).Equals(prop.T), "cancelled a power with no evidence for its base")
}

// TestStructureRing_PowerDefinitionMustNameAPower: the install refuses a
// statement that is not a constant at its binders defined as a monoid
// power.
func TestStructureRing_PowerDefinitionMustNameAPower(t *testing.T) {
	fa := newFakeAlgebra()
	t.Cleanup(func() { SetStructureRingLaws(nil); SetStructureInstances(nil) })
	A := fa.A
	x := ext.Var("x", A)
	ty := core.MakeFun(A, A)
	named := core.MakeConstTerm(core.MakeConstMeta("zz_not_a_pow", ty), ty)
	equation := ext.ForAll(x)(ext.WrapTerm(core.Eq(ext.Apply(named, x.Core()), x.Core())))
	fa.laws.PowerDefinitions = []PowerDefinition{{Entry: "zz_test.NotAPow", Equation: prop.WrapProp(core.TestThm(equation.Core()))}}
	require.PanicsWithValue(t,
		"omega.SetStructureRingLaws: the power definition zz_test.NotAPow does not define a monoid power: "+ext.PrintTerm(equation.Core()),
		func() { SetStructureRingLaws(fa.laws) })
}
