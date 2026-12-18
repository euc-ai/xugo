package prop

import (
	"math/big"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/stretchr/testify/assert"
	"github.com/stretchr/testify/require"
)

// TestContextEq_VariableAgainstNumeralReadsToTheNumeral pins the first
// exception contextEq makes to its bigger-side-on-LHS rule: a bare
// variable against a numeral tower reads variable → numeral. By raw size
// `1` is bit1(_0), two symbols, so the size rule would read `p = 1` as
// `1 → p` — and EqRewrite would then find that tower inside `2` =
// bit0(bit1(_0)) and produce `bit0(p)`, a term the arithmetic closer
// cannot evaluate. Two numerals keep the size rule.
func TestContextEq_VariableAgainstNumeralReadsToTheNumeral(t *testing.T) {
	p := Var("p", ext.NumType)
	one := ext.WrapTerm(ext.MakeNumeral(big.NewInt(1)))
	two := ext.WrapTerm(ext.MakeNumeral(big.NewInt(2)))
	f := Var("f", MakeFun(ext.NumType, ext.NumType)) // any num → num symbol
	R := Var("R", MakeFun(ext.NumType, ext.NumType, TypeBool))

	// The tower is what the raw size comparison sees.
	require.Greater(t, one.Size(), p.Size(), "the fixture needs `1` to be spelled larger than a variable")
	require.True(t, ext.IsSub(one, two), "the fixture needs `1`'s tower inside `2`'s")

	// p = 1 keeps the variable on the LHS: the rewrite is p → 1.
	eq := contextEq(p.Eq(one))
	assert.True(t, Lhs(eq).Equals(p), "p = 1 must read p → 1, got %v", eq)
	assert.True(t, Rhs(eq).Equals(one))

	// 1 = p is turned around to the same orientation.
	eq = contextEq(one.Eq(p))
	assert.True(t, Lhs(eq).Equals(p), "1 = p must read p → 1, got %v", eq)

	// An application that names a variable reads to the numeral as well,
	// as written here: f(1) = 2 and f(p) = 1.
	eq = contextEq(f.Apply(one).Eq(two))
	assert.True(t, Lhs(eq).Equals(f.Apply(one)))
	eq = contextEq(f.Apply(p).Eq(one))
	assert.True(t, Lhs(eq).Equals(f.Apply(p)))

	// Two numerals never swap: the written direction stands.
	eq = contextEq(two.Eq(one))
	assert.True(t, Lhs(eq).Equals(two))

	// The context rewriter as eqSimplify runs it: p = 1 on `R(2, p)`
	// yields `R(2, 1)` — the `2` untouched, the p substituted.
	w := ContextEqRewrite(p.Eq(one), false)(R.Apply(two, p))
	require.NotNil(t, w)
	assert.True(t, Rhs(w).Equals(R.Apply(two, one)), "p = 1 on `R(2, p)` must produce `R(2, 1)`, got %v", Rhs(w))
}

// TestContextEq_ATermAgainstALiteralReadsToTheLiteral pins the second
// exception: a numeral literal — a tower, or one under a declared
// embedding — against a term that names a variable and is not one reads
// toward the literal, whichever side it is written on and whatever the two
// sides' symbol counts. An embedded literal is spelled with more symbols
// than a small application, and the size rule would read `g(p) = emb(1)`
// as `emb(1) → g(p)`: the literal respelled as the application wherever
// it stands. A bare variable against an embedded literal keeps the size
// rule, `q = emb(1)` read `emb(1) → q`: the variable stands for the value
// through the leaf. Two ground sides keep it as well, an undeclared
// constant over a tower among them: `suc(0)` is a term with a value, not
// a literal.
func TestContextEq_ATermAgainstALiteralReadsToTheLiteral(t *testing.T) {
	carrier := core.MakeCompositeType(core.MakeMetaType("literal_test_carrier", 0))
	embMeta := core.MakeConstMeta("literal_test_embedding", MakeFun(ext.NumType, carrier))
	ext.DeclareNumeralEmbedding(embMeta.Name())
	emb := ext.WrapTerm(embMeta.Term())
	sucMeta := core.MakeConstMeta("literal_test_successor", MakeFun(ext.NumType, ext.NumType))
	suc := ext.WrapTerm(sucMeta.Term())

	p := Var("p", ext.NumType)
	zero := ext.WrapTerm(ext.MakeNumeral(big.NewInt(0)))
	one := ext.WrapTerm(ext.MakeNumeral(big.NewInt(1)))
	g := Var("g", MakeFun(ext.NumType, carrier))
	h := Var("h", MakeFun(carrier, carrier))
	R := Var("R", MakeFun(carrier, carrier, TypeBool))
	lit := emb.Apply(one) // emb(1)
	app := g.Apply(p)     // g(p)

	require.True(t, ext.IsLiteral(lit), "emb(1) is a literal once emb is declared")
	require.False(t, ext.IsLiteral(emb.Apply(p)), "emb(p) holds no tower")
	require.False(t, ext.IsLiteral(suc.Apply(zero)), "an undeclared constant over a tower is no literal")
	require.Greater(t, lit.Size(), app.Size(), "the fixture needs the literal spelled larger than the application")

	for _, written := range []Term{app.Eq(lit), lit.Eq(app)} {
		eq := contextEq(written)
		assert.True(t, Lhs(eq).Equals(app), "%v must read g(p) → emb(1), got %v", written, eq)
		assert.True(t, Rhs(eq).Equals(lit))
	}

	// The literal standing elsewhere is not respelled: the rewrite of
	// `R(emb(1), h(emb(1)))` by `g(p) = emb(1)` finds nothing to rewrite.
	target := R.Apply(lit, h.Apply(lit))
	if w := ContextEqRewrite(app.Eq(lit), false)(target); w != nil {
		t.Errorf("g(p) = emb(1) rewrote %v to %v", target, Rhs(w))
	}

	// A bare variable of the carrier against the embedded literal keeps
	// the size rule: the literal is rewritten to the variable, either way
	// round, and `R(emb(1), q)` reads `R(q, q)`.
	q := Var("q", carrier)
	for _, written := range []Term{q.Eq(lit), lit.Eq(q)} {
		eq := contextEq(written)
		assert.True(t, Lhs(eq).Equals(lit), "%v must read emb(1) → q, got %v", written, eq)
		assert.True(t, Rhs(eq).Equals(q))
	}
	w := ContextEqRewrite(q.Eq(lit), false)(R.Apply(lit, q))
	require.NotNil(t, w)
	assert.True(t, Rhs(w).Equals(R.Apply(q, q)), "q = emb(1) on `R(emb(1), q)` must produce `R(q, q)`, got %v", Rhs(w))

	// Two ground sides keep the size rule and the written direction on a
	// tie: suc(0) = 1 and 1 = suc(0) each stand as written.
	eq := contextEq(suc.Apply(zero).Eq(one))
	assert.True(t, Lhs(eq).Equals(suc.Apply(zero)))
	eq = contextEq(one.Eq(suc.Apply(zero)))
	assert.True(t, Lhs(eq).Equals(one))
}
