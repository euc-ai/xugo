package dsl

import (
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/stretchr/testify/require"
)

// nestedStructFieldsTestScope is structFieldsTestScope with a record
// `zz_curve(A)` one of whose fields, `ambient`, is a `zz_ops(A)` — the
// record of operations — beside a field `point` that is a member, and a
// constant `zz_derived` with the implicit component `op`.
func nestedStructFieldsTestScope(t *testing.T) *ParseScope {
	t.Helper()
	scope := structFieldsTestScope(t)
	typ := func(text string) core.HolType {
		ty, err := ParseTypeText(text)
		require.NoError(t, err, text)
		return ty
	}
	scope.ConstMetas["zz_ambient"] = core.MakeConstMeta("zz_ambient", typ("zz_curve(A) → zz_ops(A)"))
	scope.ConstMetas["zz_point"] = core.MakeConstMeta("zz_point", typ("zz_curve(A) → A"))
	scope.ConstMetas["zz_derived"] = core.MakeConstMeta("zz_derived", typ("(A → A → A) → A → A → A"))
	scope.ConstMetas["zz_pointwise"] = core.MakeConstMeta("zz_pointwise", typ("(A → A → A) → (num → A) → (num → A) → num → A"))
	syntax := scope.Syntax.(structFieldsSyntax)
	syntax.structs["zz_curve"] = &StructSyntax{Fields: []StructField{
		{Name: "ambient", Const: "zz_ambient"},
		{Name: "point", Const: "zz_point"},
	}}
	scope.Syntax = implicitStructFieldsSyntax{syntax}
	return scope
}

// A FIELD THAT IS ITSELF A RECORD OF OPERATIONS IS A RECORD IN SCOPE,
// ONE LEVEL DOWN. Under a binder of a record whose field holds the
// operations, a symbol the operations carry and a component a constant
// leaves implicit are read at that field, as under a binder of the
// operations themselves.
func TestStructFields_OperationsOneLevelDown(t *testing.T) {
	scope := nestedStructFieldsTestScope(t)
	const curve = "∀X:zz_curve(A). ∀x y:A. "
	for _, tc := range []struct{ short, full string }{
		// A field symbol, infix and prefix.
		{curve + "x + y = X.ambient.e ∧ -x = y",
			curve + "zz_op(zz_ambient(X))(x, y) = zz_e(zz_ambient(X)) ∧ zz_inv(zz_ambient(X))(x) = y"},
		{curve + "x + y = X.point", curve + "X.ambient.op(x, y) = X.point"},
		// An implicit component, in an application and at a bare head.
		{curve + "zz_derived(x, y) = x", curve + "zz_derived(X.ambient.op, x, y) = x"},
		{"∀X:zz_curve(A). zz_derived = X.ambient.op", "∀X:zz_curve(A). zz_derived(X.ambient.op) = X.ambient.op"},
		// A constant declaring the symbol on other operands reads its
		// component there too.
		{"∀X:zz_curve(A). ∀u v:(num → A). u + v = v + u",
			"∀X:zz_curve(A). ∀u v:(num → A). zz_pointwise(X.ambient.op, u, v) = zz_pointwise(X.ambient.op, v, u)"},
		// A declared variable of a goal is a record in scope as a binder is.
		{"X:zz_curve(A), x:A ⊢ x + x = zz_derived(x, x)",
			"X:zz_curve(A), x:A ⊢ zz_op(zz_ambient(X))(x, x) = zz_derived(zz_op(zz_ambient(X)), x, x)"},
	} {
		assertSameProp(t, scope, tc.short, tc.full)
	}
}

// A record bound directly comes first: a text that binds the operations
// beside the curve reads them where it did, and the curve's field is
// consulted only for what no record bound directly serves.
func TestStructFields_ARecordBoundDirectlyComesFirst(t *testing.T) {
	scope := nestedStructFieldsTestScope(t)
	// One carrier: the operations bound directly, never an ambiguity
	// with the curve's field.
	const both = "∀X:zz_curve(A). ∀S:zz_ops(A). ∀x y:A. "
	assertSameProp(t, scope, both+"x + y = zz_derived(x, y)", both+"S.op(x, y) = zz_derived(S.op, x, y)")
	// Two carriers: a symbol is read at the operands' types, so the
	// curve's field serves its carrier beside a record on another.
	const apart = "∀X:zz_curve(A). ∀T:zz_ops(B). ∀x:A. ∀u:B. "
	assertSameProp(t, scope, apart+"x + x = x ∧ u + u = u", apart+"X.ambient.op(x, x) = x ∧ T.op(u, u) = u")
	// A component is read by its name, and a record bound directly that
	// declares it is its owner whatever the carrier: the short form is
	// T's, and the curve's is spelled.
	assertSameProp(t, scope, apart+"zz_derived(u, u) = u", apart+"zz_derived(T.op, u, u) = u")
	res := ParsePropTextInScope(apart+"zz_derived(x, x) = x", scope)
	require.NotEmpty(t, res.Errors, "the component op is T's, at B")
	assertSameProp(t, scope, apart+"zz_derived(X.ambient.op, x, x) = x", apart+"zz_derived(zz_op(zz_ambient(X)), x, x) = x")
}

// Two records one level down at one carrier are two structures at one
// signature, as two records bound directly are, and the text spells the
// field.
func TestStructFields_TwoRecordsOneLevelDownAreRefused(t *testing.T) {
	scope := nestedStructFieldsTestScope(t)
	const two = "∀X Y:zz_curve(A). ∀x:A. "
	res := ParsePropTextInScope(two+"x + x = x", scope)
	require.NotEmpty(t, res.Errors)
	require.Contains(t, res.Errors[0].Message, "bound by two structures")
	res = ParsePropTextInScope(two+"zz_derived(x, x) = x", scope)
	require.NotEmpty(t, res.Errors)
	require.Contains(t, res.Errors[0].Message, "more than one record")
	require.Contains(t, res.Errors[0].Message, "X.ambient, Y.ambient")
	assertSameProp(t, scope, two+"X.ambient.op(x, x) = zz_derived(Y.ambient.op, x, x)",
		two+"zz_op(zz_ambient(X))(x, x) = zz_derived(zz_op(zz_ambient(Y)), x, x)")
	// On two carriers each is read at its own operands.
	const apart = "∀X:zz_curve(A). ∀Y:zz_curve(B). ∀x:A. ∀u:B. "
	assertSameProp(t, scope, apart+"x + x = x ∧ u + u = zz_derived(u, u)",
		apart+"X.ambient.op(x, x) = x ∧ Y.ambient.op(u, u) = zz_derived(Y.ambient.op, u, u)")
}

// A record in the text comes before the family's instance, one level
// down as bound directly: the component the instance binds is read at
// the curve's field under the curve's binder, and at the instance where
// no record holds it.
func TestStructFields_OneLevelDownComesBeforeTheInstance(t *testing.T) {
	scope := nestedStructFieldsTestScope(t)
	ty, err := ParseTypeText("num → num → num")
	require.NoError(t, err)
	scope.ConstMetas["zz_default_op"] = core.MakeConstMeta("zz_default_op", ty)
	scope.ImplicitBindings = map[string]core.Term{"op": scope.ConstMetas["zz_default_op"].Term()}
	assertSameProp(t, scope,
		"∀X:zz_curve(A). ∀x:A. zz_derived(x, x) = x",
		"∀X:zz_curve(A). ∀x:A. zz_derived(X.ambient.op, x, x) = x")
	assertSameProp(t, scope,
		"∀n:num. zz_derived(n, n) = n",
		"∀n:num. zz_derived(zz_default_op, n, n) = n")
}

// nestedStructurePredicateSyntax declares `zz_is_curve` a structure
// predicate, so that a text applying it to a curve carries a structure
// over it and its implicit components may be left out.
type nestedStructurePredicateSyntax struct{ SyntaxTable }

func (s nestedStructurePredicateSyntax) ConstSyntax(name string) *ConstSyntax {
	if name == "zz_is_curve" {
		return &ConstSyntax{StructurePredicate: true}
	}
	return s.SyntaxTable.ConstSyntax(name)
}

// The printer is the parser's inverse one level down: a field
// application folds into the symbol where the parser reads the symbol
// back as that field, a component the completion would supply is left
// out, and where a record bound directly or a second curve holds the
// symbol at the operands the field stays spelled. Every spelling reads
// back as the text it was made from, and is its own spelling.
func TestStructFields_ChapterSpellingOneLevelDown(t *testing.T) {
	scope := nestedStructFieldsTestScope(t)
	ty, err := ParseTypeText("zz_curve(A) → bool")
	require.NoError(t, err)
	scope.ConstMetas["zz_is_curve"] = core.MakeConstMeta("zz_is_curve", ty)
	scope.Syntax = nestedStructurePredicateSyntax{scope.Syntax}
	for _, tc := range []struct{ raw, want string }{
		{"∀X:zz_curve(A). ∀x y:A. zz_op(zz_ambient(X))(x, y) = zz_e(zz_ambient(X)) ∧ zz_inv(zz_ambient(X))(x) = y",
			"∀X:zz_curve(A). ∀x y:A. x + y = X.ambient.e ∧ -x = y"},
		{"X:zz_curve(A), x:A ⊢ zz_op(zz_ambient(X), x, x) = zz_point(X)",
			"X : zz_curve(A), x : A ⊢ x + x = X.point"},
		// An implicit component is left out under a structure over the curve.
		{"∀X:zz_curve(A). zz_is_curve(X) ⇒ (∀x:A. zz_derived(zz_op(zz_ambient(X)), x, x) = x)",
			"∀X:zz_curve(A). zz_is_curve(X) ⇒ ∀x:A. zz_derived(x, x) = x"},
		// A record bound directly holds the symbol: the curve's field is spelled.
		{"∀X:zz_curve(A). ∀S:zz_ops(A). ∀x y:A. zz_op(zz_ambient(X), x, y) = zz_op(S, x, y)",
			"∀X:zz_curve(A). ∀S:zz_ops(A). ∀x y:A. X.ambient.op(x, y) = x + y"},
		// Two curves at one carrier keep their owners; at two carriers
		// each takes its symbol.
		{"∀X Y:zz_curve(A). ∀x:A. zz_op(zz_ambient(X), x, x) = zz_op(zz_ambient(Y), x, x)",
			"∀X Y:zz_curve(A). ∀x:A. X.ambient.op(x, x) = Y.ambient.op(x, x)"},
		{"∀X:zz_curve(A). ∀Y:zz_curve(B). ∀x:A. ∀u:B. zz_op(zz_ambient(X), x, x) = x ∧ zz_op(zz_ambient(Y), u, u) = u",
			"∀X:zz_curve(A). ∀Y:zz_curve(B). ∀x:A. ∀u:B. x + x = x ∧ u + u = u"},
		// Intrinsic arithmetic keeps its meaning beside the field.
		{"∀X:zz_curve(num). ∀x y:num. zz_op(zz_ambient(X), x, y) = x + y",
			"∀X:zz_curve(num). ∀x y:num. X.ambient.op(x, y) = x + y"},
	} {
		out, err := ChapterSpelling(tc.raw, scope.Syntax, nil)
		require.NoError(t, err, tc.raw)
		require.Equal(t, tc.want, out)
		assertSameProp(t, scope, out, tc.raw)
		again, err := ChapterSpelling(out, scope.Syntax, nil)
		require.NoError(t, err)
		require.Equal(t, out, again)
	}
}

// A projection the printers annotate with its instance, where the
// constant stands at two, is the field it reads all the same: the
// component the completion would supply is left out whether the
// projection is written bare or with the annotation.
func TestChapterSpelling_AnAnnotatedProjectionIsElidedAsItsField(t *testing.T) {
	scope := chapterImplicitRecordScope(t)
	for _, raw := range []string{
		"∀S:zz_ops(A). ∀T:zz_ops(B). zz_group(S) ∧ zz_group(T) ⇒ (∀x:A. ∀u:B. zz_derived(zz_op(S), x, x) = x ∧ zz_derived(zz_op(T), u, u) = u)",
		"∀S:zz_ops(A). ∀T:zz_ops(B). zz_group(S) ∧ zz_group(T) ⇒ (∀x:A. ∀u:B. zz_derived(zz_op⟨A:A⟩(S), x, x) = x ∧ zz_derived(zz_op⟨A:B⟩(T), u, u) = u)",
	} {
		out, err := ChapterSpelling(raw, scope.Syntax, scope.ImplicitBindings)
		require.NoError(t, err, raw)
		require.Contains(t, out, "zz_derived(x, x) = x ∧ zz_derived(u, u) = u", "from %s", raw)
		assertSameProp(t, scope, out, raw)
	}
}
