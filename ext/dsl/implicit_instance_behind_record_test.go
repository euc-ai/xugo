package dsl

import (
	"slices"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/stretchr/testify/require"
)

// The family's instance behind a record in scope (implicit.go,
// shortReadings), pinned on a toy chapter at the reals whose member is
// stated over a record on a carrier of its own: `zz_derived` reads an
// operation, `zz_dot` an operation and an element behind a dimension,
// with the notation `⟪u, v⟫_n`, `zz_span` an element, and `zz_pointwise`
// an operation under the symbol `+`.

type instanceBehindRecordSyntax struct{ SyntaxTable }

func (s instanceBehindRecordSyntax) ConstSyntax(name string) *ConstSyntax {
	switch name {
	case "zz_derived":
		return &ConstSyntax{Implicit: []string{"op"}}
	case "zz_dot":
		return &ConstSyntax{Implicit: []string{"op", "e"}, Dims: 1,
			Outfix: &Outfix{Open: "⟪", Close: "⟫", Body: []int{1, 2}, Sub: 0}}
	case "zz_span":
		return &ConstSyntax{Implicit: []string{"e"}, Dims: 1}
	case "zz_pointwise":
		return &ConstSyntax{Implicit: []string{"op"}, Operator: &Operator{Symbol: "+", Args: []int{0, 1}}}
	}
	return s.SyntaxTable.ConstSyntax(name)
}

func (s instanceBehindRecordSyntax) OperatorConsts(symbol string, arity int) []string {
	names := s.SyntaxTable.OperatorConsts(symbol, arity)
	if symbol == "+" && arity == 2 {
		return append(slices.Clone(names), "zz_pointwise")
	}
	return names
}

func (s instanceBehindRecordSyntax) OutfixConsts(open, close string) []string {
	if open == "⟪" && close == "⟫" {
		return []string{"zz_dot"}
	}
	return s.SyntaxTable.OutfixConsts(open, close)
}

// instanceBehindRecordScope is the records' scope with the instance
// `op ↦ real_add, e ↦ rzero` and the constants reading it, each
// occurrence of a constant at letters of its own, as a door reads.
func instanceBehindRecordScope(t *testing.T) *ParseScope {
	t.Helper()
	scope := structFieldsTestScope(t)
	typ := func(text string) core.HolType {
		ty, err := ParseTypeText(text)
		require.NoError(t, err, text)
		return ty
	}
	scope.ConstMetas["zz_derived"] = core.MakeConstMeta("zz_derived", typ("(A → A → A) → A → A → A"))
	scope.ConstMetas["zz_dot"] = core.MakeConstMeta("zz_dot", typ("(A → A → A) → A → num → (num → A) → (num → A) → A"))
	scope.ConstMetas["zz_span"] = core.MakeConstMeta("zz_span", typ("A → num → (num → A) → bool"))
	scope.ConstMetas["zz_pointwise"] = core.MakeConstMeta("zz_pointwise", typ("(A → A → A) → (num → A) → (num → A) → num → A"))
	scope.ConstMetas["real_add"] = core.MakeConstMeta("real_add", typ("real → real → real"))
	scope.ConstMetas["rzero"] = core.MakeConstMeta("rzero", RealType)
	scope.Syntax = instanceBehindRecordSyntax{scope.Syntax}
	scope.FreshenMetaLetters = true
	scope.ImplicitBindings = map[string]core.Term{
		"op": scope.ConstMetas["real_add"].Term(),
		"e":  scope.ConstMetas["rzero"].Term(),
	}
	return scope
}

// A record whose reading the application's types contradict does not
// keep the instance from it: a member stated over `K:zz_ops(A)` reads a
// product of real vectors at the family's real operations, under the
// record's binder and at a goal that declares the record.
func TestImplicitArgs_InstanceReadWhereTheTypesContradictTheRecord(t *testing.T) {
	scope := instanceBehindRecordScope(t)
	const goal = "K:zz_ops(A), b:(num → real), d:(num → real), x:real ⊢ "
	assertSameProp(t, scope,
		goal+"⟪b, d⟫_2 = x",
		goal+"zz_dot⟨2⟩(real_add, rzero, b, d) = x")
	assertSameProp(t, scope,
		goal+"zz_dot⟨2⟩(b, d) = x",
		goal+"zz_dot⟨2⟩(real_add, rzero, b, d) = x")
	assertSameProp(t, scope,
		"∀K:zz_ops(A). ∀x y:real. zz_derived(x, y) = x",
		"∀K:zz_ops(A). ∀x y:real. zz_derived(real_add, x, y) = x")
	// A predicate's one component: the explicit reading would take the
	// vector for the element, and the instance's stands.
	assertSameProp(t, scope,
		goal+"zz_span⟨2⟩(b)",
		goal+"zz_span⟨2⟩(rzero, b)")
	// Records on two carriers, neither the arguments': the instance.
	assertSameProp(t, scope,
		"∀K:zz_ops(A). ∀L:zz_ops(B). ∀x y:real. zz_derived(x, y) = x",
		"∀K:zz_ops(A). ∀L:zz_ops(B). ∀x y:real. zz_derived(real_add, x, y) = x")
}

// The record keeps its priority wherever its reading stands: at its
// own carrier, at a record on the instance's carrier, and where the
// text leaves the arguments' types open.
func TestImplicitArgs_RecordReadWhereItsReadingStands(t *testing.T) {
	scope := instanceBehindRecordScope(t)
	assertSameProp(t, scope,
		"∀K:zz_ops(A). ∀x y:A. zz_derived(x, y) = x",
		"∀K:zz_ops(A). ∀x y:A. zz_derived(K.op, x, y) = x")
	assertSameProp(t, scope,
		"∀K:zz_ops(real). ∀x y:real. zz_derived(x, y) = x",
		"∀K:zz_ops(real). ∀x y:real. zz_derived(K.op, x, y) = x")
	assertSameProp(t, scope,
		"∀K:zz_ops(A). zz_derived = zz_derived",
		"∀K:zz_ops(A). zz_derived(K.op) = zz_derived(K.op)")
	// Of two records the one the types pick, the instance's carrier or not.
	assertSameProp(t, scope,
		"∀K:zz_ops(A). ∀L:zz_ops(real). ∀x y:real. zz_derived(x, y) = x",
		"∀K:zz_ops(A). ∀L:zz_ops(real). ∀x y:real. zz_derived(L.op, x, y) = x")
}

// Arguments that fit neither the record nor the instance are refused at
// the record, as an application under the record alone is.
func TestImplicitArgs_NeitherRecordNorInstanceFits(t *testing.T) {
	scope := instanceBehindRecordScope(t)
	res := ParsePropTextInScope("∀K:zz_ops(A). ∀x y:B. zz_derived(x, y) = x", scope)
	require.NotEmpty(t, res.Errors)
	require.Contains(t, res.Errors[0].Message, "does not match domain")
	res = ParsePropTextInScope("∀K:zz_ops(A). ∀L:zz_ops(C). ∀x y:B. zz_derived(x, y) = x", scope)
	require.NotEmpty(t, res.Errors)
	require.Contains(t, res.Errors[0].Message, "more than one record")
}

// The chapter spelling drops the instance's prefix where the short form
// reads it back — under a record the arguments contradict — and keeps it
// under a record on the instance's own carrier, which the short form
// would be read at. An operation whose prefix was the instance's behind
// a record keeps its call form: the symbol is built at the records.
func TestChapterSpelling_InstancePrefixBehindRecordRoundTrip(t *testing.T) {
	scope := instanceBehindRecordScope(t)
	for _, tc := range []struct{ name, raw, want string }{
		{"other_carrier", "K:zz_ops(A), b:(num → real), d:(num → real), x:real ⊢ zz_dot⟨2⟩(real_add, rzero, b, d) = x",
			"⊢ ⟪b, d⟫_2 = x"},
		{"bound_record", "∀K:zz_ops(A). ∀x y:real. zz_derived(real_add, x, y) = x",
			"zz_derived(x, y) = x"},
		{"same_carrier", "∀K:zz_ops(real). ∀x y:real. zz_derived(real_add, x, y) = x",
			"zz_derived(real_add, x, y) = x"},
		{"record_field", "∀K:zz_ops(A). ∀x y:A. zz_derived(zz_op(K), x, y) = x",
			"zz_derived(K.op, x, y) = x"},
		{"operation_behind_record", "∀K:zz_ops(A). ∀u v:(num → real). zz_pointwise(real_add, u, v) = u",
			"zz_pointwise(u, v) = u"},
		{"operation", "∀u v:(num → real). zz_pointwise(real_add, u, v) = u",
			"u + v = u"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			out, err := ChapterSpelling(tc.raw, scope.Syntax, scope.ImplicitBindings)
			require.NoError(t, err)
			require.Contains(t, out, tc.want)
			assertSameProp(t, scope, out, tc.raw)
			again, err := ChapterSpelling(out, scope.Syntax, scope.ImplicitBindings)
			require.NoError(t, err)
			require.Equal(t, out, again)
		})
	}
}
