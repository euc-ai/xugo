package dsl

import (
	"strings"
	"testing"

	"github.com/euc-ai/xugo/ext/prop"
)

// Predicate binders (predicate_binder.go), pinned on the toy vector
// chapter of the dimension tests with `vec` and `matrix` declaring
// their subjects.

func predicateBinderScope(t *testing.T) *ParseScope {
	t.Helper()
	scope := dimensionTestScope(t)
	table := scope.Syntax.(testSyntax)
	for name, subject := range map[string]string{"vec": "num → A", "matrix": "num → num → A"} {
		ty, err := ParseTypeText(subject)
		if err != nil {
			t.Fatalf("type %q: %v", subject, err)
		}
		table[name].Subject = &SubjectSyntax{Type: ty}
	}
	return scope
}

func TestPredicateBinder_Parse(t *testing.T) {
	scope := predicateBinderScope(t)
	same := func(binder, spelled string) {
		t.Helper()
		// One term up to the name a set-builder's λ takes from its
		// position in the text.
		a, b := parseImplicit(t, scope, binder), parseImplicit(t, scope, spelled)
		if a.AlphaKey() != b.AlphaKey() {
			t.Fatalf("%q is not the term of %q:\n  %s\n  %s", binder, spelled, prop.PrintProp(a), prop.PrintProp(b))
		}
	}
	// With no antecedent, the premise is one.
	same("∀w:vec⟨n⟩(real). ⟪w, w⟫_n = x",
		"∀w:(num → real). vec⟨n⟩(w) ⇒ ⟪w, w⟫_n = x")
	// A run's premises lead the antecedent in the binders' order, as
	// the text spelling them out parses.
	same("∀w z:vec⟨n⟩(real). x = y ∧ y = x ⇒ ⟪w, z⟫_n = x",
		"∀w z:(num → real). vec⟨n⟩(w) ∧ vec⟨n⟩(z) ∧ x = y ∧ y = x ⇒ ⟪w, z⟫_n = x")
	// A binder between two of them belongs to the run.
	same("∀w:vec⟨n⟩(real). ∀k:num. ∀P:matrix⟨n, k⟩(real). x = y ⇒ ⟪w, w⟫_n = x",
		"∀w:(num → real). ∀k:num. ∀P:(num → num → real). vec⟨n⟩(w) ∧ matrix⟨n, k⟩(P) ∧ x = y ⇒ ⟪w, w⟫_n = x")
	// A dimension is any term over what stands before the binder.
	same("∀k:num. ∀w:vec⟨k + 1⟩(real). ⟪w, w⟫_k = x",
		"∀k:num. ∀w:(num → real). vec⟨k + 1⟩(w) ⇒ ⟪w, w⟫_k = x")
	// Under ∃ the premise is a conjunct, and ∃! binds one variable to a run.
	same("∃w:vec⟨n⟩(real). ⟪w, w⟫_n = x ∧ x = y",
		"∃w:(num → real). vec⟨n⟩(w) ∧ ⟪w, w⟫_n = x ∧ x = y")
	same("∃!w:vec⟨n⟩(real). ⟪w, w⟫_n = x",
		"∃!w:(num → real). vec⟨n⟩(w) ∧ ⟪w, w⟫_n = x")
	// In a set-builder it leads the condition, identity form and
	// three-part alike.
	same("{w:vec⟨n⟩(real) | ⟪w, w⟫_n = x} = {w:vec⟨n⟩(real) | ⟪w, w⟫_n = x}",
		"{w:(num → real) | vec⟨n⟩(w) ∧ ⟪w, w⟫_n = x} = {w:(num → real) | vec⟨n⟩(w) ∧ ⟪w, w⟫_n = x}")
	same("{⟪w, w⟫_n | w:vec⟨n⟩(real) | ⟪w, u⟫_n = x} = {x | x:real | x = y}",
		"{⟪w, w⟫_n | w:(num → real) | vec⟨n⟩(w) ∧ ⟪w, u⟫_n = x} = {x | x:real | x = y}")
	// A binder inside a hypothesis is its own run.
	same("(∀w:vec⟨n⟩(real). ⟪w, u⟫_n = x) ∧ vec⟨n⟩(u) ⇒ x = y",
		"(∀w:(num → real). vec⟨n⟩(w) ⇒ ⟪w, u⟫_n = x) ∧ vec⟨n⟩(u) ⇒ x = y")
	// The term path.
	term := ParseTermTextInScope("{w:vec⟨n⟩(real) | ⟪w, w⟫_n = x}", nil, scope, nil)
	if len(term.Errors) > 0 {
		t.Fatalf("term: %s", term.Errors[0].Message)
	}
}

func TestPredicateBinder_Refusals(t *testing.T) {
	scope := predicateBinderScope(t)
	refused := func(text, want string) {
		t.Helper()
		res := ParsePropTextInScope(text, scope)
		if len(res.Errors) == 0 {
			t.Fatalf("%q: expected a refusal, parsed %s", text, prop.PrintProp(res.Prop))
		}
		if !strings.Contains(res.Errors[0].Message, want) {
			t.Fatalf("%q: refusal %q lacks %q", text, res.Errors[0].Message, want)
		}
	}
	// Anywhere but a binder's whole type.
	refused("(λw:vec⟨n⟩(real). w) = (λw:(num → real). w)", "is no type here")
	refused("∀S:set(vec⟨n⟩(real)). S = S", "is no type here")
	refused("∀f:(vec⟨n⟩(real) → real). f(u) = x", "is no type here")
	refused("(εw:vec⟨n⟩(real). ⟪w, w⟫_n = x) = u", "ε binder")
	// A constant that declares no subject.
	refused("∀w:dot⟨n⟩(real). x = y", "is no type here")
	// The suffix and the parentheses against the declaration.
	refused("∀w:vec⟨n, m⟩(real). x = y", "takes 1 dimension(s)")
	refused("∀w:vec⟨n⟩. x = y", "1 letter(s)")
	refused("∀w:vec⟨A:real, n⟩. x = y", "not in the ⟨…⟩")
	// A dimension the run binds from the binder on.
	refused("∀w:vec⟨k⟩(real). ∀k:num. x = y", "binds")
	// No table, no predicate binder.
	bare := *scope
	bare.Syntax = nil
	res := ParsePropTextInScope("∀w:vec⟨n⟩(real). x = y", &bare)
	if len(res.Errors) == 0 || !strings.Contains(res.Errors[0].Message, "is no type here") {
		t.Fatalf("a predicate binder without a syntax table must be refused: %+v", res.Errors)
	}
}

func TestPredicateBinder_ChapterSpelling(t *testing.T) {
	scope := predicateBinderScope(t)
	plain := undimensioned(scope)
	decls := "u:(num → real), n:num, m:num, x:real, y:real ⊢ "
	const dotWW = "dot(real_add, real_mul, n, w, w)"
	// spell checks the chapter spelling of a kernel text: the fragments
	// it holds, the fragments it does not, and that it reads back as
	// the kernel text's own term.
	spell := func(kernel string, has []string, lacks ...string) {
		t.Helper()
		out, err := ChapterSpelling(decls+kernel, scope.Syntax, scope.ImplicitBindings)
		if err != nil {
			t.Fatalf("%q: %v", kernel, err)
		}
		for _, frag := range has {
			if !strings.Contains(out, frag) {
				t.Errorf("chapter spelling of %q lacks %q: %s", kernel, frag, out)
			}
		}
		for _, frag := range lacks {
			if strings.Contains(out, frag) {
				t.Errorf("chapter spelling of %q holds %q: %s", kernel, frag, out)
			}
		}
		a, b := parseImplicit(t, scope, out), parseImplicit(t, plain, decls+kernel)
		if a.AlphaKey() != b.AlphaKey() {
			t.Fatalf("chapter spelling %q is not the term of %q", out, kernel)
		}
	}
	spell("∀w:(num → real). vec(rzero, n, w) ⇒ "+dotWW+" = x",
		[]string{"∀w:vec⟨n⟩(real). ⟪w, w⟫_n = x"})
	spell("∀w z:(num → real). ∀P:(num → num → real). (vec(rzero, n, w) ∧ vec(rzero, n, z)) ∧ matrix(rzero, n, m, P) ∧ x = y ⇒ "+dotWW+" = x",
		[]string{"∀w z:vec⟨n⟩(real). ∀P:matrix⟨n, m⟩(real). x = y ⇒"})
	// Only the leading premises fold, and only in the binders' order.
	spell("∀w z:(num → real). (vec(rzero, n, w) ∧ x = y) ∧ vec(rzero, n, z) ⇒ "+dotWW+" = x",
		[]string{"∀w:vec⟨n⟩(real). ∀z:(num → real). x = y ∧ vec⟨n⟩(z) ⇒"})
	spell("∀w z:(num → real). vec(rzero, n, z) ∧ vec(rzero, n, w) ⇒ "+dotWW+" = x",
		[]string{"∀w:(num → real). ∀z:vec⟨n⟩(real). vec⟨n⟩(w) ⇒"})
	spell("∀w:(num → real). x = y ∧ vec(rzero, n, w) ⇒ "+dotWW+" = x",
		[]string{"∀w:(num → real). x = y ∧ vec⟨n⟩(w) ⇒"})
	// One premise stays above a consequent that is itself an implication,
	// whose antecedent the binder would state it beside, or a binder of
	// the run's quantifier, which would join the run.
	spell("∀w:(num → real). vec(rzero, n, w) ⇒ x = y ⇒ "+dotWW+" = x",
		[]string{"∀w:(num → real). vec⟨n⟩(w) ⇒ (x = y ⇒"})
	spell("∀w z:(num → real). vec(rzero, n, w) ∧ vec(rzero, n, z) ⇒ x = y ⇒ "+dotWW+" = x",
		[]string{"∀w:vec⟨n⟩(real). ∀z:(num → real). vec⟨n⟩(z) ⇒ (x = y ⇒"})
	spell("∀w:(num → real). vec(rzero, n, w) ⇒ (∀z:real. z = z)",
		[]string{"∀w:(num → real). vec⟨n⟩(w) ⇒ ∀z:real. z = z"})
	spell("∃w z:(num → real). vec(rzero, n, w) ∧ vec(rzero, n, z) ∧ (∃c:real. c = x)",
		[]string{"∃w:vec⟨n⟩(real). ∃z:(num → real). vec⟨n⟩(z) ∧ (∃c:real. c = x)"})
	// A dimension bound from the binder on is out of the binder's reach.
	spell("∀w:(num → real). ∀k:num. vec(rzero, k, w) ⇒ x = y",
		[]string{"vec⟨k⟩(w) ⇒ x = y"}, ":vec⟨")
	// A prefix the scope does not read back keeps the premise.
	spell("∀z:real. ∀w:(num → real). vec(z, n, w) ⇒ x = y",
		[]string{"vec⟨n⟩(z, w) ⇒ x = y"}, ":vec⟨")
	// Under ∃ and in a set-builder one conjunct stays.
	spell("∃w:(num → real). vec(rzero, n, w) ∧ "+dotWW+" = x",
		[]string{"∃w:vec⟨n⟩(real). ⟪w, w⟫_n = x"})
	spell("∃w:(num → real). vec(rzero, n, w)",
		[]string{"∃w:(num → real). vec⟨n⟩(w)"})
	spell("{w:(num → real) | vec(rzero, n, w) ∧ "+dotWW+" = x} = {w:(num → real) | vec(rzero, n, w)}",
		[]string{"{w:vec⟨n⟩(real) | ⟪w, w⟫_n = x} = {w:num → real | vec⟨n⟩(w)}"})
	spell("{"+dotWW+" | w:(num → real) | vec(rzero, n, w) ∧ x = y} = {x | x:real | x = y}",
		[]string{"{⟪w, w⟫_n | w:vec⟨n⟩(real) | x = y}"})
	// A text already written with the binder keeps it, and that is no fold.
	binder := decls + "∀w z:vec⟨n⟩(real). x = y ⇒ ⟪w, z⟫_n = x"
	out, folded, err := ChapterSpellingFolded(binder, scope.Syntax, scope.ImplicitBindings)
	if err != nil || !strings.HasSuffix(out, "∀w z:vec⟨n⟩(real). x = y ⇒ ⟪w, z⟫_n = x") || folded {
		t.Fatalf("re-spelling a predicate binder: %q, folded %v (%v)", out, folded, err)
	}
	// The scope-free formatter round-trips the binder as an AST.
	formatted, err := FormatStmtText("∀u v:vec⟨n+1⟩(real). ∃P:matrix⟨n,m⟩(real). {w:vec⟨n⟩(real) | x = y} = {w:vec⟨n⟩(real) | x = y}")
	if err != nil || !strings.Contains(formatted, "∀u v:vec⟨n + 1⟩(real). ∃P:matrix⟨n, m⟩(real). {w:vec⟨n⟩(real) | x = y} = {w:vec⟨n⟩(real) | x = y}") {
		t.Fatalf("FormatStmtText: %q (%v)", formatted, err)
	}
}
