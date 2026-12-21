package dsl

import (
	"strings"
	"testing"
)

// declareAlias declares head for text under no vocabulary, once per
// process: the table is the process's, and a test run twice in one
// binary finds its alias declared.
func declareAlias(t *testing.T, head, text string) {
	t.Helper()
	name, _, _ := strings.Cut(head, "(")
	if declared, ok := LookupTypeAlias(name); ok {
		if declared.Type != OneLine(text) {
			t.Fatalf("%s is declared for %s, not %s", head, declared.Type, text)
		}
		return
	}
	if _, err := DeclareTypeAlias(head, text, nil); err != nil {
		t.Fatalf("declare %s: %v", head, err)
	}
}

// sameStatement fails unless the two texts read to one statement.
func sameStatement(t *testing.T, scope *ParseScope, a, b string) {
	t.Helper()
	ra, rb := ParsePropTextInScope(a, scope), ParsePropTextInScope(b, scope)
	requireParses(t, ra)
	requireParses(t, rb)
	if ra.Prop.AlphaKey() != rb.Prop.AlphaKey() {
		t.Fatalf("%q and %q read to different statements:\n  %v\n  %v", a, b, ra.Prop, rb.Prop)
	}
}

func TestTypeAliasIsTheTypeItStandsFor(t *testing.T) {
	declareAlias(t, "zz_chart(A)", "prod(set(A), A → num → real)")
	declareAlias(t, "zz_polynomial", "num → real")
	declareAlias(t, "zz_sequence", "num → real")
	declareAlias(t, "zz_atlas(A)", "set(zz_chart(A))")
	declareAlias(t, "zz_map(A, B)", "prod(set(A), A → B)")

	for _, scope := range []*ParseScope{nil, vocab(map[string]int{"num": 0, "real": 0})} {
		sameStatement(t, scope, "∀c:zz_chart(A). c = c", "∀c:prod(set(A), A → num → real). c = c")
		// At another instance, and at a composite argument.
		sameStatement(t, scope, "∀c:zz_chart(num). c = c", "∀c:prod(set(num), num → num → real). c = c")
		sameStatement(t, scope, "∀c:zz_chart(prod(A, B)). c = c", "∀c:prod(set(prod(A, B)), prod(A, B) → num → real). c = c")
		// Two letters fill in the order the head writes them.
		sameStatement(t, scope, "∀f:zz_map(B, A). f = f", "∀f:prod(set(B), B → A). f = f")
		// An alias with no letters, and two aliases of one type.
		sameStatement(t, scope, "∀p:zz_polynomial. ∀u:zz_sequence. p = u", "∀p u:(num → real). p = u")
		// An alias spelled by another, and under an arrow and a set.
		sameStatement(t, scope, "∀𝒜:zz_atlas(A). ∀c:zz_chart(A). c ∈ 𝒜", "∀𝒜:set(prod(set(A), A → num → real)). ∀c:prod(set(A), A → num → real). c ∈ 𝒜")
		sameStatement(t, scope, "∀g:(zz_chart(A) → zz_polynomial). g = g", "∀g:(prod(set(A), A → num → real) → num → real). g = g")
		// In a declaration prefix, a λ and a set-builder.
		sameStatement(t, scope, "c:zz_chart(A) ⊢ c = c", "c:prod(set(A), A → num → real) ⊢ c = c")
		sameStatement(t, scope, "(λp:zz_polynomial. p) = (λp:zz_polynomial. p)", "(λp:(num → real). p) = (λp:(num → real). p)")
		sameStatement(t, scope, "{p:zz_polynomial | p = p} = {p:zz_polynomial | p = p}", "{p:(num → real) | p = p} = {p:(num → real) | p = p}")
	}

	scope := vocab(map[string]int{})
	got, err := ParseTypeTextInScope("zz_chart(A) → zz_polynomial", scope)
	if err != nil {
		t.Fatal(err)
	}
	want, err := ParseTypeTextInScope("prod(set(A), A → num → real) → num → real", scope)
	if err != nil {
		t.Fatal(err)
	}
	if !got.Equals(want) {
		t.Fatalf("zz_chart(A) → zz_polynomial lowered to %v, want %v", got, want)
	}
}

func TestTypeAliasArityIsChecked(t *testing.T) {
	declareAlias(t, "zz_arity_chart(A)", "prod(set(A), A → num → real)")
	declareAlias(t, "zz_arity_polynomial", "num → real")
	for _, scope := range []*ParseScope{nil, vocab(map[string]int{})} {
		requireCode(t, ParsePropTextInScope("∀c:zz_arity_chart. c = c", scope), CodeArityMismatch)
		requireCode(t, ParsePropTextInScope("∀c:zz_arity_chart(A, B). c = c", scope), CodeArityMismatch)
		requireCode(t, ParsePropTextInScope("∀p:zz_arity_polynomial(A). p = p", scope), CodeArityMismatch)
	}
	if arity, ok := TypeAliasArity("zz_arity_chart"); !ok || arity != 1 {
		t.Fatalf("TypeAliasArity(zz_arity_chart) = %d, %v", arity, ok)
	}
	if arity, ok := TypeAliasArity("zz_arity_polynomial"); !ok || arity != 0 {
		t.Fatalf("TypeAliasArity(zz_arity_polynomial) = %d, %v", arity, ok)
	}
	if _, ok := TypeAliasArity("zz_arity_none"); ok {
		t.Fatal("an undeclared name is an alias")
	}
	if got, want := TypeAliasMeaning("zz_arity_chart"), "zz_arity_chart(A) = prod(set(A), A → num → real)"; got != want {
		t.Fatalf("TypeAliasMeaning = %q, want %q", got, want)
	}
	if got, want := TypeAliasMeaning("set"), "set(τ) = τ → bool"; got != want {
		t.Fatalf("TypeAliasMeaning(set) = %q, want %q", got, want)
	}
}

// A pass that reads a type's shape before it is lowered reads through
// an alias: a function under an alias is applied, a set under one is
// not.
func TestTypeAliasIsReadThroughBySetSpelling(t *testing.T) {
	declareAlias(t, "zz_shape_polynomial", "num → real")
	declareAlias(t, "zz_shape_family(A)", "set(set(A))")
	declareAlias(t, "zz_shape_fibres(A, B)", "A → set(B)")
	requireParses(t, ParsePropText("∀p:zz_shape_polynomial. ∀i:num. p(i) = p(i)"))
	requireParses(t, ParsePropText("∀s:zz_shape_family(A). ∀x:set(A). x ∈ s"))
	requireCode(t, ParsePropText("∀s:zz_shape_family(A). ∀x:set(A). s(x)"), CodeSetApplied)
	requireParses(t, ParsePropText("∀t:zz_shape_fibres(A, B). ∀x:A. ∀y:B. y ∈ t(x)"))
	requireCode(t, ParsePropText("∀t:zz_shape_fibres(A, B). ∀x:A. ∀y:B. t(x)(y)"), CodeSetApplied)
	requireCode(t, ParsePropText("∀t:zz_shape_fibres(A, B). ∀x:A. ∀y:B. t(x, y)"), CodeSetApplied)
}

func TestTypeAliasDeclarationRefusals(t *testing.T) {
	declareAlias(t, "zz_taken(A)", "set(A)")
	types := func(name string) (int, bool) {
		if arity, ok := BuiltinTypeArity(name); ok {
			return arity, true
		}
		if name == "zz_minted" {
			return 1, true
		}
		return 0, false
	}
	for _, c := range []struct{ head, text, want string }{
		{"A", "num", "type letter"},
		{"var:Rep", "num", "type letter"},
		{"set(A)", "A → bool", "the text DSL's own alias"},
		{"num", "real", "the engine mints"},
		{"prod(A, B)", "prod(B, A)", "the engine mints"},
		{"zz_minted(A)", "set(A)", "a type of the corpus"},
		{"zz_taken(A)", "set(A)", "declared already"},
		{"A → B", "prod(A, B)", "a name applied to type letters"},
		{"zz_bad(num)", "set(num)", "not a type letter"},
		{"zz_bad(A, A)", "prod(A, A)", "written twice"},
		{"zz_bad(A)", "prod(A, B)", "the head does not declare"},
		{"zz_bad(A, B)", "set(A)", "does not write the letter B"},
		{"zz_bad(A)", "prod(A, zz_bad(A))", "spells zz_bad itself"},
		{"zz_bad(A)", "zz_unknown(A)", "unknown type"},
		{"zz_bad(A)", "prod(A)", "takes 2 argument"},
		{"zz_bad(A)", "set(A", "expected"},
		{"zz_bad(A)", "set(A) set(A)", "after the type"},
	} {
		_, err := DeclareTypeAlias(c.head, c.text, types)
		if err == nil {
			t.Errorf("%s for %s was declared", c.head, c.text)
			continue
		}
		if !strings.Contains(err.Error(), c.want) {
			t.Errorf("%s for %s: refused with %q, want a refusal naming %q", c.head, c.text, err, c.want)
		}
	}
	if _, declared := LookupTypeAlias("zz_bad"); declared {
		t.Fatal("a refused declaration left its name in the table")
	}
}

func TestSpellsTypeAlias(t *testing.T) {
	declareAlias(t, "zz_spell_chart(A)", "prod(set(A), A → num → real)")
	for text, want := range map[string]bool{
		"zz_spell_chart(A)":            true,
		"set(zz_spell_chart(A))":       true,
		"(B → zz_spell_chart(A))":      true,
		"prod(set(A), A → num → real)": false,
		"set(A)":                       false,
		"zz_spell_chart":               false,
		"zz_spell_other(A)":            false,
		"not a ) type":                 false,
	} {
		if got := SpellsTypeAlias(text); got != want {
			t.Errorf("SpellsTypeAlias(%q) = %v, want %v", text, got, want)
		}
	}
}

func TestTypeAliasesWrittenOut(t *testing.T) {
	declareAlias(t, "zz_out_chart(A)", "prod(set(A), A → num → real)")
	declareAlias(t, "zz_out_atlas(A)", "set(zz_out_chart(A))")
	declareAlias(t, "zz_out_polynomial", "num → real")
	for text, want := range map[string]string{
		"zz_out_chart(A)":                       "prod(set(A), A → num → real)",
		"zz_out_chart(prod(A, B))":              "prod(set(prod(A, B)), prod(A, B) → num → real)",
		"zz_out_chart(num → real)":              "prod(set(num → real), (num → real) → num → real)",
		"zz_out_atlas(B)":                       "set(prod(set(B), B → num → real))",
		"set(zz_out_chart(A))":                  "set(prod(set(A), A → num → real))",
		"zz_out_polynomial":                     "(num → real)",
		"(zz_out_chart(A) → zz_out_polynomial)": "(prod(set(A), A → num → real) → num → real)",
		"set(A)":       "set(A)",
		"not a ) type": "not a ) type",
	} {
		if got := TypeAliasesWrittenOut(text); got != want {
			t.Errorf("TypeAliasesWrittenOut(%q) = %q, want %q", text, got, want)
		}
	}
}

func TestBindersAsAuthored(t *testing.T) {
	declareAlias(t, "zz_auth_chart(A)", "prod(set(A), A → num → real)")
	declareAlias(t, "zz_auth_polynomial", "num → real")
	declareAlias(t, "zz_auth_sequence", "num → real")
	readsAs := func(stated string) func(string) bool {
		key := ParsePropText(stated).Prop.AlphaKey()
		return func(text string) bool {
			res := ParsePropText(text)
			return len(res.Errors) == 0 && res.Prop.AlphaKey() == key
		}
	}
	for _, c := range []struct{ name, printed, authored, want string }{
		{
			"an alias the author wrote",
			"∀c:prod(set(A), A → num → real). c = c",
			"∀c:zz_auth_chart(A). c = c",
			"∀c:zz_auth_chart(A). c = c",
		},
		{
			"an alias inside a set the fold rule gave",
			"∀𝒜:set(prod(set(A), A → num → real)). ∀c:prod(set(A), A → num → real). c ∈ 𝒜",
			"∀𝒜:set(zz_auth_chart(A)). ∀c:zz_auth_chart(A). c ∈ 𝒜",
			"∀𝒜:set(zz_auth_chart(A)). ∀c:zz_auth_chart(A). c ∈ 𝒜",
		},
		{
			"two aliases of one type, each on its own binder",
			"∀p:(num → real). ∀u:(num → real). p = u",
			"∀p:zz_auth_polynomial. ∀u:zz_auth_sequence. p = u",
			"∀p:zz_auth_polynomial. ∀u:zz_auth_sequence. p = u",
		},
		{
			"a binder the author left as the type itself",
			"∀p:(num → real). ∀f:(num → real). p = f",
			"∀p:zz_auth_polynomial. ∀f:(num → real). p = f",
			"∀p:zz_auth_polynomial. ∀f:(num → real). p = f",
		},
		{
			"a name the print binds more often than the author takes no alias",
			"(∀p:(num → real). p = p) ∧ (∀p:(num → real). p = p)",
			"«same» ∧ (∀p:zz_auth_polynomial. p = p)",
			"(∀p:(num → real). p = p) ∧ (∀p:(num → real). p = p)",
		},
		{
			"where the alias is not taken, the sets of the type it stands for are",
			"(∀c:prod(A → bool, A → num → real). c = c) ∧ (∀c:prod(A → bool, A → num → real). c = c)",
			"«same» ∧ (∀c:zz_auth_chart(A). c = c)",
			"(∀c:prod(set(A), A → num → real). c = c) ∧ (∀c:prod(A → bool, A → num → real). c = c)",
		},
		{
			"a name bound as often takes each occurrence's spelling",
			"(∀p:(num → real). p = p) ∧ (∀p:(num → real). p = p)",
			"(∀p:zz_auth_sequence. p = p) ∧ (∀p:zz_auth_polynomial. p = p)",
			"(∀p:zz_auth_sequence. p = p) ∧ (∀p:zz_auth_polynomial. p = p)",
		},
		{
			"a set is taken by occurrence alone, as before",
			"(∀s:(A → bool). s = s) ∧ (∀s:(A → bool). s = s)",
			"«same» ∧ (∀s:set(A). s = s)",
			"(∀s:set(A). s = s) ∧ (∀s:(A → bool). s = s)",
		},
	} {
		if got := BindersAsAuthored(c.printed, AuthoredBinders(c.authored, nil), readsAs(c.printed)); got != c.want {
			t.Errorf("%s:\n  printed   %s\n  authored  %s\n  got       %s\n  want      %s", c.name, c.printed, c.authored, got, c.want)
		}
	}

	// A respelling the door does not read back leaves the print as it is.
	printed := "∀c:prod(set(A), A → num → real). c = c"
	if got := BindersAsAuthored(printed, AuthoredBinders("∀c:zz_auth_chart(A). c = c", nil), func(string) bool { return false }); got != printed {
		t.Errorf("an unread respelling was served: %s", got)
	}
	// The sets alone are served where the door reads them and not the aliases.
	printed = "∀s:(A → bool). ∀p:(num → real). s = s ∧ p = p"
	authored := "∀s:set(A). ∀p:zz_auth_polynomial. s = s ∧ p = p"
	noAlias := func(text string) bool { return !strings.Contains(text, "zz_auth_") }
	if got, want := BindersAsAuthored(printed, AuthoredBinders(authored, nil), noAlias), "∀s:set(A). ∀p:(num → real). s = s ∧ p = p"; got != want {
		t.Errorf("sets alone: got %s, want %s", got, want)
	}
}

// The author's binders are read through the abbreviations the text
// spells: a binder an entry's term writes is the author's as the
// statement's own are.
func TestAuthoredBinders(t *testing.T) {
	declareAlias(t, "zz_bind_chart(A)", "prod(set(A), A → num → real)")
	table, err := ParseAbbreviations(Abbrev{
		{Name: "zero", Text: "λc:zz_bind_chart(A). λi:num. &0"},
		{Name: "along", Text: "λs:set(A). λf:(A → real). ∀x:A. x ∈ s ⇒ f(x) = &0"},
	})
	if err != nil {
		t.Fatal(err)
	}
	spelled := func(binders []AuthoredBinder) string {
		var out []string
		for _, b := range binders {
			out = append(out, b.Name+":"+b.Type)
		}
		return strings.Join(out, "; ")
	}
	for _, c := range []struct{ name, text, want string }{
		{
			"a statement's own binders, in order",
			"∀c:zz_bind_chart(A). ∀f g:(A → real). ∃s:set(A). c = c",
			"c:zz_bind_chart(A); f:A → real; g:A → real; s:set(A)",
		},
		{
			"an abbreviation's binders stand where it is written",
			"∀v:(zz_bind_chart(A) → num → real). v = «zero» ⇒ (∀c:zz_bind_chart(A). v(c) = «zero»(c))",
			"v:zz_bind_chart(A) → num → real; c:zz_bind_chart(A); i:num; c:zz_bind_chart(A); c:zz_bind_chart(A); i:num",
		},
		{
			"an applied abbreviation keeps the binders it is applied through",
			"∀t:set(A). ∀g:(A → real). «along»(t, g)",
			"t:set(A); g:A → real; s:set(A); f:A → real; x:A",
		},
		{
			"a subscripted name is the name the parse reads",
			"∀c₁ c₂:zz_bind_chart(A). c₁ = c₂",
			"c_1:zz_bind_chart(A); c_2:zz_bind_chart(A)",
		},
		{"a text that does not read binds none", "∀c:. c", ""},
	} {
		if got := spelled(AuthoredBinders(c.text, table)); got != c.want {
			t.Errorf("%s:\n  text  %s\n  got   %s\n  want  %s", c.name, c.text, got, c.want)
		}
	}
	// Without the table the abbreviation is left as a name, and the
	// text binds its own.
	if got, want := spelled(AuthoredBinders("∀v:(zz_bind_chart(A) → num → real). v = «zero»", nil)), "v:zz_bind_chart(A) → num → real"; got != want {
		t.Errorf("no table: got %s, want %s", got, want)
	}
}

// The pairing is by name and type, and the splice is made in the text
// as written: a subscripted name does not stop it, a binder an
// abbreviation's term wrote takes its alias, and a binder of another
// type under the same name takes nothing.
func TestBindersAsAuthoredByNameAndType(t *testing.T) {
	declareAlias(t, "zz_pair_chart(A)", "prod(set(A), A → num → real)")
	declareAlias(t, "zz_pair_polynomial", "num → real")
	readsAs := func(stated string) func(string) bool {
		key := ParsePropText(stated).Prop.AlphaKey()
		return func(text string) bool {
			res := ParsePropText(text)
			return len(res.Errors) == 0 && res.Prop.AlphaKey() == key
		}
	}
	chart := "prod(A → bool, A → num → real)"
	for _, c := range []struct {
		name, printed string
		authored      []AuthoredBinder
		want          string
	}{
		{
			"a subscripted name",
			"∀c₁ c₂:" + chart + ". ∀s₀:(A → bool). c₁ = c₂ ∧ s₀ = s₀",
			AuthoredBinders("∀c₁ c₂:zz_pair_chart(A). ∀s₀:set(A). c₁ = c₂ ∧ s₀ = s₀", nil),
			"∀c₁ c₂:zz_pair_chart(A). ∀s₀:set(A). c₁ = c₂ ∧ s₀ = s₀",
		},
		{
			"a binder the author wrote in an abbreviation, shown twice",
			"∀v:(" + chart + " → num → real). v = (λc:" + chart + ". λi:num. &0) ∨ v = (λc:" + chart + ". λi:num. &1)",
			[]AuthoredBinder{{"v", "zz_pair_chart(A) → num → real"}, {"c", "zz_pair_chart(A)"}, {"i", "num"}, {"c", "zz_pair_chart(A)"}, {"i", "num"}},
			"∀v:(zz_pair_chart(A) → num → real). v = (λc:zz_pair_chart(A). λi:num. &0) ∨ v = (λc:zz_pair_chart(A). λi:num. &1)",
		},
		{
			"one name at two types: each binder is paired at its own",
			"(∀p:(num → real). p = p) ∧ (∀p:" + chart + ". p = p)",
			[]AuthoredBinder{{"p", "zz_pair_chart(A)"}, {"p", "zz_pair_polynomial"}},
			"(∀p:zz_pair_polynomial. p = p) ∧ (∀p:zz_pair_chart(A). p = p)",
		},
		{
			"a datatype's principle: the arguments, and the function in a constructor's place",
			"∀mk':(num → (" + chart + " → bool) → Z). ∃fn:(B → Z). ∀a0:num. ∀a1:(" + chart + " → bool). fn = fn ∧ mk'(a0, a1) = mk'(a0, a1)",
			[]AuthoredBinder{{"a0", "num"}, {"a1", "set(zz_pair_chart(A))"}, {"mk'", "num → set(zz_pair_chart(A)) → Z"}},
			"∀mk':(num → set(zz_pair_chart(A)) → Z). ∃fn:(B → Z). ∀a0:num. ∀a1:set(zz_pair_chart(A)). fn = fn ∧ mk'(a0, a1) = mk'(a0, a1)",
		},
		{
			"a set-builder's variable is written bare, a quantifier's function type in parentheses",
			"{f:(" + chart + " → bool) → num | f = f} = {f:(" + chart + " → bool) → num | f = f} ∧ (∀g:((" + chart + " → bool) → num). g = g)",
			[]AuthoredBinder{{"f", "set(zz_pair_chart(A)) → num"}, {"f", "set(zz_pair_chart(A)) → num"}, {"g", "set(zz_pair_chart(A)) → num"}},
			"{f:set(zz_pair_chart(A)) → num | f = f} = {f:set(zz_pair_chart(A)) → num | f = f} ∧ (∀g:(set(zz_pair_chart(A)) → num). g = g)",
		},
	} {
		if got := BindersAsAuthored(c.printed, c.authored, readsAs(c.printed)); got != c.want {
			t.Errorf("%s:\n  printed   %s\n  got       %s\n  want      %s", c.name, c.printed, got, c.want)
		}
	}
}

func TestFunctionTypeText(t *testing.T) {
	for _, c := range []struct {
		domains  []string
		codomain string
		want     string
	}{
		{nil, "Z", "Z"},
		{[]string{"num", "set(set(A))"}, "Z", "num → set(set(A)) → Z"},
		{[]string{"A → num → real", "(num → A)", "Z"}, "Z", "(A → num → real) → (num → A) → Z → Z"},
	} {
		got, err := FunctionTypeText(c.domains, c.codomain)
		if err != nil || got != c.want {
			t.Errorf("FunctionTypeText(%q, %q) = %q, %v; want %q", c.domains, c.codomain, got, err, c.want)
		}
	}
	if _, err := FunctionTypeText([]string{"not a ) type"}, "Z"); err == nil {
		t.Error("a domain that is no type was accepted")
	}
}

func TestTypeAliasesIn(t *testing.T) {
	declareAlias(t, "zz_in_chart(A)", "prod(set(A), A → num → real)")
	declareAlias(t, "zz_in_atlas(A)", "set(zz_in_chart(A))")
	declareAlias(t, "zz_in_polynomial", "num → real")
	heads := func(text string) string {
		var out []string
		for _, a := range TypeAliasesIn(text) {
			out = append(out, a.Head())
		}
		return strings.Join(out, " ")
	}
	for text, want := range map[string]string{
		"∀c:zz_in_chart(B). c = c":                                "zz_in_chart(A)",
		"∀p:zz_in_polynomial. ∀c d:zz_in_chart(A). c = d ∧ p = p": "zz_in_polynomial zz_in_chart(A)",
		"∀𝒜:zz_in_atlas(A). 𝒜 = 𝒜":                                "zz_in_atlas(A) zz_in_chart(A)",
		"∀c:zz_in_chart(A). ∀𝒜:zz_in_atlas(A). c ∈ 𝒜":             "zz_in_chart(A) zz_in_atlas(A)",
		"∀c:prod(set(A), A → num → real). c = c":                  "",
		"∀c:zz_in_chart. c = c":                                   "",
		"«named» ∧ ∀c:zz_in_chart(A). c = c":                      "zz_in_chart(A)",
		"∀c₀:zz_in_chart(A). ∀p_1:zz_in_polynomial. c₀ = c₀":      "zz_in_chart(A) zz_in_polynomial",
		"∀x:num. x = x":     "",
		"not ) a statement": "",
	} {
		if got := heads(text); got != want {
			t.Errorf("TypeAliasesIn(%q) = %q, want %q", text, got, want)
		}
	}
}
