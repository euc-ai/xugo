// typealias.go — the corpus's type aliases: a name a chapter gives a
// type its statements write often, spelled in a type position as a
// minted type is.
//
// A chart of a manifold is a pair of its domain and its coordinate map,
// `prod(set(A), A → num → real)`; the chapter declares `chart(A)` for
// it once (registry.Family.WithTypeAlias) and every text after writes
// `∀c:chart(A).`. The alias is a spelling and nothing else, as `set(τ)`
// is for `τ → bool` (typenames.go): resolveType lowers it, so keys,
// matching and the printers never see a type named chart, and a
// statement respelled with it is the statement it was.
//
// The table is the process's. An alias a chapter declared is read at
// every door of the process, under a scope or under none, so no door
// builds the composite type its name would otherwise parse to. The
// type AST keeps the author's node: a diagnostic quotes the spelling
// the author wrote, and a pass that reads a type's shape before it is
// lowered asks unaliased for the type behind the name.
//
// An alias names a use of a type, and two aliases may stand for one
// type: a polynomial and a sequence are both `num → real`. A term
// holds types, not uses, so no printer writes an alias from the shape
// of a type; a text carries one where its author wrote it
// (BindersAsAuthored).

package dsl

import (
	"fmt"
	"maps"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
)

// TypeAlias is one declared alias: Name applied to Params stands for
// Type.
type TypeAlias struct {
	// Name is the head a type position spells: chart.
	Name string
	// Params are the type letters the alias is declared over, in the
	// order its arguments are written: [A] for chart(A).
	Params []string
	// Type is the type the alias stands for, over Params, on one line.
	Type string

	body astType
}

// Head is the alias applied to its own letters, as its declaration
// writes it: `chart(A)`, or the bare name of an alias with none.
func (a *TypeAlias) Head() string {
	if len(a.Params) == 0 {
		return a.Name
	}
	return a.Name + "(" + strings.Join(a.Params, ", ") + ")"
}

// at is the type the alias stands for at args, one per parameter.
func (a *TypeAlias) at(args []astType) astType {
	if len(a.Params) == 0 {
		return a.body
	}
	letters := make(map[string]astType, len(args))
	for i, p := range a.Params {
		letters[p] = args[i]
	}
	return substituteLetters(a.body, letters)
}

// typeAliases is the process's table. A reader loads the map and never
// locks; a declaration replaces the map under mu.
var typeAliases struct {
	mu    sync.Mutex
	table atomic.Pointer[map[string]*TypeAlias]
}

func lookupTypeAlias(name string) *TypeAlias {
	table := typeAliases.table.Load()
	if table == nil {
		return nil
	}
	return (*table)[name]
}

// LookupTypeAlias is the declared alias named name, false for a name
// no chapter declared. The DSL's own `set` is not in the table.
func LookupTypeAlias(name string) (TypeAlias, bool) {
	a := lookupTypeAlias(name)
	if a == nil {
		return TypeAlias{}, false
	}
	return *a, true
}

// TypeAliases is every declared alias, by name.
func TypeAliases() []TypeAlias {
	table := typeAliases.table.Load()
	if table == nil {
		return nil
	}
	out := make([]TypeAlias, 0, len(*table))
	for _, name := range slices.Sorted(maps.Keys(*table)) {
		out = append(out, *(*table)[name])
	}
	return out
}

// DeclareTypeAlias declares head as a spelling of the type text: head
// is the alias applied to distinct type letters (`chart(A)`, or a bare
// name), text a type over exactly those letters. types is the corpus's
// type vocabulary (ParseScope.TypeResolver), nil for a caller that has
// none: under it the name must be free and every name text spells
// known. An alias declared before may be spelled in text.
//
// A name is declared once. The engine's own types, `set`, a type
// letter and a type the corpus minted are not names an alias may take,
// and the mint doors refuse an alias's name in turn (TypeAliasArity).
func DeclareTypeAlias(head, text string, types func(name string) (arity int, ok bool)) (TypeAlias, error) {
	headType, _, err := parseTypeAST(head)
	if err != nil {
		return TypeAlias{}, fmt.Errorf("type alias %q: %v", head, err)
	}
	named, ok := headType.(*astTypeNamed)
	if !ok {
		return TypeAlias{}, fmt.Errorf("type alias %q: the head is a name applied to type letters, as in chart(A)", head)
	}
	name := named.name
	switch {
	case isTypeVarName(name):
		return TypeAlias{}, fmt.Errorf("type alias %q: %s is a type letter, not a name an alias may take", head, name)
	case name[0] >= '0' && name[0] <= '9':
		return TypeAlias{}, fmt.Errorf("type alias %q: a name starts with a letter", head)
	case name == typeAliasSet:
		return TypeAlias{}, fmt.Errorf("type alias %q: set is the text DSL's own alias", head)
	}
	if _, builtin := BuiltinTypeArity(name); builtin {
		return TypeAlias{}, fmt.Errorf("type alias %q: %s is a type the engine mints", head, name)
	}
	if types != nil {
		if _, minted := types(name); minted {
			return TypeAlias{}, fmt.Errorf("type alias %q: %s is a type of the corpus", head, name)
		}
	}
	params := make([]string, len(named.args))
	for i, arg := range named.args {
		letter, isLetter := typeLetter(arg)
		if !isLetter || len(letter) != 1 {
			return TypeAlias{}, fmt.Errorf("type alias %q: argument %d is %s, not a type letter", head, i+1, typeText(arg))
		}
		if slices.Contains(params[:i], letter) {
			return TypeAlias{}, fmt.Errorf("type alias %q: the letter %s is written twice", head, letter)
		}
		params[i] = letter
	}

	body, names, err := parseTypeAST(text)
	if err != nil {
		return TypeAlias{}, fmt.Errorf("type alias %s: %v", head, err)
	}
	for _, n := range names {
		if n.name == name {
			return TypeAlias{}, fmt.Errorf("type alias %s: its type spells %s itself", head, name)
		}
	}
	if errs := checkTypeNames(names, types); len(errs) > 0 {
		return TypeAlias{}, fmt.Errorf("type alias %s: %s", head, errs[0].Message)
	}
	var written []string
	walkTypeLetters(body, func(letter string) {
		if !slices.Contains(written, letter) {
			written = append(written, letter)
		}
	})
	for _, letter := range written {
		if !slices.Contains(params, letter) {
			return TypeAlias{}, fmt.Errorf("type alias %s: its type writes the letter %s, which the head does not declare", head, letter)
		}
	}
	for _, letter := range params {
		if !slices.Contains(written, letter) {
			return TypeAlias{}, fmt.Errorf("type alias %s: its type does not write the letter %s", head, letter)
		}
	}

	alias := &TypeAlias{Name: name, Params: params, Type: OneLine(text), body: body}
	typeAliases.mu.Lock()
	defer typeAliases.mu.Unlock()
	next := map[string]*TypeAlias{}
	if table := typeAliases.table.Load(); table != nil {
		if declared := (*table)[name]; declared != nil {
			return TypeAlias{}, fmt.Errorf("type alias %s: %s is declared already, for %s", head, declared.Head(), declared.Type)
		}
		next = maps.Clone(*table)
	}
	next[name] = alias
	typeAliases.table.Store(&next)
	return *alias, nil
}

// parseTypeAST reads text as one type, with every named node the parse
// built.
func parseTypeAST(text string) (astType, []*astTypeNamed, error) {
	normalized, _ := NormalizeTextSymbols(text)
	tokens, lexErr := lex(normalized)
	if lexErr != nil {
		return nil, nil, fmt.Errorf("%s", lexErr.Message)
	}
	par := &parser{tokens: tokens}
	t, perr := par.parseType()
	if perr != nil {
		return nil, nil, fmt.Errorf("%s", perr.Message)
	}
	if par.pos < len(par.tokens) && par.tokens[par.pos].kind != tokEOF {
		return nil, nil, fmt.Errorf("unexpected %q after the type", par.tokens[par.pos].text)
	}
	return t, par.typeNames, nil
}

// unaliased is the type behind t's head: t itself unless its head is a
// declared alias at its arity, and then what the alias stands for at
// t's arguments, read through again while that is an alias. The
// arguments keep their own spelling.
func unaliased(t astType) astType {
	for {
		named, ok := t.(*astTypeNamed)
		if !ok {
			return t
		}
		alias := lookupTypeAlias(named.name)
		if alias == nil || len(named.args) != len(alias.Params) {
			return t
		}
		t = alias.at(named.args)
	}
}

// TypeAliasesWrittenOut is the type text with every declared alias it
// spells, at any depth, replaced by the type the alias stands for
// there: `set(chart(A))` is `set(prod(set(A), A → num → real))`. A
// function type comes in the parentheses a binder writes it in. A text
// that does not read as a type stands as it is.
func TypeAliasesWrittenOut(text string) string {
	t, _, err := parseTypeAST(text)
	if err != nil {
		return text
	}
	out := writtenOut(t)
	if _, isFun := out.(*astTypeFun); isFun {
		return "(" + typeText(out) + ")"
	}
	return typeText(out)
}

// writtenOut is t with the aliases in it read through, its head's and
// those of every type under it.
func writtenOut(t astType) astType {
	switch x := unaliased(t).(type) {
	case *astTypeNamed:
		if len(x.args) == 0 {
			return x
		}
		args := make([]astType, len(x.args))
		for i, a := range x.args {
			args[i] = writtenOut(a)
		}
		return &astTypeNamed{name: x.name, args: args}
	case *astTypeFun:
		return &astTypeFun{domain: writtenOut(x.domain), codomain: writtenOut(x.codomain)}
	default:
		return x
	}
}

// SpellsTypeAlias reports whether the type text spells a declared
// alias anywhere in it. A text that does not read as a type spells
// none.
func SpellsTypeAlias(text string) bool {
	if typeAliases.table.Load() == nil {
		return false
	}
	_, names, err := parseTypeAST(text)
	if err != nil {
		return false
	}
	for _, n := range names {
		if alias := lookupTypeAlias(n.name); alias != nil && len(n.args) == len(alias.Params) {
			return true
		}
	}
	return false
}

// TypeAliasesIn is the declared aliases the text spells — a statement,
// or the term an abbreviation stands for — in the order it first spells
// each, and after each the aliases its own type spells that are not
// listed yet: what a reader of the text is told with it. A text that
// does not read as a statement or a term spells none.
func TypeAliasesIn(text string) []TypeAlias {
	table := typeAliases.table.Load()
	if table == nil {
		return nil
	}
	// A text that spells an alias holds its name, and most texts hold
	// none: those are neither normalized nor parsed. The text is looked
	// through as its author wrote it, where a subscript is `₀` or `_0`,
	// so a name is looked for by what stands before its first `_`.
	named := false
	for name := range *table {
		stem, _, _ := strings.Cut(name, "_")
		if strings.Contains(text, stem) {
			named = true
			break
		}
	}
	if !named {
		return nil
	}
	normalized, _ := NormalizeTextSymbols(text)
	tokens, lexErr := lex(normalized)
	if lexErr != nil {
		return nil
	}
	par := &parser{tokens: tokens}
	if _, err := par.parseProp(); err != nil {
		return nil
	}
	var out []TypeAlias
	listed := map[string]bool{}
	var list func(names []*astTypeNamed)
	list = func(names []*astTypeNamed) {
		for _, n := range names {
			alias := lookupTypeAlias(n.name)
			if alias == nil || len(n.args) != len(alias.Params) || listed[alias.Name] {
				continue
			}
			listed[alias.Name] = true
			out = append(out, *alias)
			if _, spelled, err := parseTypeAST(alias.Type); err == nil {
				list(spelled)
			}
		}
	}
	list(par.typeNames)
	return out
}
