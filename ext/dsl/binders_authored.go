// binders_authored.go — a printed statement's binder types respelled
// as its author wrote them.
//
// The printer writes a binder's type as the kernel holds it: a set as
// an arrow into bool, a chapter's alias as the type it stands for. The
// fold rule gives a set back where the binder's uses show one
// (RespellSets); nothing in a term says which alias a type was written
// under, so that spelling is taken from the one place that holds it,
// the texts the statement's author wrote: the statement, the terms of
// the abbreviations it spells, the equations of a definition, the
// argument types of a datatype's constructors.

package dsl

import (
	"fmt"
	"sort"
	"strings"

	"github.com/euc-ai/xugo/utils"
)

// AuthoredBinder is one binder as an author typed it: the name it
// binds and the type written for it, on one line and without the
// parentheses a binder sets a function type in.
type AuthoredBinder struct {
	Name string
	Type string
}

// AuthoredBinders is every typed binder of text — a statement, or a
// term — in the order the text binds them, each with the type its
// author wrote. Under table the abbreviations text spells are read
// through: the binders of an entry's term stand where the text writes
// `«Name»`, at the letters that use reads the entry at, so the list
// holds every binder the statement's print can show. A text that does
// not read binds none; one whose abbreviations do not expand binds its
// own.
func AuthoredBinders(text string, table *AbbreviationTable) []AuthoredBinder {
	ast, err := parseStmtAST(text)
	if err != nil {
		return nil
	}
	if table != nil && strings.ContainsRune(text, abbrevOpen) {
		leading := map[string]bool{}
		for body := ast.body; ; {
			q, isQ := body.(*astQuantNode)
			if !isQ || q.quantifier != utils.ForAllStr {
				break
			}
			for _, name := range q.boundNames() {
				leading[name] = true
			}
			body = q.body
		}
		if diag := expandProp(ast, &ParseScope{Abbreviations: table, AbbreviationBinders: leading}); diag != nil {
			if ast, err = parseStmtAST(text); err != nil {
				return nil
			}
		}
	}
	w := &surfaceWalker{scope: map[string][]*binderRec{}}
	w.walk(ast)
	var out []AuthoredBinder
	for _, r := range w.recs {
		if r.ty == nil || writesDimensions(r.ty) {
			continue
		}
		out = append(out, AuthoredBinder{Name: r.name, Type: typeText(r.ty)})
	}
	return out
}

// FunctionTypeText is the type of a function that takes arguments of
// the types domains spell, in order, into the type codomain spells:
// each text as its author wrote it, a function type among the domains
// in parentheses. With no domain it is codomain. The error is a text
// that does not read as a type.
func FunctionTypeText(domains []string, codomain string) (string, error) {
	out, _, err := parseTypeAST(codomain)
	if err != nil {
		return "", fmt.Errorf("type %q: %v", codomain, err)
	}
	for i := len(domains) - 1; i >= 0; i-- {
		domain, _, err := parseTypeAST(domains[i])
		if err != nil {
			return "", fmt.Errorf("type %q: %v", domains[i], err)
		}
		out = &astTypeFun{domain: domain, codomain: out}
	}
	return typeText(out), nil
}

// BindersAsAuthored respells text's binder types as authored spells
// them, where authored writes a set or a chapter's alias
// (typealias.go). A binder of text is paired with the authored binders
// of its name and its type — the type both spellings stand for — by
// occurrence among them.
//
// An alias is taken where the pairing cannot give a binder another
// binder's spelling: where the author wrote that name at that type one
// way throughout and at least as often as text binds it, or two ways
// and exactly as often. A print that binds the name more often shows
// a binder no authored text typed, and an alias names one use of a
// type among several; such a binder takes the sets of the type the
// alias stands for (TypeAliasesWrittenOut), a set being a set under
// either spelling.
//
// The result is kept only where reads accepts it, the respelling of
// the sets alone where it accepts that and not the whole. A text that
// does not parse stands as it is.
func BindersAsAuthored(text string, authored []AuthoredBinder, reads func(string) bool) string {
	if len(authored) == 0 {
		return text
	}
	got := AnalyzeSetSpelling(text)
	if len(got.Errors) > 0 {
		return text
	}
	type slot struct{ name, key string }
	written := map[slot][]astType{}
	for _, a := range authored {
		ty, _, err := parseTypeAST(a.Type)
		if err != nil || writesDimensions(ty) {
			continue
		}
		at := slot{a.Name, typeKey(ty)}
		written[at] = append(written[at], ty)
	}
	printed := map[slot]int{}
	slots := make([]slot, len(got.Binders))
	for i, b := range got.Binders {
		if b.ty == nil || writesDimensions(b.ty) {
			continue
		}
		slots[i] = slot{b.Name, typeKey(b.ty)}
		printed[slots[i]]++
	}

	type splice struct {
		start, end int
		text       string
		alias      bool
	}
	var splices []splice
	aliases := false
	rawOffset := func(n int) int { return n }
	if !got.Verbatim {
		rawOffset = normalizedOffsetMap(text)
	}
	seen := map[slot]int{}
	spliced := map[int]bool{}
	for i, b := range got.Binders {
		at := slots[i]
		if at.name == "" {
			continue
		}
		k := seen[at]
		seen[at]++
		source := written[at]
		if len(source) == 0 || spliced[b.TypeStart] {
			continue
		}
		var spelled astType
		switch {
		case oneSpelling(source) && printed[at] <= len(source):
			spelled = source[0]
		case k >= len(source):
			continue
		case len(source) == printed[at]:
			spelled = source[k]
		default:
			spelled = writtenOut(source[k])
		}
		spelling := typeText(spelled)
		if spelling == typeText(b.ty) {
			continue
		}
		alias := SpellsTypeAlias(spelling)
		if !alias && !strings.Contains(spelling, typeAliasSet+"(") {
			continue
		}
		spliced[b.TypeStart] = true
		splices = append(splices, splice{rawOffset(b.TypeStart), rawOffset(b.TypeEnd), inBinderPosition(spelled, b), alias})
		aliases = aliases || alias
	}
	if len(splices) == 0 {
		return text
	}
	sort.Slice(splices, func(i, j int) bool { return splices[i].start > splices[j].start })
	respell := func(withAliases bool) string {
		out := text
		for _, s := range splices {
			if s.alias && !withAliases {
				continue
			}
			out = out[:s.start] + s.text + out[s.end:]
		}
		return out
	}
	if out := respell(true); reads(out) {
		return out
	}
	if aliases {
		if out := respell(false); out != text && reads(out) {
			return out
		}
	}
	return text
}

// oneSpelling reports whether every type of spellings is written the
// same way.
func oneSpelling(spellings []astType) bool {
	first := typeText(spellings[0])
	for _, s := range spellings[1:] {
		if typeText(s) != first {
			return false
		}
	}
	return true
}

// inBinderPosition is the text of ty where the print wrote b's type:
// a function type in parentheses where the print set its own in them,
// or wrote a type that needs none, and bare where the print wrote a
// function type bare — a set-builder's variable.
func inBinderPosition(ty astType, b SetBinder) string {
	text := typeText(ty)
	if _, isFun := ty.(*astTypeFun); !isFun {
		return text
	}
	_, printedFun := b.ty.(*astTypeFun)
	if printedFun && stripOuterParens(b.TypeText) == b.TypeText {
		return text
	}
	return "(" + text + ")"
}

// typeKey names the type t stands for, whatever spelling wrote it:
// its text with every alias read through and every `set(τ)` an arrow
// into bool.
func typeKey(t astType) string {
	return typeText(unfoldSet(writtenOut(t)))
}

// writesDimensions reports whether t, or a type under it, writes
// dimensions in a `⟨…⟩`: a predicate standing as a binder's type
// (predicate_binder.go), which is no type and has no other spelling.
func writesDimensions(t astType) bool {
	switch t := t.(type) {
	case *astTypeNamed:
		if len(t.dims) > 0 {
			return true
		}
		for _, a := range t.args {
			if writesDimensions(a) {
				return true
			}
		}
	case *astTypeFun:
		return writesDimensions(t.domain) || writesDimensions(t.codomain)
	}
	return false
}
