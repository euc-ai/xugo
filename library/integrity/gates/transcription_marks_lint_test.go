// transcription_marks_lint_test.go — A PROOF LANDS CURATED, its Go
// names and its section boundary included. TestLintNoRawTranscription
// refuses the verbs that address a hypothesis by restating it; this lint
// refuses the marks a session's transcription leaves in a proof's Go
// once those verbs are gone. A proof file is refused for each of:
//
//   - a numbered handle: a name made of a word for the value's place in
//     the proof's bookkeeping (transcriptionRoleStems: fact, claim,
//     premise, step, branch, …) and a counter, `fact12`, `claim8`; an
//     `*Argument` receiver named by a word of two or more letters and a
//     counter, `reasoning4`, `step15`; a `Fact` or `*Argument` parameter
//     with a numeric suffix after an underscore, `h_4`, the emitter's
//     suffix for a name already taken. A counter numbers a value by the
//     order the session made it in, and says nothing of what it states;
//     a curated handle is named for what it states (prover file, Phase 2,
//     step 5), a receiver is a letter or a word for its block. A digit
//     that is mathematics stays: `h2` for a second hypothesis, `x1` and
//     `x2` for two points, `parts0` for the parts of A₀, `d2` for a
//     second receiver `d`.
//   - a call to `ConstAt`: the emitter's binding of a constant the family
//     vocabulary serves to a Go value its rendered expressions reference.
//     A curated body spells the term as text (`a.TermAs[φ]("…")`), which
//     the vocabulary reads.
//   - the emitter's type tag: an identifier or a string spelling ᐸ or ᐳ
//     (U+1438, U+1433), which the emitter appends to a variable's Go name
//     where two variables share a name at different types
//     (emit.typeSuffixForIdent). No mathematics is written with them.
//   - a section's hypotheses split back out of one Fact under their own
//     texts: `X.Conjuncts(h, "H₁", …, "Hₙ")` where h is a `Fact`
//     parameter of the closure a Theorem, Lemma or Sections statement
//     binds, and every label is, word for word, one of that statement's
//     Hypotheses. The section boundary binds those hypotheses one Fact
//     each (constitution §"The section boundary is a binding form"), so
//     the split restates what the parameter list names; the emitter
//     labels a split's parts with their texts. A split with a sentence
//     among its labels, or of a fact the body proved or assumed, is not
//     read.
//   - an opening strip: `a.Do(StripQuant(), …)` or `a.Do(StripImp(), …)`
//     — the strip bare, package-qualified or a Script's — as the first
//     statement of a Theorem, Lemma or Law closure (bare, or an
//     `Opening(…)`'s) whose `*Argument` parameter is a, the
//     declarations before it that call no method of a but Ctx
//     (`ctx := a.Ctx()`, `x_0 := ctx.Var(…)`, `v := ops(ctx)`) not
//     counting. The strip opens the statement the closure was handed,
//     which its parameters bind at the section boundary, a Term for each
//     binder and a Fact for each hypothesis (constitution §"The section
//     boundary is a binding form").
//
// The lint does not read ctx.Var, a strip anywhere but a section
// closure's opening, a subscripted name in a text, or a label that
// repeats its claim: each stands in proofs no session transcribed — a
// strip inside a Have's steps or later in a body, a short claim
// labelled by its own text, the subscripts of A₀ and x₁, the real
// tower's terms built in Go over ctx.Var handles — and no syntactic rule
// tells those from the transcription's. There is no allowlist.

package gates

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"regexp"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/library/xugofmt"
)

// transcriptionRoleStems are the words a numbered handle is made of:
// each names a value's place in a proof's bookkeeping — a fact, a claim,
// a premise, a step or branch of the argument, a case's or a direction's
// hypothesis, a Let's definition — and none of them what the value
// states.
var transcriptionRoleStems = []string{
	"arg",
	"branch",
	"casePremise",
	"casework",
	"claim",
	"conclusion",
	"definition",
	"direction",
	"fact",
	"guard",
	"implication",
	"indexCase",
	"labelDefinition",
	"premise",
	"proof",
	"reasoning",
	"resident",
	"step",
}

var (
	// numberedRoleName is a role stem and a counter: `fact12`, `step_3`.
	numberedRoleName = regexp.MustCompile(`^(` + strings.Join(transcriptionRoleStems, "|") + `)_?[0-9]+$`)
	// numberedWord is a word of two or more letters and a counter.
	numberedWord = regexp.MustCompile(`^\pL{2,}[0-9]+$`)
	// collisionSuffixed is a name with the emitter's `_N` suffix.
	collisionSuffixed = regexp.MustCompile(`^\pL+_[0-9]+$`)
)

// transcriptionTypeTag is the emitter's type tag's brackets.
const transcriptionTypeTag = "ᐸᐳ"

// transcriptionMark is one refusal: where, and what the mark is.
type transcriptionMark struct {
	pos  token.Position
	what string
}

func (m transcriptionMark) String() string {
	return fmt.Sprintf("%s: %s", m.pos, m.what)
}

// transcriptionMarks lists the marks of af and how many declarations
// it read.
func transcriptionMarks(fset *token.FileSet, af *ast.File) (marks []transcriptionMark, read int) {
	mark := func(pos token.Pos, format string, args ...any) {
		marks = append(marks, transcriptionMark{fset.Position(pos), fmt.Sprintf(format, args...)})
	}
	declared := func(id *ast.Ident) {
		if id == nil || id.Name == "_" {
			return
		}
		read++
		if strings.ContainsAny(id.Name, transcriptionTypeTag) {
			mark(id.Pos(), "%s carries the emitter's type tag: name the variable for what it is", id.Name)
		}
		if numberedRoleName.MatchString(id.Name) {
			mark(id.Pos(), "%s is a numbered handle: name it for what it states", id.Name)
		}
	}
	params := func(fields *ast.FieldList) {
		if fields == nil {
			return
		}
		for _, field := range fields.List {
			argument, fact := isArgumentType(field.Type), isFactType(field.Type)
			for _, id := range field.Names {
				declared(id)
				switch {
				case (argument || fact) && collisionSuffixed.MatchString(id.Name):
					mark(id.Pos(), "%s carries the emitter's suffix for a name already taken: name it for what it states", id.Name)
				case argument && numberedWord.MatchString(id.Name) && !numberedRoleName.MatchString(id.Name):
					mark(id.Pos(), "%s is a numbered receiver: a receiver is a letter, or a word for its block", id.Name)
				}
			}
		}
	}
	ast.Inspect(af, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncDecl:
			declared(n.Name)
			params(n.Recv)
			params(n.Type.Params)
		case *ast.FuncLit:
			params(n.Type.Params)
		case *ast.AssignStmt:
			if n.Tok == token.DEFINE {
				for _, lhs := range n.Lhs {
					if id, ok := lhs.(*ast.Ident); ok {
						declared(id)
					}
				}
			}
		case *ast.ValueSpec:
			for _, id := range n.Names {
				declared(id)
			}
		case *ast.RangeStmt:
			if n.Tok == token.DEFINE {
				for _, e := range []ast.Expr{n.Key, n.Value} {
					if id, ok := e.(*ast.Ident); ok {
						declared(id)
					}
				}
			}
		case *ast.BasicLit:
			if n.Kind == token.STRING && strings.ContainsAny(n.Value, transcriptionTypeTag) {
				mark(n.Pos(), "a text carries the emitter's type tag: spell the variable by its own name")
			}
		case *ast.CallExpr:
			if sel, ok := n.Fun.(*ast.SelectorExpr); ok && sel.Sel.Name == "ConstAt" {
				mark(n.Pos(), "ConstAt binds a vocabulary constant to a Go value: spell the term as text (a.TermAs[φ](\"…\"))")
			}
		}
		return true
	})
	for _, split := range restatedHypothesisSplits(af) {
		mark(split.Pos(), "Conjuncts splits the section's hypotheses out of one Fact under their own texts: "+
			"bind them in the closure's parameter list, one Fact each, named for what they state")
	}
	for _, strip := range openingStrips(af) {
		mark(strip.Pos(), "the section's closure opens by stripping its own statement: "+
			"bind its binders and hypotheses as the closure's parameters, a Term each and a Fact each")
	}
	return marks, read
}

// openingStrips is the strip of every `a.Do(StripQuant(), …)` or
// `a.Do(StripImp(), …)` that is the first statement of a Theorem, Lemma
// or Law closure whose *Argument parameter is a, the declarations
// before it that call nothing on a but Ctx skipped.
func openingStrips(af *ast.File) []*ast.CallExpr {
	var strips []*ast.CallExpr
	ast.Inspect(af, func(n ast.Node) bool {
		call, ok := n.(*ast.CallExpr)
		if !ok || len(call.Args) < 2 {
			return true
		}
		switch calleeSelector(call.Fun) {
		case "Theorem", "Lemma", "Law":
		default:
			return true
		}
		closure, ok := sectionClosure(call.Args[1])
		if !ok {
			return true
		}
		recv := argumentParam(closure)
		if recv == "" {
			return true
		}
		for _, stmt := range closure.Body.List {
			if isDeclaration(stmt) && !callsOn(stmt, recv) {
				continue
			}
			if strip, ok := stripOn(stmt, recv); ok {
				strips = append(strips, strip)
			}
			break
		}
		return true
	})
	return strips
}

// argumentParam is the name of closure's first parameter where that is
// an *Argument, "" otherwise.
func argumentParam(closure *ast.FuncLit) string {
	params := closure.Type.Params.List
	if len(params) == 0 || len(params[0].Names) == 0 || !isArgumentType(params[0].Type) {
		return ""
	}
	return params[0].Names[0].Name
}

// isDeclaration reports whether stmt declares: a `:=` or a `var`.
func isDeclaration(stmt ast.Stmt) bool {
	switch s := stmt.(type) {
	case *ast.DeclStmt:
		return true
	case *ast.AssignStmt:
		return s.Tok == token.DEFINE
	}
	return false
}

// callsOn reports whether n calls a method of recv other than Ctx.
func callsOn(n ast.Node, recv string) bool {
	found := false
	ast.Inspect(n, func(m ast.Node) bool {
		call, ok := m.(*ast.CallExpr)
		if !ok {
			return !found
		}
		if sel, ok := call.Fun.(*ast.SelectorExpr); ok {
			if id, ok := sel.X.(*ast.Ident); ok && id.Name == recv && sel.Sel.Name != "Ctx" {
				found = true
			}
		}
		return !found
	})
	return found
}

// stripOn is stmt's strip call where stmt is `recv.Do(S(), …)` and S
// is StripQuant or StripImp, bare or selected.
func stripOn(stmt ast.Stmt, recv string) (*ast.CallExpr, bool) {
	expr, ok := stmt.(*ast.ExprStmt)
	if !ok {
		return nil, false
	}
	do, ok := expr.X.(*ast.CallExpr)
	if !ok || calleeSelector(do.Fun) != "Do" || len(do.Args) == 0 {
		return nil, false
	}
	if id, ok := do.Fun.(*ast.SelectorExpr).X.(*ast.Ident); !ok || id.Name != recv {
		return nil, false
	}
	strip, ok := do.Args[0].(*ast.CallExpr)
	if !ok || len(strip.Args) != 0 {
		return nil, false
	}
	name := calleeSelector(strip.Fun)
	if id, ok := strip.Fun.(*ast.Ident); ok {
		name = id.Name
	}
	if name != "StripQuant" && name != "StripImp" {
		return nil, false
	}
	return strip, true
}

// restatedHypothesisSplits is every Conjuncts call of af that splits a
// section's Fact parameter into parts labelled, each, by one of the
// section statement's hypotheses as written. A section is a Theorem or
// Lemma call whose statement is a Statement literal, or the Theorem a
// Sections closure states its headline by.
func restatedHypothesisSplits(af *ast.File) []*ast.CallExpr {
	var splits []*ast.CallExpr
	ast.Inspect(af, func(n ast.Node) bool {
		call, ok := n.(*ast.CallExpr)
		if !ok || len(call.Args) != 2 {
			return true
		}
		switch calleeSelector(call.Fun) {
		case "Theorem", "Lemma":
			stmt, isStmt := statementLiteral(call.Args[0])
			closure, isClosure := sectionClosure(call.Args[1])
			if isStmt && isClosure {
				splits = append(splits, hypothesisSplits(stmt.Hypotheses, closure)...)
			}
		case "Sections":
			stmt, isStmt := statementLiteral(call.Args[0])
			script, isFn := call.Args[1].(*ast.FuncLit)
			if !isStmt || !isFn {
				return true
			}
			headline := ""
			for _, field := range script.Type.Params.List {
				if id, ok := field.Type.(*ast.Ident); ok && id.Name == "string" && len(field.Names) == 1 {
					headline = field.Names[0].Name
				}
			}
			ast.Inspect(script.Body, func(m ast.Node) bool {
				inner, ok := m.(*ast.CallExpr)
				if !ok || len(inner.Args) != 2 || calleeSelector(inner.Fun) != "Theorem" {
					return true
				}
				if id, ok := inner.Args[0].(*ast.Ident); ok && id.Name == headline {
					if closure, ok := sectionClosure(inner.Args[1]); ok {
						splits = append(splits, hypothesisSplits(stmt.Hypotheses, closure)...)
					}
				}
				return true
			})
		}
		return true
	})
	return splits
}

// hypothesisSplits is the Conjuncts calls in closure's body that split
// one of its Fact parameters, with two labels or more, every label one
// of hypotheses as written (spaces aside). A parameter the body or a
// closure inside it declares again is not followed.
func hypothesisSplits(hypotheses []string, closure *ast.FuncLit) []*ast.CallExpr {
	if len(hypotheses) < 2 {
		return nil
	}
	stated := map[string]bool{}
	for _, h := range hypotheses {
		stated[strings.Join(strings.Fields(h), " ")] = true
	}
	facts := map[string]bool{}
	for _, field := range closure.Type.Params.List {
		if isFactType(field.Type) {
			for _, id := range field.Names {
				facts[id.Name] = true
			}
		}
	}
	ast.Inspect(closure.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			for _, field := range n.Type.Params.List {
				for _, id := range field.Names {
					delete(facts, id.Name)
				}
			}
		case *ast.AssignStmt:
			if n.Tok == token.DEFINE {
				for _, lhs := range n.Lhs {
					if id, ok := lhs.(*ast.Ident); ok {
						delete(facts, id.Name)
					}
				}
			}
		}
		return true
	})
	var splits []*ast.CallExpr
	ast.Inspect(closure.Body, func(n ast.Node) bool {
		call, ok := n.(*ast.CallExpr)
		if !ok || calleeSelector(call.Fun) != "Conjuncts" || len(call.Args) < 3 {
			return true
		}
		if id, ok := call.Args[0].(*ast.Ident); !ok || !facts[id.Name] {
			return true
		}
		for _, arg := range call.Args[1:] {
			label, ok := xugofmt.StringValue(arg)
			if !ok || !stated[strings.Join(strings.Fields(label), " ")] {
				return true
			}
		}
		splits = append(splits, call)
		return true
	})
	return splits
}

// calleeSelector is the method or qualified name a call's function
// selects, "" for any other function.
func calleeSelector(fun ast.Expr) string {
	if sel, ok := fun.(*ast.SelectorExpr); ok {
		return sel.Sel.Name
	}
	return ""
}

// isArgumentType reports whether e is `*Argument`, bare or qualified.
func isArgumentType(e ast.Expr) bool {
	star, ok := e.(*ast.StarExpr)
	if !ok {
		return false
	}
	switch x := star.X.(type) {
	case *ast.Ident:
		return x.Name == "Argument"
	case *ast.SelectorExpr:
		return x.Sel.Name == "Argument"
	}
	return false
}

func TestLintNoTranscriptionMarks(t *testing.T) {
	// The negative control: each mark is found, and each curated use of
	// a digit, a Var, a strip and a split is not — a strip later in a
	// body or inside a Have's steps among them.
	const bad = `package x
var S = family.Sections(Statement{
	Binders:    "∀x y:num.",
	Hypotheses: []string{"x ≤ y", "y ≤ x"},
	Conclusion: "x = y",
}, func(ctx *Script, headline string) *GoalStackNode {
	fᐸnumᐳ := ctx.ConstAt("f", NumType)
	inner := ctx.Lemma(Statement{
		Binders:    "∀x:num.",
		Hypotheses: []string{"x ≤ 1", "1 ≤ x"},
		Conclusion: "x = 1",
	}, func(a *Argument, x Term, h_4 Fact) {
		parts7 := a.Conjuncts(h_4, "x ≤ 1", "1 ≤ x")
		a.Show("one", ByArith(parts7[0], parts7[1]), Var("fᐸnumᐳ", NumType))
	})
	reflexive := ctx.Lemma("∀x:num. x ≤ x", func(a *Argument) {
		v := ops(a.Ctx())
		a.Do(StripQuant(), Cite(v.LeRefl))
	})
	return ctx.Theorem(headline, func(a *Argument, x, y Term, h2 Fact) {
		fact1 := a.Conjuncts(h2,
			"x ≤ y",
			"y ≤ x")
		a.Do(Derive(func(reasoning3 *Argument) {
			reasoning3.Do(Derive(func(inner2 *Argument) {
				inner2.Show("equal", ByArith(fact1[0], fact1[1]), CiteNode(inner), CiteNode(reflexive))
			}))
		}))
	})
})
`
	const good = `package x
var T = family.Theorem(Statement{
	Binders:    "∀x y:num.",
	Hypotheses: []string{"x ≤ y", "y ≤ x"},
	Conclusion: "x = y",
}, func(a *Argument, x, y Term, given Fact) {
	x1, x2 := ctx.Var("x_0", NumType), Var("y_0", NumType)
	held := a.Conjuncts(given, "x is at most y", "y ≤ x")
	bounds := a.Conjuncts(a.Assume(), "x ≤ y", "y ≤ x")
	a.Do(StripQuant(), StripImp())
	parts0 := a.Have("x ≤ y", "x ≤ y", By(held[0]))
	a.Do(Derive(func(d2 *Argument) {
		d2.Show("x₀ and x₁", By(parts0, bounds[1], x1, x2))
	}))
	a.Given(func(b *Argument, given, h2 Fact) {
		lemma1 := b.Conjuncts(given, "x ≤ y", "y ≤ x")
		b.Show("equal", ByArith(lemma1[0], h2))
	})
})
var U = group.GroupOn.Law("∀x:A. x = x", func(a *Argument, group Fact) {
	ctx := a.Ctx()
	refl := a.Have("x = x for every x", "∀x:A. x = x", Chain(StripQuant(), Refl()))
	a.Do(StripQuant(), By(refl, ctx.Var("x_0", A)))
})
`
	control := func(name, src string) []string {
		set := token.NewFileSet()
		af, err := parser.ParseFile(set, name, src, 0)
		if err != nil {
			t.Fatal(err)
		}
		marks, _ := transcriptionMarks(set, af)
		var lines []string
		for _, m := range marks {
			lines = append(lines, m.String())
		}
		return lines
	}
	if got := control("bad.go", bad); len(got) != 10 {
		t.Fatalf("negative control: want 10 marks (the tag, ConstAt, the tagged text, h_4, the two splits, "+
			"fact1, reasoning3, inner2, the opening strip), got %d:\n  %s",
			len(got), strings.Join(got, "\n  "))
	}
	if got := control("good.go", good); len(got) != 0 {
		t.Fatalf("positive control: curated uses were refused:\n  %s", strings.Join(got, "\n  "))
	}
	declared := proverDeclaredNames(t)
	for _, name := range []string{"ConstAt", "Conjuncts", "StripQuant", "StripImp"} {
		if !declared[name] {
			t.Errorf("%s is not declared in %s — renamed? the lint would no longer see its calls", name, proverSourceDir)
		}
	}

	checkChapters(t)
}

func lintNoTranscriptionMarks(t *chapterRule) {

	read := 0

	t.visit = func(pkg *chapterPackage) {
		fset := pkg.fset
		for _, path := range pkg.files {
			marks, n := transcriptionMarks(fset, pkg.asts[path])
			read += n
			for _, m := range marks {
				t.Errorf("%s — the transcription of a session, not a curated proof (.claude/agents/xugo-prover.md, Phase 2)", m)
			}
		}
	}
	t.finish = func(t *testing.T) {
		t.Logf("declarations read: %d", read)
		if wholeCorpus(t) && read == 0 {
			t.Fatalf("no declaration read in any proof file — the reader broke, the gate is vacuous")
		}
	}
}
