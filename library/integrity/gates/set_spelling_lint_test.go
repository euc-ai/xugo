// set_spelling_lint_test.go — the set(τ) spelling gate.
//
// The text DSL spells a set's type set(τ) and a predicate's τ → bool
// (ext/dsl/typenames.go, setspelling.go). The parser holds one
// direction at every door — a binder declared set(…) is never applied.
// This gate holds the other over the corpus: a binder declared
// `X → bool` that is never applied and stands under a set operator
// (∈ ⊆ ⊊ ∪ ∩ ∖, ⋃ ⋂, a Σ range, an equation with a set-shaped
// partner) is a set spelled as a predicate, and the finding names the
// spelling to write. A binder handed whole to a constant is the
// author's call — `finite(s)` reads either way — and stays unreported.
//
// A statement written in parts, `Statement{Binders, Hypotheses,
// Conclusion}`, is read as the one statement its parts assemble to: a
// binder its Binders declare is used in the other parts.
package gates

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/ext/dsl"
)

// dslPiece is one string literal of a chapter file: its content, where
// the content starts in the file and on which line, and where it sits
// in the joined text of the chain it belongs to. verbatim reports that
// the file spells the content byte for byte (no escapes), so a rewrite
// can splice into it.
type dslPiece struct {
	content   string
	fileStart int
	line      int
	off       int
	verbatim  bool
}

// dslLiteral is a statement-shaped text of a chapter file: a string
// literal, a `+` chain of literals and Go expressions, or a Statement
// literal's parts, joined — each non-literal leaf stands as a
// placeholder identifier, so the text still parses as the statement it
// spells. A Statement's parts are joined as dsl.Statement assembles
// them, `Binders (H₁) ∧ … ∧ (Hₙ) ⇒ (C)`, with each hypothesis and the
// conclusion parenthesized; statement reports that the text is one.
type dslLiteral struct {
	file      string
	line      int
	text      string
	pieces    []dslPiece
	statement bool
}

// lineAt is the file line the byte off of the joined text stands on:
// the line of the piece holding it, or the literal's first line where
// no piece does (a placeholder, a joining parenthesis).
func (l dslLiteral) lineAt(off int) int {
	for _, p := range l.pieces {
		if p.off <= off && off < p.off+len(p.content) {
			return p.line
		}
	}
	return l.line
}

// dslSeg is one stretch of the text walkDSLLiterals assembles: a Go
// expression of the file (a string literal, or a leaf that stands as a
// placeholder), or text of its own that joins a Statement's parts.
type dslSeg struct {
	expr ast.Expr
	text string
}

// walkDSLLiterals visits every literal of the chapter files (minus the
// construction chapters' internals) whose joined text satisfies want.
// A Statement literal's Binders, Hypotheses and Conclusion are visited
// once, together; its other fields as any literal is.
func walkDSLLiterals(t *testing.T, want func(string) bool, visit func(dslLiteral)) {
	t.Helper()
	for _, file := range chapterProofFiles(t) {
		fset := token.NewFileSet()
		src := readChapterSource(t, file)
		if !want(string(src)) {
			continue
		}
		af, err := parser.ParseFile(fset, file, src, parser.ParseComments)
		if err != nil {
			t.Fatalf("%s: %v", file, err)
		}
		handled := map[ast.Node]bool{}
		var leaves func(e ast.Expr) ([]ast.Expr, bool)
		leaves = func(e ast.Expr) ([]ast.Expr, bool) {
			switch e := e.(type) {
			case *ast.ParenExpr:
				return leaves(e.X)
			case *ast.BinaryExpr:
				if e.Op == token.ADD {
					l, lok := leaves(e.X)
					r, rok := leaves(e.Y)
					if lok || rok {
						return append(l, r...), true
					}
				}
			case *ast.BasicLit:
				if e.Kind == token.STRING {
					return []ast.Expr{e}, true
				}
			}
			return []ast.Expr{e}, false
		}
		exprSegs := func(e ast.Expr) []dslSeg {
			ls, _ := leaves(e)
			segs := make([]dslSeg, len(ls))
			for i, l := range ls {
				segs[i] = dslSeg{expr: l}
			}
			return segs
		}
		emit := func(segs []dslSeg, statement bool) {
			lit := dslLiteral{statement: statement}
			var joined strings.Builder
			holes := 0
			for _, s := range segs {
				if s.expr == nil {
					joined.WriteString(s.text)
					continue
				}
				bl, ok := s.expr.(*ast.BasicLit)
				if !ok || bl.Kind != token.STRING {
					fmt.Fprintf(&joined, "zzhole%d", holes)
					holes++
					continue
				}
				content, err := strconv.Unquote(bl.Value)
				if err != nil {
					return
				}
				pos := fset.Position(bl.Pos())
				if lit.file == "" {
					lit.file, lit.line = file, pos.Line
				}
				lit.pieces = append(lit.pieces, dslPiece{
					content:   content,
					fileStart: pos.Offset + 1,
					line:      pos.Line,
					off:       joined.Len(),
					verbatim:  strings.HasPrefix(bl.Value, "`") || strconv.Quote(content) == bl.Value,
				})
				joined.WriteString(content)
			}
			lit.text = joined.String()
			if lit.file != "" && want(lit.text) {
				visit(lit)
			}
		}
		ast.Inspect(af, func(n ast.Node) bool {
			if handled[n] {
				return false
			}
			switch n := n.(type) {
			case *ast.CompositeLit:
				parts, ok := statementParts(n)
				if !ok {
					return true
				}
				var segs []dslSeg
				if parts.binders != nil {
					segs = append(exprSegs(parts.binders), dslSeg{text: " "})
				}
				for i, h := range parts.hypotheses {
					if i == 0 {
						segs = append(segs, dslSeg{text: "("})
					} else {
						segs = append(segs, dslSeg{text: ") ∧ ("})
					}
					segs = append(segs, exprSegs(h)...)
				}
				if len(parts.hypotheses) > 0 {
					segs = append(segs, dslSeg{text: ") ⇒ "})
				}
				segs = append(segs, dslSeg{text: "("})
				segs = append(segs, exprSegs(parts.conclusion)...)
				segs = append(segs, dslSeg{text: ")"})
				for _, part := range parts.nodes() {
					ast.Inspect(part, func(m ast.Node) bool {
						if m != nil {
							handled[m] = true
						}
						return true
					})
				}
				emit(segs, true)
				return true
			case *ast.BinaryExpr:
				if n.Op != token.ADD {
					return true
				}
				ls, anyLit := leaves(n)
				if !anyLit {
					return true
				}
				for _, l := range ls {
					handled[l] = true
				}
				emit(exprSegs(n), false)
				return false
			case *ast.BasicLit:
				if n.Kind == token.STRING {
					emit([]dslSeg{{expr: n}}, false)
				}
			}
			return true
		})
	}
}

// stmtParts is a Statement literal's three statement fields as the
// file writes them: the Binders expression (nil when the field is
// left out), the Hypotheses elements, the Conclusion expression.
type stmtParts struct {
	binders    ast.Expr
	hypotheses []ast.Expr
	conclusion ast.Expr
}

// nodes is every expression of the parts.
func (p stmtParts) nodes() []ast.Expr {
	out := append([]ast.Expr{p.conclusion}, p.hypotheses...)
	if p.binders != nil {
		out = append(out, p.binders)
	}
	return out
}

// statementParts reads cl as a Statement literal (`Statement{…}` or
// `<pkg>.Statement{…}`) with keyed fields and a Conclusion. A literal
// whose Hypotheses are not written out element by element (a Go
// variable, a call) is not read as one statement: its parts are
// visited one by one.
func statementParts(cl *ast.CompositeLit) (stmtParts, bool) {
	switch ty := cl.Type.(type) {
	case *ast.Ident:
		if ty.Name != "Statement" {
			return stmtParts{}, false
		}
	case *ast.SelectorExpr:
		if ty.Sel.Name != "Statement" {
			return stmtParts{}, false
		}
	default:
		return stmtParts{}, false
	}
	var p stmtParts
	for _, elt := range cl.Elts {
		kv, ok := elt.(*ast.KeyValueExpr)
		if !ok {
			return stmtParts{}, false
		}
		key, ok := kv.Key.(*ast.Ident)
		if !ok {
			return stmtParts{}, false
		}
		switch key.Name {
		case "Binders":
			p.binders = kv.Value
		case "Conclusion":
			p.conclusion = kv.Value
		case "Hypotheses":
			hs, ok := kv.Value.(*ast.CompositeLit)
			if !ok {
				return stmtParts{}, false
			}
			p.hypotheses = hs.Elts
		}
	}
	return p, p.conclusion != nil
}

func TestSetSpellingLint(t *testing.T) {
	var findings []string
	statements := 0
	walkDSLLiterals(t, func(s string) bool { return strings.Contains(s, "→ bool") }, func(l dslLiteral) {
		rep := dsl.AnalyzeSetSpelling(l.text)
		if len(rep.Errors) > 0 {
			return // the parse gate (B0) owns unparseable texts
		}
		if l.statement {
			statements++
		}
		for _, b := range rep.Binders {
			if b.SpelledAsPredicate() {
				findings = append(findings, fmt.Sprintf("%s:%d: %s:%s stands under a set operator but is spelled as a predicate; write %s:%s",
					l.file, l.lineAt(b.TypeStart), b.Name, b.TypeText, b.Name, b.Folded))
			}
		}
	})
	if wholeCorpus(t) && statements == 0 {
		t.Fatalf("no Statement literal with a predicate-typed text was read as one statement — the reader broke, the gate is vacuous")
	}
	t.Logf("Statement literals read as one statement: %d", statements)
	sort.Strings(findings)
	for _, f := range findings {
		t.Error(f)
	}
}
