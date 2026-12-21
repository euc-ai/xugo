package replayplan

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"strings"

	"github.com/euc-ai/xugo/library/internal/prooflink"
)

func Digest(data []byte) string { return fmt.Sprintf("%x", sha256.Sum256(data)) }

// Inputs binds the embedded recordings back to disk. Only the arguments
// of recognized registrations are local to a member. Everything else,
// including named builders, imports and package helpers, is shared.
func (s *Snapshot) Inputs(root string, sites, recordings map[string]string) error {
	s.Shared = map[string]string{}
	return prooflink.WalkInputs(root, func(path string) error {
		rel, err := filepath.Rel(root, path)
		if err != nil {
			return err
		}
		rel = filepath.ToSlash(rel)
		src, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		if hash, ok := recordings[rel]; ok {
			if Digest(src) != hash {
				return fmt.Errorf("recording mismatch: %s", rel)
			}
			delete(recordings, rel)
			return nil
		}
		const prefix = "library/proofs/"
		if strings.HasPrefix(rel, prefix) && strings.HasSuffix(rel, ".go") && bytes.Contains(src, []byte("family.Add")) {
			src, err = s.split(strings.TrimPrefix(rel, prefix), src, sites)
			if err != nil {
				return err
			}
		}
		s.Shared[rel] = Digest(src)
		return nil
	})
}

func familyCall(expr ast.Expr, names ...string) *ast.CallExpr {
	c, ok := expr.(*ast.CallExpr)
	if !ok {
		return nil
	}
	sel, ok := c.Fun.(*ast.SelectorExpr)
	if !ok {
		return nil
	}
	recv, ok := sel.X.(*ast.Ident)
	if !ok || recv.Name != "family" {
		return nil
	}
	for _, name := range names {
		if sel.Sel.Name == name {
			return c
		}
	}
	return nil
}

// split recognizes a top-level family.Add with a unique registration
// site, optionally inside a generated typed handle. Keep the constructor,
// variable, parameter types and any nonliteral headline in the shared
// hash. Raw byte slices preserve binder order even at equal normalized keys.
func (s *Snapshot) split(path string, src []byte, sites map[string]string) ([]byte, error) {
	fs := token.NewFileSet()
	file, err := parser.ParseFile(fs, path, src, parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	var rest bytes.Buffer
	last := 0
	pos := func(p token.Pos) token.Position { return fs.PositionFor(p, false) }
	for _, decl := range file.Decls {
		g, ok := decl.(*ast.GenDecl)
		if !ok || g.Tok != token.VAR || len(g.Specs) != 1 {
			continue
		}
		v := g.Specs[0].(*ast.ValueSpec)
		if len(v.Values) != 1 || len(v.Names) != 1 {
			continue
		}
		value := v.Values[0]
		if wrap, ok := value.(*ast.CompositeLit); ok && len(wrap.Elts) == 1 {
			value = wrap.Elts[0]
		}
		call := familyCall(value, "Add")
		if call == nil || len(call.Args) != 1 {
			continue
		}
		entry, ok := call.Args[0].(*ast.CompositeLit)
		if !ok {
			continue
		}
		name := sites[fmt.Sprintf("%s:%d", path, pos(call.Pos()).Line)]
		member, ok := s.Members[name]
		if !ok || member.Definition || member.Axiom || member.Body != "" {
			continue
		}
		var spans []ast.Node
		var body *ast.BlockStmt
		for _, elt := range entry.Elts {
			field, ok := elt.(*ast.KeyValueExpr)
			if !ok {
				continue
			}
			key, ok := field.Key.(*ast.Ident)
			if !ok {
				continue
			}
			switch key.Name {
			case "Key":
				if lit, ok := field.Value.(*ast.BasicLit); ok && lit.Kind == token.STRING {
					spans = append(spans, lit)
				}
			case "Build":
				build := familyCall(field.Value, "Theorem", "Sections")
				if build == nil || len(build.Args) < 2 {
					continue
				}
				fn, ok := build.Args[1].(*ast.FuncLit)
				if !ok {
					continue
				}
				if lit, ok := build.Args[0].(*ast.BasicLit); ok && lit.Kind == token.STRING {
					spans = append(spans, lit)
				}
				body = fn.Body
				spans = append(spans, body)
			}
		}
		if body == nil {
			continue
		}
		for _, node := range spans {
			start, end := pos(node.Pos()).Offset, pos(node.End()).Offset
			rest.Write(src[last:start])
			rest.WriteByte(0)
			last = end
			if node == body {
				member.Body = Digest(src[start:end])
			} else {
				member.Statement += Digest(src[start:end])
			}
		}
		s.Members[name] = member
	}
	rest.Write(src[last:])
	return rest.Bytes(), nil
}
