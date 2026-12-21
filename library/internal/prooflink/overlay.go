// Package prooflink builds Go overlays for the declaration and worker
// variants of the corpus. It reads source without importing any chapter.
package prooflink

import (
	"bytes"
	"encoding/json"
	"go/ast"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
)

// Overlay uses absolute source paths so a worker can build from either
// the module root or its test's working directory.
type Overlay struct{ Replace map[string]string }

// Generate writes one declaration source per changed file. A full
// package reads all its files from the checkout, including the helpers
// and typed wrappers shared with its proof bodies.
func Generate(root, work string) (Overlay, error) {
	out := Overlay{Replace: map[string]string{}}
	proofs := filepath.Join(root, "library", "proofs")
	err := filepath.WalkDir(proofs, func(file string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() || !strings.HasSuffix(file, ".go") || strings.HasSuffix(file, "_test.go") {
			return nil
		}
		src, err := os.ReadFile(file)
		if err != nil {
			return err
		}
		changed, err := declarations(file, src)
		if err != nil {
			return err
		}
		if changed == nil {
			return nil
		}
		rel, err := filepath.Rel(proofs, file)
		if err != nil {
			return err
		}
		dst := filepath.Join(work, "declarations", rel)
		if err := os.MkdirAll(filepath.Dir(dst), 0755); err != nil {
			return err
		}
		if err := os.WriteFile(dst, changed, 0644); err != nil {
			return err
		}
		out.Replace[file] = dst
		return nil
	})
	return out, err
}

// Only a literal or bare function name can be discarded without losing
// a call's initialization effects. Keep the expression under a constant
// false branch. The compiler sees the original dependencies and the
// linker sees no reference to the proof. Insertions preserve line numbers.
func declarations(file string, src []byte) ([]byte, error) {
	if !bytes.Contains(src, []byte("Build")) {
		return nil, nil
	}
	fset := token.NewFileSet()
	af, err := parser.ParseFile(fset, file, src, parser.SkipObjectResolution)
	if err != nil {
		return nil, err
	}
	var out bytes.Buffer
	at := 0
	insert := func(pos token.Pos, s string) {
		off := fset.PositionFor(pos, false).Offset
		out.Write(src[at:off])
		out.WriteString(s)
		at = off
	}
	ast.Inspect(af, func(n ast.Node) bool {
		field, ok := n.(*ast.KeyValueExpr)
		if !ok {
			return true
		}
		key, ok := field.Key.(*ast.Ident)
		if !ok || key.Name != "Build" {
			return true
		}
		c, ok := field.Value.(*ast.CallExpr)
		if !ok || len(c.Args) < 2 {
			return false
		}
		sel, ok := c.Fun.(*ast.SelectorExpr)
		if !ok {
			return false
		}
		switch sel.Sel.Name {
		case "Theorem", "Sections":
			recv, ok := sel.X.(*ast.Ident)
			if !ok || recv.Name != "family" {
				return false
			}
		case "Law":
			if _, ok := c.Args[1].(*ast.FuncLit); !ok {
				return false
			}
		default:
			return false
		}
		switch c.Args[1].(type) {
		case *ast.FuncLit, *ast.Ident:
		default:
			return false
		}
		insert(sel.Sel.Pos(), "Declare")
		insert(c.Args[1].Pos(), "func(){if false { _ = ")
		insert(c.Args[1].End(), " }}")
		return false
	})
	if at == 0 {
		return nil, nil
	}
	out.Write(src[at:])
	return out.Bytes(), nil
}

func (o Overlay) WithBodies(dirs []string) Overlay {
	full := map[string]bool{}
	for _, dir := range dirs {
		full[dir] = true
	}
	out := Overlay{Replace: map[string]string{}}
	for f, dst := range o.Replace {
		if !full[filepath.Dir(f)] {
			out.Replace[f] = dst
		}
	}
	return out
}

func (o Overlay) Write(path string) error {
	data, err := json.Marshal(o)
	if err != nil {
		return err
	}
	return os.WriteFile(path, data, 0644)
}
