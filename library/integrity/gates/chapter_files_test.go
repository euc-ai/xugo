package gates

import (
	"go/ast"
	"go/parser"
	"go/token"
	"io/fs"
	"iter"
	"os"
	"path/filepath"
	"slices"
	"sort"
	"strings"
	"sync"
	"testing"

	"github.com/euc-ai/xugo/library/registry"
)

// Only the paths survive the walk. A source pass owns one package's
// source, syntax trees and derived collections at a time.

// chapterWalk is the list chapterProofFiles returns, and the error of
// the walk that made it.
var chapterWalk = sync.OnceValues(func() ([]string, error) {
	var files []string
	err := filepath.WalkDir(corpusRoot, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			return nil
		}
		name := d.Name()
		if !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			return nil
		}
		if reads, err := lintScopeReads(path); err != nil || !reads {
			return err
		}
		files = append(files, path)
		return nil
	})
	return files, err
})

// chapterProofFiles returns every proof .go file under corpusRoot,
// RECURSIVELY (family sub-packages nest arbitrarily deep:
// real/tower/internal/eudoxus_slope is three directories down), in the
// walk's order; where envLintScope names families, the files under
// their directories alone. Tests are excluded. Every lint that reads
// the chapters runs over this set. The slice is the caller's own.
func chapterProofFiles(t *testing.T) []string {
	t.Helper()
	lintFamilyScope(t)
	files, err := chapterWalk()
	if err != nil {
		t.Fatalf("walk: %v", err)
	}
	return slices.Clone(files)
}

func readChapterSource(t *testing.T, f string) []byte {
	t.Helper()
	src, err := os.ReadFile(f)
	if err != nil {
		t.Fatal(err)
	}
	return src
}

// A package includes sibling files where a proof reads a string
// constant, declares a vocabulary name or calls a shared helper.
type chapterPackage struct {
	dir     string
	files   []string
	fset    *token.FileSet
	src     map[string][]byte
	asts    map[string]*ast.File
	parsed  []*ast.File
	family  *registry.Family
	consts  map[string]string
	spans   map[*ast.File][]abbreviationSpan
	scopes  *claimScopeCache
	claims  *claimCollection
	env     *envCollection
	entries *entryCollection
	source  *packageSource
}

func chapterGroups(files []string) [][]string {
	byDir := map[string][]string{}
	var dirs []string
	for _, f := range files {
		dir := filepath.Dir(f)
		if byDir[dir] == nil {
			dirs = append(dirs, dir)
		}
		byDir[dir] = append(byDir[dir], f)
	}
	sort.Strings(dirs)
	groups := make([][]string, 0, len(dirs))
	for _, dir := range dirs {
		groups = append(groups, byDir[dir])
	}
	return groups
}

func readChapterPackage(t *testing.T, files []string, families map[string]*registry.Family) *chapterPackage {
	t.Helper()
	dir := filepath.ToSlash(filepath.Dir(files[0]))
	p := &chapterPackage{
		dir: dir, files: files, family: families[dir], fset: token.NewFileSet(),
		src: map[string][]byte{}, asts: map[string]*ast.File{}, consts: map[string]string{},
	}
	for _, f := range files {
		src := readChapterSource(t, f)
		af, err := parser.ParseFile(p.fset, f, src, parser.SkipObjectResolution)
		if err != nil {
			t.Fatalf("parse %s: %v", f, err)
		}
		p.src[f], p.asts[f] = src, af
		p.parsed = append(p.parsed, af)
	}
	collectStringConsts(p.parsed, p.consts)
	return p
}

func (p *chapterPackage) abbreviations() map[*ast.File][]abbreviationSpan {
	if p.spans == nil {
		p.spans = packageAbbreviationSpans(p.parsed, p.consts, p.family.Abbrev())
	}
	return p.spans
}

func chapterPackages(t *testing.T) iter.Seq[*chapterPackage] {
	return func(yield func(*chapterPackage) bool) {
		families := claimFamilyByDir()
		for _, files := range chapterGroups(chapterProofFiles(t)) {
			if !yield(readChapterPackage(t, files, families)) {
				return
			}
		}
	}
}

// chapterContextPackage reads an imported package outside the selected families.
func chapterContextPackage(t *testing.T, dir string) []*ast.File {
	t.Helper()
	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatalf("read %s: %v", dir, err)
	}
	var files []*ast.File
	for _, e := range entries {
		name := e.Name()
		if e.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		af, err := parser.ParseFile(token.NewFileSet(), filepath.Join(dir, name), nil, parser.SkipObjectResolution)
		if err != nil {
			t.Fatalf("parse %s: %v", filepath.Join(dir, name), err)
		}
		files = append(files, af)
	}
	return files
}
