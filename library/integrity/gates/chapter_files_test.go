package gates

import (
	"go/ast"
	"go/parser"
	"go/token"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"testing"
)

// The chapters' proof files are walked, read and parsed once for the
// test binary, and every lint reads that one copy: chapterProofFiles
// lists them, chapterSource is a file's bytes, and chapterAST its syntax
// tree in chapterFileSet. A lint reads all three and writes none of
// them, so the copy one lint walks is the copy the next one does.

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

// chapterRead is one proof file as read: its bytes, or the error of
// reading it.
type chapterRead struct {
	src []byte
	err error
}

// chapterReads is every file of chapterWalk as read, by path.
var chapterReads = sync.OnceValue(func() map[string]chapterRead {
	files, _ := chapterWalk()
	reads := fanOut(files, func(f string) chapterRead {
		src, err := os.ReadFile(f)
		return chapterRead{src, err}
	})
	byPath := make(map[string]chapterRead, len(files))
	for i, f := range files {
		byPath[f] = reads[i]
	}
	return byPath
})

// chapterSource is the bytes of f, a file of chapterProofFiles. They are
// shared by every lint: a caller reads them and does not write them.
func chapterSource(t *testing.T, f string) []byte {
	t.Helper()
	if _, err := chapterWalk(); err != nil {
		t.Fatalf("walk: %v", err)
	}
	read, listed := chapterReads()[f]
	if !listed {
		t.Fatalf("%s is not a file of chapterProofFiles", f)
	}
	if read.err != nil {
		t.Fatalf("read %s: %v", f, read.err)
	}
	return read.src
}

// chapterParse is the proof files parsed into one file set, in the
// walk's order: a file's tree, or the error of parsing it. The trees
// carry no comments and no resolved objects (an identifier's Obj is
// nil).
type chapterParse struct {
	fset *token.FileSet
	asts map[string]*ast.File
	errs map[string]error
}

var chapterParses = sync.OnceValue(func() *chapterParse {
	files, _ := chapterWalk()
	reads := chapterReads()
	p := &chapterParse{
		fset: token.NewFileSet(),
		asts: make(map[string]*ast.File, len(files)),
		errs: map[string]error{},
	}
	for _, f := range files {
		read := reads[f]
		if read.err != nil {
			p.errs[f] = read.err
			continue
		}
		af, err := parser.ParseFile(p.fset, f, read.src, parser.SkipObjectResolution)
		if err != nil {
			p.errs[f] = err
			continue
		}
		p.asts[f] = af
	}
	return p
})

// chapterFileSet is the file set the trees of chapterAST are positioned
// in.
func chapterFileSet(t *testing.T) *token.FileSet {
	t.Helper()
	if _, err := chapterWalk(); err != nil {
		t.Fatalf("walk: %v", err)
	}
	return chapterParses().fset
}

// chapterAST is the syntax tree of f, a file of chapterProofFiles, parsed
// without comments or resolved objects and positioned in
// chapterFileSet. It is shared by every lint: a caller walks it and does
// not write it.
func chapterAST(t *testing.T, f string) *ast.File {
	t.Helper()
	if _, err := chapterWalk(); err != nil {
		t.Fatalf("walk: %v", err)
	}
	p := chapterParses()
	if err, failed := p.errs[f]; failed {
		t.Fatalf("parse %s: %v", f, err)
	}
	af, listed := p.asts[f]
	if !listed {
		t.Fatalf("%s is not a file of chapterProofFiles", f)
	}
	return af
}

// parseChapterFile is f's file set and tree; the caller walks the tree.
func parseChapterFile(t *testing.T, f string) (*token.FileSet, *ast.File) {
	t.Helper()
	return chapterFileSet(t), chapterAST(t, f)
}

// contextPackages is chapterContextPackage's answers, by directory.
var contextPackages = map[string][]*ast.File{}

// chapterContextPackage is the trees of the proof files of the chapter
// package at dir, for a lint that reads the package as the context of a
// file it judges — the entries a cite names — and judges nothing in
// it: a package a scope leaves out of chapterProofFiles is parsed here,
// once. A package chapterProofFiles lists is read through chapterAST.
func chapterContextPackage(t *testing.T, dir string) []*ast.File {
	t.Helper()
	if files, done := contextPackages[dir]; done {
		return files
	}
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
	contextPackages[dir] = files
	return files
}
