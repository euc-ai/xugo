package gates

import (
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"sort"
	"strings"
	"sync"
	"testing"
	"unicode"

	"github.com/euc-ai/xugo/library/registry"
)

// envLintScope narrows the lint battery to the families it names: a
// comma- or whitespace-separated list of family names, a member's name
// standing for its family, read as XUGO_REPLAY_SCOPE reads them. Unset,
// the battery reads the whole corpus.
//
// A lint is a judgement of one of three things, and the scope reaches
// each its own way. A lint of the chapters' files, of their members or
// of their families reads the named families' alone — their proof
// files (chapterProofFiles), their entries (lintEntries), their blobs
// and READMEs (lintFamilies, lintWalkSkips). A lint of the module, of
// the site or of how the corpus is laid out as a whole has no part that
// is one family's, and a scoped run skips it (wholeCorpusGate). A lint
// of the lint's own instrument reads no chapter and runs as it is.
//
// A lint's guard that its walk found something — a statement in parts,
// a certificate, a README — is the whole corpus's: a family may hold
// none, so a scoped run does not ask it (wholeCorpus).
//
// A scoped lint reads a package outside the scope only as the context
// of a file inside it — the entries a cite names
// (chapterContextPackage) — and judges nothing there. Where a lint
// would read a second package's source for more than that, as the
// claim-text gate reads the consts a text splices from an imported
// package, the scoped run reads none and the landing's run does.
//
// What a scoped run establishes is that the named families pass. The
// battery over the whole corpus is the landing's.
const envLintScope = "XUGO_LINT_SCOPE"

// lintScope is the families envLintScope names, by name, and the error
// of a token that names none; nil where the variable is unset.
var lintScope = sync.OnceValues(func() (map[string]*registry.Family, error) {
	spec := strings.TrimSpace(os.Getenv(envLintScope))
	if spec == "" {
		return nil, nil
	}
	byName := map[string]*registry.Family{}
	for _, f := range registry.Families() {
		byName[f.Name] = f
	}
	scope := map[string]*registry.Family{}
	separator := func(r rune) bool { return r == ',' || unicode.IsSpace(r) }
	for _, tok := range strings.FieldsFunc(spec, separator) {
		if f, ok := byName[tok]; ok {
			scope[f.Name] = f
			continue
		}
		if e, ok := registry.ByName(tok); ok {
			scope[e.Family().Name] = e.Family()
			continue
		}
		return nil, fmt.Errorf("%s: %q is neither a family name nor a registered entry name "+
			"(tokens are separated by commas or whitespace; an entry name carries its family prefix — `nat_arith.AddSym`, not `AddSym`).\n"+
			"  families: %s", envLintScope, tok, strings.Join(slices.Sorted(maps.Keys(byName)), " "))
	}
	return scope, nil
})

// lintScopeDirs is the directory of each family of lintScope, absolute.
var lintScopeDirs = sync.OnceValues(func() ([]string, error) {
	scope, err := lintScope()
	if err != nil {
		return nil, err
	}
	dirs := make([]string, 0, len(scope))
	for _, f := range scope {
		abs, err := filepath.Abs(familyDir(f))
		if err != nil {
			return nil, err
		}
		dirs = append(dirs, abs)
	}
	sort.Strings(dirs)
	return dirs, nil
})

// lintFamilyScope is lintScope, a token that names nothing fatal.
func lintFamilyScope(t *testing.T) map[string]*registry.Family {
	t.Helper()
	scope, err := lintScope()
	if err != nil {
		t.Fatal(err)
	}
	return scope
}

// wholeCorpus reports whether the lints read every family: no scope is
// set.
func wholeCorpus(t *testing.T) bool {
	t.Helper()
	return lintFamilyScope(t) == nil
}

// wholeCorpusGate skips a gate that judges the module, the site or the
// corpus's layout as a whole when a scope is set.
func wholeCorpusGate(t *testing.T) {
	t.Helper()
	if !wholeCorpus(t) {
		t.Skipf("%s is set: this gate judges more than a family and runs over the whole corpus", envLintScope)
	}
}

// lintFamilies is the families a lint judges: every registered family,
// or the scope's, in registration order.
func lintFamilies(t *testing.T) []*registry.Family {
	t.Helper()
	scope := lintFamilyScope(t)
	all := registry.Families()
	if scope == nil {
		return all
	}
	var out []*registry.Family
	for _, f := range all {
		if scope[f.Name] != nil {
			out = append(out, f)
		}
	}
	return out
}

// lintReadsFamily reports whether a lint judges the family named.
func lintReadsFamily(t *testing.T, name string) bool {
	t.Helper()
	scope := lintFamilyScope(t)
	return scope == nil || scope[name] != nil
}

// lintEntries is the entries a lint judges: every registered entry, or
// those of the scope's families, in registration order.
func lintEntries(t *testing.T) []*registry.ProofEntry {
	t.Helper()
	scope := lintFamilyScope(t)
	all := registry.All()
	if scope == nil {
		return all
	}
	var out []*registry.ProofEntry
	for _, e := range all {
		if scope[e.Family().Name] != nil {
			out = append(out, e)
		}
	}
	return out
}

// lintReadsPath reports whether a lint reads the file or directory at
// path: with no scope every path, with one a path at or under a scoped
// family's directory.
func lintReadsPath(t *testing.T, path string) bool {
	t.Helper()
	reads, err := lintScopeReads(path)
	if err != nil {
		t.Fatal(err)
	}
	return reads
}

func lintScopeReads(path string) (bool, error) {
	scope, err := lintScope()
	if err != nil || scope == nil {
		return err == nil, err
	}
	dirs, err := lintScopeDirs()
	if err != nil {
		return false, err
	}
	abs, err := filepath.Abs(path)
	if err != nil {
		return false, err
	}
	for _, dir := range dirs {
		if abs == dir || strings.HasPrefix(abs, dir+string(filepath.Separator)) {
			return true, nil
		}
	}
	return false, nil
}

// lintWalkSkips reports whether a walk of a tree passes over path under
// the scope: a file outside the scoped families' directories, and a
// directory that neither lies in one nor holds one. A walk answers a
// skipped directory with filepath.SkipDir. With no scope a walk passes
// over nothing.
func lintWalkSkips(t *testing.T, path string, isDir bool) bool {
	t.Helper()
	if wholeCorpus(t) {
		return false
	}
	if lintReadsPath(t, path) {
		return false
	}
	if !isDir {
		return true
	}
	dirs, err := lintScopeDirs()
	if err != nil {
		t.Fatal(err)
	}
	abs, err := filepath.Abs(path)
	if err != nil {
		t.Fatal(err)
	}
	for _, dir := range dirs {
		if strings.HasPrefix(dir, abs+string(filepath.Separator)) {
			return false
		}
	}
	return true
}
