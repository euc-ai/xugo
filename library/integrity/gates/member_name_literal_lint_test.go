// member_name_literal_lint_test.go — a member the code outside
// library/ names by a string is a registered member.
//
// The kernel, the prover and the engine cannot import the corpus, so
// where one of them cites a member — the elementarity bridge's lemmas,
// the reifier's congruences — it spells the member's registered name as
// a string, `<family>.<Name>`, and the proof's cite resolves it when a
// proof runs. A member that moves to another family keeps its key and
// changes that name; the build, the key gate and every lint of the
// chapters pass, and the stale string is met only by a replay of a
// member whose proof goes through the code that holds it.
//
// This gate reads every string literal of the module's Go outside
// library/, test files apart (a test serves the names of its own
// fixtures). A literal that is `<prefix>.<Name>` whole, its prefix the
// one some registered member's name carries, names a member, and the
// registry resolves it by the door the cite reads, registry.ByName. A
// name inside a longer literal — a help text's example, a message — is
// not read.
//
// Under XUGO_LINT_SCOPE the literals judged are those whose prefix is a
// scoped family's: a member moved out of a scoped family leaves its old
// name there.

package gates

import (
	"fmt"
	"go/scanner"
	"go/token"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/library/registry"
)

// memberNameShape is a registered member's name as a whole literal:
// the family's prefix, a dot, the member's name in upper camel case. A
// literal whose second part opens in lower case is a file's name
// ("module.go") as often as a helper lemma's, and is not read.
var memberNameShape = regexp.MustCompile(`^([a-z][a-z0-9_]*)\.([A-Z][A-Za-z0-9_]*)$`)

// _NameLiteral is a string literal of a Go file that has the shape of
// a member's name.
type _NameLiteral struct {
	name   string
	prefix string
	at     string
}

// memberNameLiterals is the string literals of src shaped as a
// member's name, in source order; at names each as <rel>:<line>.
func memberNameLiterals(rel string, src []byte) []_NameLiteral {
	fset := token.NewFileSet()
	var sc scanner.Scanner
	sc.Init(fset.AddFile(rel, fset.Base(), len(src)), src, nil, 0)
	var out []_NameLiteral
	for {
		pos, tok, lit := sc.Scan()
		if tok == token.EOF {
			return out
		}
		if tok != token.STRING {
			continue
		}
		text, err := strconv.Unquote(lit)
		if err != nil {
			continue
		}
		if m := memberNameShape.FindStringSubmatch(text); m != nil {
			out = append(out, _NameLiteral{name: text, prefix: m[1], at: fmt.Sprintf("%s:%d", rel, fset.Position(pos).Line)})
		}
	}
}

// unresolvedMemberNames is the literals whose prefix is a family's
// (judged[prefix]) and whose name resolve does not find, and how many
// literals carried such a prefix.
func unresolvedMemberNames(lits []_NameLiteral, judged map[string]bool, resolve func(string) bool) (stale []_NameLiteral, read int) {
	for _, l := range lits {
		if !judged[l.prefix] {
			continue
		}
		read++
		if !resolve(l.name) {
			stale = append(stale, l)
		}
	}
	return stale, read
}

// memberNamePrefixes is the prefix of every registered member's name
// whose family the lint judges.
func memberNamePrefixes(t *testing.T) map[string]bool {
	t.Helper()
	prefixes := map[string]bool{}
	for _, e := range lintEntries(t) {
		if prefix, _, ok := strings.Cut(e.Name, "."); ok {
			prefixes[prefix] = true
		}
	}
	return prefixes
}

func TestLintMemberNameLiteralsResolve(t *testing.T) {
	prefixes := memberNamePrefixes(t)
	resolve := func(name string) bool {
		_, ok := registry.ByName(name)
		return ok
	}
	var files, read int
	err := filepath.WalkDir(moduleRoot, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		name := d.Name()
		if d.IsDir() {
			if namesWalkPassesOver(moduleRoot, path, name) || path != moduleRoot && name == "library" {
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			return nil
		}
		src, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		rel, err := filepath.Rel(moduleRoot, path)
		if err != nil {
			return err
		}
		files++
		stale, n := unresolvedMemberNames(memberNameLiterals(filepath.ToSlash(rel), src), prefixes, resolve)
		read += n
		for _, l := range stale {
			t.Errorf("%s: %q names no registered member, and %q is the prefix of a family's members.\n"+
				"    The code outside library/ cites a member by its registered name, resolved only when a proof runs through this line: "+
				"a member that moved or was renamed leaves the string behind. `xugo query member <Name>` finds where it is now; spell that name here.",
				l.at, l.name, l.prefix)
		}
		return nil
	})
	if err != nil {
		t.Fatalf("walk: %v", err)
	}
	// A walk that read no member name read the wrong tree, or the
	// names are no longer whole literals and the gate judges nothing.
	if wholeCorpus(t) && (files == 0 || read == 0) {
		t.Fatalf("walked %d .go files under %q and read %d member names", files, moduleRoot, read)
	}
}

// The instrument: a whole literal with a family's prefix is read, and
// a comment, a longer literal, a file's name and a literal with another
// prefix are not.
func TestLintMemberNameLiterals_Instrument(t *testing.T) {
	src := []byte("package p\n" +
		"// \"fam.InAComment\" is not read.\n" +
		"const moved = \"fam.Moved\"\n" +
		"const held = `fam.Held`\n" +
		"const file = \"fam.go\"\n" +
		"const help = \"cite it as fam.InALongerLiteral\"\n" +
		"const other = \"proof.Fact\"\n")
	lits := memberNameLiterals("p/p.go", src)
	stale, read := unresolvedMemberNames(lits, map[string]bool{"fam": true}, func(name string) bool { return name != "fam.Moved" })
	if read != 2 {
		t.Errorf("read %d literals with the family's prefix, want 2 (%v)", read, lits)
	}
	if len(stale) != 1 || stale[0].name != "fam.Moved" || stale[0].at != "p/p.go:3" {
		t.Errorf("stale = %v, want fam.Moved at p/p.go:3", stale)
	}
}
