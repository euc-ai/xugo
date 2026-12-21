// name_lint_test.go — the names a change hands to a different theorem.
//
// A registered name is the corpus's citation surface: the recorded
// dependencies and a card's `Deps`, `By` premises, session
// `with_lemmas` keys and typed wrappers all
// reach a theorem through it, and nothing else checks what they reach.
// Two entries with the same typed wrapper signature are
// interchangeable to the compiler, so a name re-pointed at a
// DIFFERENT theorem — the recast that renamed FiniteInductStrong's
// theorem to FiniteInductFresh and handed the vacated name to the
// door's weaker principle — builds, vets and lints green. Inside the
// tree the replay of the citers' scope checks every cite; a citer on a
// branch cut before the change is reached by no replay until that
// branch merges.
//
// The report reads the (name, key) pairs every proof file declared at
// a BASE commit (HEAD, or XUGO_GATE_BASE) and compares them with the
// registry this tree links. A name whose key changed while its OLD key
// is still registered under ANOTHER name is listed: the theorem
// survived under a new name and its old name was reused. Re-pointing is
// allowed (chapter_constitution.md §"Inventory and names"); the list is
// what a later merge searches the incoming branch for. A name whose key
// changed because its own statement changed (the old key is gone) is an
// ordinary restatement, checked by the citers' replay, and not listed.
package gates

import (
	"bufio"
	"bytes"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"io"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/library/registry"
)

// declaredNameKeys reads every `Name: "…"` / `Key: "…"` pair a Go
// source declares in one composite literal — an entry literal's two
// identity fields. Door literals mint derived entries without a Key
// line and are not read; the hand entries the gate exists for spell
// both. Names are unqualified, as the literal spells them.
func declaredNameKeys(src []byte, file string) (map[string]string, error) {
	af, err := parser.ParseFile(token.NewFileSet(), file, src, 0)
	if err != nil {
		return nil, err
	}
	return declaredNameKeysIn(af), nil
}

// declaredNameKeysIn is declaredNameKeys of a parsed file.
func declaredNameKeysIn(af *ast.File) map[string]string {
	out := map[string]string{}
	ast.Inspect(af, func(n ast.Node) bool {
		cl, ok := n.(*ast.CompositeLit)
		if !ok {
			return true
		}
		var name, key string
		for _, elt := range cl.Elts {
			kv, ok := elt.(*ast.KeyValueExpr)
			if !ok {
				continue
			}
			id, ok := kv.Key.(*ast.Ident)
			if !ok {
				continue
			}
			lit, ok := kv.Value.(*ast.BasicLit)
			if !ok || lit.Kind != token.STRING {
				continue
			}
			v, err := strconv.Unquote(lit.Value)
			if err != nil {
				continue
			}
			switch id.Name {
			case "Name":
				name = v
			case "Key":
				key = v
			}
		}
		if name != "" && key != "" && !strings.HasPrefix(key, registry.UnmintedKeyPrefix) {
			out[name] = key
		}
		return true
	})
	return out
}

// walkBase reads the selected files in package order. Git answers in
// request order, so a missing file consumes its own header and no bytes.
func walkBase(t *testing.T, repo, base string, groups [][]string, visit func([]string, map[string][]byte)) {
	t.Helper()
	var specs bytes.Buffer
	for _, files := range groups {
		for _, f := range files {
			abs, err := filepath.Abs(f)
			if err != nil {
				t.Fatal(err)
			}
			rel, err := filepath.Rel(repo, abs)
			if err != nil {
				t.Fatal(err)
			}
			if strings.ContainsAny(rel, "\r\n") {
				t.Fatalf("cat-file cannot read a path containing a newline: %q", rel)
			}
			specs.WriteString(base + ":" + filepath.ToSlash(rel) + "\n")
		}
	}
	cmd := exec.Command("git", "-C", repo, "cat-file", "--batch")
	cmd.Stdin = &specs
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	defer func() {
		out.Close()
		if err := cmd.Wait(); err != nil {
			t.Errorf("git cat-file --batch: %v: %s", err, strings.TrimSpace(stderr.String()))
		}
	}()
	reader := bufio.NewReader(out)
	for _, files := range groups {
		sources := map[string][]byte{}
		for _, file := range files {
			src, err := readBaseBlob(reader)
			if err != nil {
				t.Fatalf("git cat-file --batch: %s:%s: %v", base, file, err)
			}
			if src != nil {
				sources[file] = src
			}
		}
		visit(files, sources)
	}
}

func readBaseBlob(r *bufio.Reader) ([]byte, error) {
	header, err := r.ReadString('\n')
	if err != nil {
		return nil, err
	}
	if strings.HasSuffix(header, " missing\n") {
		return nil, nil
	}
	fields := strings.Fields(header)
	if len(fields) != 3 || fields[1] != "blob" {
		return nil, fmt.Errorf("unexpected header %q", header)
	}
	size, err := strconv.Atoi(fields[2])
	if err != nil || size < 0 {
		return nil, fmt.Errorf("bad size in %q", header)
	}
	content := make([]byte, size)
	if _, err := io.ReadFull(r, content); err != nil {
		return nil, err
	}
	if nl, err := r.ReadByte(); err != nil || nl != '\n' {
		return nil, fmt.Errorf("no newline after %d bytes", size)
	}
	return content, nil
}

// envGateBase names the git ref the gates that compare the tree against
// a commit read — this one and the claim-text gate; HEAD when unset.
// `master` compares a branch against the trunk.
const envGateBase = "XUGO_GATE_BASE"

// gateBase is the repository root and the base commit a comparing gate
// reads, from envGateBase; the gate is skipped where git or a checkout
// is missing, and fails where the ref names no commit.
func gateBase(t *testing.T) (repo, base string) {
	t.Helper()
	if _, err := exec.LookPath("git"); err != nil {
		t.Skip("git is not on PATH — the gate compares the tree against a commit")
	}
	base = os.Getenv(envGateBase)
	if base == "" {
		base = "HEAD"
	}
	repoOut, err := exec.Command("git", "rev-parse", "--show-toplevel").Output()
	if err != nil {
		t.Skipf("not inside a git checkout: %v", err)
	}
	repo = strings.TrimSpace(string(repoOut))
	if out, err := exec.Command("git", "-C", repo, "rev-parse", "--verify", base+"^{commit}").CombinedOutput(); err != nil {
		t.Fatalf("%s=%q names no commit: %s", envGateBase, base, strings.TrimSpace(string(out)))
	}
	return repo, base
}

func TestLintRepointedNames(t *testing.T) {
	repo, base := gateBase(t)

	famByDir := claimFamilyByDir()
	type finding struct {
		name, oldKey, newKey, occupant, file string
	}
	var findings []finding
	compared := 0
	walkBase(t, repo, base, chapterGroups(chapterProofFiles(t)), func(files []string, sources map[string][]byte) {
		for _, f := range files {
			src, ok := sources[f]
			if !ok {
				continue
			}
			af, err := parser.ParseFile(token.NewFileSet(), f, src, parser.SkipObjectResolution)
			if err != nil {
				t.Logf("%s at %s does not parse (%v) — skipped", chapterRel(f), base, err)
				continue
			}
			declared := declaredNameKeysIn(af)
			fam := famByDir[path.Dir(filepath.ToSlash(f))]
			if fam == nil {
				continue
			}
			prefix := path.Base(fam.Name) + "."
			for short, oldKey := range declared {
				name := prefix + short
				entry, ok := registry.ByName(name)
				if !ok {
					continue // the name is gone: a rename or a retirement, no citer resolves it
				}
				compared++
				if entry.Key == oldKey {
					continue
				}
				occupant, live := registry.ByKey(oldKey)
				if !live || occupant.Name == name {
					continue // the theorem itself moved key: a restatement, the citers' replay checks it
				}
				findings = append(findings, finding{name: name, oldKey: oldKey, newKey: entry.Key, occupant: occupant.Name, file: chapterRel(f)})
			}
		}
	})
	sort.Slice(findings, func(i, j int) bool { return findings[i].name < findings[j].name })
	for _, x := range findings {
		t.Logf("re-pointed: %s: registered name %s pointed at %s at %s and now resolves to %s, while %s is registered as %s — "+
			"a cite of %s on a branch cut before this change compiles against the new statement: "+
			"say so in the landing, and search a branch merged after it for cites of %s",
			x.file, x.name, x.oldKey, base, x.newKey, x.oldKey, x.occupant, x.name, x.name)
	}
	t.Logf("%d registered names compared against %s; %d re-pointed", compared, base, len(findings))
}

// TestDeclaredNameKeysReadsAnEntryLiteral pins the source reader on the
// two literal shapes the corpus writes: a bare entry and a typed
// wrapper around one, beside a door literal with no Key line.
func TestDeclaredNameKeysReadsAnEntryLiteral(t *testing.T) {
	src := []byte(`package x

var A = family.Add(registry.ProofEntry{
	Name: "Alpha",
	Key:  "prop_0000000000000001",
})

var B = betaThm{family.Add(registry.ProofEntry{
	Name: "Beta",
	Key:  "prop_0000000000000002",
})}

var Unminted = family.Add(registry.ProofEntry{
	Name: "Gamma",
	Key:  "` + registry.UnmintedKeyPrefix + `x",
})

var D = family.DefineData(registry.DataEntry{Name: "List"})
`)
	got, err := declaredNameKeys(src, "x.go")
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]string{"Alpha": "prop_0000000000000001", "Beta": "prop_0000000000000002"}
	if len(got) != len(want) {
		t.Fatalf("got %v, want %v", got, want)
	}
	for k, v := range want {
		if got[k] != v {
			t.Errorf("%s: got %q, want %q", k, got[k], v)
		}
	}
}
