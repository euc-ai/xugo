package engine

// The replay of an emitted member as emitted: the text EmitSection
// renders is compiled in a scratch package beside this one and its
// Build is run under a fresh corpus env, so a rendering is checked by
// the compiler and the kernel, never by eye. A test emits into a
// scratch family of its own (emitScratchFamily), where every dependency
// is an import and nothing of a chapter's is in reach.

import (
	"context"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"reflect"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/stretchr/testify/require"
)

// emitScratchFamily is the family path a member is emitted into for a
// replay as emitted: its last segment is the scratch package's name.
func emitScratchFamily(pkg string) string { return "zz_emit/" + pkg }

// emitInto renders section 0 of s into emitScratchFamily(pkg) under
// Build_<name>, checking the source parses, and returns it.
func emitInto(t *testing.T, e *Engine, s *Session, pkg, name string) string {
	t.Helper()
	require.True(t, s.sections[0].root.Proved(), "section 0 is proved")
	out, err := e.EmitSection(&EmitSectionRequest{
		SessionID: s.ID, Section: 0, FuncName: "Build_" + name, Family: emitScratchFamily(pkg), IncludePrior: []int{},
	})
	require.NoError(t, err)
	parsesAsGo(t, out.Go)
	return out.Go
}

// replayEmitted queues src for the compile-and-replay batch TestMain runs
// after the selected tests pass. Each member keeps its own package, and
// its replay a frontier the other queued members are left out of: no
// other fixture's statement enters its trust boundary.
func replayEmitted(t *testing.T, pkg, name, src string) {
	t.Helper()
	replayEmittedUnder(t, ".", pkg, name, src)
}

// replayEmittedWithPhantoms is replayEmitted for a member whose
// signature names the phantom of a type a chapter mints: phantoms is
// the Go file declaring it in the scratch package, as the generated
// wrapper file of the family the member lands in aliases it from its
// owner.
func replayEmittedWithPhantoms(t *testing.T, pkg, name, src, phantoms string) {
	t.Helper()
	replayEmittedUnder(t, ".", pkg, name, src)
	emittedReplays[len(emittedReplays)-1].phantoms = phantoms
}

// replayEmittedUnder is replayEmitted with the scratch package under
// parent, a directory given relative to this one: a member that reads
// an internal chapter compiles only inside that chapter's tree.
func replayEmittedUnder(t *testing.T, parent, pkg, name, src string) {
	t.Helper()
	if !strings.HasPrefix(src, "package "+pkg+"\n") {
		t.Fatalf("the member is not emitted into the scratch package %s:\n%s", pkg, src)
	}
	for _, r := range emittedReplays {
		if r.pkg == pkg {
			t.Fatalf("the scratch package %s is queued by %s already: the queued members are replayed in one process, which declares a family once", pkg, r.test)
		}
	}
	emittedReplays = append(emittedReplays, _EmittedReplay{test: t.Name(), parent: parent, pkg: pkg, name: name, src: src})
}

type _EmittedReplay struct {
	test, parent, pkg, name, src string
	// phantoms is the scratch package's phantoms.go, "" for none.
	phantoms string
}

var emittedReplays []_EmittedReplay

// replayEmittedBatch compiles queued, each member in its scratch
// package, and replays them a round to a process: the test of one more
// scratch package, which imports the round's members, so the corpus is
// registered and the bundles are warmed once for the round. A failure
// fails the package even though the rendering assertions have already
// finished.
func replayEmittedBatch(queued []_EmittedReplay) error {
	if len(queued) == 0 {
		return nil
	}
	rounds, err := emittedRounds(queued)
	if err != nil {
		return err
	}
	enginePkg := reflect.TypeFor[Engine]().PkgPath()
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Minute)
	defer cancel()
	for _, round := range rounds {
		var imports, members, sources strings.Builder
		for _, r := range round {
			dir, err := os.MkdirTemp(r.parent, "zz_emit_"+r.pkg+"_")
			if err != nil {
				return fmt.Errorf("%s: create replay package: %w", r.test, err)
			}
			defer os.RemoveAll(dir)
			files := map[string]string{
				"member.go": r.src,
				"family.go": fmt.Sprintf("package %s\n\nimport \"github.com/euc-ai/xugo/library/registry\"\n\nvar family = registry.NewFamily(%q, nil)\n",
					r.pkg, emitScratchFamily(r.pkg)),
			}
			if r.phantoms != "" {
				files["phantoms.go"] = r.phantoms
			}
			for file, content := range files {
				if err := os.WriteFile(filepath.Join(dir, file), []byte(content), 0o644); err != nil {
					return fmt.Errorf("%s: write replay package: %w", r.test, err)
				}
			}
			fmt.Fprintf(&imports, "\t_ %q\n", path.Join(enginePkg, filepath.ToSlash(dir)))
			fmt.Fprintf(&members, "\t%q,\n", r.pkg+"."+r.name)
			fmt.Fprintf(&sources, "\n--- %s (%s): ---\n%s", r.test, dir, r.src)
		}
		driver, err := os.MkdirTemp(".", "zz_emit_replay_")
		if err != nil {
			return fmt.Errorf("create the replay package: %w", err)
		}
		defer os.RemoveAll(driver)
		test := fmt.Sprintf(replayEmittedTest, imports.String(), members.String())
		if err := os.WriteFile(filepath.Join(driver, "replay_test.go"), []byte(test), 0o644); err != nil {
			return fmt.Errorf("write the replay package: %w", err)
		}
		out, err := exec.CommandContext(ctx, "go", "test", "-count=1", "-timeout", "10m", "-run", "^TestReplayEmitted$",
			"./"+filepath.ToSlash(driver)).CombinedOutput()
		if err != nil {
			return fmt.Errorf("emitted members do not compile and replay: %w\n%s\n%s", err, out, sources.String())
		}
		fmt.Printf("emitted-member replay (%d of %d fixtures):\n%s", len(round), len(queued), out)
	}
	return nil
}

// emittedRounds cuts the queued members into rounds no two members of
// which state one statement: the registry holds one entry to a
// statement, so two fixtures that prove one goal two ways are
// registered by processes apart. A member goes to the first round that
// holds none of the keys its entries are emitted under.
func emittedRounds(queued []_EmittedReplay) ([][]_EmittedReplay, error) {
	var rounds [][]_EmittedReplay
	var held []map[string]bool
	for _, r := range queued {
		file, err := parser.ParseFile(token.NewFileSet(), "member.go", r.src, 0)
		if err != nil {
			return nil, fmt.Errorf("%s: the emitted member does not parse: %w\n%s", r.test, err, r.src)
		}
		var keys []string
		ast.Inspect(file, func(n ast.Node) bool {
			field, ok := n.(*ast.KeyValueExpr)
			if !ok {
				return true
			}
			name, ok := field.Key.(*ast.Ident)
			if !ok || name.Name != "Key" {
				return true
			}
			if lit, ok := field.Value.(*ast.BasicLit); ok && lit.Kind == token.STRING {
				key, err := strconv.Unquote(lit.Value)
				if err != nil {
					panic(fmt.Sprintf("%s: a string literal the parser read does not unquote: %s", r.test, lit.Value))
				}
				keys = append(keys, key)
			}
			return true
		})
		i := slices.IndexFunc(held, func(round map[string]bool) bool {
			return !slices.ContainsFunc(keys, func(key string) bool { return round[key] })
		})
		if i < 0 {
			i = len(rounds)
			rounds = append(rounds, nil)
			held = append(held, map[string]bool{})
		}
		rounds[i] = append(rounds[i], r)
		for _, key := range keys {
			held[i][key] = true
		}
	}
	return rounds, nil
}

// replayEmittedTest is the test of the scratch package that imports a
// round's members: each member found by its registered name, built
// under a seed env wired as the corpus replay wires one — the bundles
// installed and warmed under the trust frontier, every other registered
// entry served by name as a trusted dep is, its statement settled at
// the frontier, a card as its axiom — and forced with that frontier;
// the member's own proof is the one that runs, and its certificate is
// held to the member's statement. To one member the families of the
// round's other members are not there: their entries state nothing at
// its frontier and no name of theirs is served, as in a process that
// registered the member alone. The bundles are warmed at the frontier
// no queued family has a part in.
const replayEmittedTest = `package zz_emit_replay

import (
	"context"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext/prop"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/library/serve"
	"github.com/euc-ai/xugo/prover/proof"

%s)

var members = []string{
%s}

func TestReplayEmitted(t *testing.T) {
	queued := map[*registry.Family]bool{}
	var entries []*registry.ProofEntry
	for _, name := range members {
		member, ok := registry.ByName(name)
		if !ok {
			t.Fatalf("the emitted member %%s is not registered under its name", name)
		}
		entries = append(entries, member)
		queued[member.Family()] = true
	}
	ctx := context.Background()
	serve.InstallProofPolicy()
	serve.InstallNatBundle()
	serve.InstallRealBundle()
	serve.InstallIntBundle()
	serve.InstallStructureRingBundle()
	serve.InstallChaseBundle()
	serve.InstallRecordNormal()
	corpus := func(s core.Prop) bool {
		for _, e := range registry.EntriesStating(s) {
			if !queued[e.Family()] {
				return true
			}
		}
		return false
	}
	if _, err := serve.WarmBundles(ctx, corpus); err != nil {
		t.Fatalf("warming the bundles: %%v", err)
	}
	for _, member := range entries {
		t.Run(member.Name, func(t *testing.T) {
			apart := func(e *registry.ProofEntry) bool {
				return e == member || queued[e.Family()] && e.Family() != member.Family()
			}
			boundary := func(s core.Prop) bool {
				for _, e := range registry.EntriesStating(s) {
					if !apart(e) {
						return true
					}
				}
				return false
			}
			env := serve.NewSeedEnv()
			env.LibraryResolver = func(name string) (proof.Thm, bool) {
				e, ok := registry.ByName(name)
				if !ok {
					e, ok = registry.ByServesAs(name)
				}
				if !ok || apart(e) {
					return nil, false
				}
				if e.ServedAsAxiom() {
					return serve.EntryAxiom(e), true
				}
				stated := core.Promise(e.Statement().Prop, func(core.Forcer) core.ThmCert {
					panic("the replay trusts every registered statement, so no dependency is built: " + e.Name)
				})
				cert, _ := core.ForceWithBoundary(ctx, stated, boundary)
				return cert, true
			}
			env.Scope = proof.NewProofScope(core.PropKey(member.Key))
			top, built := member.Build.Fn(env)
			for _, s := range built.SectionThms() {
				core.ForceWithBoundary(ctx, s, boundary)
			}
			cert, _ := core.ForceWithBoundary(ctx, top, boundary)
			if says, _ := prop.Normalize(cert); !member.Statement().Normalized().AlphaEquals(says) {
				t.Fatalf("the member's proof yields a certificate of %%s, which is not the member's statement %%s",
					prop.PrintProp(says), prop.PrintProp(member.Statement().Normalized()))
			}
		})
	}
}
`

// TestEmitSection_ReplayFailsAtTheMemberThatDoesNotClose: the replay
// runs each queued member's own proof and fails at the one that does
// not prove its statement. Two members state one statement under two
// keys, so one round holds both, and the second's proof is cut short
// of its closing step: the replay fails at the second, on its open
// goal, and the first is proved.
func TestEmitSection_ReplayFailsAtTheMemberThatDoesNotClose(t *testing.T) {
	e, s := boundSession(t, "sets/set_order")
	addTextGoal(t, s, "∀s t:set(num). s = t ⇒ t ⊆ s")
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "intro"})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "simp_with", WithLemmas: []LemmaWithSpec{{Key: "set_order.SubsetAntisymEq"}}})
	applyOnSoleGoal(t, e, s.ID, TacticReq{Type: "expand"})
	proved := emitInto(t, e, s, "zzproved", "ZzProved")

	const key, closing = "\tKey:  \"", "\t\t\t\tBasic(),\n"
	for _, part := range []string{"package zzproved\n", "ZzProved", key, closing} {
		require.Contains(t, proved, part, "--- source: ---\n%s", proved)
	}
	cut := strings.NewReplacer("package zzproved\n", "package zzcut\n", "ZzProved", "ZzCut", key, key+"zzcut_", closing, "").Replace(proved)

	err := replayEmittedBatch([]_EmittedReplay{
		{test: t.Name(), parent: ".", pkg: "zzproved", name: "ZzProved", src: proved},
		{test: t.Name(), parent: ".", pkg: "zzcut", name: "ZzCut", src: cut},
	})
	require.Error(t, err, "the replay passes a member whose proof is cut short")
	require.Contains(t, err.Error(), "--- FAIL: TestReplayEmitted/zzcut.ZzCut")
	require.Contains(t, err.Error(), "block ended with 1 open goal(s)")
	require.NotContains(t, err.Error(), "--- FAIL: TestReplayEmitted/zzproved.ZzProved")
}
