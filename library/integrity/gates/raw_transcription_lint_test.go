// raw_transcription_lint_test.go — A PROOF LANDS CURATED. `emit-section`
// writes a session's steps as the session took them: a hypothesis no Go
// value names is `ResidentHyp(ctx.MakePropText("…"))`, located by its
// restated text; an asserted branch is `AssertStep(…)`; a dropped
// hypothesis is `Clear(…)`; a hypothesis grounded in place is
// `GroundHyp(…)` or `SpecializeResident(…)`. That is the transcription of
// the session that found the proof. The prover file's Phase 2 re-spells
// it as mathematics before it lands: each claim is the text of a Have, a
// Suffices or an Obtain; each premise is a handle (a verb's result, a
// Given's parameter, `a.Hyp` where no verb returns the fact); a close
// reads only the premises its `By` lists, so nothing is cleared, and a
// ∀-fact is read at its witnesses by `h.At(w…)`. A proof file that calls
// one of these names has a part that was never curated, however well it
// replays, and this lint names the call. There is no allowlist: no landed
// proof calls them.

package gates

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"slices"
	"strings"
	"testing"
)

// rawTranscriptionCalls are the prover/proof names whose call is the
// emitter's transcription of a session step and never a curated
// proof's: each one names a hypothesis by restating it, or keeps the
// context's books by hand.
var rawTranscriptionCalls = []string{
	"MakePropText",
	"ResidentHyp",
	"AssertStep",
	"Clear",
	"GroundHyp",
	"GroundHypKeep",
	"SpecializeResident",
	"SpecializeResidentKeep",
}

// rawTranscriptionSites lists every call in af to a name of
// rawTranscriptionCalls — bare (`Clear(h)`), through a package
// (`proof.Clear(h)`) or as a method (`ctx.MakePropText("…")`) — and how
// many calls af holds in all.
func rawTranscriptionSites(fset *token.FileSet, af *ast.File) (sites []string, calls int) {
	ast.Inspect(af, func(n ast.Node) bool {
		call, ok := n.(*ast.CallExpr)
		if !ok {
			return true
		}
		calls++
		var name string
		switch fun := call.Fun.(type) {
		case *ast.Ident:
			name = fun.Name
		case *ast.SelectorExpr:
			name = fun.Sel.Name
		}
		if slices.Contains(rawTranscriptionCalls, name) {
			sites = append(sites, fset.Position(call.Pos()).String()+": "+name)
		}
		return true
	})
	return sites, calls
}

func TestLintNoRawTranscription(t *testing.T) {
	// The negative control: every name, in each spelling, is found once.
	const bad = `package x
func f(a *Argument, ctx *Script, h Fact) {
	a.Do(AssertStep(ctx.MakePropText("p"), Case("c", By(ResidentHyp(a.Ctx().MakePropText("q"))))))
	a.Do(proof.Clear(h), GroundHyp(h, w), GroundHypKeep(h, w))
	a.Do(SpecializeResident(h), SpecializeResidentKeep(h), Clear(h))
	a.Do(h.Rw(), By(h))
}
`
	badSet := token.NewFileSet()
	af, err := parser.ParseFile(badSet, "bad.go", bad, 0)
	if err != nil {
		t.Fatal(err)
	}
	sites, _ := rawTranscriptionSites(badSet, af)
	if len(sites) != 10 {
		t.Fatalf("negative control: want 10 sites, got %d: %v", len(sites), sites)
	}
	declared := proverDeclaredNames(t)
	for _, name := range rawTranscriptionCalls {
		if !declared[name] {
			t.Errorf("%s is not declared in %s — renamed? the lint would no longer see its calls", name, proverSourceDir)
		}
	}

	checkChapters(t)
}

// proverDeclaredNames is every function and method name prover/proof
// declares outside its tests.
func proverDeclaredNames(t *testing.T) map[string]bool {
	t.Helper()
	fset := token.NewFileSet()
	pkgs, err := parser.ParseDir(fset, proverSourceDir, func(fi os.FileInfo) bool {
		return !strings.HasSuffix(fi.Name(), "_test.go")
	}, 0)
	if err != nil {
		t.Fatalf("parse %s: %v", proverSourceDir, err)
	}
	names := map[string]bool{}
	for _, pkg := range pkgs {
		for _, file := range pkg.Files {
			for _, decl := range file.Decls {
				if fn, ok := decl.(*ast.FuncDecl); ok {
					names[fn.Name.Name] = true
				}
			}
		}
	}
	return names
}

func lintNoRawTranscription(t *chapterRule) {

	calls := 0

	t.visit = func(pkg *chapterPackage) {
		fset := pkg.fset
		for _, path := range pkg.files {
			sites, n := rawTranscriptionSites(fset, pkg.asts[path])
			calls += n
			for _, site := range sites {
				t.Errorf("%s — the emitter's transcription of a session step, not a curated proof: "+
					"state the claim as the text of a Have, name each premise by its handle "+
					"(a verb's result, Given, a.Hyp), and let the close's By list what it reads "+
					"(.claude/agents/xugo-prover.md, Phase 2)", site)
			}
		}
	}
	t.finish = func(t *testing.T) {
		if wholeCorpus(t) && calls == 0 {
			t.Fatalf("no call read in any proof file — the reader broke, the gate is vacuous")
		}
	}
}
