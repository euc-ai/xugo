package main

import (
	"os/exec"
	"strings"
	"testing"
)

// The file that stands in for gen_family's corpus.go imports each
// named family once; a family under an internal directory is linked
// through the package above it.
func TestCorpusSource(t *testing.T) {
	got := corpusSource([]string{"algebra/ring/ring", "real/tower/internal/eudoxus_slope", "real/tower/internal/nonneg_real"})
	want := "package main\n\nimport (\n" +
		"\t_ \"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring\"\n" +
		"\t_ \"github.com/euc-ai/xugo/library/proofs/real/tower\"\n" +
		")\n"
	if got != want {
		t.Errorf("corpusSource:\n%s\nwant:\n%s", got, want)
	}
}

// A build of gen_family that links one family renders that family's
// generated files as the build that links the corpus does: -check on a
// family of the tree, whose files the drift gates hold current, finds
// nothing stale and writes nothing.
func TestBootstrap_OneFamilyRendersItsFilesAsTheCorpusBuildDoes(t *testing.T) {
	if _, err := exec.LookPath("go"); err != nil {
		t.Skipf("go binary unavailable: %v", err)
	}
	out, err := exec.Command("go", "run", ".", "-dir", "nat_num/peano", "-check").CombinedOutput()
	if err != nil {
		t.Fatalf("gen_family_bootstrap -dir nat_num/peano -check: %v\n%s", err, out)
	}
	if !strings.Contains(string(out), "nat_num/peano: zz_typed_thms_gen.go is current") {
		t.Errorf("the run did not report peano's wrapper file current:\n%s", out)
	}
}
