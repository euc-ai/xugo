package gates

import (
	"bufio"
	"go/parser"
	"go/token"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/euc-ai/xugo/prover/proof"
)

func TestChapterBatch(t *testing.T) {
	const name = "TestLintClaimParse"
	for _, tc := range []struct {
		run, skip string
		want      []string
	}{
		{"^TestLintClaimParse$", "", []string{name}},
		{"^TestLintClaim(Parse|VarScope|PartsByWidth)$", "Parts", []string{name, "TestLintClaimVarScope"}},
		{"TestLint/part", "", []string{name}},
	} {
		if got := chapterBatch(name, tc.run, tc.skip); !slices.Equal(got, tc.want) {
			t.Errorf("run %q skip %q: got %v, want %v", tc.run, tc.skip, got, tc.want)
		}
	}
}

func TestChapterWalkKeepsSiblingsAndResolvesLaterImports(t *testing.T) {
	path := func(file string) string { return filepath.Join(corpusRoot, file) }
	caller, first, other, last := path("a/use.go"), path("z/a.go"), path("z/nested/x.go"), path("z/z.go")
	groups := chapterGroups([]string{caller, first, other, last})
	if !reflect.DeepEqual(groups, [][]string{{caller}, {first, last}, {other}}) {
		t.Fatalf("package order and membership: %v", groups)
	}
	sources := map[string][]byte{
		caller: []byte("package a\nimport term \"" + chapterImportPrefix + "z\"\nfunc f(){a.Have(\"a\",term.Word,nil)}"),
		first:  []byte("package z\nconst Word = base + \"x\""),
		other:  []byte("package nested\nconst Word = 1"),
		last:   []byte("package z\nconst base = \"a\""),
	}
	read := func() []assembledSite {
		index := map[string]map[string]string{}
		for _, files := range groups {
			indexChapterConsts(index, files, sources)
		}
		fset := token.NewFileSet()
		af, err := parser.ParseFile(fset, caller, sources[caller], parser.SkipObjectResolution)
		if err != nil {
			t.Fatal(err)
		}
		return chapterAssemblies(fset, af, sources[caller], caller, nil, nil, index)
	}
	if sites := read(); len(sites) != 1 || sites[0].text != "term.Word" || sites[0].line != 3 {
		t.Fatalf("imported const: %v", sites)
	}
	delete(sources, last)
	if sites := read(); len(sites) != 0 {
		t.Fatalf("another snapshot supplied a missing sibling: %v", sites)
	}
}

func TestBaseBlobFraming(t *testing.T) {
	reader := bufio.NewReader(strings.NewReader("base:gone missing\nid blob 0\n\nid blob 3\na\nb\n"))
	for _, want := range [][]byte{nil, {}, []byte("a\nb")} {
		if got, err := readBaseBlob(reader); err != nil || !reflect.DeepEqual(got, want) {
			t.Fatalf("read %q, %v, want %q", got, err, want)
		}
	}
	for _, bad := range []string{"", "id tree 0\n", "id blob -1\n", "id blob 2\na", "id blob 1\nab"} {
		if _, err := readBaseBlob(bufio.NewReader(strings.NewReader(bad))); err == nil {
			t.Errorf("accepted %q", bad)
		}
	}
}

func TestBlobChecksKeepFindingsWithTheirRule(t *testing.T) {
	var checks blobChecks
	checks.check("fixture", &proof.CNFCache{
		ExactKeys:  map[string]string{"exact": "missing"},
		MemberRows: map[string]*proof.RowList{"member": {Certificates: []string{"missing"}, Plans: []string{"plan"}}},
	})
	if checks.exactKeys.checked != 1 || len(checks.exactKeys.findings) != 1 || checks.memberRows.checked != 1 || len(checks.memberRows.findings) != 3 || checks.certificates.checked != 0 || len(checks.certificates.findings) != 0 {
		t.Fatalf("a dangling exact key, an unrecorded member and two missing rows should be reported separately: %+v", checks)
	}
}
