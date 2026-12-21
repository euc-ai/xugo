package prooflink

import (
	"bytes"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/require"
)

func TestDeclarationsKeepPositionsAndInitialization(t *testing.T) {
	src := []byte(`package chapter
var a = Add(Entry{Build: family.Theorem(headline(), func() {
	use(imported.Handle)
}, section...)})
var b = Add(Entry{Build: family.Sections("b", named)})
var c = Add(Entry{Build: structure.Law("c", func(){ do() })})
var d = Add(Entry{Build: family.Theorem("d", makeBody())})
var e = Add(Entry{Build: view.Law("e", anotherLaw)})
var f = family.Theorem("f", named)
var g = Add(Entry{Build: family.Card("g", "story")})
`)
	got, err := declarations("chapter.go", src)
	require.NoError(t, err)
	_, err = parser.ParseFile(token.NewFileSet(), "chapter.go", got, 0)
	require.NoError(t, err)
	require.Equal(t, bytes.Count(src, []byte("\n")), bytes.Count(got, []byte("\n")))
	require.Contains(t, string(got), "family.DeclareTheorem(headline(), func(){if false { _ = func() {\n\tuse(imported.Handle)\n} }}, section...)")
	require.Contains(t, string(got), "family.DeclareSections")
	require.Contains(t, string(got), "structure.DeclareLaw")
	require.True(t, bytes.HasSuffix(got, src[bytes.Index(src, []byte("var d")):]))
}

func TestWorkerPartitionAndStaleInputs(t *testing.T) {
	root, work := t.TempDir(), t.TempDir()
	for _, dir := range []string{"core", "engine", "ext", "prover", "utils"} {
		require.NoError(t, os.Mkdir(filepath.Join(root, dir), 0755))
	}
	write := func(path, text string) {
		require.NoError(t, os.WriteFile(path, []byte(text), 0644))
	}
	write(filepath.Join(root, "go.mod"), "module fixture")
	write(filepath.Join(root, "go.sum"), "")
	a := filepath.Join(root, "library", "proofs", "a")
	b := filepath.Join(a, "b")
	c := filepath.Join(a, "c")
	src := "package p\nvar a = Entry{Build: family.Theorem(statement, named)}\n"
	for _, dir := range []string{a, b, c} {
		require.NoError(t, os.MkdirAll(dir, 0755))
		write(filepath.Join(dir, "entry.go"), src)
		write(filepath.Join(dir, "ignored_test.go"), src)
	}
	write(filepath.Join(a, "more.go"), src)
	write(filepath.Join(a, "cache.cnf.pb"), "blob")
	o, err := Generate(root, work)
	require.NoError(t, err)
	require.Len(t, o.Replace, 4)
	file := filepath.Join(work, "overlay.json")
	stamp, err := o.Snapshot(root)
	require.NoError(t, err)
	write(file+".inputs", stamp)
	require.NoError(t, o.Write(file))
	base, err := Read(root, file)
	require.NoError(t, err)
	want := [][]string{{a}, {b, c}}
	for _, selection := range [][]string{{a, b, c}, {c, b, a}} {
		batches, err := base.Batches(selection, int64(2*len(src)))
		require.NoError(t, err)
		require.Equal(t, want, batches)
	}
	_, err = base.Batches([]string{a, a}, 1)
	require.Error(t, err)
	_, err = base.Batches([]string{a}, 0)
	require.Error(t, err)
	one, err := base.Batches([]string{a}, 1)
	require.NoError(t, err)
	require.Equal(t, [][]string{{a}}, one)
	worker := base.WithBodies([]string{a})
	require.Len(t, worker.Replace, 2)
	require.Contains(t, worker.Replace, filepath.Join(b, "entry.go"))
	require.Len(t, base.Replace, 4)
	write(filepath.Join(a, "a.proof.pb"), "kernel programs")
	require.NoError(t, base.Verify(root, file))
	for _, path := range []string{filepath.Join(a, "more.go"), filepath.Join(a, "cache.cnf.pb"), base.Replace[filepath.Join(b, "entry.go")]} {
		data, err := os.ReadFile(path)
		require.NoError(t, err)
		write(path, "stale")
		require.ErrorContains(t, base.Verify(root, file), "stale")
		write(path, string(data))
	}
}
