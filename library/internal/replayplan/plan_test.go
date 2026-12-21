package replayplan

import (
	"maps"
	"slices"
	"strings"
	"testing"

	"github.com/stretchr/testify/require"
)

func fixture() Snapshot {
	s := Snapshot{Version: 1, Shared: map[string]string{"shared.go": "hash"}, Members: map[string]Member{}, Roots: map[string][]string{"arith": {"root"}}}
	for name, deps := range map[string][]string{"a": nil, "b": {"a"}, "c": {"b"}, "root": nil, "user": nil, "independent": nil} {
		m := Member{Family: "f", Key: name, Statement: name, Deps: deps}
		if name == "user" {
			m.Capabilities = []string{"arith"}
		}
		s.Members[name] = m
	}
	return s
}

func TestCompareEditsAndUndo(t *testing.T) {
	for _, tc := range []struct {
		name, member string
		edit         func(*Member)
		want         string
	}{
		{"isolated", "a", func(m *Member) { m.Body = "changed" }, "a"},
		{"binder order", "a", func(m *Member) { m.Statement = "same key, new order" }, "a b"},
		{"capability root", "root", func(m *Member) { m.Statement = "different" }, "root user"},
		{"old reach", "b", func(m *Member) { m.Deps = nil }, "b c"},
		{"unfold", "a", func(m *Member) { m.Opens = []string{"root"} }, "a b c"},
		{"capability", "a", func(m *Member) { m.Capabilities = []string{"arith"} }, "a b c"},
		{"denial", "b", func(m *Member) { m.Denied = []string{"arith"} }, "b c"},
		{"definition", "a", func(m *Member) { m.Definition = true }, "a b c independent root user"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			old, now := fixture(), fixture()
			m := now.Members[tc.member]
			tc.edit(&m)
			now.Members[tc.member] = m
			for _, p := range []Plan{Compare(old, now), Compare(now, old)} {
				require.Equal(t, tc.want, strings.Join(slices.Sorted(maps.Keys(p.Selected)), " "))
			}
			require.Empty(t, Compare(old, fixture()).Selected)
		})
	}
}

func TestCompareFallbacks(t *testing.T) {
	old, now := fixture(), fixture()
	require.NoError(t, old.Validate())
	now.Shared["helper.go"] = "new"
	require.Len(t, Compare(old, now).Selected, 6)
	now = fixture()
	delete(now.Members, "a")
	require.Error(t, now.Validate())
	b := now.Members["b"]
	b.Deps = nil
	now.Members["b"] = b
	p := Compare(old, now)
	require.Equal(t, []string{"a"}, p.Removed)
	require.Contains(t, p.Selected["b"], "depends on changed a")
	require.Contains(t, p.Selected, "c")
	now = fixture()
	a := now.Members["a"]
	a.Axiom = true
	now.Members["a"] = a
	require.Len(t, Compare(old, now).Selected, 2)
	require.Len(t, Compare(now, old).Selected, 3)
	now = fixture()
	for name, m := range now.Members {
		m.Blob = "new"
		now.Members[name] = m
	}
	require.Len(t, Compare(old, now).Selected, 6)
	now = fixture()
	now.Roots["arith"] = []string{"a"}
	require.Contains(t, Compare(old, now).Selected, "user")
}

func TestIsolatedProofSource(t *testing.T) {
	const src = `package f
var A = aThm{family.Add(registry.ProofEntry{Name:"A",Key:"k",Build:family.Theorem("P",func(a *Argument){ a.Do(first) })})}
func shared() { helper() }
`
	read := func(source string) Snapshot {
		s := fixture()
		rest, err := s.split("proof.go", []byte(source), map[string]string{"proof.go:2": "a"})
		require.NoError(t, err)
		s.Shared["proof.go"] = Digest(rest)
		return s
	}
	old := read(src)
	require.NotEmpty(t, old.Members["a"].Body)
	for _, tc := range []struct {
		from, to string
		n        int
	}{
		{"first", "second", 1}, {`"P"`, `"Q"`, 2}, {"helper", "changed", 6}, {"*Argument", "*Other", 6},
		{"func(a *Argument){ a.Do(first) }", "shared", 6},
	} {
		p := Compare(old, read(strings.Replace(src, tc.from, tc.to, 1)))
		require.Len(t, p.Selected, tc.n, tc.from)
	}
}
