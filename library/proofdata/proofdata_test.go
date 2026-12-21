package proofdata

import (
	"encoding/json"
	"os"
	"path/filepath"
	"testing"

	"github.com/stretchr/testify/require"

	"github.com/euc-ai/xugo/library/index"
	"github.com/euc-ai/xugo/library/proofdag"
	_ "github.com/euc-ai/xugo/library/proofs"
)

// The texts are those of the DAG's members and of the definitions their
// statements are written with, followed through the constants of
// defining statements and no further.
func TestTexts(t *testing.T) {
	c, err := index.Load("../proofs")
	require.NoError(t, err)
	bound, err := c.ResolveOne("frobenius_primes.SubfieldResidues")
	require.NoError(t, err)
	root, err := c.ResolveOne("dedekind_critical_line.RiemannHypothesis")
	require.NoError(t, err)

	// A small graph makes the separation independent of which cards land.
	r := &read{root: root.ID, deps: map[string][]string{root.ID: {bound.ID}, bound.ID: {}}}
	require.NoError(t, r.texts(c))
	require.NoError(t, r.validate())
	d := r.definitions
	require.Contains(t, d.Uses[root.ID].Hypotheses, "complex_re")
	require.Contains(t, d.Uses[root.ID].Conclusion, "complex_re")
	require.Contains(t, d.Uses[bound.ID].Hypotheses, "nf_galois")
	require.Contains(t, d.Uses[bound.ID].Conclusion, "dedekind_zeta")
	require.Contains(t, d.Uses[bound.ID].Conclusion, "frob_residue")
	for name, nested := range map[string]string{
		"dedekind_zeta": "dedekind_regular",
		"frob_residue":  "frob_series",
	} {
		id := d.Constants[name]
		require.Contains(t, d.Uses[id].Conclusion, nested)
		require.NotContains(t, d.Uses[id].Conclusion, name)
		def := c.DefinitionOf(nested)
		require.Equal(t, def.Member, d.Constants[nested])
		require.Equal(t, def.Statement, r.members[def.Member].Statement)
		require.Equal(t, def.Source, r.members[def.Member].Source)
		require.False(t, r.members[def.Member].InProofDAG)
	}

	// A member of the DAG says what its page says: its statement, its
	// gloss, and for a card that it is one and what its proof is to do.
	said := r.members[root.ID]
	require.True(t, said.InProofDAG)
	require.Equal(t, root.Statement, said.Statement)
	require.NotEmpty(t, said.Gloss)
	require.Equal(t, root.Card, said.Card)
	require.Equal(t, root.Note, said.Note)

	// A statement that spells a type alias comes with the type the alias
	// stands for, and the file holds it.
	chart, err := c.ResolveOne("smooth_manifold.ChartDomainOpen")
	require.NoError(t, err)
	spelled := &read{root: chart.ID, deps: map[string][]string{chart.ID: {}}}
	require.NoError(t, spelled.texts(c))
	require.NoError(t, spelled.validate())
	require.Equal(t, []index.TypeAlias{{Alias: "chart(A)", Type: "prod(set(A), A → num → real)"}}, spelled.members[chart.ID].TypeAliases)
	written, err := json.Marshal(spelled.members[chart.ID])
	require.NoError(t, err)
	var again Member
	require.NoError(t, json.Unmarshal(written, &again))
	require.Equal(t, spelled.members[chart.ID], again)
	require.Empty(t, said.TypeAliases)

	// A cited definition still occurs in the statement index.
	id := d.Constants["dedekind_zeta"]
	cited := &read{root: root.ID, deps: map[string][]string{root.ID: {bound.ID}, bound.ID: {id}, id: nil}}
	require.NoError(t, cited.texts(c))
	require.NoError(t, cited.validate())
	require.True(t, cited.members[id].InProofDAG)
	require.Equal(t, d.Uses, cited.definitions.Uses)
	require.Equal(t, d.Constants, cited.definitions.Constants)
}

// Data is written without its per-citation table, each discovery with
// its own citations, and is recomputed from the file with its texts
// kept; a file whose texts are not those of its graph is refused.
func TestFromFile(t *testing.T) {
	file := filepath.Join(t.TempDir(), "proof_data.json")
	write := func(v any) {
		b, err := json.Marshal(v)
		require.NoError(t, err)
		require.NoError(t, os.WriteFile(file, b, 0o600))
	}
	graph, err := proofdag.Analyze("root", map[string][]string{"root": {"A", "B"}, "A": {"B", "X"}, "B": {"X"}, "X": {}}, 5)
	require.NoError(t, err)
	members := map[string]Member{"def": {Kind: "definition", Statement: "x = 1"}}
	uses := map[string]Use{"def": {}}
	for _, n := range graph.Nodes {
		members[n.ID] = Member{Kind: "theorem", Statement: n.ID, InProofDAG: true}
		uses[n.ID] = Use{}
	}
	uses["root"] = Use{Conclusion: []string{"x"}}
	data := &Data{Report: graph, Members: members, Definitions: &Definitions{Uses: uses, Constants: map[string]string{"x": "def"}}}
	write(data)

	var written map[string]json.RawMessage
	b, err := os.ReadFile(file)
	require.NoError(t, err)
	require.NoError(t, json.Unmarshal(b, &written))
	require.NotContains(t, written, "edges")
	require.Contains(t, written, "members")
	require.Contains(t, string(written["schema"]), proofdag.Schema)
	require.NotEmpty(t, graph.Discoveries.Items)
	for _, item := range graph.Discoveries.Items {
		require.Len(t, item.Cited, len(item.Edges))
		for i, e := range item.Edges {
			require.Equal(t, graph.Edges[e], item.Cited[i])
		}
	}

	again, err := FromFile(file, 5)
	require.NoError(t, err)
	require.Equal(t, members, again.Members)
	require.Equal(t, data.Definitions, again.Definitions)
	require.Equal(t, graph.GraphSHA256, again.GraphSHA256)
	require.Len(t, again.Edges, len(graph.Edges))

	// The analysis of a member's citations is computed when asked for.
	cited, err := again.Citations("X")
	require.NoError(t, err)
	require.Len(t, cited, 2)
	_, err = again.Citations("none")
	require.Error(t, err)

	delete(members, "def")
	write(data)
	_, err = FromFile(file, 5)
	require.ErrorContains(t, err, "missing definition")
	members["def"] = Member{Kind: "definition", Statement: "x = 1"}

	data.Members = nil
	write(data)
	_, err = FromFile(file, 5)
	require.ErrorContains(t, err, "come together")
	data.Members = members

	// A citation-only file carries no evidence about statement names.
	write(graph)
	bare, err := FromFile(file, 5)
	require.NoError(t, err)
	require.Nil(t, bare.Members)
	require.Nil(t, bare.Definitions)

	write(map[string]any{"root": "root", "graph_sha256": "0", "deps": map[string][]string{"root": {}}})
	_, err = FromFile(file, 5)
	require.ErrorContains(t, err, "fingerprint")
}

// The data of a member's proof holds the text of every member of its
// DAG.
func TestOf(t *testing.T) {
	c, err := index.Load("../proofs")
	require.NoError(t, err)
	data, err := Of(c, "analysis/lp_quotient.LpBanach", 5)
	require.NoError(t, err)
	require.Equal(t, "analysis/lp_quotient.LpBanach", data.Root)
	for _, n := range data.Nodes {
		said, held := data.Members[n.ID]
		require.True(t, held, n.ID)
		require.True(t, said.InProofDAG, n.ID)
		require.Contains(t, data.Definitions.Uses, n.ID)
	}
	b, err := json.Marshal(data)
	require.NoError(t, err)
	t.Logf("%d members, %d texts, %d bytes", len(data.Nodes), len(data.Members), len(b))
}
