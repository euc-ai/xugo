// Package proofdata is the data of one member's proof, for a reader and
// a reader's own tools: the proof's DAG with what is read off it
// (proofdag), what every member of it says, and the definitions the
// statements are written with. It is what `proof_data_gen` writes and what
// the corpus browser holds beside a narrative, proof_data.json.
//
// The file keeps what cannot be computed from it — the citations and
// the texts — and what a reader meets first of what can: closures,
// dominators, regions, the leading citations by each measure, and the
// discoveries with their own citations. The analysis of every other
// citation is computed when it is asked for (proofdag.Report.Citations).
package proofdata

import (
	"encoding/json"
	"fmt"
	"io"
	"maps"
	"os"
	"runtime/debug"
	"slices"

	"github.com/euc-ai/xugo/ext/dsl"
	"github.com/euc-ai/xugo/library/index"
	"github.com/euc-ai/xugo/library/proofdag"
)

// Data is a proof's data. Members are the members of the proof's DAG
// and, beyond them, the definitions their statements are written with,
// by full ID; Definitions index the constants each statement mentions.
// Both are absent from data recomputed from citations alone.
type Data struct {
	*proofdag.Report
	Members     map[string]Member `json:"members,omitempty"`
	Definitions *Definitions      `json:"statement_definitions,omitempty"`
}

// Member is what a member says: its kind, whether it is a card, stated
// without a proof, its statement with the names the statement
// abbreviates and the type aliases the two spell, each with what it
// stands for, its gloss, its reading, a card's note on what its proof
// must establish, the file and line it is registered at, relative to
// library/proofs, and whether it is a member of the proof's DAG or only
// a definition a statement of the DAG is written with.
type Member struct {
	Kind          string            `json:"kind"`
	Card          bool              `json:"card,omitempty"`
	Statement     string            `json:"statement"`
	Abbreviations dsl.Abbrev        `json:"abbreviations,omitempty"`
	TypeAliases   []index.TypeAlias `json:"type_aliases,omitempty"`
	Gloss         string            `json:"gloss,omitempty"`
	Reading       string            `json:"reading,omitempty"`
	Note          string            `json:"note,omitempty"`
	Source        string            `json:"source,omitempty"`
	InProofDAG    bool              `json:"in_proof_dag"`
}

// Definitions index a statement's vocabulary. Uses maps a member's full
// ID to the constants its statement mentions; Constants resolves each
// name to the member that defines it, whose text is in Data.Members.
// Several names can share one definition.
type Definitions struct {
	Uses      map[string]Use    `json:"uses"`
	Constants map[string]string `json:"constants"`
}

// Use lists the constants of a statement's hypotheses and of its
// conclusion. A name can occur in both.
type Use struct {
	Hypotheses []string `json:"hypotheses,omitempty"`
	Conclusion []string `json:"conclusion,omitempty"`
}

// read is a proof as it is read before it is analyzed: its root, every
// member's direct citations, and the texts.
type read struct {
	root        string
	deps        map[string][]string
	members     map[string]Member
	definitions *Definitions
}

// Of is the data of the proof of a member of the corpus, named as the
// index resolves a name (index.Corpus.ResolveOne). limit caps the
// previews the analysis ranks (proofdag.Analyze).
func Of(c *index.Corpus, member string, limit int) (*Data, error) {
	root, err := c.ResolveOne(member)
	if err != nil {
		return nil, err
	}
	r := &read{root: root.ID, deps: map[string][]string{}}
	todo := []string{r.root}
	for len(todo) > 0 {
		id := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		if _, seen := r.deps[id]; seen {
			continue
		}
		m, ok := c.Resolve(id)
		if !ok {
			panic("proofdata: the registry cites " + id + " and holds no such member")
		}
		r.deps[id] = m.Deps
		todo = append(todo, m.Deps...)
	}
	if err := r.texts(c); err != nil {
		return nil, err
	}
	return r.analyze(limit)
}

// texts reads what the members say. It starts at every member of the
// DAG, cards among them, and beyond that set follows only the constants
// of defining statements, never their proofs' citations.
func (r *read) texts(c *index.Corpus) error {
	r.members = map[string]Member{}
	r.definitions = &Definitions{Uses: make(map[string]Use, len(r.deps)), Constants: map[string]string{}}
	todo := slices.Sorted(maps.Keys(r.deps))
	for len(todo) > 0 {
		id := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		if _, seen := r.definitions.Uses[id]; seen {
			continue
		}
		m, ok := c.Resolve(id)
		if !ok {
			panic("proofdata: the registry names " + id + " and holds no such member")
		}
		gloss, err := c.Description(m)
		if err != nil {
			return err
		}
		_, inDAG := r.deps[id]
		r.members[id] = Member{
			Kind: m.Kind, Card: m.Card, Statement: m.Statement, Abbreviations: m.Abbreviations, TypeAliases: m.TypeAliases,
			Gloss: gloss, Reading: m.Reading, Note: m.Note, Source: m.Source, InProofDAG: inDAG,
		}
		for _, name := range m.Defines {
			r.definitions.Constants[name] = id
		}
		mentions := func(names []string) []string {
			var use []string
			for _, name := range names {
				def := c.DefinitionOf(name)
				if def == nil || def.Member == id {
					continue // built in, or the defining occurrence itself
				}
				use = append(use, name)
				if _, seen := r.definitions.Uses[def.Member]; !seen {
					todo = append(todo, def.Member)
				}
			}
			return slices.Compact(use) // the index sorts each role by name
		}
		r.definitions.Uses[id] = Use{Hypotheses: mentions(m.HypothesisConstants), Conclusion: mentions(m.ConclusionConstants)}
	}
	return nil
}

// analyze is the read proof's data: its DAG analyzed, with the texts
// and the revision of the tree the running program was built from.
func (r *read) analyze(limit int) (*Data, error) {
	report, err := proofdag.Analyze(r.root, r.deps, limit)
	if err != nil {
		return nil, err
	}
	if info, ok := debug.ReadBuildInfo(); ok {
		for _, setting := range info.Settings {
			switch setting.Key {
			case "vcs.revision":
				report.Revision = setting.Value
			case "vcs.modified":
				report.Modified = setting.Value == "true"
			}
		}
	}
	return &Data{Report: report, Members: r.members, Definitions: r.definitions}, nil
}

// FromFile recomputes a proof's data from a file: saved data, whose
// citations are its nodes', or a graph alone, {root, deps} with full IDs
// and direct citations. Every number is computed again from the
// citations; the texts of saved data are kept as they are, and a graph
// alone has none. The file is input: one whose graph is not the one its
// fingerprint names, or whose texts are not those of its graph, is an
// error.
func FromFile(file string, limit int) (*Data, error) {
	f, err := os.Open(file)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	var in struct {
		Root        string              `json:"root"`
		Revision    string              `json:"revision"`
		Modified    bool                `json:"modified"`
		Hash        string              `json:"graph_sha256"`
		Deps        map[string][]string `json:"deps"`
		Members     map[string]Member   `json:"members"`
		Definitions *Definitions        `json:"statement_definitions"`
		Nodes       []struct {
			ID   string `json:"id"`
			Deps []int  `json:"deps"`
		} `json:"nodes"`
	}
	dec := json.NewDecoder(f)
	if err := dec.Decode(&in); err != nil {
		return nil, err
	}
	if dec.Decode(new(any)) != io.EOF {
		return nil, fmt.Errorf("unexpected data after graph")
	}
	if in.Deps != nil && in.Nodes != nil {
		return nil, fmt.Errorf("supply deps or nodes, not both")
	}
	if in.Deps == nil {
		in.Deps = make(map[string][]string)
		for _, n := range in.Nodes {
			if _, ok := in.Deps[n.ID]; ok {
				return nil, fmt.Errorf("duplicate member %q", n.ID)
			}
			ids := make([]string, len(n.Deps))
			for j, v := range n.Deps {
				if v < 0 || v >= len(in.Nodes) {
					return nil, fmt.Errorf("%s has invalid dependency index %d", n.ID, v)
				}
				ids[j] = in.Nodes[v].ID
			}
			in.Deps[n.ID] = ids
		}
	}
	r := &read{root: in.Root, deps: in.Deps, members: in.Members, definitions: in.Definitions}
	if err := r.validate(); err != nil {
		return nil, err
	}
	data, err := proofdag.Analyze(r.root, r.deps, limit)
	if err != nil {
		return nil, err
	}
	if in.Hash != "" && in.Hash != data.GraphSHA256 {
		return nil, fmt.Errorf("graph fingerprint mismatch")
	}
	data.Revision, data.Modified = in.Revision, in.Modified
	return &Data{Report: data, Members: r.members, Definitions: r.definitions}, nil
}

// validate checks the texts against the graph: where there are any,
// every member of the DAG has its text and its statement's vocabulary,
// every other text is a definition's, and every constant resolves.
func (r *read) validate() error {
	if r.members == nil && r.definitions == nil {
		return nil
	}
	if r.members == nil || r.definitions == nil {
		return fmt.Errorf("members and statement_definitions come together")
	}
	d := r.definitions
	defined := map[string]bool{}
	for name, id := range d.Constants {
		if _, ok := r.members[id]; !ok {
			return fmt.Errorf("missing definition %s for %s", id, name)
		}
		defined[id] = true
	}
	for id := range r.deps {
		if _, ok := d.Uses[id]; !ok {
			return fmt.Errorf("missing statement data for %s", id)
		}
	}
	for id, m := range r.members {
		_, inDAG := r.deps[id]
		if _, ok := d.Uses[id]; !ok || m.InProofDAG != inDAG || !inDAG && !defined[id] {
			return fmt.Errorf("inconsistent member %s", id)
		}
	}
	for id, use := range d.Uses {
		if _, ok := r.members[id]; !ok {
			return fmt.Errorf("unknown statement member %s", id)
		}
		for _, names := range [][]string{use.Hypotheses, use.Conclusion} {
			for _, name := range names {
				if target, ok := d.Constants[name]; !ok || target == id {
					return fmt.Errorf("invalid definition reference from %s to %s", id, name)
				}
			}
		}
	}
	return nil
}
