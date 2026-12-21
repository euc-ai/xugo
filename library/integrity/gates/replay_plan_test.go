package gates

import (
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"testing"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/library/integrity/manifest"
	"github.com/euc-ai/xugo/library/internal/prooflink"
	"github.com/euc-ai/xugo/library/internal/replayplan"
	"github.com/euc-ai/xugo/library/registry"
	"github.com/euc-ai/xugo/prover/proof"
)

var (
	saveSnapshot = flag.String("replay-snapshot", "", "save the checked coordinator's replay inputs")
	replayBase   = flag.String("replay-base", "", "compare this coordinator with a saved snapshot")
)

// The inventory has already checked statement keys, cycles, foundations
// and the compiled policy. Recheck the overlay around the source walk.
func inventoryPlan(t *testing.T, g *manifest.Graph, stated []core.PropKey) *replayplan.Plan {
	t.Helper()
	if *saveSnapshot == "" && *replayBase == "" {
		return nil
	}
	root, err := filepath.Abs(moduleRoot)
	if err != nil {
		t.Fatal(err)
	}
	overlay, err := prooflink.Read(root, *replayOverlay)
	if err != nil {
		t.Fatal(err)
	}
	s := replayplan.Snapshot{Version: 1, Members: map[string]replayplan.Member{}, Roots: map[string][]string{}}
	sites, recordings, blobs := map[string]string{}, map[string]string{}, map[string]string{}
	for _, f := range registry.Families() {
		sum := replayplan.Digest(f.CNF)
		blobs[f.Name] = sum
		recordings["library/proofs/"+chapterRel(familyPBPath(f))] = sum
	}
	for i, e := range registry.All() {
		f := e.Family()
		key := core.PropKey(e.Key)
		n := g.Nodes[key]
		if n.Name != e.Name {
			t.Fatalf("ambiguous graph node %s for %s", key, e.Name)
		}
		m := replayplan.Member{
			Family: f.Name, Key: e.Key, Alias: e.ServesAs,
			Statement: replayplan.Digest([]byte(fmt.Sprintf("%q %q", stated[i], e.Build.Headline))),
			Axiom:     e.ServedAsAxiom(), Definition: len(e.Defines()) != 0 || e.DefinesType() != "",
			Blob: blobs[f.Name], Reads: f.RecordedDeps()[e.Name], Opens: f.RecordedUnfolds()[e.Name],
			Capabilities: slices.Clone(n.Capabilities),
		}
		for _, d := range e.DepEntries() {
			m.Deps = append(m.Deps, d.Name)
		}
		slices.Sort(m.Deps)
		slices.Sort(m.Capabilities)
		s.Members[e.Name] = m
		if _, dup := sites[e.Source()]; dup {
			sites[e.Source()] = ""
		} else {
			sites[e.Source()] = e.Name
		}
	}
	for _, p := range manifest.CanonicalProofPolicies(g) {
		m := s.Members[p.Name]
		m.Denied = p.Denied
		s.Members[p.Name] = m
	}
	for name, spec := range proof.DependencyCapabilitySnapshot() {
		var roots []string
		for _, key := range spec.Roots {
			roots = append(roots, g.Nodes[key].Name)
		}
		slices.Sort(roots)
		s.Roots[name] = roots
	}
	if err := s.Inputs(root, sites, recordings); err != nil {
		t.Fatal(err)
	}
	if len(recordings) != 0 {
		t.Fatalf("missing recordings: %v", recordings)
	}
	if err := s.Validate(); err != nil {
		t.Fatal(err)
	}
	if err := overlay.Verify(root, *replayOverlay); err != nil {
		t.Fatal(err)
	}
	if *saveSnapshot != "" {
		data, err := json.Marshal(s)
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(*saveSnapshot, data, 0600); err != nil {
			t.Fatal(err)
		}
		t.Logf("saved %d registrations in %s", len(s.Members), *saveSnapshot)
	}
	if *replayBase == "" {
		return nil
	}
	data, err := os.ReadFile(*replayBase)
	if err != nil {
		t.Fatal(err)
	}
	var old replayplan.Snapshot
	if err := json.Unmarshal(data, &old); err != nil {
		t.Fatal(err)
	}
	if err := old.Validate(); err != nil {
		t.Fatal(err)
	}
	plan := replayplan.Compare(old, s)
	t.Logf("advisory plan: %d proofs selected from %d entries, %d removed", len(plan.Selected), plan.Total, len(plan.Removed))
	return &plan
}
