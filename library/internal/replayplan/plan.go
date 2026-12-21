// Package replayplan recommends developer replays from two checked
// registries. Its output never authorizes skipping a corpus gate.
package replayplan

import (
	"fmt"
	"slices"
)

type Snapshot struct {
	Version int
	Shared  map[string]string
	Members map[string]Member
	Roots   map[string][]string
}

type Member struct {
	Family, Key, Statement, Body, Blob, Alias string
	Axiom, Definition                         bool
	Deps, Reads, Opens, Capabilities, Denied  []string
}

type Plan struct {
	Total    int
	Full     []string
	Removed  []string
	Selected map[string][]string
}

// Keep capability nodes factored: one root list per capability, one
// use edge per consumer. The union includes deleted edges and old callers.
func Compare(old, now Snapshot) Plan {
	p := Plan{Total: len(now.Members), Selected: map[string][]string{}}
	selectMember := func(name, why string) {
		if m, ok := now.Members[name]; ok && !m.Axiom {
			p.Selected[name] = append(p.Selected[name], why)
		}
	}
	for path, sum := range old.Shared {
		if now.Shared[path] != sum {
			p.Full = append(p.Full, "shared input changed or removed: "+path)
		}
	}
	for path := range now.Shared {
		if _, ok := old.Shared[path]; !ok {
			p.Full = append(p.Full, "new shared input: "+path)
		}
	}
	consumers := map[string][]string{}
	var queue []string
	for _, snap := range []Snapshot{old, now} {
		for name, m := range snap.Members {
			for _, dep := range m.Deps {
				consumers[dep] = append(consumers[dep], name)
			}
			for _, cap := range m.Capabilities {
				consumers["@"+cap] = append(consumers["@"+cap], name)
			}
		}
		for cap, roots := range snap.Roots {
			for _, root := range roots {
				consumers[root] = append(consumers[root], "@"+cap)
			}
			if !slices.Equal(old.Roots[cap], now.Roots[cap]) {
				queue = append(queue, "@"+cap)
			}
		}
	}
	for name, a := range old.Members {
		if _, ok := now.Members[name]; !ok {
			p.Removed = append(p.Removed, name)
			queue = append(queue, name)
			if a.Definition || a.Alias != "" {
				p.Full = append(p.Full, "removed definition or alias: "+name)
			}
		}
	}
	for name, b := range now.Members {
		a, exists := old.Members[name]
		if a.Definition != b.Definition || a.Alias != b.Alias || exists && a.Family != b.Family {
			p.Full = append(p.Full, "registration changed: "+name)
		}
		if !exists {
			selectMember(name, "added")
			queue = append(queue, name)
			continue
		}
		if a.Body != b.Body {
			selectMember(name, "proof body")
		}
		if a.Blob != b.Blob {
			selectMember(name, "family recording")
		}
		if a.Statement != b.Statement || a.Key != b.Key {
			if b.Definition {
				p.Full = append(p.Full, "definition: "+name)
			}
			selectMember(name, "statement")
			for _, user := range consumers[name] {
				if user[0] == '@' {
					queue = append(queue, user)
				} else {
					selectMember(user, "reads statement of "+name)
				}
			}
		}
		if a.Axiom != b.Axiom || !slices.Equal(a.Deps, b.Deps) || !slices.Equal(a.Reads, b.Reads) ||
			!slices.Equal(a.Opens, b.Opens) || !slices.Equal(a.Capabilities, b.Capabilities) ||
			!slices.Equal(a.Denied, b.Denied) {
			selectMember(name, "dependencies, axiom status or policy")
			queue = append(queue, name)
		}
	}
	// The two DAGs together can contain cycles. Visit each node once
	// even when many capability roots changed in a single edit.
	seen := map[string]bool{}
	slices.Sort(queue)
	for len(queue) > 0 {
		n := queue[0]
		queue = queue[1:]
		if seen[n] {
			continue
		}
		seen[n] = true
		for _, user := range consumers[n] {
			selectMember(user, "depends on changed "+n)
			if !seen[user] {
				queue = append(queue, user)
			}
		}
	}
	slices.Sort(p.Full)
	slices.Sort(p.Removed)
	if len(p.Full) > 0 {
		for name := range now.Members {
			selectMember(name, "full replay")
		}
	}
	for name, why := range p.Selected {
		slices.Sort(why)
		p.Selected[name] = slices.Compact(why)
	}
	return p
}

func (s Snapshot) Validate() error {
	if s.Version != 1 || len(s.Members) == 0 || len(s.Shared) == 0 || s.Roots == nil {
		return fmt.Errorf("incomplete or incompatible replay snapshot")
	}
	for name, m := range s.Members {
		if name == "" || name[0] == '@' || m.Key == "" || m.Family == "" || m.Statement == "" {
			return fmt.Errorf("incomplete replay entry %q", name)
		}
		for _, d := range m.Deps {
			if _, ok := s.Members[d]; !ok {
				return fmt.Errorf("%s: missing dependency %q", name, d)
			}
		}
		for _, c := range m.Capabilities {
			if _, ok := s.Roots[c]; !ok {
				return fmt.Errorf("%s: missing capability %q", name, c)
			}
		}
	}
	for c, roots := range s.Roots {
		for _, r := range roots {
			if _, ok := s.Members[r]; !ok {
				return fmt.Errorf("%s: missing root %q", c, r)
			}
		}
	}
	return nil
}
