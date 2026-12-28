package proof

import (
	"context"
	"fmt"
	"slices"

	"github.com/euc-ai/xugo/core"
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/prover/tactic"
)

// ByIndex reads the coordinates and defaults of a member of an indexed
// product, or compares two members of the same product. By discharges
// all side conditions.
func ByIndex(premises ...any) Action {
	return _ByAction{premises: premises, inference: "ByIndex", site: authorCallSite()}
}

type indexedWord struct {
	f, sites, zero, factors core.Term
}

// Reading a record may expose the factor function in one membership
// while another still names the projection. Compare both in the same
// instance normal form, retaining the original witnesses for By.
func sameIndexTerm(x, y core.Term) bool {
	return x.AlphaEquals(y) || tactic.InstanceNormalTerm(x).AlphaEquals(tactic.InstanceNormalTerm(y))
}

func (w indexedWord) sameFamily(v indexedWord) bool {
	return sameIndexTerm(w.sites, v.sites) && sameIndexTerm(w.zero, v.zero) && sameIndexTerm(w.factors, v.factors)
}

type indexReader struct {
	words []indexedWord
	facts []core.Term
	plan  byLawPlan
}

// A binder opened for inspection must never escape as a witness. Use a
// fresh variable even when an input has the same spelling as the binder.
func openIndexBinder(abs core.AbsTerm, facts []core.Term) (core.VarTerm, core.Term) {
	i := abs.Var().RenameToAvoid(append(slices.Clone(facts), abs.Body())...)
	return i, abs.Body().Substitute(core.MakeTermSubst(abs.Var(), i))
}

func indexApp(f, i core.Term) core.Term {
	return ext.BetaCollapse(context.Background(), core.Apply(f, i))
}

func (r *indexReader) comparison(goal core.Term) (bool, error) {
	var i core.VarTerm
	var sites, active core.Term
	// Extensionality and the separating-coordinate statement have the
	// same normal form. Both cite the registered extensionality law.
	const name = "indexed_functions.IndexedFunctionsExtensional"
	if ex := ext.MatchesEXISTS(goal); !ex.IsZero() {
		var body core.Term
		i, body = openIndexBinder(ex, r.facts)
		guard, diff, ok := ext.MatchesAND(body)
		if !ok {
			return false, nil
		}
		m := lawArgs(guard, "set_member", 2)
		if m == nil || !m[0].AlphaEquals(i) {
			return false, nil
		}
		sites, active = m[1], guard
		goal = ext.MatchesNOT(diff)
		if goal == nil {
			return false, nil
		}
	}
	l, h, ok := core.MatchesEQ(goal)
	if !ok {
		return false, nil
	}
	var choices byLawPlan
	matches := func(w indexedWord, side core.Term) bool {
		if sites == nil {
			return w.f.AlphaEquals(side)
		}
		if !sites.AlphaEquals(w.sites) {
			return false
		}
		value := indexApp(w.f, i)
		if value.AlphaEquals(side) {
			return true
		}
		// A padded word can be displayed just by its active branch
		// inside the separating existential.
		c, yes, _, ok := ext.MatchesCond(value)
		return ok && c.AlphaEquals(active) && yes.AlphaEquals(side)
	}
	for _, a := range r.words {
		if !matches(a, l) {
			continue
		}
		for _, b := range r.words {
			if matches(b, h) && a.sameFamily(b) {
				choices.add(name, a.sites, a.zero, a.factors, a.f, b.f)
			}
		}
	}
	if len(choices) > 1 {
		return false, fmt.Errorf("ByIndex: ambiguous common indexed product")
	}
	if len(choices) == 0 {
		return false, nil
	}
	r.plan.add(name, choices[0].Witnesses...)
	return true, nil
}

// A membership guard may occur in a listed conjunction or under the
// goal's own universal quantifier. It selects a law, never proves it.
func indexGuard(facts []core.Term, i, j core.Term) (inside, known bool) {
	for _, h := range facts {
		positive := true
		if n := ext.MatchesNOT(h); n != nil {
			h = n
			positive = false
		}
		if a := lawArgs(h, "set_member", 2); a != nil && i.AlphaEquals(a[0]) && j.AlphaEquals(a[1]) {
			return positive, true
		}
	}
	return false, false
}

// An equation in the list can give an index set or a coded label a
// local name. Read only direct aliases, never a chain of rewrites.
func indexAliases(t core.Term, facts []core.Term) []core.Term {
	names := []core.Term{t}
	for _, h := range facts {
		l, r, ok := core.MatchesEQ(h)
		if !ok {
			continue
		}
		if t.AlphaEquals(l) {
			names = append(names, r)
		}
		if t.AlphaEquals(r) {
			names = append(names, l)
		}
	}
	return names
}

// Only read a conditional branch when a listed fact chooses it.
func indexBranch(t core.Term, facts []core.Term) core.Term {
	if c, yes, no, ok := ext.MatchesCond(t); ok {
		for _, h := range facts {
			if c.AlphaEquals(h) {
				return yes
			}
			if n := ext.MatchesNOT(h); n != nil && c.AlphaEquals(n) {
				return no
			}
		}
	}
	return t
}

// A local equation may name an entire normalized function. A listed
// active site then reads either side of that equation at this site.
func normalizedReads(left, right core.Term, facts []core.Term) byLawPlan {
	var plan byLawPlan
	for _, h := range facts {
		l, r, ok := core.MatchesEQ(h)
		if !ok {
			continue
		}
		n := lawArgs(l, "normalize_on", 3)
		if n == nil {
			n = lawArgs(r, "normalize_on", 3)
			r = l
		}
		if n == nil {
			continue
		}
		for _, guard := range facts {
			m := lawArgs(guard, "set_member", 2)
			if m == nil || !n[0].AlphaEquals(m[1]) {
				continue
			}
			i := m[0]
			for _, fn := range []core.Term{n[2], r} {
				value := indexBranch(indexApp(fn, i), facts)
				if value.AlphaEquals(left) || value.AlphaEquals(right) {
					plan.add("functions.NormalizeOnIn", n[0], n[1], n[2], i)
					break
				}
			}
		}
	}
	return plan
}

// Each target contributes only instances at the function applications it
// actually reads. Under a binder, stop the positional tuple before the
// first witness containing it and leave the rest to ordinary By.
func (r *indexReader) read(goal core.Term, guards []core.Term, bound []core.VarTerm) error {
	if all := ext.MatchesFORALL(goal); !all.IsZero() {
		i, body := openIndexBinder(all, guards)
		return r.read(body, guards, append(bound, i))
	}
	if h, c, ok := ext.MatchesIMPLY(goal); ok {
		return r.read(c, slices.Concat(guards, ext.DecomposesAND(h)), bound)
	}
	if l, h, ok := ext.MatchesAND(goal); ok {
		if err := r.read(l, guards, bound); err != nil {
			return err
		}
		return r.read(h, guards, bound)
	}
	if len(bound) == 0 {
		if matched, err := r.comparison(goal); matched || err != nil {
			return err
		}
	}
	add := func(name string, ws ...core.Term) {
		for k, w := range ws {
			if slices.ContainsFunc(bound, w.HasFree) {
				ws = ws[:k]
				break
			}
		}
		r.plan.add(name, ws...)
	}
	if a := lawArgs(goal, "finite", 1); a != nil {
		for _, s := range indexAliases(a[0], guards) {
			if f := lawArgs(s, "indexed_functions", 3); f != nil {
				add("indexed_functions.IndexedFunctionsFinite", f...)
				return nil
			}
		}
	}
	var element core.Term
	if mem := lawArgs(goal, "set_member", 2); mem != nil {
		// An unpacking equation can identify the element as a coordinate.
		// Read that coordinate before inspecting projections in its alias.
		value := indexBranch(mem[0], guards)
		for _, t := range indexAliases(value, guards) {
			a, ok := t.AsAppliedTerm()
			if !ok || !slices.ContainsFunc(r.words, func(w indexedWord) bool { return w.f.AlphaEquals(a.Fun()) }) {
				continue
			}
			if element != nil && !element.AlphaEquals(t) {
				return fmt.Errorf("ByIndex: ambiguous coordinate aliases for %s", ext.PrintTerm(value))
			}
			element = t
			if value.AlphaEquals(t) {
				break
			}
		}
	}
	l, h, eq := core.MatchesEQ(goal)
	if eq {
		// Funext can expose further arguments of a function-valued
		// coordinate. Inspect the common prefixes for the same reading.
		for x, y := l, h; ; {
			for _, side := range [][2]core.Term{{x, y}, {y, x}} {
				c, yes, no, ok := ext.MatchesCond(side[0])
				if ok && yes.AlphaEquals(side[1]) && lawArgs(c, "set_member", 2) != nil {
					return r.read(core.Eq(no, side[1]), append(guards, ext.Not(c)), bound)
				}
			}
			for _, law := range normalizedReads(x, y, guards) {
				add(law.Name, law.Witnesses...)
			}
			a, aok := x.AsAppliedTerm()
			b, bok := y.AsAppliedTerm()
			if !aok || !bok || !a.Arg().AlphaEquals(b.Arg()) {
				break
			}
			x, y = a.Fun(), b.Fun()
		}
		l, h = indexBranch(l, guards), indexBranch(h, guards)
	}
	equates := func(t, u core.Term) bool {
		return eq && (l.AlphaEquals(t) && h.AlphaEquals(u) || h.AlphaEquals(t) && l.AlphaEquals(u))
	}
	seen := map[core.TermKey]bool{}
	var visit func(core.Term) error
	visit = func(t core.Term) error {
		if abs, ok := t.AsAbsTerm(); ok {
			i, body := openIndexBinder(abs, guards)
			return r.read(body, guards, append(bound, i))
		}
		a, ok := t.AsAppliedTerm()
		if !ok || seen[t.AlphaKey()] {
			return nil
		}
		seen[t.AlphaKey()] = true
		i := a.Arg()
		if n := lawArgs(t, "normalize_on", 4); n != nil {
			in, known := indexGuard(guards, i, n[0])
			value := indexApp(n[2], i)
			if known && in || !known && equates(t, value) {
				add("functions.NormalizeOnIn", n...)
				if err := visit(value); err != nil {
					return err
				}
			} else if known || equates(t, n[1]) {
				add("functions.NormalizeOnOut", n...)
			}
		}
		var choices byLawPlan
		for _, w := range r.words {
			if !w.f.AlphaEquals(a.Fun()) {
				continue
			}
			in, known := indexGuard(guards, i, w.sites)
			if known && in || !known && element != nil && element.AlphaEquals(t) {
				choices.add("indexed_functions.IndexedFunctionsCoordinate", w.sites, w.zero, w.factors, i, w.f)
			} else if known || equates(t, indexApp(w.zero, i)) {
				choices.add("indexed_functions.IndexedFunctionsInactive", w.sites, w.zero, w.factors, i, w.f)
			}
		}
		if len(choices) > 1 {
			return fmt.Errorf("ByIndex: ambiguous indexed products for %s", ext.PrintTerm(t))
		}
		if len(choices) == 1 {
			add(choices[0].Name, choices[0].Witnesses...)
		}
		if err := visit(a.Fun()); err != nil {
			return err
		}
		return visit(i)
	}
	if element != nil {
		return visit(element)
	}
	return visit(goal)
}

func indexLaws(goal core.Term, facts []core.Term) ([]InferredLaw, error) {
	r := indexReader{facts: facts}
	for _, h := range facts {
		if m := lawArgs(h, "set_member", 2); m != nil {
			if a := lawArgs(m[1], "indexed_functions", 3); a != nil {
				r.words = append(r.words, indexedWord{m[0], a[0], a[1], a[2]})
			}
		}
	}
	if err := r.read(ext.BetaCollapse(context.Background(), goal), facts, nil); err != nil {
		return nil, err
	}
	if len(r.plan) == 0 {
		return nil, fmt.Errorf("ByIndex: no matching indexed product, coordinate or label projection in the goal")
	}
	return r.plan, nil
}
