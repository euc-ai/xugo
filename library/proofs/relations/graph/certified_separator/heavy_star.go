package certified_separator

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_order"
	"github.com/euc-ai/xugo/library/proofs/relations/graph/port_map"
	"github.com/euc-ai/xugo/library/proofs/relations/well_founded"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// MergeChoosesCandidate — a merge map sends a cluster that has candidates to one
// of them: the merge rule picks the least candidate, and a nonempty set of
// numbers has a least element.
var MergeChoosesCandidate = mergeChoosesCandidateThm{family.Add(registry.ProofEntry{
	Name: "MergeChoosesCandidate",
	Key:  "prop_cdb25eabb2daf84e",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"∀Q:num. " +
			"∀f:(num → num). " +
			"∀i:num.",
		Hypotheses: []string{
			"port_merge(V, σ, p, Q, f)",
			"i ∈ image(p, V)",
			"«C» ≠ ∅",
		},
		Conclusion: "f(i) ∈ «C»",
		Abbrev: Abbrev{
			{Name: "C", Text: "port_candidates(V, σ, p, Q, f, i)"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p *Arrow[Nat, Nat],
		Q *Expr[Nat],
		f *Arrow[Nat, Nat],
		i *Expr[Nat],
		isMerge, named, nonempty Fact,
	) {
		merge := a.Unfolded(isMerge, PortMergeDef)
		least := a.Have(
			"the candidates of i have a least element",
			"∃j:num. j ∈ «C» ∧ (∀h:num. h ∈ «C» ⇒ j ≤ h)",
			By(nonempty, set_basic.MemberNotEmpty, nat_order.WellOrdering, nat_order.NotLessThan))
		a.Show(
			"f(i) is that least candidate",
			By(HilbertDenoted, merge.At(i), least, named, nonempty))
	}),
})}

// MergeIdempotent — every merge map is idempotent: a cluster with candidates
// goes to its least candidate, which the map fixes by the definition of a
// candidate, and a cluster without one stays where it is.
var MergeIdempotent = mergeIdempotentThm{family.Add(registry.ProofEntry{
	Name: "MergeIdempotent",
	Key:  "prop_adcfa1e8fc7bcdb8",
	Build: family.Theorem(Statement{
		Binders: "∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"∀Q:num. " +
			"∀f:(num → num). " +
			"∀i:num.",
		Hypotheses: []string{
			"port_merge(V, σ, p, Q, f)",
		},
		Conclusion: "f(f(i)) = f(i)",
		Abbrev: Abbrev{
			{Name: "C", Text: "port_candidates(V, σ, p, Q, f, i)"},
		},
	}, func(
		a *Argument,
		V *Expr[Set[Nat]],
		σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
		p *Arrow[Nat, Nat],
		Q *Expr[Nat],
		f *Arrow[Nat, Nat],
		i *Expr[Nat],
		isMerge Fact,
	) {
		merge := a.Unfolded(isMerge, PortMergeDef)
		a.Cases(a.Term("i ∈ image(p, V) ∧ «C» ≠ ∅"))
		a.When(
			"i has candidates, and f sends it to the least of them",
			func(b *Argument, has Fact) {
				chosen := b.Have(
					"f(i) is one of the candidates",
					"f(i) ∈ «C»",
					By(isMerge, has, At(MergeChoosesCandidate, V, σ, p, Q, f, i)))
				b.Show(
					"a candidate is a fixed point of f",
					By(b.Simplified(chosen, Fwd(PortCandidatesDef))))
			})
		a.Otherwise(
			"i has no candidate, so f(i) = i",
			func(b *Argument, none Fact) {
				b.Show(
					"f fixes i",
					By(none, merge.At(i)))
			})
	}),
})}

// HeavyStarChoice — the merge map exists and is unique: the
// processing order (descending load, ties by increasing name) is well-founded
// on the finitely many cluster names, and the merge rule at a cluster reads the
// map only at clusters before it, so well-founded recursion along the order
// gives exactly one map satisfying it.
var HeavyStarChoice = heavyStarChoiceThm{family.Add(registry.ProofEntry{
	Name: "HeavyStarChoice",
	Key:  "prop_5de0a2598737f062",
	Reading: "Descending load with increasing cluster " +
		"name as tie-breaker determines a unique merge map.",
	Build: family.Sections(Statement{
		Binders: "∀V:(num → bool). ∀σ:(prod(num, num) → prod(num, num)). ∀p:(num → num). ∀Q:num.",
		Hypotheses: []string{
			"port_map_on(V, σ)",
		},
		Conclusion: "∃!f:(num → num). port_merge(V, σ, p, Q, f)",
	}, func(ctx *Script, headline string) *GoalStackNode {
		return ctx.Theorem(headline, func(
			a *Argument,
			V *Expr[Set[Nat]],
			σ *Arrow[Prod[Nat, Nat], Prod[Nat, Nat]],
			p *Arrow[Nat, Nat],
			Q *Expr[Nat],
			mapOn Fact,
		) {
			names := a.Have(
				"the cluster names form a finite set",
				"finite(image(p, V))",
				By(mapOn, port_map.PortMapOnDef, finite_set.FiniteImage))
			// The merge rule at i as an operator on maps, and the order it is processed in.
			hDef := a.Let("H", a.Term("λf:(num → num). λi:num. "+
				"    COND(i ∈ image(p, V) ∧ port_candidates(V, σ, p, Q, f, i) ≠ ∅, "+
				"        εj:num. "+
				"            j ∈ port_candidates(V, σ, p, Q, f, i) ∧ "+
				"            (∀h:num. h ∈ port_candidates(V, σ, p, Q, f, i) ⇒ j ≤ h), "+
				"        i)"))
			rDef := a.Let("R", a.Term("λj:num. λi:num. "+
				"    j ∈ image(p, V) ∧ "+
				"    (port_load(V, σ, p, Q, i) < port_load(V, σ, p, Q, j) ∨ "+
				"        (port_load(V, σ, p, Q, i) = port_load(V, σ, p, Q, j) ∧ j < i))"))
			wf := a.Have(
				"the processing order is well-founded",
				"wellfounded(R)",
				By(
					names,
					rDef,
					well_founded.HeavierFirstWellFounded.At(
						a.TermAs[Set[Nat]]("image(p, V)"), a.TermAs[Fun[Nat, Nat]]("port_load(V, σ, p, Q)"))))
			local := a.Have(
				"H at x reads a map only at the clusters processed before x",
				"∀f g:(num → num). ∀x:num. (∀z:num. R(z, x) ⇒ f(z) = g(z)) ⇒ H(f, x) = H(g, x)",
				Derive(func(b *Argument) {
					b.Fix()
					b.Fix()
					b.Fix()
					agree := b.Assume()
					same := b.Have(
						"f and g have the same candidates at x",
						"port_candidates(V, σ, p, Q, f, x) = port_candidates(V, σ, p, Q, g, x)",
						Simp(Fwd(set_basic.Extension)),
						Derive(func(c *Argument) {
							j := c.FixAs[Nat]()
							c.Show(
								"j is a candidate for f exactly when it is one for g",
								Simp(Fwd(PortCandidatesDef)),
								By(agree.At(j), rDef))
						}))
					b.Show(
						"so H(f, x) and H(g, x) are the same choice",
						hDef.Rw(),
						same.Rw(),
						Basic())
				}))
			f, fixed := a.ObtainAs[Fun[Nat, Nat]](
				"by well-founded recursion along R, some f is a fixed point of H",
				"∃f:(num → num). ∀i:num. f(i) = H(f, i)",
				By(wf, local, well_founded.Recursion))
			merges := a.Have(
				"the merge maps are exactly the fixed points of H",
				"∀h:(num → num). port_merge(V, σ, p, Q, h) ⇔ ∀i:num. h(i) = H(h, i)",
				hDef.Rw(),
				By(PortMergeDef))
			unique := a.Have(
				"a fixed point of H is unique, so every merge map is f",
				"∀h:(num → num). port_merge(V, σ, p, Q, h) ⇒ h = f",
				By(wf, local, merges, fixed, well_founded.RecursionUnique))
			a.Take(f)
			a.Show(
				"f is a merge map, and the only one",
				By(merges, fixed, unique))
		})
	}),
})}
