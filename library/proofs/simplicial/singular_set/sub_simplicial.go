// sub_simplicial.go — the singular simplices in the form the local cochains
// take a set of simplices, and a simplicial subset of them a simplicial set.

package singular_set

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/registry"
)

// SingularSetSubSimplicial — the singular set of a space is a simplicial
// subset of itself: the form in which the singular sheaf takes its simplices,
// here the continuous ones, and in smooth_singular.SmoothSingularSet the
// smooth ones. Every simplicial set is so: its simplices are a sub-simplicial
// set of it (SubSimplicialSetRefl), and restricting it to all of them gives it
// back (RestrictSimplicialSetWhole).
var SingularSetSubSimplicial = singularSetSubSimplicialThm{family.Add(registry.ProofEntry{
	Name: "SingularSetSubSimplicial",
	Key:  "prop_79290561afc3a189",
	Build: family.Theorem("∀T:set(set(A)). simplicial_subset(singular_set(T), singular_set(T))",
		func(a *Argument, T *Expr[Set[Set[A]]]) {
			singular := a.TermAs[simplicial_set.SimplicialOps[Fun[Fun[Nat, Real], A]]]("singular_set(T)")
			a.Show(
				"the singular set is a simplicial set, and so a simplicial subset of itself",
				simplicial_set.SimplicialSubsetDef.Intro(
					Case(
						"its simplices are a sub-simplicial set of it",
						By(SingularSimplicialSet.At(T), simplicial_set.SubSimplicialSetRefl.At(singular))),
					Case(
						"and it is its own restriction to them",
						By(simplicial_set.RestrictSimplicialSetWhole.At(singular)))))
		}),
})}

// SingularSubsetSimplicial — a simplicial subset of the singular set of a
// space is a simplicial set: the singular set is one (SingularSimplicialSet),
// and a simplicial subset of a simplicial set is one
// (simplicial_set.SimplicialSubsetSimplicial).
var SingularSubsetSimplicial = singularSubsetSimplicialThm{family.Add(registry.ProofEntry{
	Name: "SingularSubsetSimplicial",
	Key:  "prop_ab821e42c97ed1e3",
	Build: family.Theorem(Statement{
		Binders:    "∀T:set(set(A)). ∀K:simplicial_ops((num → real) → A).",
		Hypotheses: []string{"simplicial_subset(singular_set(T), K)"},
		Conclusion: "simplicial_set(K)",
	}, func(
		a *Argument,
		T *Expr[Set[Set[A]]],
		K *Expr[simplicial_set.SimplicialOps[Fun[Fun[Nat, Real], A]]],
		inSingular Fact,
	) {
		a.Show(
			"a simplicial subset of the simplicial set of singular simplices",
			By(inSingular, simplicial_set.SimplicialSubsetSimplicial, SingularSimplicialSet.At(T)))
	}),
})}
