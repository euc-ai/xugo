package singular_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/registry"
)

// SubspaceComplex — the singular cochain complex of a subspace U of T is the
// complex of cochains on the singular simplices of T that lie inside U: the
// singular cochain complex of a space is the cochain complex of its singular
// set, and the singular set of the subspace is that of T restricted to U.
var SubspaceComplex = subspaceComplexThm{family.Add(registry.ProofEntry{
	Name: "SubspaceComplex",
	Key:  "prop_97ce82427b5c1ad3",
	Build: family.Theorem(
		Statement{
			Binders: "∀T:set(set(A)). ∀U:set(A).",
			Conclusion: "singular_cochain_complex(subtopology(T, U)) = " +
				"singular_cochain_complex_of(singular_restricted_set(singular_set(T), U))",
		},
		func(a *Argument, T *Expr[Set[Set[A]]], U *Expr[Set[A]]) {
			a.Show(
				"the complex of the subspace is that of its singular set, T's restricted to U",
				Simp(Fwd(ComplexDef), Fwd(singular_set.SubspaceSingularSet)),
				Refl())
		}),
})}
