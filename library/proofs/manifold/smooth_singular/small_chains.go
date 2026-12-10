// Small smooth chains. The smooth singular set is singular and affine-closed
// (SmoothSetAffineClosed): its simplices are singular simplices, closed under
// reading through affine simplices, and with the faces of the singular set it
// is the kind of simplicial set the small-chains theorems of singular homology
// and cohomology read. So for a cover 𝒰 of ⋃T by members of T the small
// smooth chains include into the smooth chains by a quasi-isomorphism
// (SmoothSmallChainsQuasiIsomorphism), and restricting the smooth singular
// cochains to the small simplices is an isomorphism in cohomology
// (SmoothSmallCochainsQuasiIsomorphism).

package smooth_singular

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_set"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_cohomology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_homology"
	"github.com/euc-ai/xugo/library/registry"
)

// SmoothSetAffineClosed — the smooth singular set is singular and
// affine-closed: its simplices are singular simplices (SmoothSimplexSingular),
// and a smooth simplex read through an affine simplex is smooth
// (SmoothThroughAffineSimplex). This, with K.d = singular_set(T).d and K a
// simplicial set, is what the small-chains theorems of singular homology and
// cohomology read of a family K of simplices; the smooth singular set has the
// faces of the singular set as a simplicial subset of it.
var SmoothSetAffineClosed = smoothSetAffineClosedThm{family.Add(registry.ProofEntry{
	Name: "SmoothSetAffineClosed",
	Key:  "prop_bcaf8833d3cf7c85",
	Build: family.Theorem(Statement{
		Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)).",
		Conclusion: "«singular and affine-closed»(T, smooth_singular_set⟨n⟩(T, 𝒜))",
	}, func(a *Argument, n *Expr[Nat], T *Expr[Set[Set[A]]], 𝒜 *Expr[atlas]) {
		a.Show(
			"its simplices, the smooth simplices, are singular "+
				"and closed under reading through affine simplices",
			SplitConjAll(
				Case(
					"a smooth simplex is a singular simplex",
					Cite(SmoothSimplexSingular)),
				Case(
					"and one read through an affine simplex is smooth",
					Simp(Fwd(SingularSetDef)),
					Cite(SmoothThroughAffineSimplex))))
	}),
})}

// SmoothSmallChainsQuasiIsomorphism — the smooth chains on the simplices
// small for a cover 𝒰 of ⋃T by members of T compute the smooth singular
// homology: the inclusion of the small smooth chains into the smooth chains is
// a quasi-isomorphism. The smooth singular set is a simplicial set of singular
// simplices closed under reading through affine simplices, with the faces of
// the singular set, which is what the small-chains theorem
// (singular_homology.SmallChainsQuasiIsomorphismOf) reads.
var SmoothSmallChainsQuasiIsomorphism = smoothSmallChainsQuasiIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "SmoothSmallChainsQuasiIsomorphism",
	Key:  "prop_5681202cf6314a5",
	Reading: "𝒰 is any subfamily of T whose union holds ⋃T, its members open " +
		"sets when T is a topology; T need not be one. Where (T, 𝒜) is no manifold " +
		"there are no smooth simplices and both complexes are 0; 𝒰 = ∅ forces ⋃T = ∅.",
	Build: family.Theorem(
		Statement{
			Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀𝒰:set(set(A)).",
			Hypotheses: []string{"𝒰 ⊆ T", "⋃T ⊆ ⋃𝒰"},
			Conclusion: "quasi_isomorphism(real_ring, " +
				"    «small chains», " +
				"    smooth_singular_complex⟨n⟩(T, 𝒜), " +
				"    (λk:num. λz:(((num → real) → A) → real). z))",
		},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			𝒜 *Expr[atlas],
			𝒰 *Expr[Set[Set[A]]],
			open, covers Fact,
		) {
			a.Show(
				"the smooth chains are those of the smooth singular set, a simplicial "+
					"set, singular and affine-closed, with the faces of the singular set",
				Simp(Fwd(ChainComplexDef)),
				By(
					SmoothSetAffineClosed.At(n, T, 𝒜),
					SmoothSingularSet.At(n, T, 𝒜),
					simplicial_set.SimplicialSubsetFacesDegeneracies,
					SmoothSingularSimplicial.At(n, T, 𝒜),
					open,
					covers,
					singular_homology.SmallChainsQuasiIsomorphismOf.Read(real_ring.CommRingOn).At(
						T,
						𝒰,
						a.TermAs[simplicial_set.SimplicialOps[simplexMap]]("smooth_singular_set⟨n⟩(T, 𝒜)"))))
		}),
})}

// SmoothSmallCochainsQuasiIsomorphism — restricting the real smooth singular
// cochains to the smooth simplices small for a cover 𝒰 of ⋃T by members of T
// is an isomorphism in cohomology in every degree: the small-cochains theorem
// (singular_cohomology.SmallCochainsQuasiIsomorphismOf) at the smooth singular
// set, a simplicial set of singular simplices closed under reading through
// affine simplices, with the faces of the singular set.
var SmoothSmallCochainsQuasiIsomorphism = smoothSmallCochainsQuasiIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "SmoothSmallCochainsQuasiIsomorphism",
	Key:  "prop_fc68a12462992bb4",
	Reading: "𝒰 is any subfamily of T whose union holds ⋃T; T need not be a topology. Every degree " +
		"k, 0 included. Where (T, 𝒜) is no manifold both cochain complexes are 0; 𝒰 = ∅ forces ⋃T = ∅.",
	Build: family.Theorem(
		Statement{
			Binders:    "∀n:num. ∀T:set(set(A)). ∀𝒜:set(prod(set(A), A → num → real)). ∀𝒰:set(set(A)). ∀k:num.",
			Hypotheses: []string{"𝒰 ⊆ T", "⋃T ⊆ ⋃𝒰"},
			Conclusion: "module_isomorphism(real_ring, " +
				"    smooth_singular_cohomology_module⟨n⟩(T, 𝒜, k), " +
				"    cohomology_module(singular_cochain_complex_of(«small»), k), " +
				"    singular_cohomology_restriction(«small», k))",
		},
		func(
			a *Argument,
			n *Expr[Nat],
			T *Expr[Set[Set[A]]],
			𝒜 *Expr[atlas],
			𝒰 *Expr[Set[Set[A]]],
			k *Expr[Nat],
			open, covers Fact,
		) {
			a.Show(
				"the smooth singular cochains are those of the smooth singular set: "+
					"a simplicial set, singular and affine-closed, with the singular faces",
				Simp(Fwd(CohomologyModuleDef)),
				By(
					SmoothSetAffineClosed.At(n, T, 𝒜),
					SmoothSingularSet.At(n, T, 𝒜),
					simplicial_set.SimplicialSubsetFacesDegeneracies,
					SmoothSingularSimplicial.At(n, T, 𝒜),
					open,
					covers,
					singular_cohomology.SmallCochainsQuasiIsomorphismOf.At(
						T,
						𝒰,
						a.TermAs[simplicial_set.SimplicialOps[simplexMap]]("smooth_singular_set⟨n⟩(T, 𝒜)"),
						k)))
		}),
})}
