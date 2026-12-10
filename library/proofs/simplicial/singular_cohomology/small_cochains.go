// small_cochains.go — restricting the cochains of K to those of K' is an
// isomorphism in cohomology whenever the real chains of both are chain
// complexes and those of K' include into those of K by a chain homotopy
// equivalence, the cochains being the duals of the chains; and so
// restricting the cochains of a simplicial set of singular simplices closed
// under reading through affine simplices to its simplices small for an open
// cover is an isomorphism in cohomology, the singular cochains of a space
// among them.

package singular_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_complex_duality"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	"github.com/euc-ai/xugo/library/proofs/real/real_ring"
	"github.com/euc-ai/xugo/library/proofs/simplicial/simplicial_chain"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_homology"
	"github.com/euc-ai/xugo/library/proofs/simplicial/singular_set"
	"github.com/euc-ai/xugo/library/registry"
)

// RestrictionCohomologyIsomorphism — restricting the real cochains of K to
// those of K' is an isomorphism in cohomology in every degree whenever the
// real chains of both form complexes and the inclusion of the chains of K'
// into those of K is a chain homotopy equivalence. The cochains are the
// duals of the chains based by the identity on the simplices; the
// transposes of the inclusion and of its homotopy inverse ρ are a cochain
// homotopy equivalence of the duals, the transpose of the inclusion being
// restriction to the simplices of K'; and a cochain homotopy equivalence is
// an isomorphism in cohomology.
var RestrictionCohomologyIsomorphism = restrictionCohomologyIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "RestrictionCohomologyIsomorphism",
	Key:  "prop_394c54ac7903d875",
	Build: family.Theorem(Statement{
		Binders: "∀K K':simplicial_ops((num → real) → A). " +
			"∀ρ:(num → (((num → real) → A) → real) → ((num → real) → A) → real). " +
			"∀k:num.",
		Hypotheses: []string{
			"chain_complex(real_ring, simplicial_chain_complex(real_ring, K))",
			"chain_complex(real_ring, simplicial_chain_complex(real_ring, K'))",
			"chain_homotopy_equivalence(real_ring, " +
				"    simplicial_chain_complex(real_ring, K'), " +
				"    simplicial_chain_complex(real_ring, K), " +
				"    λn:num. λz:(((num → real) → A) → real). z, " +
				"    ρ)",
		},
		Conclusion: "module_isomorphism(real_ring, " +
			"    cohomology_module(singular_cochain_complex_of(K), k), " +
			"    cohomology_module(singular_cochain_complex_of(K'), k), " +
			"    singular_cohomology_restriction(K', k))",
	},
		func(
			a *Argument,
			K, KPrime *Expr[SimplicialOps[singularSimplex]],
			ρ *Expr[Fun2[Nat, realCochain, realCochain]],
			k *Expr[Nat],
			chainsK, chainsKPrime, inclusion Fact,
		) {
			line := module.RegularModuleOn.Read(real_ring.CommRingOn)
			basedK := a.Have(
				"the real chains of K are based by the identity on its simplices",
				"based_chain_complex(real_ring, "+
					"    simplicial_chain_complex(real_ring, K), "+
					"    K.simplices, "+
					"    λn:num. λa:(((num → real) → A) → real). a, "+
					"    λn:num. λa:(((num → real) → A) → real). a)",
				Unfold(simplicial_chain.SimplicialChainComplexDef),
				By(
					a.Unfolded(chainsK, simplicial_chain.SimplicialChainComplexDef),
					free_complex_duality.FreeComplexBased))
			basedKPrime := a.Have(
				"and those of K' by the identity on its simplices",
				"based_chain_complex(real_ring, "+
					"    simplicial_chain_complex(real_ring, K'), "+
					"    K'.simplices, "+
					"    λn:num. λa:(((num → real) → A) → real). a, "+
					"    λn:num. λa:(((num → real) → A) → real). a)",
				Unfold(simplicial_chain.SimplicialChainComplexDef),
				By(
					a.Unfolded(chainsKPrime, simplicial_chain.SimplicialChainComplexDef),
					free_complex_duality.FreeComplexBased))
			cochainsK := a.Have(
				"the cochains of K, the dual of its based chains, form a cochain complex",
				"cochain_complex(real_ring, singular_cochain_complex_of(K))",
				Simp(Fwd(CochainsFreeDual)),
				By(line, free_complex_duality.FreeDualCochainComplex.Read(basedK)))
			cochainsKPrime := a.Have(
				"and so do those of K'",
				"cochain_complex(real_ring, singular_cochain_complex_of(K'))",
				Simp(Fwd(CochainsFreeDual)),
				By(line, free_complex_duality.FreeDualCochainComplex.Read(basedKPrime)))
			transposed := a.Have(
				"restriction to the simplices of K', the transpose of the "+
					"inclusion, and the transpose of ρ are a cochain homotopy equivalence",
				"cochain_homotopy_equivalence(real_ring, "+
					"    singular_cochain_complex_of(K), "+
					"    singular_cochain_complex_of(K'), "+
					"    singular_cochain_restriction(K'), "+
					"    free_dual_map(real_ring, "+
					"        regular_module(real_ring), "+
					"        K.simplices, "+
					"        λn:num. λa:(((num → real) → A) → real). a, "+
					"        λn:num. λa:(((num → real) → A) → real). a, "+
					"        ρ))",
				Simp(Fwd(CochainsFreeDual), Rev(RestrictionFreeDual)),
				By(basedK, inclusion, line, free_complex_duality.FreeDualHomotopyEquivalence.Read(basedKPrime)))
			a.Show(
				"a cochain homotopy equivalence is an isomorphism in cohomology",
				Simp(Fwd(CohomologyRestrictionDef)),
				By(
					cochainsKPrime,
					transposed,
					cochain_complex.CochainHomotopyEquivalenceIsomorphism.Read(cochainsK)))
		}),
})}

// SmallCochainsQuasiIsomorphismOf — restricting the real cochains of a
// simplicial set K to its simplices small for a cover 𝒰 of the space is an
// isomorphism in cohomology in every degree, for K a family of singular
// simplices closed under reading through affine simplices whose faces are
// those of the singular set: the small chains include into the chains of K by
// a chain homotopy equivalence, the small chain retraction its homotopy
// inverse; both are real chain complexes, the small chains by the small-chains
// theorem and the chains of K as those of a simplicial set; and restriction to
// simplices whose chains so include is an isomorphism in cohomology. The
// cochains are the real duals of the chains, so the chain homotopy equivalence
// transposes to a cochain homotopy equivalence and no universal coefficient
// theorem enters.
var SmallCochainsQuasiIsomorphismOf = smallCochainsQuasiIsomorphismOfThm{family.Add(registry.ProofEntry{
	Name: "SmallCochainsQuasiIsomorphismOf",
	Key:  "prop_799adaa1565c590b",
	Reading: "No topology on T is asked: the small-chain theorem reads only " +
		"that the members of 𝒰 belong to T and cover its points. " +
		"simplicial_set(K) is read only for the chains of K to be a chain complex.",
	Build: family.Theorem(
		Statement{
			Binders: "∀T 𝒰:set(set(A)). ∀K:simplicial_ops((num → real) → A). ∀k:num.",
			Hypotheses: []string{
				"«singular and affine-closed»(T, K)",
				"K.d = singular_set(T).d",
				"simplicial_set(K)",
				"𝒰 ⊆ T",
				"⋃T ⊆ ⋃𝒰",
			},
			Conclusion: "module_isomorphism(real_ring, " +
				"    cohomology_module(singular_cochain_complex_of(K), k), " +
				"    cohomology_module(singular_cochain_complex_of(singular_small_set(K, 𝒰)), k), " +
				"    singular_cohomology_restriction(singular_small_set(K, 𝒰), k))",
			Abbrev: Abbrev{
				{Name: "small chains", Text: "simplicial_chain_complex(real_ring, singular_small_set(K, 𝒰))"},
			},
		},
		func(
			a *Argument,
			T, 𝒰 *Expr[Set[Set[A]]],
			K *Expr[SimplicialOps[singularSimplex]],
			k *Expr[Nat],
			singular, closed, faces, simplicial, open, covers Fact,
		) {
			equivalence := a.Have(
				"the small chains include into the chains of K by a chain homotopy "+
					"equivalence, the small chain retraction its homotopy inverse",
				"chain_homotopy_equivalence(real_ring, "+
					"    «small chains», "+
					"    simplicial_chain_complex(real_ring, K), "+
					"    λn:num. λz:(((num → real) → A) → real). z, "+
					"    small_chain_retraction(real_ring, 𝒰, K.d))",
				By(
					singular,
					closed,
					faces,
					open,
					covers,
					singular_homology.SmallChainsHomotopyEquivalence.Read(real_ring.CommRingOn).At(T, 𝒰, K)))
			complexes := a.Have(
				"both are real chain complexes, K being a simplicial set",
				"chain_complex(real_ring, simplicial_chain_complex(real_ring, K)) ∧ "+
					"chain_complex(real_ring, «small chains»)",
				By(
					simplicial,
					simplicial_chain.ChainComplex.Read(real_ring.CommRingOn).At(K),
					singular,
					closed,
					faces,
					singular_homology.SmallChainsComplex.Read(real_ring.CommRingOn).At(T, 𝒰, K)))
			a.Show(
				"so restricting the cochains of K to the small simplices is an isomorphism in cohomology",
				By(
					equivalence,
					complexes,
					RestrictionCohomologyIsomorphism.At(
						K,
						a.TermAs[SimplicialOps[singularSimplex]]("singular_small_set(K, 𝒰)"),
						a.TermAs[Fun2[Nat, realCochain, realCochain]]("small_chain_retraction(real_ring, 𝒰, K.d)"),
						k)))
		}),
})}

// SmallCochainsQuasiIsomorphism — restricting the real singular cochains of
// a space to the simplices small for a cover by open sets is an isomorphism
// in cohomology in every degree: the singular set is a simplicial set of
// singular simplices closed under reading through affine simplices, so
// SmallCochainsQuasiIsomorphismOf applies to it.
var SmallCochainsQuasiIsomorphism = smallCochainsQuasiIsomorphismThm{family.Add(registry.ProofEntry{
	Name: "SmallCochainsQuasiIsomorphism",
	Key:  "prop_cd813391720b89e5",
	Reading: "No topology on T is asked: the small-chain theorem reads only that " +
		"the members of 𝒰 belong to T, open sets when T is a topology, and that they " +
		"cover its points. 𝒰 = ∅ forces ⋃T = ∅, where both cochain complexes are 0.",
	Build: family.Theorem(
		Statement{
			Binders:    "∀T 𝒰:set(set(A)). ∀k:num.",
			Hypotheses: []string{"𝒰 ⊆ T", "⋃T ⊆ ⋃𝒰"},
			Conclusion: "module_isomorphism(real_ring, " +
				"    cohomology_module(singular_cochain_complex(T), k), " +
				"    cohomology_module(singular_cochain_complex_of(«small»), k), " +
				"    singular_cohomology_restriction(«small», k))",
			Abbrev: Abbrev{
				{Name: "small", Text: "singular_small_set(singular_set(T), 𝒰)"},
			},
		},
		func(a *Argument, T, 𝒰 *Expr[Set[Set[A]]], k *Expr[Nat], open, covers Fact) {
			a.Show(
				"the singular cochains are those of the singular set, a simplicial set "+
					"of singular simplices closed under reading through affine simplices",
				Simp(Fwd(ComplexDef)),
				By(
					singular_homology.SingularSetAffineClosed.At(T),
					singular_set.SingularSimplicialSet.At(T),
					open,
					covers,
					SmallCochainsQuasiIsomorphismOf.At(
						T,
						𝒰,
						a.TermAs[SimplicialOps[singularSimplex]]("singular_set(T)"),
						k)))
		}),
})}
