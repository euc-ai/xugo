// Finite bases and cohomology isomorphisms compute Betti numbers.

package de_rham_betti

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_kunneth"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/registry"
)

var BettiAboveDimension = bettiAboveDimensionThm{family.Add(registry.ProofEntry{
	Name: "BettiAboveDimension",
	Key:  "prop_dcb92b2930b09470",
	Reading: "No finiteness hypothesis in the lower degrees is needed. Vanishing is a " +
		"statement about the cohomology carrier, not the entire host type of sets of forms.",
	Deps: []registry.EntryLike{
		BettiDef,
		de_rham.Complex,
		de_rham.CohomologyModuleDef,
		de_rham.CohomologyAboveDimension,
		cochain_complex.CohomologyModuleOn,
		module_dimension.FiniteCarrierFiniteDimensional,
		module_dimension.DimZero,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀k:num.",
		Hypotheses: []string{
			"M.dim < k",
		},
		Conclusion: "finite_dimensional(real_ring, de_rham_cohomology_module(M, k)) ∧ " +
			"de_rham_betti(M, k) = 0",
	},
		"CohomologyAboveDimension makes the cohomology carrier the singleton zero class. The "+
			"finite-carrier criterion gives finite dimensionality, and DimZero computes its dimension."),
})}

var BettiBasis = bettiBasisThm{family.Add(registry.ProofEntry{
	Name: "BettiBasis",
	Key:  "prop_9bda98a983d8e916",
	Reading: "The basis is a finite set of cohomology classes, each a set of whole " +
		"normalized forms. No orientation or compactness of the manifold is required.",
	Deps: []registry.EntryLike{
		BettiDef,
		de_rham.Complex,
		de_rham.CohomologyModuleDef,
		cochain_complex.CohomologyModuleOn,
		module_dimension.FiniteBasisDim,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀k:num. " +
			"∀B:set(set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)).",
		Hypotheses: []string{
			"finite(B)",
			"module_basis(real_ring, de_rham_cohomology_module(M, k), B)",
		},
		Conclusion: "finite_dimensional(real_ring, de_rham_cohomology_module(M, k)) ∧ " +
			"de_rham_betti(M, k) = card(B)",
	},
		"Apply FiniteBasisDim to the degree-k cohomology module over the "+
			"real field. Unfold BettiDef to identify the resulting dimension."),
})}

var BettiIsomorphic = bettiIsomorphicThm{family.Add(registry.ProofEntry{
	Name: "BettiIsomorphic",
	Key:  "prop_442042a73f112586",
	Reading: "The point types and manifold dimensions may differ. Finiteness on " +
		"one side is what the first conclusion carries to the other. The equation of " +
		"Betti numbers would hold without it, module_dim taking one value on every " +
		"module with no finite basis, and would then say nothing about dimension.",
	Deps: []registry.EntryLike{
		BettiDef,
		de_rham.Complex,
		de_rham.CohomologyModuleDef,
		cochain_complex.CohomologyModuleOn,
		module_dimension.IsomorphicDim,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀N:smooth_manifold_on(B). ∀k:num.",
		Hypotheses: []string{
			"finite_dimensional(real_ring, de_rham_cohomology_module(M, k))",
			"module_isomorphic(real_ring, de_rham_cohomology_module(M, k), de_rham_cohomology_module(N, k))",
		},
		Conclusion: "finite_dimensional(real_ring, de_rham_cohomology_module(N, k)) ∧ " +
			"de_rham_betti(N, k) = de_rham_betti(M, k)",
	},
		"Use IsomorphicDim on the two cohomology modules over the real "+
			"field. It transfers both finite dimensionality and the dimension."),
})}

var BettiHomogeneousBasis = bettiHomogeneousBasisThm{family.Add(registry.ProofEntry{
	Name: "BettiHomogeneousBasis",
	Key:  "prop_e2237c5f04999e7e",
	Reading: "Degree tags distinguish classes of different degrees even if their " +
		"representations happen to agree. Empty fibres are bases exactly of the zero modules.",
	Deps: []registry.EntryLike{de_rham_kunneth.HomogeneousBasisDef, BettiBasis},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:set(prod(num, " +
			"            set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real))). " +
			"∀k:num.",
		Hypotheses: []string{
			"de_rham_homogeneous_basis(M, E)",
		},
		Conclusion: "finite_dimensional(real_ring, de_rham_cohomology_module(M, k)) ∧ " +
			"de_rham_betti(M, k) = " +
			"card({s:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) | " +
			"        (k, s) ∈ E})",
	},
		"Each degree fibre of E is a basis by definition and finite because it "+
			"injects into E by tagging its degree. Apply BettiBasis to that fibre."),
})}

var CompactZeroDimensionBetti = compactZeroDimensionBettiThm{family.Add(registry.ProofEntry{
	Name: "CompactZeroDimensionBetti",
	Key:  "prop_3821b5fcf6a4a943",
	Reading: "Compactness is essential for the finite cardinal interpretation. An empty " +
		"carrier has cardinal zero; each point contributes one independently of any orientation " +
		"convention. Points of the host type outside the manifold carrier contribute nothing.",
	Deps: []registry.EntryLike{
		BettiDef,
		BettiAboveDimension,
		de_rham.Complex,
		de_rham.CohomologyModuleDef,
		de_rham.DeRhamCocyclesCoboundaries,
		cochain_complex.CohomologyModuleOn,
		cochain_complex.DegreeZeroClassSingleton,
		cochain_complex.CohomologyClassRepresentative,
		cochain_complex.CohomologyClassOperations,
		differential_form.FormZeroDegree,
		differential_form.FunctionForm,
		differential_form.FormAboveDimension,
		module_dimension.FreeModuleFiniteDim,
		module_dimension.IsomorphismDim,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀k:num.",
		Hypotheses: []string{
			"M.dim = 0",
			"compact_in(M.topology, ⋃M.topology)",
		},
		Conclusion: "finite(⋃M.topology) ∧ " +
			"finite_dimensional(real_ring, de_rham_cohomology_module(M, k)) ∧ " +
			"de_rham_betti(M, k) = COND(k = 0, card(⋃M.topology), 0)",
	},
		"Every nonempty zero-dimensional chart is a singleton, so compactness extracts a finite "+
			"singleton cover. Every function on this finite discrete carrier is smooth. Evaluation "+
			"identifies H^0 with its real free module: degree-zero coboundaries are zero "+
			"(DeRhamCocyclesCoboundaries, DegreeZeroClassSingleton) and degree-one forms vanish. "+
			"FreeModuleFiniteDim computes degree zero, and BettiAboveDimension handles positive degrees."),
})}
