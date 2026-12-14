// Homogeneous bases have finite degree range, and their coefficient records are modules.

package de_rham_kunneth

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/registry"
)

var HomogeneousBasisExists = homogeneousBasisExistsThm{family.Add(registry.ProofEntry{
	Name: "HomogeneousBasisExists",
	Key:  "prop_7edfeba2ab07878b",
	Reading: "Finite dimensionality is required in each degree. The finite manifold dimension " +
		"makes the union of the degreewise bases finite; no compactness or orientability is assumed.",
	Deps: []registry.EntryLike{
		HomogeneousBasisDef,
		de_rham.CohomologyAboveDimension,
		module_dimension.FiniteDimensionalBasis,
		linear_independence.IndependentEmpty,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A).",
		Hypotheses: []string{
			"∀q:num. finite_dimensional(real_ring, de_rham_cohomology_module(M, q))",
		},
		Conclusion: "∃E:set(prod(num, " +
			"            set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real))). " +
			"    de_rham_homogeneous_basis(M, E)",
	},
		"Choose finite bases in the finitely many degrees from zero through "+
			"M.dim and take their degree-tagged union. CohomologyAboveDimension "+
			"gives zero modules in all higher degrees, whose basis is empty."),
})}

var HomogeneousBasisDegreeBound = homogeneousBasisDegreeBoundThm{family.Add(registry.ProofEntry{
	Name: "HomogeneousBasisDegreeBound",
	Key:  "prop_867e168c183e678c",
	Deps: []registry.EntryLike{
		HomogeneousBasisDef,
		de_rham.CohomologyAboveDimension,
		linear_independence.IndependentZeroNotIn,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:set(prod(num, " +
			"            set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real))). " +
			"∀e:prod(num, set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)).",
		Hypotheses: []string{
			"de_rham_homogeneous_basis(M, E)",
			"e ∈ E",
		},
		Conclusion: "fst(e) ≤ M.dim",
	},
		"If the degree exceeds M.dim, its entire cohomology carrier is the "+
			"singleton zero class. The basis fibre is independent and therefore cannot "+
			"contain this class, contradicting membership of the tagged element."),
})}

var KunnethCoefficientModule = kunnethCoefficientModuleThm{family.Add(registry.ProofEntry{
	Name: "KunnethCoefficientModule",
	Key:  "prop_a146a9c1065f42f5",
	Reading: "No basis or finiteness hypothesis on E is needed for this " +
		"module construction. Labels above k carry forced zero coordinates.",
	Deps: []registry.EntryLike{
		KunnethCoefficientModuleDef,
		de_rham.Complex,
		de_rham.CohomologyModuleDef,
		cochain_complex.CohomologyModuleOn,
		function_module.IndexedProductModule,
		submodule.ZeroSubmodule,
		submodule.SubmoduleModuleOn,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀k:num. " +
			"∀E:set(prod(num, set(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real))).",
		Conclusion: "module_on(real_ring, de_rham_kunneth_module(M, k, E))",
	},
		"For a label at most k use de_rham.Complex and CohomologyModuleOn in the difference "+
			"degree. For a higher label use the zero submodule of H^0. IndexedProductModule "+
			"assembles these into a module, also when E is infinite or empty."),
})}
