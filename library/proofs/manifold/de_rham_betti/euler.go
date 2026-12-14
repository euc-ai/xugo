// The Euler characteristic is an integer-valued signed dimension sum, also read on a homogeneous basis or by traces.

package de_rham_betti

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/iterate/real/real_sum"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/registry"
)

var EulerFiniteRange = eulerFiniteRangeThm{family.Add(registry.ProofEntry{
	Name: "EulerFiniteRange",
	Key:  "prop_265aeea4885b5376",
	Reading: "This only extends the summation bound; it does not change the manifold " +
		"dimension parameter. The identity holds even without finite-dimensional lower cohomology.",
	Deps: []registry.EntryLike{EulerDef, BettiAboveDimension, real_sum.Superset},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀N:num.",
		Hypotheses: []string{
			"M.dim ≤ N",
		},
		Conclusion: "de_rham_euler(M) = " +
			"real_sum({q:num | q ≤ N}, λq:num. (-&1) ^ q * &de_rham_betti(M, q))",
	},
		"The extra degrees are above M.dim and hence have zero Betti number "+
			"by BettiAboveDimension. Extend the finite sum by these zero terms."),
})}

var EulerEmpty = eulerEmptyThm{family.Add(registry.ProofEntry{
	Name: "EulerEmpty",
	Key:  "prop_c5c528d4522318a1",
	Reading: "The empty manifold is allowed in every dimension, " +
		"and its Euler characteristic is zero in all of them.",
	Deps: []registry.EntryLike{BettiDef, EulerDef, de_rham.EmptyCohomology, real_sum.EqZero},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A).",
		Hypotheses: []string{
			"⋃M.topology = ∅",
		},
		Conclusion: "(∀k:num. de_rham_betti(M, k) = 0) ∧ de_rham_euler(M) = &0",
	},
		"EmptyCohomology computes every degree dimension as zero. "+
			"Substitute these values in the defining finite sum."),
})}

var EulerConvexOpen = eulerConvexOpenThm{family.Add(registry.ProofEntry{
	Name: "EulerConvexOpen",
	Key:  "prop_74325fd0dc4514b9",
	Reading: "This is ordinary de Rham cohomology: a nonempty open Euclidean ball has Euler " +
		"characteristic one in every dimension, not the compact-support sign. Dimension zero is included.",
	Deps: []registry.EntryLike{EulerDef, BettiDef, de_rham.ConvexOpenCohomology, real_sum.Delta},
	Build: family.Card(Statement{
		Binders: "∀n:num. ∀U:set(num → real).",
		Hypotheses: []string{
			"U ∈ euclidean_topology(n)",
			"convex(U)",
		},
		Conclusion: "de_rham_euler(euclidean_open_manifold(n, U)) = COND(U = ∅, &0, &1)",
	},
		"ConvexOpenCohomology gives dimension one only in degree zero when U is nonempty, "+
			"and zero in every degree otherwise. Evaluate the resulting single-term sum."),
})}

var EulerZeroDimension = eulerZeroDimensionThm{family.Add(registry.ProofEntry{
	Name: "EulerZeroDimension",
	Key:  "prop_cb2da0e4183e6e55",
	Reading: "Empty and disconnected zero-manifolds are included. No " +
		"signed-point convention or orientation enters this cohomological count.",
	Deps: []registry.EntryLike{EulerDef, CompactZeroDimensionBetti, real_sum.Clauses},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A).",
		Hypotheses: []string{
			"M.dim = 0",
			"compact_in(M.topology, ⋃M.topology)",
		},
		Conclusion: "de_rham_euler(M) = &card(⋃M.topology)",
	},
		"The degree set has only zero. CompactZeroDimensionBetti identifies "+
			"this Betti number with the finite cardinal of the carrier."),
})}

var EulerIdentityTrace = eulerIdentityTraceThm{family.Add(registry.ProofEntry{
	Name: "EulerIdentityTrace",
	Key:  "prop_eae4262339e04b58",
	Reading: "The trace is real-valued, so the natural dimension is coerced to real. This gives " +
		"the alternating identity-trace formula without a pairing, an orientation or Poincaré duality. " +
		"Finite dimensionality justifies both choice operators; an empty basis gives trace zero.",
	Deps: []registry.EntryLike{
		EulerDef,
		BettiDef,
		de_rham.Complex,
		de_rham.CohomologyModuleDef,
		cochain_complex.CohomologyModuleOn,
		module_dimension.FiniteDimensionalDef,
		module_dimension.DimBasis,
		module_dimension.TraceFromBasis,
		module_dimension.BasisCoordinateDelta,
		module_homomorphism.HomIdentity,
		real_sum.RealModuleSum,
		real_sum.CardAsSum,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A).",
		Hypotheses: []string{
			"∀q:num. finite_dimensional(real_ring, de_rham_cohomology_module(M, q))",
		},
		Conclusion: "de_rham_euler(M) = " +
			"real_sum({q:num | q ≤ M.dim}, " +
			"    λq:num. (-&1) ^ q * module_trace(real_ring, de_rham_cohomology_module(M, q), identity_map))",
	},
		"Choose a finite basis in each degree. TraceFromBasis and BasisCoordinateDelta make "+
			"the identity trace a sum of ones, equal to the real coercion of its dimension by "+
			"DimBasis and RealModuleSum. Substitute degree by degree into EulerDef."),
})}
