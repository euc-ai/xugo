package projective_bundle

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_matrix"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_topology"
	"github.com/euc-ai/xugo/library/proofs/manifold/chern_weil"
	"github.com/euc-ai/xugo/library/proofs/manifold/form_integral"
	"github.com/euc-ai/xugo/library/proofs/manifold/projection_geometry"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/topology/countability"
	"github.com/euc-ai/xugo/library/proofs/topology/product_topology"
	"github.com/euc-ai/xugo/library/proofs/topology/projection_bundle"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean_topology"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var ProjectiveManifold = projectiveManifoldThm{family.Add(registry.ProofEntry{
	Name: "ProjectiveManifold",
	Key:  "prop_9a6ff9cd4a699523",
	Deps: []registry.EntryLike{
		projection_geometry.LocalFrame,
		module_dimension.IdempotentTraceIsRank,
		smooth_manifold.CompatibleTransition,
		smooth_manifold.SmoothMapCompatibleCharts,
		smooth_manifold.CountableAtlas,
		smooth_manifold.FunctionContinuous,
		vec_smooth.SmoothMul,
		vec_smooth.SmoothReciprocal,
		vec_smooth.SmoothCompose,
		complex_topology.ComplexHausdorff,
		complex_topology.ContinuousIffParts,
		complex_topology.CoordinateRealHomeomorphism,
		euclidean_topology.BoxCompact,
		euclidean_topology.EuclideanSecondCountable,
		continuous.ImageCompact,
		product_topology.Tychonoff,
		product_topology.IndexedHausdorff,
		product_topology.HausdorffProduct,
		product_topology.CompactProduct,
		compact.ClosedSubsetCompact,
		compact.CompactInSubtopology,
		countability.SecondCountableOpenCover,
		countability.SecondCountableImpLindelof,
		countability.SecondCountableSubtopology,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀r:num.",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"0 < r",
		},
		Conclusion: "smooth_manifold_on(projective_bundle_manifold(M, E, r)) ∧ " +
			"smooth_manifold_map(projective_bundle_manifold(M, E, r), " +
			"    M, " +
			"    λp:prod(A, num → num → complex). fst(p)) ∧ " +
			"kc_proper_map(projective_bundle_manifold(M, E, r).topology, " +
			"    M.topology, " +
			"    λp:prod(A, num → num → complex). fst(p))",
	},
		"Frames F exist near every point (projection_geometry.LocalFrame). For Q in a fibre, R = F*QF "+
			"is a trace-one Hermitian idempotent, so R = uu* with |u| = 1 (IdempotentTraceIsRank): some "+
			"R_ll > 0 puts Q in a chart, Q = F ww* F*/|w|² with w_k = R_kl/R_ll inverts it, and transitions "+
			"are base transitions times smooth linear-fractional maps. Hausdorff comes from the product "+
			"laws and second countability from SecondCountableOpenCover over countably many chart domains; "+
			"over a compact K the preimage is closed in K times unit-bounded rows, each row set compact as "+
			"the image of a box under complex_topology.CoordinateRealHomeomorphism. The filler promotes the "+
			"product of compact subsets: compact K(i) in T(i) for i ∈ J give compact indexed_functions(J, "+
			"z, K) in indexed_product_topology(J, z, T), from Tychonoff and IndexedContinuousIff."),
})}

var TautologicalSplitting = tautologicalSplittingThm{family.Add(registry.ProofEntry{
	Name: "TautologicalSplitting",
	Key:  "prop_fb8d66d005119e6c",
	Deps: []registry.EntryLike{
		ProjectiveManifold,
		projection_bundle.RankTrace,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀r:num.",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"0 < r",
		},
		Conclusion: "smooth_projection_bundle(projective_bundle_manifold(M, E, r), " +
			"    projective_tautological(M.topology, E)) ∧ " +
			"smooth_projection_bundle(projective_bundle_manifold(M, E, r), " +
			"    projective_complement(M.topology, E)) ∧ " +
			"projection_isomorphic(projective_bundle_manifold(M, E, r).topology, " +
			"    projection_pullback(projective_bundle_manifold(M, E, r).topology, " +
			"        λp:prod(A, num → num → complex). fst(p), " +
			"        E), " +
			"    projection_sum(projective_tautological(M.topology, E), " +
			"        projective_complement(M.topology, E))) ∧ " +
			"(∀p:prod(A, num → num → complex). " +
			"    p ∈ projective_space(M.topology, E) ⇒ " +
			"    projection_rank(projective_tautological(M.topology, E), p) = 1 ∧ " +
			"    projection_rank(projective_complement(M.topology, E), p) = r - 1)",
	},
		"The matrices Q and E.projection − Q are orthogonal smooth projections. Addition of "+
			"their image vectors identifies their external direct sum with im E.projection. Each "+
			"rank is the trace of its projection at the point (RankTrace): Q has trace one, the "+
			"line being one-dimensional, and E.projection − Q the trace of E.projection less one."),
})}

var PullbackInjective = pullbackInjectiveThm{family.Add(registry.ProofEntry{
	Name: "PullbackInjective",
	Key:  "prop_20d22ec59355448a",
	Deps: []registry.EntryLike{ProjectiveLeftInverse},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀a b:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"0 < r",
			"a ∈ de_rham_cohomology_module(M, k).carrier",
			"b ∈ de_rham_cohomology_module(M, k).carrier",
			"de_rham_pullback(projective_bundle_manifold(M, E, r), " +
				"    M, " +
				"    k, " +
				"    λp:prod(A, num → num → complex). fst(p))(a) = " +
				"de_rham_pullback(projective_bundle_manifold(M, E, r), " +
				"    M, " +
				"    k, " +
				"    λp:prod(A, num → num → complex). fst(p))(b)",
		},
		Conclusion: "a = b",
	},
		"Integrate along the compact projective fibres after wedging with "+
			"c1(S*)^(r-1). Affine polar coordinates give fibre integral one in the complex "+
			"orientation. The projection formula therefore supplies a left inverse."),
})}

var CompactPullbackInjective = compactPullbackInjectiveThm{family.Add(registry.ProofEntry{
	Name: "CompactPullbackInjective",
	Key:  "prop_183d927f64f35f80",
	Deps: []registry.EntryLike{CompactProjectiveLeftInverse},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀a b:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"0 < r",
			"a ∈ compact_de_rham_module(M, k).carrier",
			"b ∈ compact_de_rham_module(M, k).carrier",
			"compact_de_rham_pullback(projective_bundle_manifold(M, E, r), " +
				"    M, " +
				"    k, " +
				"    λp:prod(A, num → num → complex). fst(p), " +
				"    a) = " +
				"compact_de_rham_pullback(projective_bundle_manifold(M, E, r), " +
				"    M, " +
				"    k, " +
				"    λp:prod(A, num → num → complex). fst(p), " +
				"    b)",
		},
		Conclusion: "a = b",
	},
		"The same fibre integral left inverse preserves compact support; "+
			"properness makes the initial pullback compactly supported."),
})}

var ModelOrientation = modelOrientationThm{family.Add(registry.ProofEntry{
	Name: "ModelOrientation",
	Key:  "prop_53f14b333b59158a",
	Deps: []registry.EntryLike{
		ProjectiveManifold,
		form_integral.OrientedZeroDimension,
		compact.FiniteCompact,
		smooth_manifold.FunctionConstant,
		smooth_manifold.AtlasMemberCompatible,
		smooth_manifold.CompatibleTransition,
		vec_smooth.DiffeomorphismJacobianNonzero,
		complex_matrix.RealifiedDeterminant,
	},
	Build: family.Card(Statement{
		Binders:    "∀r:num.",
		Hypotheses: []string{"0 < r"},
		Conclusion: "oriented_manifold_on(projective_model_manifold(r)) ∧ " +
			"compact_in(projective_model_manifold(r).topology, ⋃projective_model_manifold(r).topology)",
	},
		"ProjectiveManifold at dimension zero, over the point with the trivial rank-r bundle "+
			"(smooth_manifold.FunctionConstant, trace r), gives the smooth structure, and properness "+
			"of fst onto the compact point (compact.FiniteCompact) gives compactness. At r = 1 the "+
			"dimension is zero and form_integral.OrientedZeroDimension orients it; for r ≥ 2 a "+
			"transition is a linear-fractional map holomorphic in the interleaved coordinates, whose "+
			"real Jacobian determinant is |det_ℂ|² (complex_matrix.RealifiedDeterminant), nonzero "+
			"since the transition is a diffeomorphism (CompatibleTransition, "+
			"DiffeomorphismJacobianNonzero). The filler promotes the point as a 0-manifold: "+
			"smooth_manifold_on(mk_manifold(0, {U:set(bool) | U ⊆ {⊤}}, {({⊤}, λb:bool. λi:num. &0)}))."),
})}

var FiberIntegral = fiberIntegralThm{family.Add(registry.ProofEntry{
	Name: "FiberIntegral",
	Key:  "prop_80ab0762e21381c4",
	Deps: []registry.EntryLike{ModelOrientation, ProjectiveManifold},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀ω:(prod(set(prod(A, num → num → complex)), prod(A, num → num → complex) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real).",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"0 < r",
			"manifold_form_on(projective_bundle_manifold(M, E, r), k + 2 * (r - 1), ω)",
		},
		Conclusion: "manifold_form_on(M, k, projective_fiber_integral(M, E, r, k, ω)) ∧ " +
			"(∀U:set(A). ∀F:(A → num → num → complex). " +
			"    smooth_projection_frame(M, E, r, U, F) ⇒ " +
			"    manifold_form_restrict(M, U, projective_fiber_integral(M, E, r, k, ω)) = " +
			"    manifold_fiber_integral(open_submanifold(M, U), " +
			"        projective_model_manifold(r), " +
			"        k, " +
			"        manifold_form_pullback( " +
			"            product_manifold(open_submanifold(M, U), projective_model_manifold(r)), " +
			"            projective_bundle_manifold(M, E, r), " +
			"            k + 2 * (r - 1), " +
			"            projective_frame_map(r, F), " +
			"            ω)))",
	},
		"The compact oriented projective fibre permits differentiation under the "+
			"integral. Unitary transition maps preserve fibre orientation; horizontal "+
			"insertion and change of variables make the local formulas agree."),
})}

var HyperplaneNormalization = hyperplaneNormalizationThm{family.Add(registry.ProofEntry{
	Name: "HyperplaneNormalization",
	Key:  "prop_88aa15d5f5849a37",
	Deps: []registry.EntryLike{FiberIntegral, chern_weil.ChernClosed},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀r:num.",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"0 < r",
		},
		Conclusion: "projective_fiber_integral(M, " +
			"    E, " +
			"    r, " +
			"    0, " +
			"    projective_hyperplane_power(M, E, r, r - 1)) = " +
			"manifold_form_unit(M)",
	},
		"The dual tautological Chern form restricts to the positive hyperplane "+
			"form. Its top power integrates to one, computed in an affine chart by "+
			"polar coordinates and the normalized 2 pi curvature factor."),
})}

var ProjectiveLeftInverse = projectiveLeftInverseThm{family.Add(registry.ProofEntry{
	Name: "ProjectiveLeftInverse",
	Key:  "prop_2b87aff38e726ece",
	Deps: []registry.EntryLike{
		HyperplaneNormalization,
		FiberIntegralDifferential,
		FiberIntegralStokes,
		form_integral.FiberIntegralProjectionFormula,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀a:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"0 < r",
			"a ∈ de_rham_cohomology_module(M, k).carrier",
		},
		Conclusion: "projective_fiber_class(M, " +
			"    E, " +
			"    r, " +
			"    k, " +
			"    de_rham_wedge(projective_bundle_manifold(M, E, r), " +
			"        k, " +
			"        2 * (r - 1), " +
			"        de_rham_pullback(projective_bundle_manifold(M, E, r), " +
			"            M, " +
			"            k, " +
			"            λp:prod(A, num → num → complex). fst(p))(a), " +
			"        de_rham_class(projective_bundle_manifold(M, E, r), " +
			"            2 * (r - 1), " +
			"            projective_hyperplane_power(M, E, r, r - 1)))) = " +
			"a",
	},
		"The fibre projection formula and hyperplane normalization give a left inverse on "+
			"representatives. Fibre Stokes shows it descends to the actual de Rham quotient."),
})}

var FiberIntegralCompact = fiberIntegralCompactThm{family.Add(registry.ProofEntry{
	Name: "FiberIntegralCompact",
	Key:  "prop_99db6e33817ad101",
	Deps: []registry.EntryLike{FiberIntegral},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀ω:(prod(set(prod(A, num → num → complex)), prod(A, num → num → complex) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real).",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"0 < r",
			"manifold_form_on(projective_bundle_manifold(M, E, r), k + 2 * (r - 1), ω)",
			"compact_in(projective_bundle_manifold(M, E, r).topology, " +
				"    manifold_form_support(projective_bundle_manifold(M, E, r), ω))",
		},
		Conclusion: "compact_in(M.topology, " +
			"    manifold_form_support(M, projective_fiber_integral(M, E, r, k, ω)))",
	}, "The base support is contained in the image of the compact total support."),
})}

var FiberIntegralDifferential = fiberIntegralDifferentialThm{family.Add(registry.ProofEntry{
	Name: "FiberIntegralDifferential",
	Key:  "prop_e0ab204acf88561a",
	Deps: []registry.EntryLike{FiberIntegral},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀ω:(prod(set(prod(A, num → num → complex)), prod(A, num → num → complex) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real).",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"0 < r",
			"manifold_form_on(projective_bundle_manifold(M, E, r), k + 2 * (r - 1), ω)",
		},
		Conclusion: "manifold_exterior_derivative(M, k, projective_fiber_integral(M, E, r, k, ω)) = " +
			"projective_fiber_integral(M, " +
			"    E, " +
			"    r, " +
			"    suc(k), " +
			"    manifold_exterior_derivative(projective_bundle_manifold(M, E, r), k + 2 * (r - 1), ω))",
	},
		"Local product differentiation and Stokes on the compact projective fibre "+
			"remove the vertical derivative; its even dimension leaves positive sign."),
})}

var FiberIntegralStokes = fiberIntegralStokesThm{family.Add(registry.ProofEntry{
	Name: "FiberIntegralStokes",
	Key:  "prop_897893e8740859ac",
	Reading: "This is the degree below FiberIntegralDifferential: a degree-zero " +
		"fibre integral of a coboundary on the projective bundle vanishes.",
	Deps: []registry.EntryLike{FiberIntegral, ModelOrientation, form_integral.ManifoldStokes},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r:num. " +
			"∀η:(prod(set(prod(A, num → num → complex)), prod(A, num → num → complex) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real).",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"1 < r",
			"manifold_form_on(projective_bundle_manifold(M, E, r), 2 * (r - 1) - 1, η)",
		},
		Conclusion: "projective_fiber_integral(M, " +
			"    E, " +
			"    r, " +
			"    0, " +
			"    manifold_exterior_derivative(projective_bundle_manifold(M, E, r), 2 * (r - 1) - 1, η)) = " +
			"λc:prod(set(A), A → num → real). λy:(num → real). λV:(num → num → real). &0",
	},
		"In a local frame the degree-zero fibre integral of dη is, at each base point, "+
			"the integral over the compact model fibre of the exterior derivative of a "+
			"top-minus-one form; ManifoldStokes on the closed oriented model makes it zero."),
})}

var CompactProjectiveLeftInverse = compactProjectiveLeftInverseThm{family.Add(registry.ProofEntry{
	Name: "CompactProjectiveLeftInverse",
	Key:  "prop_3bb63db5ccf139a4",
	Deps: []registry.EntryLike{
		HyperplaneNormalization,
		FiberIntegralCompact,
		FiberIntegralDifferential,
		FiberIntegralStokes,
		form_integral.FiberIntegralProjectionFormula,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀a:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"0 < r",
			"a ∈ compact_de_rham_module(M, k).carrier",
		},
		Conclusion: "projective_compact_fiber_class(M, " +
			"    E, " +
			"    r, " +
			"    k, " +
			"    compact_de_rham_product(projective_bundle_manifold(M, E, r), " +
			"        k, " +
			"        2 * (r - 1), " +
			"        compact_de_rham_pullback(projective_bundle_manifold(M, E, r), " +
			"            M, " +
			"            k, " +
			"            λp:prod(A, num → num → complex). fst(p), " +
			"            a), " +
			"        de_rham_class(projective_bundle_manifold(M, E, r), " +
			"            2 * (r - 1), " +
			"            projective_hyperplane_power(M, E, r, r - 1)))) = " +
			"a",
	},
		"Proper projective pullback preserves compact support. The projection "+
			"formula and hyperplane normalization give the identity, and fibre Stokes "+
			"and compact support preservation make the compact quotient map well defined."),
})}
