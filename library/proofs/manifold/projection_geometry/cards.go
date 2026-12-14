package projection_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/free_module"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/complex/complex_matrix"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var LocalFrame = localFrameThm{family.Add(registry.ProofEntry{
	Name: "LocalFrame",
	Key:  "prop_e4f781c4bce5f43d",
	Deps: []registry.EntryLike{
		module_dimension.IdempotentTraceIsRank,
		module_dimension.TraceFromBasis,
		free_module.DeltaAtBasis,
		linear_independence.BasisWithinSpanning,
		module_dimension.IndependentFullBasis,
		smooth_manifold.FunctionAdd,
		smooth_manifold.FunctionMul,
		smooth_manifold.FunctionFiniteSum,
		smooth_manifold.FunctionReciprocal,
		smooth_manifold.FunctionContinuous,
		smooth_manifold.FunctionRestrict,
		smooth_manifold.OpenSubmanifold,
		smooth_manifold.SmoothFunctionDef,
		vec_smooth.SmoothSqrt,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀r:num. ∀x:A.",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀y:A. y ∈ ⋃M.topology ⇒ projection_rank(E, y) = r",
			"x ∈ ⋃M.topology",
		},
		Conclusion: "∃U:set(A). ∃F:(A → num → num → complex). " +
			"    x ∈ U ∧ smooth_projection_frame(M, E, r, U, F)",
	},
		"On ℂ^(E.size) the trace of E.projection(y) in the delta basis is Σ E.projection(y)_{ii} "+
			"(TraceFromBasis, DeltaAtBasis) and equals the dimension of its image (IdempotentTraceIsRank), "+
			"so the ε in projection_rank is met and every image has dimension r. Choose r columns "+
			"E.projection(x)e_j forming a basis of the image at x (BasisWithinSpanning) and apply complex "+
			"Gram–Schmidt to E.projection(y)e_j, whose squared residuals stay smooth and positive near x. "+
			"The r orthonormal columns span an image of dimension r (IndependentFullBasis), so FF* = "+
			"E.projection(y). The filler promotes smooth_manifold.FunctionSqrt, a sibling of "+
			"FunctionReciprocal, from vec_smooth.SmoothSqrt in charts."),
})}

var TotalManifold = totalManifoldThm{family.Add(registry.ProofEntry{
	Name: "TotalManifold",
	Key:  "prop_8d7a715dc7652d3e",
	Deps: []registry.EntryLike{TotalManifoldDef, LocalFrame},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀E:projection_bundle_ops(A). ∀r:num.",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
		},
		Conclusion: "smooth_manifold_on(projection_total_manifold(M, E, r)) ∧ " +
			"smooth_manifold_map(projection_total_manifold(M, E, r), M, λp:prod(A, num → complex). fst(p))",
	},
		"Local unitary frames identify the projection image with the product of "+
			"a base chart and C^r. Frame transitions are smooth complex linear maps."),
})}

var TotalOrientation = totalOrientationThm{family.Add(registry.ProofEntry{
	Name: "TotalOrientation",
	Key:  "prop_d6442cb591bd8d95",
	Deps: []registry.EntryLike{OrientedManifoldDef, TotalManifold, complex_matrix.RealifiedDeterminant},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). ∀E:projection_bundle_ops(A). ∀r:num.",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
		},
		Conclusion: "oriented_manifold_on(projection_oriented_manifold(M, E, r))",
	},
		"Base coordinates precede complex fibre coordinates. A complex linear "+
			"frame transition has positive real determinant, the squared modulus "+
			"of its complex determinant (complex_matrix.RealifiedDeterminant)."),
})}

var FiberIntegralExistsUnique = fiberIntegralExistsUniqueThm{family.Add(registry.ProofEntry{
	Name: "FiberIntegralExistsUnique",
	Key:  "prop_b49f7625ce4c872b",
	Deps: []registry.EntryLike{LocalFrame, FiberIntegrandCompact},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀ω:(prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real).",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"manifold_form_on(projection_total_manifold(M, E, r), k + 2 * r, ω)",
			"projection_fiber_proper(M, E, r, ω)",
		},
		Conclusion: "projection_has_fiber_integral(M, " +
			"    E, " +
			"    r, " +
			"    k, " +
			"    ω, " +
			"    projection_fiber_integral(M, E, r, k, ω)) ∧ " +
			"(∀β:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    projection_has_fiber_integral(M, E, r, k, ω, β) ⇒ " +
			"    β = projection_fiber_integral(M, E, r, k, ω))",
	},
		"Differentiate compact fibre integrals in a local trivialization. On compact base "+
			"neighborhoods the support bound is uniform. Frame changes preserve the complex fibre "+
			"orientation; change of variables and horizontal insertion glue the local integrals."),
})}

var FiberIntegralCompact = fiberIntegralCompactThm{family.Add(registry.ProofEntry{
	Name: "FiberIntegralCompact",
	Key:  "prop_c68a1057e06bce71",
	Deps: []registry.EntryLike{FiberIntegralExistsUnique},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀ω:(prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real).",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"manifold_form_on(projection_total_manifold(M, E, r), k + 2 * r, ω)",
			"compact_in(projection_total_manifold(M, E, r).topology, " +
				"    manifold_form_support(projection_total_manifold(M, E, r), ω))",
		},
		Conclusion: "compact_in(M.topology, " +
			"    manifold_form_support(M, projection_fiber_integral(M, E, r, k, ω)))",
	}, "The support of the integral lies in the projection of the compact total support."),
})}

var FiberIntegralDifferential = fiberIntegralDifferentialThm{family.Add(registry.ProofEntry{
	Name: "FiberIntegralDifferential",
	Key:  "prop_ed46c111cd3ca6b3",
	Deps: []registry.EntryLike{FiberIntegralExistsUnique, FiberIntegrandCompact},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀ω:(prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real).",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"manifold_form_on(projection_total_manifold(M, E, r), k + 2 * r, ω)",
			"projection_fiber_proper(M, E, r, ω)",
		},
		Conclusion: "manifold_exterior_derivative(M, k, projection_fiber_integral(M, E, r, k, ω)) = " +
			"projection_fiber_integral(M, " +
			"    E, " +
			"    r, " +
			"    suc(k), " +
			"    manifold_exterior_derivative(projection_total_manifold(M, E, r), k + 2 * r, ω))",
	},
		"In each frame integrate the vertical derivative by compact-support "+
			"Stokes. The even fibre dimension leaves a positive sign."),
})}

var FiberIntegralStokes = fiberIntegralStokesThm{family.Add(registry.ProofEntry{
	Name: "FiberIntegralStokes",
	Key:  "prop_c86d0367ef90ec20",
	Reading: "This is the degree below FiberIntegralDifferential: a " +
		"degree-zero fibre integral of a coboundary on the total space vanishes.",
	Deps: []registry.EntryLike{FiberIntegralExistsUnique, FiberIntegrandCompact},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r:num. " +
			"∀η:(prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real).",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"0 < r",
			"manifold_form_on(projection_total_manifold(M, E, r), 2 * r - 1, η)",
			"projection_fiber_proper(M, E, r, η)",
		},
		Conclusion: "projection_fiber_integral(M, " +
			"    E, " +
			"    r, " +
			"    0, " +
			"    manifold_exterior_derivative(projection_total_manifold(M, E, r), 2 * r - 1, η)) = " +
			"λc:prod(set(A), A → num → real). λy:(num → real). λV:(num → num → real). &0",
	},
		"On the 2r vertical coordinate vectors of a framed chart, dη is a sum of "+
			"fibre partial derivatives of η's components, each compactly supported in the "+
			"fibre; each integrates to zero over the fibre, so the zero form satisfies "+
			"the local formula and uniqueness identifies it with the fibre integral."),
})}
