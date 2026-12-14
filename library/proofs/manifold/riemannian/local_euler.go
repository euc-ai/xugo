// The normalized curvature Pfaffian is a closed local form and agrees on positive overlaps.

package riemannian

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/form_integral"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var LocalEulerForm = localEulerFormThm{family.Add(registry.ProofEntry{
	Name: "LocalEulerForm",
	Key:  "prop_e9ed39dd0451b65d",
	Deps: []registry.EntryLike{
		localEulerDef,
		ConnectionSkew,
		vec_form.CurvatureSkew,
		vec_form.FormModule,
		vec_form.PfaffianForm,
	},
	Build: family.Card(Statement{
		Binders:    "∀n:num. ∀U:set(num → real). ∀G E:((num → real) → num → num → real).",
		Hypotheses: []string{"riemannian_local_frame⟨n⟩(U, G, E)"},
		Conclusion: "vec_form_on⟨n⟩(U, n, riemannian_local_euler_form⟨n⟩(U, G, E))",
	},
		"The connection curvature is a skew matrix of two-forms. Constant "+
			"multiplication by 1/(2π) preserves each two-form carrier and "+
			"padding, so its order-n Pfaffian is a normalized smooth n-form."),
})}

var LocalEulerScale = localEulerScaleThm{family.Add(registry.ProofEntry{
	Name: "LocalEulerScale",
	Key:  "prop_366ac1f08dcb2f89",
	Deps: []registry.EntryLike{
		localEulerDef,
		ConnectionSkew,
		vec_form.CurvatureForm,
		vec_form.PfaffianScale,
	},
	Build: family.Card(Statement{
		Binders:    "∀n:num. ∀U:set(num → real). ∀G E:((num → real) → num → num → real). ∀m:num.",
		Hypotheses: []string{"riemannian_local_frame⟨n⟩(U, G, E)", "n = 2 * m"},
		Conclusion: "riemannian_local_euler_form⟨n⟩(U, G, E) = " +
			"(λy:(num → real). λP:(num → num → real). " +
			"    (&1 / (&2 * π)) ^ m * " +
			"    vec_form_pfaffian⟨n⟩(U, " +
			"        n, " +
			"        vec_form_curvature⟨n⟩(U, n, riemannian_connection⟨n⟩(U, G, E)), " +
			"        y, " +
			"        P))",
	},
		"Apply the homogeneous Pfaffian scaling law in order 2m to the constant factor "+
			"1/(2π). At m=0 the factor is one and the empty matching remains the normalized unit."),
})}

var LocalEulerFrameIndependent = localEulerFrameIndependentThm{family.Add(registry.ProofEntry{
	Name: "LocalEulerFrameIndependent",
	Key:  "prop_c30b7b7a022cb330",
	Deps: []registry.EntryLike{
		PositiveFrameDef,
		LocalFrameDef,
		LocalEulerForm,
		LocalIsometryFrameChange,
		LocalIsometryCurvaturePfaffian,
		smooth_manifold.ChartOpenImage,
		vec_form.PullbackIdentity,
		vec_smooth.LinearSmoothMap,
		vec_smooth.JacobianDerivative,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀E F:((num → real) → num → num → real).",
		Hypotheses: []string{
			"riemannian_positive_frame(M, g, c, E)",
			"riemannian_positive_frame(M, g, c, F)",
		},
		Conclusion: "riemannian_local_euler_form⟨M.dim⟩(«chart image»(c), g(c), E) = " +
			"riemannian_local_euler_form⟨M.dim⟩(«chart image»(c), g(c), F)",
	},
		"Apply LocalIsometryFrameChange and LocalIsometryCurvaturePfaffian on U₁ = U₂ = «chart image»(c) "+
			"with G₁ = G₂ = g(c), E₁ = E, E₂ = F, and τ = id. The Jacobian is the identity with determinant "+
			"1, and both frames have positive determinant, so det(H) = 1 everywhere on «chart image»(c). "+
			"PullbackIdentity simplifies id* to the identity on normalized forms, giving equality."),
})}

var LocalEulerOverlap = localEulerOverlapThm{family.Add(registry.ProofEntry{
	Name: "LocalEulerOverlap",
	Key:  "prop_4cd9d257626c6b48",
	Deps: []registry.EntryLike{
		MetricDef,
		PositiveFrameDef,
		LocalFrameDef,
		LocalEulerForm,
		LocalIsometryFrameChange,
		LocalIsometryCurvaturePfaffian,
		form_integral.PositiveTransition,
		smooth_manifold.CompatibleTransition,
		smooth_manifold.ChartOpenImage,
		vec_form.PullbackDef,
		vec_smooth.SmoothSubset,
		vec_smooth.LinearSmoothMap,
		vec_smooth.JacobianDerivative,
	},
	Reading: "Both charts must be positive for this unsigned equality. A " +
		"general compatible overlap may have determinant minus one, whose Pfaffian " +
		"sign cannot be discarded. Normalization is to the actual overlap image.",
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀c d:prod(set(A), A → num → real). " +
			"∀E F:((num → real) → num → num → real).",
		Hypotheses: []string{
			"riemannian_positive_frame(M, g, c, E)",
			"riemannian_positive_frame(M, g, d, F)",
			"positive_manifold_chart(M, c)",
			"positive_manifold_chart(M, d)",
		},
		Conclusion: "normalize_on(«overlap»(c, d), " +
			"    (λP:(num → num → real). &0), " +
			"    riemannian_local_euler_form⟨M.dim⟩(«chart image»(c), g(c), E)) = " +
			"vec_form_pullback⟨M.dim, M.dim⟩(«overlap»(c, d), " +
			"    M.dim, " +
			"    «transition»(c, d), " +
			"    riemannian_local_euler_form⟨M.dim⟩(«chart image»(d), g(d), F))",
	},
		"Let U₁ = «overlap»(c, d) ⊆ «chart image»(c) and U₂ = «chart image»(d). By SmoothSubset, "+
			"(g(c), E) is a local frame on U₁. Apply LocalIsometryFrameChange and "+
			"LocalIsometryCurvaturePfaffian first to τ = «transition»(c, d) : U₁ → U₂ (where MetricDef "+
			"gives the isometry and PositiveTransition plus positivity of E, F give det(H) = 1) to get "+
			"τ* e(U₂, g(d), F) = e(U₁, g(c), E), and second to the open inclusion τ = id : U₁ → «chart "+
			"image»(c) with E₁ = E₂ = E (where H = I, det(H) = 1) to get id*_{U₁} e(«chart image»(c), "+
			"g(c), E) = e(U₁, g(c), E). Identity pullback to U₁ is normalized restriction."),
})}
