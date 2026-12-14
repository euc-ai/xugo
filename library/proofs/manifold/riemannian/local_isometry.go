// Local isometries transform coframes, connections, curvature and Euler Pfaffians by one orthogonal gauge law.

package riemannian

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var LocalIsometryFrameChange = localIsometryFrameChangeThm{family.Add(registry.ProofEntry{
	Name: "LocalIsometryFrameChange",
	Key:  "prop_cd96b59be40113d8",
	Deps: []registry.EntryLike{
		localIsometryFrameChangeDef,
		LocalFrameDef,
		LocalMetricDef,
		LocalFrameInverse,
		vec_form.FormZeroDegree,
		vec_form.FormOrthogonalOnDef,
		vec_smooth.SmoothMapCompose,
		vec_smooth.SmoothPartial,
		vec_smooth.SmoothSum,
		vec_smooth.SmoothMul,
		determinant.DeterminantMultiplicative,
		determinant.DeterminantTranspose,
		determinant.MatrixInverse,
	},
	Reading: "The determinant sign is pointwise; a disconnected source open set U₁ need not " +
		"have a single sign. Since E₁ᵀ G₁ E₁ = I, E₂ᵀ G₂ E₂ = I, and Jᵀ G₂(τ) J = G₁, all three " +
		"determinants det(J), det(E₁), det(E₂(τ)) are nonzero and det(G₂(τ)) > 0, so det(H) ∈ {1, " +
		"-1} matches the sign of their product, including the empty determinant 1 in dimension zero.",
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀U₁ U₂:set(num → real). " +
			"∀τ:((num → real) → num → real). " +
			"∀G₁ G₂ E₁ E₂:((num → real) → num → num → real).",
		Hypotheses: []string{
			"riemannian_local_frame⟨n⟩(U₁, G₁, E₁)",
			"riemannian_local_frame⟨n⟩(U₂, G₂, E₂)",
			"vec_smooth_map_on⟨n, n⟩(U₁, τ)",
			"∀y:(num → real). y ∈ U₁ ⇒ τ(y) ∈ U₂",
			"∀y:(num → real). " +
				"    y ∈ U₁ ⇒ " +
				"    G₁(y) = " +
				"    matrix_product(real_ring, " +
				"        n, " +
				"        transpose(vec_jacobian_matrix⟨n, n⟩(τ, y)), " +
				"        matrix_product(real_ring, n, G₂(τ(y)), vec_jacobian_matrix⟨n, n⟩(τ, y)))",
		},
		Conclusion: "vec_form_orthogonal_on⟨n⟩(U₁, " +
			"    n, " +
			"    riemannian_isometry_frame_change⟨n⟩(U₁, τ, G₂, E₁, E₂)) ∧ " +
			"(∀y:(num → real). " +
			"    y ∈ U₁ ⇒ " +
			"    determinant(real_ring, " +
			"        n, " +
			"        (λi:num. λj:num. " +
			"            riemannian_isometry_frame_change⟨n⟩(U₁, τ, G₂, E₁, E₂, i, j, y, «empty frame»))) = " +
			"    COND(&0 < " +
			"        vec_jacobian_determinant⟨n⟩(τ, y) * " +
			"        determinant(real_ring, n, E₁(y)) * " +
			"        determinant(real_ring, n, E₂(τ(y))), " +
			"        &1, " +
			"        -&1))",
	},
		"The metric isometry gives (J E₁)ᵀ G₂(τ) (J E₁) = E₁ᵀ G₁ E₁ = I, so J E₁ is invertible "+
			"with two-sided inverse (J E₁)ᵀ G₂(τ). Hence H = (J E₁)ᵀ G₂(τ) E₂(τ) satisfies J E₁ H = "+
			"E₂(τ) and Hᵀ H = E₂(τ)ᵀ G₂(τ) E₂(τ) = I. Smoothness of τ, J, G₂, E₁, E₂ gives "+
			"normalized zero-form entries. Taking determinants gives det(H) = det(J) det(E₁) "+
			"det(G₂(τ)) det(E₂(τ)); since det(E₂(τ))² det(G₂(τ)) = 1 implies det(G₂(τ)) > 0 and Hᵀ "+
			"H = I implies det(H) = ±1, the sign of det(H) equals that of det(J) det(E₁) det(E₂(τ))."),
})}

var LocalIsometryCoframe = localIsometryCoframeThm{family.Add(registry.ProofEntry{
	Name: "LocalIsometryCoframe",
	Key:  "prop_eb7084f6a3ee3f7",
	Deps: []registry.EntryLike{
		localIsometryFrameChangeDef,
		LocalIsometryFrameChange,
		coframeDef,
		LocalFrameInverse,
		CoframeForm,
		vec_form.FormMatrixPullbackDef,
		vec_form.FormMatrixProductDef,
		vec_form.PullbackDef,
		vec_form.WedgeDef,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀U₁ U₂:set(num → real). " +
			"∀τ:((num → real) → num → real). " +
			"∀G₁ G₂ E₁ E₂:((num → real) → num → num → real).",
		Hypotheses: []string{
			"riemannian_local_frame⟨n⟩(U₁, G₁, E₁)",
			"riemannian_local_frame⟨n⟩(U₂, G₂, E₂)",
			"vec_smooth_map_on⟨n, n⟩(U₁, τ)",
			"∀y:(num → real). y ∈ U₁ ⇒ τ(y) ∈ U₂",
			"∀y:(num → real). " +
				"    y ∈ U₁ ⇒ " +
				"    G₁(y) = " +
				"    matrix_product(real_ring, " +
				"        n, " +
				"        transpose(vec_jacobian_matrix⟨n, n⟩(τ, y)), " +
				"        matrix_product(real_ring, n, G₂(τ(y)), vec_jacobian_matrix⟨n, n⟩(τ, y)))",
		},
		Conclusion: "vec_form_matrix_pullback⟨n, n⟩(U₁, 1, n, 1, τ, riemannian_coframe⟨n⟩(U₂, G₂, E₂)) = " +
			"vec_form_matrix_product⟨n⟩(U₁, " +
			"    0, " +
			"    1, " +
			"    n, " +
			"    n, " +
			"    1, " +
			"    transpose(riemannian_isometry_frame_change⟨n⟩(U₁, τ, G₂, E₁, E₂)), " +
			"    riemannian_coframe⟨n⟩(U₁, G₁, E₁))",
	},
		"On U₁, the pulled-back target coframe has coefficient matrix E₂(τ)ᵀ G₂(τ) J. Since "+
			"E₂(τ) = J E₁ H and Jᵀ G₂(τ) J = G₁, this equals Hᵀ E₁ᵀ Jᵀ G₂(τ) J = Hᵀ E₁ᵀ G₁, which "+
			"is Hᵀ times the coefficient matrix of the source coframe; both sides vanish outside U₁."),
})}

var LocalIsometryConnection = localIsometryConnectionThm{family.Add(registry.ProofEntry{
	Name: "LocalIsometryConnection",
	Key:  "prop_92889e8b133b9f27",
	Deps: []registry.EntryLike{
		LocalIsometryFrameChange,
		LocalIsometryCoframe,
		ConnectionUnique,
		ConnectionSkew,
		ConnectionTorsionFree,
		vec_form.GaugeConnectionSkew,
		vec_form.FormGaugeConnectionDef,
		vec_form.MatrixPullbackForm,
		vec_form.MatrixPullbackProduct,
		vec_form.MatrixPullbackDerivative,
		vec_form.MatrixDerivativeLeibniz,
		vec_form.MatrixProductAssociative,
		vec_form.PullbackLinear,
	},
	Reading: "This applies uniformly to same-chart frame changes (τ = id), open-subset restrictions " +
		"(τ = inclusion), and cross-chart coordinate transitions (including orientation-reversing ones). " +
		"Uniqueness is applied directly on U₁ after gauging the pulled-back target connection back by Hᵀ.",
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀U₁ U₂:set(num → real). " +
			"∀τ:((num → real) → num → real). " +
			"∀G₁ G₂ E₁ E₂:((num → real) → num → num → real).",
		Hypotheses: []string{
			"riemannian_local_frame⟨n⟩(U₁, G₁, E₁)",
			"riemannian_local_frame⟨n⟩(U₂, G₂, E₂)",
			"vec_smooth_map_on⟨n, n⟩(U₁, τ)",
			"∀y:(num → real). y ∈ U₁ ⇒ τ(y) ∈ U₂",
			"∀y:(num → real). " +
				"    y ∈ U₁ ⇒ " +
				"    G₁(y) = " +
				"    matrix_product(real_ring, " +
				"        n, " +
				"        transpose(vec_jacobian_matrix⟨n, n⟩(τ, y)), " +
				"        matrix_product(real_ring, n, G₂(τ(y)), vec_jacobian_matrix⟨n, n⟩(τ, y)))",
		},
		Conclusion: "vec_form_matrix_pullback⟨n, n⟩(U₁, " +
			"    1, " +
			"    n, " +
			"    n, " +
			"    τ, " +
			"    riemannian_connection⟨n⟩(U₂, G₂, E₂)) = " +
			"vec_form_gauge_connection⟨n⟩(U₁, " +
			"    n, " +
			"    riemannian_isometry_frame_change⟨n⟩(U₁, τ, G₂, E₁, E₂), " +
			"    riemannian_connection⟨n⟩(U₁, G₁, E₁))",
	},
		"Pull back the target torsion equation dθ₂ + A₂ ∧ θ₂ = 0 along τ to U₁, then "+
			"gauge τ* A₂ back by Hᵀ. By LocalIsometryFrameChange and GaugeConnectionSkew "+
			"the resulting connection is skew on U₁; differentiating θ₁ = H (τ* θ₂) with "+
			"d(H Hᵀ) = 0 shows it solves dθ₁ + B ∧ θ₁ = 0. ConnectionUnique on (U₁, G₁, "+
			"E₁) identifies it with A₁, and gauging by H yields τ* A₂ = Hᵀ A₁ H + Hᵀ dH."),
})}

var LocalIsometryCurvaturePfaffian = localIsometryCurvaturePfaffianThm{family.Add(registry.ProofEntry{
	Name: "LocalIsometryCurvaturePfaffian",
	Key:  "prop_186ac365f77f9ae1",
	Deps: []registry.EntryLike{
		localEulerDef,
		LocalIsometryFrameChange,
		LocalIsometryConnection,
		ConnectionSkew,
		vec_form.CurvatureSkew,
		vec_form.CurvaturePullback,
		vec_form.CurvatureGauge,
		vec_form.PfaffianPullback,
		vec_form.PfaffianCongruence,
		vec_form.PfaffianOdd,
		vec_form.PullbackLinear,
	},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀U₁ U₂:set(num → real). " +
			"∀τ:((num → real) → num → real). " +
			"∀G₁ G₂ E₁ E₂:((num → real) → num → num → real).",
		Hypotheses: []string{
			"riemannian_local_frame⟨n⟩(U₁, G₁, E₁)",
			"riemannian_local_frame⟨n⟩(U₂, G₂, E₂)",
			"vec_smooth_map_on⟨n, n⟩(U₁, τ)",
			"∀y:(num → real). y ∈ U₁ ⇒ τ(y) ∈ U₂",
			"∀y:(num → real). " +
				"    y ∈ U₁ ⇒ " +
				"    G₁(y) = " +
				"    matrix_product(real_ring, " +
				"        n, " +
				"        transpose(vec_jacobian_matrix⟨n, n⟩(τ, y)), " +
				"        matrix_product(real_ring, n, G₂(τ(y)), vec_jacobian_matrix⟨n, n⟩(τ, y)))",
		},
		Conclusion: "vec_form_matrix_pullback⟨n, n⟩(U₁, " +
			"    2, " +
			"    n, " +
			"    n, " +
			"    τ, " +
			"    vec_form_curvature⟨n⟩(U₂, n, riemannian_connection⟨n⟩(U₂, G₂, E₂))) = " +
			"vec_form_matrix_conjugate⟨n⟩(U₁, " +
			"    2, " +
			"    n, " +
			"    riemannian_isometry_frame_change⟨n⟩(U₁, τ, G₂, E₁, E₂), " +
			"    vec_form_curvature⟨n⟩(U₁, n, riemannian_connection⟨n⟩(U₁, G₁, E₁))) ∧ " +
			"vec_form_pullback⟨n, n⟩(U₁, n, τ, riemannian_local_euler_form⟨n⟩(U₂, G₂, E₂)) = " +
			"(λy:(num → real). λP:(num → num → real). " +
			"    determinant(real_ring, " +
			"        n, " +
			"        (λi:num. λj:num. " +
			"            riemannian_isometry_frame_change⟨n⟩(U₁, τ, G₂, E₁, E₂, i, j, y, «empty frame»))) * " +
			"    riemannian_local_euler_form⟨n⟩(U₁, G₁, E₁, y, P))",
	},
		"Curvature commutes with pullback (CurvaturePullback); substituting LocalIsometryConnection "+
			"and applying CurvatureGauge gives τ* Ω₂ = Hᵀ Ω₁ H. For even n, PfaffianPullback, "+
			"PullbackLinear, and PfaffianCongruence on (1/(2π)) Ω₁ pull out det(H). For odd n both "+
			"local Euler forms vanish by PfaffianOdd, and outside U₁ both sides vanish by normalization."),
})}
