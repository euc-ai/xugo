// Smooth Gram-Schmidt gives positive orthonormal frames; local frames have dual coframe expansions.

package riemannian

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var PositiveFrameExists = positiveFrameExistsThm{family.Add(registry.ProofEntry{
	Name: "PositiveFrameExists",
	Key:  "prop_54bf0d0f237770d2",
	Deps: []registry.EntryLike{
		MetricDef,
		PositiveFrameDef,
		vec_smooth.SmoothSqrt,
		vec_smooth.SmoothReciprocal,
		vec_smooth.SmoothSum,
		vec_smooth.SmoothMul,
		vec_smooth.SmoothAdd,
		determinant.DeterminantTriangular,
	},
	Reading: "The frame exists on the whole coordinate image; no connectedness or " +
		"contractibility of that image is needed. Positivity is relative to this chart, not a " +
		"choice of global manifold orientation. At dimension zero the empty determinant is one.",
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀c:prod(set(A), A → num → real).",
		Hypotheses: []string{"riemannian_metric_on(M, g)", "compatible_chart(M, c)"},
		Conclusion: "∃E:((num → real) → num → num → real). riemannian_positive_frame(M, g, c, E)",
	},
		"Apply Gram-Schmidt to the ordered coordinate vectors with the positive "+
			"coordinate metric. Each residual has strictly positive squared length, so square "+
			"root and reciprocal are smooth; the resulting triangular frame has positive "+
			"diagonal and hence positive determinant, and is set to zero off the chart image."),
})}

var LocalFrameInverse = localFrameInverseThm{family.Add(registry.ProofEntry{
	Name: "LocalFrameInverse",
	Key:  "prop_c80d4e4644b4720",
	Deps: []registry.EntryLike{
		LocalFrameDef,
		determinant.MatrixInverse,
		determinant.DeterminantMultiplicative,
	},
	Build: family.Card(Statement{
		Binders:    "∀n:num. ∀U:set(num → real). ∀G E:((num → real) → num → num → real). ∀y:(num → real).",
		Hypotheses: []string{"riemannian_local_frame⟨n⟩(U, G, E)", "y ∈ U"},
		Conclusion: "matrix_product(real_ring, n, «dual matrix»(n, G, E, y), E(y)) = " +
			"matrix_identity(real_ring, n) ∧ " +
			"matrix_product(real_ring, n, E(y), «dual matrix»(n, G, E, y)) = matrix_identity(real_ring, n)",
	},
		"The defining orthonormality equation says E-transpose G is a left inverse of E. Taking "+
			"determinants gives det(E-transpose G) det(E) = 1, so det(E) ≠ 0; MatrixInverse yields "+
			"an inverse of E, which coincides with this left inverse and gives the right inverse."),
})}

var CoframeForm = coframeFormThm{family.Add(registry.ProofEntry{
	Name: "CoframeForm",
	Key:  "prop_5f150c7bcc12c1fe",
	Deps: []registry.EntryLike{
		coframeDef,
		LocalFrameDef,
		LocalMetricDef,
		vec_form.FormOnDef,
		vec_form.FormMatrixOnDef,
		vec_smooth.SmoothSum,
		vec_smooth.SmoothMul,
	},
	Build: family.Card(Statement{
		Binders:    "∀n:num. ∀U:set(num → real). ∀G E:((num → real) → num → num → real).",
		Hypotheses: []string{"riemannian_local_frame⟨n⟩(U, G, E)"},
		Conclusion: "vec_form_matrix_on⟨n⟩(U, 1, n, 1, riemannian_coframe⟨n⟩(U, G, E))",
	},
		"Every coframe entry is a smooth linear combination of coordinate "+
			"one-forms, with coefficients E-transpose G. The explicit row, column "+
			"and domain guards give the matrix padding and form normalization."),
})}

var CoframeDual = coframeDualThm{family.Add(registry.ProofEntry{
	Name: "CoframeDual",
	Key:  "prop_2b22f42686c0e28",
	Deps: []registry.EntryLike{coframeDef, LocalFrameInverse},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀U:set(num → real). " +
			"∀G E:((num → real) → num → num → real). " +
			"∀y:(num → real). " +
			"∀a b:num.",
		Hypotheses: []string{
			"riemannian_local_frame⟨n⟩(U, G, E)",
			"y ∈ U",
			"a < n",
			"b < n",
		},
		Conclusion: "riemannian_coframe⟨n⟩(U, G, E, a, 0, y, «frame column»(n, E, y, b)) = " +
			"COND(a = b, &1, &0)",
	},
		"Evaluation on the b-th frame column is entry (a,b) "+
			"of E-transpose G E, hence the Kronecker delta."),
})}

var CoframeExpansion = coframeExpansionThm{family.Add(registry.ProofEntry{
	Name: "CoframeExpansion",
	Key:  "prop_93faf5b2599cb0d7",
	Deps: []registry.EntryLike{coframeDef, LocalFrameInverse},
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀U:set(num → real). " +
			"∀G E:((num → real) → num → num → real). " +
			"∀y v:(num → real).",
		Hypotheses: []string{
			"riemannian_local_frame⟨n⟩(U, G, E)",
			"y ∈ U",
			"vec⟨n⟩(v)",
		},
		Conclusion: "matrix_act⟨n⟩(E(y), " +
			"    (λa:num. " +
			"        COND(a < n, " +
			"            riemannian_coframe⟨n⟩(U, G, E, a, 0, y, (λi:num. λj:num. COND(j = 0, v(i), &0))), " +
			"            &0))) = " +
			"v",
	},
		"The coframe coefficients form (E-transpose G)v. Multiplying by E "+
			"gives v by the right-inverse identity; the padded vector hypothesis "+
			"supplies literal equality also in the inactive coordinates."),
})}

var CoframeTwoFormExpansion = coframeTwoFormExpansionThm{family.Add(registry.ProofEntry{
	Name: "CoframeTwoFormExpansion",
	Key:  "prop_a06eac2b7cbc44e8",
	Deps: []registry.EntryLike{
		CoframeExpansion,
		CoframeDual,
		CoframeForm,
		vec_form.FormOnDef,
		vec_form.WedgeDef,
	},
	Reading: "The factor one half is required because both index orders are summed. In dimensions " +
		"zero and one every two-form is zero, and arbitrary unused frame columns do not contribute.",
	Build: family.Card(Statement{
		Binders: "∀n:num. " +
			"∀U:set(num → real). " +
			"∀G E:((num → real) → num → num → real). " +
			"∀ω:((num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"riemannian_local_frame⟨n⟩(U, G, E)",
			"vec_form_on⟨n⟩(U, 2, ω)",
		},
		Conclusion: "ω = " +
			"(λy:(num → real). λP:(num → num → real). " +
			"    (&1 / &2) * " +
			"    (Σ_{a<n} Σ_{b<n} ω(y, «frame pair»(n, E, y, a, b)) * " +
			"        vec_form_wedge⟨n⟩(U, " +
			"            1, " +
			"            1, " +
			"            riemannian_coframe⟨n⟩(U, G, E, a, 0), " +
			"            riemannian_coframe⟨n⟩(U, G, E, b, 0), " +
			"            y, " +
			"            P)))",
	},
		"Expand each input vector in the frame and use bilinearity and alternation of ω. "+
			"The ordered pair sum counts each exterior basis contribution twice, so its factor "+
			"one half matches the shuffle wedge convention; both sides vanish outside U."),
})}
