package projection_geometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/continuous"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

// FiberIntegrandCompact — in a framed chart of the total space, the integrand of the fibre
// integral over a base point is smooth, continuous and compactly supported in the 2r fibre
// coordinates.
var FiberIntegrandCompact = fiberIntegrandCompactThm{family.Add(registry.ProofEntry{
	Name: "FiberIntegrandCompact",
	Key:  "prop_572a3e8570a3b860",
	Deps: []registry.EntryLike{
		TotalManifold,
		smooth_manifold.AtlasMemberCompatible,
		vec_smooth.SmoothCompose,
		compact.FiniteCompact,
		continuous.ImageCompact,
		differential_form.SupportCoordinate,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E:projection_bundle_ops(A). " +
			"∀r k:num. " +
			"∀ω:(prod(set(prod(A, num → complex)), prod(A, num → complex) → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀F:(A → num → num → complex). " +
			"∀y:(num → real). " +
			"∀V:(num → num → real).",
		Hypotheses: []string{
			"smooth_projection_bundle(M, E)",
			"∀x:A. x ∈ ⋃M.topology ⇒ projection_rank(E, x) = r",
			"manifold_form_on(projection_total_manifold(M, E, r), k, ω)",
			"projection_fiber_proper(M, E, r, ω)",
			"compatible_chart(M, c)",
			"smooth_projection_frame(M, E, r, fst(c), F)",
			"y ∈ image(snd(c), fst(c))",
		},
		Conclusion: "vec_smooth_on⟨2 * r⟩({u:num → real | vec⟨2 * r⟩(&0, u)}, «integrand») ∧ " +
			"continuous_map(euclidean_topology(2 * r), real_topology, «integrand») ∧ " +
			"vec_compactly_supported_in⟨2 * r⟩({u:num → real | vec⟨2 * r⟩(&0, u)}, «integrand»)",
		Abbrev: Abbrev{
			{Name: "integrand", Text: "λz:(num → real). " +
				"    ω(projection_total_chart(M, E, r, c, F), " +
				"        λi:num. COND(i < M.dim, y(i), COND(i < M.dim + 2 * r, z(i - M.dim), &0)), " +
				"        V)"},
		},
	},
		"The chart built from c and F is a compatible chart of the total manifold "+
			"(TotalManifold, AtlasMemberCompatible), and since F is a unitary frame its image holds "+
			"y followed by every z. The integrand is ω's chart coefficient composed with the smooth "+
			"map z ↦ (y, z), smooth by vec_form_on and SmoothCompose, hence continuous. Fibre "+
			"properness over the compact set holding the point of c at y (FiniteCompact) makes ω's "+
			"support over it compact; its image in the chart and then in the fibre coordinates "+
			"(ImageCompact) is a compact set off which the integrand vanishes (SupportCoordinate)."),
	Reading: "The frame is load-bearing: with orthonormal columns and FF* = " +
		"E.projection, every padded fibre coordinate is a chart image, so the integrand " +
		"is the chart coefficient on all of ℝ^{2r}. An arbitrary V is harmless, since a " +
		"form pins its value on the whole matrix; at r = 0 the fibre is the point {0}.",
})}
