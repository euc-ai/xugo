// Scaling tangent fibers by a smooth step gives a homotopy inside the disk bundle D_δ.

package manifold_diagonal

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/manifold/tangent"
	"github.com/euc-ai/xugo/library/proofs/vector/euclidean"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var DiagonalHomotopy = diagonalHomotopyThm{family.Add(registry.ProofEntry{
	Name: "DiagonalHomotopy",
	Key:  "prop_fd9fe11905465334",
	Reading: "Fiber scaling stays inside D_δ for all real time parameters t, so " +
		"the time manifold is the whole line euclidean_manifold(1) with no ambient " +
		"strip constraint. At t = 0 every point maps to the zero section (which Φ " +
		"sends to the diagonal), and at t = 1 the map is the identity on D_δ.",
	Deps: []registry.EntryLike{
		diagonalHomotopyDef,
		EmbeddedTangentDiskDef,
		EmbeddedTangentDiskOpen,
		tangent.TangentManifold,
		tangent.TangentModule,
		tangent.TangentChartInverse,
		tangent.ZeroSectionDef,
		tangent.EuclideanDifferentialLinear,
		smooth_manifold.OpenSubmanifold,
		smooth_manifold.ProductManifold,
		smooth_manifold.SmoothMapCompatibleCharts,
		smooth_manifold.SmoothMapRestrict,
		euclidean.NormSmul,
		vec_smooth.SmoothStep,
		vec_smooth.SmoothConst,
		vec_smooth.SmoothSub,
		vec_smooth.SmoothMul,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀N:num. ∀i:(A → num → real). ∀δ:real.",
		Hypotheses: []string{"smooth_manifold_map(M, euclidean_manifold(N), i)", "&0 < δ"},
		Conclusion: "∃θ:(real → real). " +
			"    smooth_manifold_map(product_manifold(«disk manifold»(M, N, i, δ), euclidean_manifold(1)), " +
			"        «disk manifold»(M, N, i, δ), " +
			"        diagonal_disk_homotopy(θ)) ∧ " +
			"    (∀p:prod(A, prod(set(A), A → num → real) → num → real). " +
			"        p ∈ embedded_tangent_disk(M, N, i, δ) ⇒ " +
			"        diagonal_disk_homotopy(θ, (p, (λj:num. &0))) = tangent_zero_section(fst(p)) ∧ " +
			"        diagonal_disk_homotopy(θ, (p, (λj:num. COND(j = 0, &1, &0)))) = p)",
	},
		"Apply vec_smooth.SmoothStep with 0 < 1 to obtain ρ : ℝ → [0, 1] with ρ(t) = 1 for t "+
			"≤ 0 and ρ(t) = 0 for t ≥ 1, and set θ(t) = 1 − ρ(t), so θ(0) = 0, θ(1) = 1, and 0 ≤ "+
			"θ(t) ≤ 1. For (x, v) ∈ D_δ, TangentModule keeps (x, θ(t(0)) · v) in "+
			"tangent_bundle(M), and EuclideanDifferentialLinear with NormSmul gives ‖di_x(θ(t(0)) "+
			"· v)‖_N = θ(t(0)) ‖di_x(v)‖_N < δ, so the map lands in D_δ for all t ∈ ℝ. In lifted "+
			"tangent coordinates it reads ((y, u), t) ↦ (y, θ(t(0)) u), which is smooth by "+
			"SmoothStep and SmoothMul. Evaluating at t = 0 and t = 1 gives the two endpoints."),
})}
