// Diagonal fiber maps preserve orientation and the integral of forms supported inside their image.

package manifold_diagonal

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/form_integral"
	"github.com/euc-ai/xugo/library/registry"
)

var DiagonalFiberOrientedDiffeomorphism = diagonalFiberOrientedDiffeomorphismThm{family.Add(registry.ProofEntry{
	Name: "DiagonalFiberOrientedDiffeomorphism",
	Key:  "prop_fc921917af7abf36",
	Reading: "The chosen base chart must be positive. The fiber disk is connected and the " +
		"map is a diffeomorphism throughout it, so the determinant cannot change sign from " +
		"its value one at zero. The target oriented open submanifold retains the orientation " +
		"while sharing the ordinary open submanifold's smooth compatibility class. The " +
		"conclusion uses the given δ and W and does not orient the total product manifold.",
	Deps: []registry.EntryLike{
		DiagonalFiberDiffeomorphism,
		EmbeddedTangentFiberDiskGeometry,
		DiagonalFiberMapZeroJacobian,
		DiagonalFiberMapZero,
		form_integral.OrientedEuclidean,
		form_integral.OrientedOpenSubmanifold,
		form_integral.PositiveChartRestrict,
		form_integral.DiffeomorphismOrientationAtPoint,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀N:num. " +
			"∀i:(A → num → real). " +
			"∀U:set(num → real). " +
			"∀r:((num → real) → A). " +
			"∀δ:real. " +
			"∀W:set(prod(A, A)). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀x:A.",
		Hypotheses: []string{
			"smooth_manifold_embedding(M, euclidean_manifold(N), i)",
			"U ∈ euclidean_topology(N)",
			"image(i, ⋃M.topology) ⊆ U",
			"smooth_manifold_map(euclidean_open_manifold(N, U), M, r)",
			"∀z:A. z ∈ ⋃M.topology ⇒ r(i(z)) = z",
			"&0 < δ",
			"W ∈ product_manifold(M, M).topology",
			"smooth_manifold_diffeomorphism(«disk manifold»(M, N, i, δ), " +
				"    «diagonal target manifold»(M, W), " +
				"    diagonal_neighbourhood_map(M, N, i, r))",
			"positive_manifold_chart(M, c)",
			"x ∈ fst(c)",
		},
		Conclusion: "oriented_diffeomorphism( " +
			"    euclidean_open_manifold(M.dim, embedded_tangent_fiber_disk(M, N, i, c, x, δ)), " +
			"    oriented_open_submanifold(M, «diagonal slice»(M, x, W)), " +
			"    diagonal_fiber_map(M, N, i, r, c, x))",
	},
		"DiagonalFiberDiffeomorphism gives the smooth diffeomorphism, and OrientedOpenSubmanifold "+
			"supplies the positive target atlas. EmbeddedTangentFiberDiskGeometry gives a connected "+
			"source containing zero, while DiagonalFiberMapZeroJacobian has positive determinant "+
			"there in the chosen positive chart. Apply DiffeomorphismOrientationAtPoint, using a "+
			"target-chart restriction near x if the entire fiber image does not lie in c."),
})}

var DiagonalFiberIntegral = diagonalFiberIntegralThm{family.Add(registry.ProofEntry{
	Name: "DiagonalFiberIntegral",
	Key:  "prop_ed2e63cf2da3f00d",
	Reading: "The entire compact support must lie in the actual slice W at x. This support includes " +
		"its ambient closure and is then compact also in the slice. A fiber map need not be proper as a " +
		"map into the whole manifold; compact pullback support follows here from the slice " +
		"diffeomorphism and this containment. The equality has positive sign and includes dimension zero.",
	Deps: []registry.EntryLike{
		DiagonalFiberOrientedDiffeomorphism,
		form_integral.IntegralRestriction,
		form_integral.IntegralDiffeomorphism,
		form_integral.DiffeomorphismPullbackSupport,
		form_integral.OrientedOpenSubmanifold,
		differential_form.PullbackCompose,
		differential_form.PullbackOpenInclusion,
		differential_form.SupportRestrict,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀N:num. " +
			"∀i:(A → num → real). " +
			"∀U:set(num → real). " +
			"∀r:((num → real) → A). " +
			"∀δ:real. " +
			"∀W:set(prod(A, A)). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀x:A. " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_manifold_embedding(M, euclidean_manifold(N), i)",
			"U ∈ euclidean_topology(N)",
			"image(i, ⋃M.topology) ⊆ U",
			"smooth_manifold_map(euclidean_open_manifold(N, U), M, r)",
			"∀z:A. z ∈ ⋃M.topology ⇒ r(i(z)) = z",
			"&0 < δ",
			"W ∈ product_manifold(M, M).topology",
			"smooth_manifold_diffeomorphism(«disk manifold»(M, N, i, δ), " +
				"    «diagonal target manifold»(M, W), " +
				"    diagonal_neighbourhood_map(M, N, i, r))",
			"positive_manifold_chart(M, c)",
			"x ∈ fst(c)",
			"manifold_form_on(M, M.dim, ω)",
			"compact_in(M.topology, manifold_form_support(M, ω))",
			"manifold_form_support(M, ω) ⊆ «diagonal slice»(M, x, W)",
		},
		Conclusion: "compact_in( " +
			"    euclidean_open_manifold(M.dim, embedded_tangent_fiber_disk(M, N, i, c, x, δ)).topology, " +
			"    manifold_form_support( " +
			"        euclidean_open_manifold(M.dim, embedded_tangent_fiber_disk(M, N, i, c, x, δ)), " +
			"        manifold_form_pullback( " +
			"            euclidean_open_manifold(M.dim, embedded_tangent_fiber_disk(M, N, i, c, x, δ)), " +
			"            M, " +
			"            M.dim, " +
			"            diagonal_fiber_map(M, N, i, r, c, x), " +
			"            ω))) ∧ " +
			"manifold_form_integral( " +
			"    euclidean_open_manifold(M.dim, embedded_tangent_fiber_disk(M, N, i, c, x, δ)), " +
			"    manifold_form_pullback( " +
			"        euclidean_open_manifold(M.dim, embedded_tangent_fiber_disk(M, N, i, c, x, δ)), " +
			"        M, " +
			"        M.dim, " +
			"        diagonal_fiber_map(M, N, i, r, c, x), " +
			"        ω)) = " +
			"manifold_form_integral(M, ω)",
	},
		"Use IntegralRestriction to move the compactly supported target form to the slice. "+
			"DiagonalFiberOrientedDiffeomorphism and IntegralDiffeomorphism identify its integral "+
			"with the fiber-coordinate pullback integral, and DiffeomorphismPullbackSupport gives "+
			"compact pullback support. PullbackCompose with PullbackOpenInclusion identifies this "+
			"restricted pullback with the displayed pullback from the whole manifold."),
})}
