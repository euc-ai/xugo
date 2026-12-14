// Horizontal-before-vertical order fixes both projection formulas and product-form integration.

package form_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_form"
	"github.com/euc-ai/xugo/library/registry"
)

var FiberIntegralProjectionFormula = fiberIntegralProjectionFormulaThm{family.Add(registry.ProofEntry{
	Name: "FiberIntegralProjectionFormula",
	Key:  "prop_7b91ecf4bf6253af",
	Reading: "The projected base form is on the left. Horizontal-before-vertical order gives " +
		"exactly this formula with no factorial or sign, including zero and excessive degrees.",
	Deps: []registry.EntryLike{
		FiberIntegralForm,
		FiberIntegralDef,
		fiberSliceDef,
		IntegralAdd,
		IntegralScale,
		smooth_manifold.SmoothProductProjections,
		differential_form.PullbackCoordinate,
		differential_form.WedgeDef,
		vec_form.WedgeDef,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀N:oriented_manifold_on(B). " +
			"∀p q:num. " +
			"∀α:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀ω:(prod(set(prod(A, B)), prod(A, B) → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"compact_in(N.topology, ⋃N.topology)",
			"manifold_form_on(M, p, α)",
			"manifold_form_on(product_manifold(M, N), q + N.dim, ω)",
		},
		Conclusion: "manifold_fiber_integral(M, " +
			"    N, " +
			"    p + q, " +
			"    manifold_form_wedge(product_manifold(M, N), " +
			"        p, " +
			"        q + N.dim, " +
			"        manifold_form_pullback(product_manifold(M, N), M, p, fst, α), " +
			"        ω)) = " +
			"manifold_form_wedge(M, p, q, α, manifold_fiber_integral(M, N, q, ω))",
	},
		"On a product chart the pullback of α vanishes if any of its inputs is "+
			"vertical. In the shuffle expansion, only choices of p horizontal columns "+
			"for α survive; all vertical columns stay in the other factor. Integrate the "+
			"finite horizontal shuffle sum using linearity to recover the base wedge."),
})}

var FiberIntegralRightProjection = fiberIntegralRightProjectionThm{family.Add(registry.ProofEntry{
	Name: "FiberIntegralRightProjection",
	Key:  "prop_f5f4fa5595ae81ec",
	Reading: "Moving a base p-form past integration contributes the fiber-degree sign. " +
		"This is distinct from the sign-free exterior-derivative and left-projection formulas.",
	Deps: []registry.EntryLike{
		FiberIntegralProjectionFormula,
		FiberIntegralScale,
		FiberIntegralForm,
		differential_form.WedgeGradedCommutative,
		differential_form.PullbackForm,
		smooth_manifold.SmoothProductProjections,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀N:oriented_manifold_on(B). " +
			"∀p q:num. " +
			"∀α:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀ω:(prod(set(prod(A, B)), prod(A, B) → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"compact_in(N.topology, ⋃N.topology)",
			"manifold_form_on(M, p, α)",
			"manifold_form_on(product_manifold(M, N), q + N.dim, ω)",
		},
		Conclusion: "manifold_fiber_integral(M, " +
			"    N, " +
			"    q + p, " +
			"    manifold_form_wedge(product_manifold(M, N), " +
			"        q + N.dim, " +
			"        p, " +
			"        ω, " +
			"        manifold_form_pullback(product_manifold(M, N), M, p, fst, α))) = " +
			"λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"    (-&1) ^ (N.dim * p) * " +
			"    manifold_form_wedge(M, q, p, manifold_fiber_integral(M, N, q, ω), α)(c, y, P)",
	},
		"Move the pulled-back p-form to the left in the product, apply the "+
			"left projection formula, and move it back on the base. The two "+
			"graded signs multiply to (-1)^(p*(q+N.dim)+p*q) = (-1)^(N.dim*p)."),
})}

var FiberIntegralProduct = fiberIntegralProductThm{family.Add(registry.ProofEntry{
	Name: "FiberIntegralProduct",
	Key:  "prop_13ab5bef036a51b4",
	Reading: "No orientation of the base or of the product is required. The sign is positive " +
		"because the factor order, coordinate blocks and wedge factors all put the base before the fiber.",
	Deps: []registry.EntryLike{
		FiberIntegralDef,
		fiberSliceDef,
		IntegralScale,
		smooth_manifold.SmoothProductProjections,
		differential_form.PullbackCoordinate,
		differential_form.WedgeDef,
		vec_form.WedgeDef,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀N:oriented_manifold_on(B). " +
			"∀k:num. " +
			"∀α:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"∀β:(prod(set(B), B → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"compact_in(N.topology, ⋃N.topology)",
			"manifold_form_on(M, k, α)",
			"manifold_form_on(N, N.dim, β)",
		},
		Conclusion: "manifold_fiber_integral(M, " +
			"    N, " +
			"    k, " +
			"    manifold_form_wedge(product_manifold(M, N), " +
			"        k, " +
			"        N.dim, " +
			"        manifold_form_pullback(product_manifold(M, N), M, k, fst, α), " +
			"        manifold_form_pullback(product_manifold(M, N), N, N.dim, snd, β))) = " +
			"λc:prod(set(A), A → num → real). λy:(num → real). λP:(num → num → real). " +
			"    manifold_form_integral(N, β) * α(c, y, P)",
	},
		"For a split frame, the pullback of α reads only the k horizontal columns and "+
			"the pullback of β reads only the N.dim vertical columns. Exactly the "+
			"identity block shuffle survives, so the slice is α(c,y,P) times β. Integrate "+
			"that scalar multiple on the compact fiber and retain the base normalization."),
})}
