// A diffeomorphism preserves orientation on a connected source once one local sign is positive.

package form_integral

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/topology/connected"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var DiffeomorphismOrientationAtPoint = diffeomorphismOrientationAtPointThm{family.Add(registry.ProofEntry{
	Name: "DiffeomorphismOrientationAtPoint",
	Key:  "prop_be6534c7549a491",
	Reading: "Connectedness and invertibility throughout the source are essential: a positive " +
		"determinant at one point alone does not control other components or pass through a " +
		"singularity. Positive source and target charts make the local signs agree on overlaps.",
	Deps: []registry.EntryLike{
		OrientedDiffeomorphismDef,
		PositiveTransition,
		smooth_manifold.DiffeomorphismDef,
		smooth_manifold.SmoothMapCompatibleCharts,
		vec_smooth.DiffeomorphismJacobianNonzero,
		vec_smooth.JacobianDeterminantChain,
		vec_smooth.SmoothPartial,
		vec_smooth.SmoothDeterminant,
		connected.ConnectedIffNoClopen,
	},
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀N:oriented_manifold_on(B). " +
			"∀f:(A → B). " +
			"∀x:A. " +
			"∀c:prod(set(A), A → num → real). " +
			"∀d:prod(set(B), B → num → real).",
		Hypotheses: []string{
			"smooth_manifold_diffeomorphism(M, N, f)",
			"connected_in(M.topology, ⋃M.topology)",
			"positive_manifold_chart(M, c)",
			"positive_manifold_chart(N, d)",
			"x ∈ fst(c)",
			"f(x) ∈ fst(d)",
			"&0 < vec_jacobian_determinant⟨M.dim⟩(«coordinate map»(c, d, f), snd(c)(x))",
		},
		Conclusion: "oriented_diffeomorphism(M, N, f)",
	},
		"A smooth diffeomorphism has nonzero coordinate Jacobian determinants. Their sign is "+
			"continuous locally and agrees under positive chart changes, so the positive-sign "+
			"locus is both open and closed in the source. ConnectedIffNoClopen and the supplied "+
			"positive point make this locus the whole source, giving OrientedDiffeomorphismDef."),
})}

var OrientedDiffeomorphismOpenRestrict = orientedDiffeomorphismOpenRestrictThm{family.Add(registry.ProofEntry{
	Name: "OrientedDiffeomorphismOpenRestrict",
	Key:  "prop_4045600a0794f51",
	Reading: "The restricted submanifolds carry positive charts. The " +
		"all-compatible open atlas gives the same smooth structure but generally " +
		"does not itself carry the chosen orientation. Empty opens are allowed.",
	Deps: []registry.EntryLike{
		OrientedDiffeomorphismDef,
		OrientedOpenSubmanifold,
		smooth_manifold.DiffeomorphismDef,
		smooth_manifold.DiffeomorphismOpenRestrict,
		smooth_manifold.SmoothMapCompatibleCharts,
		vec_smooth.PartialDerivativeLocal,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B). ∀V:set(A).",
		Hypotheses: []string{
			"oriented_diffeomorphism(M, N, f)",
			"V ∈ M.topology",
		},
		Conclusion: "image(f, V) ∈ N.topology ∧ " +
			"oriented_diffeomorphism(oriented_open_submanifold(M, V), " +
			"    oriented_open_submanifold(N, image(f, V)), " +
			"    f)",
	},
		"The underlying smooth diffeomorphism restricts to V and its open image. OrientedOpenSubmanifold "+
			"identifies the positive charts of these opens with the ambient positive charts contained there; "+
			"their coordinate Jacobians agree locally with the original map and remain positive."),
})}
