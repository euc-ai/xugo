// Regular points admit projection coordinates and regular fibers are embedded submanifolds.

package manifold_critical_point

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/topology/countability"
	"github.com/euc-ai/xugo/library/proofs/topology/topological_space"
	"github.com/euc-ai/xugo/library/proofs/vector/basis"
	"github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_smooth"
	"github.com/euc-ai/xugo/library/registry"
)

var RegularPointCoordinates = regularPointCoordinatesThm{family.Add(registry.ProofEntry{
	Name: "RegularPointCoordinates",
	Key:  "prop_9a4c00cdc0357f87",
	Reading: "The identity is on the whole selected source chart, whose image under f lies in the " +
		"target chart. Append fixed linear functions completing the independent Jacobian rows to " +
		"obtain that source chart by the inverse theorem. No assertion is made outside that chart. For " +
		"N.dim = 0, the target chart is a singleton and the projection is the normalized zero vector.",
	Deps: []registry.EntryLike{
		CriticalPointCoordinate,
		RegularPointDimensionBound,
		smooth_manifold.SmoothMapCompatibleCharts,
		basis.Steinitz,
		determinant.DeterminantZeroIffDependent,
		vec_smooth.LinearSmoothMap,
		vec_smooth.SmoothInverseFunction,
		vec_smooth.SmoothMapCompose,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B). ∀x:A.",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"x ∈ ⋃M.topology",
			"¬manifold_critical_point(M, N, f, x)",
		},
		Conclusion: "∃c:prod(set(A), A → num → real). ∃d:prod(set(B), B → num → real). " +
			"    compatible_chart(M, c) ∧ " +
			"    compatible_chart(N, d) ∧ " +
			"    x ∈ fst(c) ∧ " +
			"    f(x) ∈ fst(d) ∧ " +
			"    image(f, fst(c)) ⊆ fst(d) ∧ " +
			"    (∀z:A. z ∈ fst(c) ⇒ snd(d)(f(z)) = (λj:num. COND(j < N.dim, snd(c)(z, j), &0)))",
	},
		"At x the coordinate differential is onto. Extend its independent N.dim coordinate rows to a "+
			"basis of the M.dim-dimensional dual by Steinitz, appending fixed linear coordinate "+
			"functions to the coordinate expression of f; the augmented map has invertible square "+
			"Jacobian. SmoothInverseFunction makes these M.dim functions a compatible source chart after "+
			"shrinking inside the target-chart preimage, where f is the displayed coordinate projection."),
})}

var RegularLevelSubmanifold = regularLevelSubmanifoldThm{family.Add(registry.ProofEntry{
	Name: "RegularLevelSubmanifold",
	Key:  "prop_8661d4ba4a739af3",
	Reading: "The point type remains A but the carrier is the actual fiber with its subspace " +
		"topology. The explicit N.dim≤M.dim guard prevents truncated subtraction from hiding the " +
		"codimension; it follows automatically if this regular fiber is nonempty. The slice " +
		"coordinate domain is open as the inverse image of the ambient chart image under affine " +
		"insertion of the fixed first N.dim coordinates. Insertion and deletion also give the smooth " +
		"slice transitions and injective inclusion differential, including N.dim=0 and N.dim=M.dim. " +
		"Empty fibers admit an empty atlas and do not assert the existence of a level point.",
	Deps: []registry.EntryLike{
		RegularValueDef,
		RegularPointCoordinates,
		RegularPointDimensionBound,
		smooth_manifold.EmbeddingDef,
		smooth_manifold.EmptyManifold,
		countability.SecondCountableSubtopology,
		topological_space.HausdorffSubtopology,
		vec_smooth.LinearSmoothMap,
		vec_smooth.SmoothMapCompose,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). ∀N:manifold_ops(B). ∀f:(A → B). ∀y:B.",
		Hypotheses: []string{
			"smooth_manifold_map(M, N, f)",
			"manifold_regular_value(M, N, f, y)",
			"N.dim ≤ M.dim",
		},
		Conclusion: "∃𝒞:set(prod(set(A), A → num → real)). " +
			"    smooth_manifold_embedding(mk_manifold(M.dim - N.dim, " +
			"            subtopology(M.topology, {x:A | x ∈ ⋃M.topology ∧ f(x) = y}), " +
			"            𝒞), " +
			"        M, " +
			"        identity_map)",
	},
		"At every point of the fiber use RegularPointCoordinates and fix the first N.dim coordinates "+
			"at the target value. The remaining coordinates give an open (M.dim−N.dim)-dimensional slice "+
			"chart, and its inverse inserts those fixed coordinates; the induced transitions are smooth. "+
			"These charts give the subspace topology, Hausdorffness and second countability descend from "+
			"the source, and the inclusion has injective coordinate differential, giving EmbeddingDef."),
})}
