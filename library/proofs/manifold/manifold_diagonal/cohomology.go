// The two projections of a tangent-disk diagonal neighbourhood induce the same cohomology pullback.

package manifold_diagonal

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/registry"
)

var DiagonalNeighbourhoodCohomology = diagonalNeighbourhoodCohomologyThm{family.Add(registry.ProofEntry{
	Name: "DiagonalNeighbourhoodCohomology",
	Key:  "prop_282d185ea13ad52d",
	Reading: "The equality uses the open submanifold of the product manifold on the " +
		"chosen neighbourhood W. It is only an equality on cohomology carriers, and needs " +
		"no ambient time-strip hypothesis because DiagonalHomotopy scales fibers inside D_δ.",
	Deps: []registry.EntryLike{
		DiagonalHomotopy,
		DiagonalMapZeroSection,
		diagonalMapDef,
		de_rham.HomotopyInvariance,
		de_rham.Complex,
		de_rham.PullbackCochain,
		de_rham.PullbackDef,
		differential_form.PullbackCompose,
		differential_form.PullbackIdentity,
		differential_form.PullbackCoordinate,
		cochain_complex.CohomologyMapHom,
		cochain_complex.CohomologyMapCompose,
		cochain_complex.CohomologyMapIdentity,
		cochain_complex.CohomologyMapCongruence,
		smooth_manifold.DiffeomorphismDef,
		smooth_manifold.DiffeomorphismInverse,
		smooth_manifold.SmoothMapCompose,
		smooth_manifold.SmoothProductProjections,
		smooth_manifold.EuclideanManifoldDef,
		smooth_manifold.EuclideanOpenManifoldDef,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀N:num. " +
			"∀i:(A → num → real). " +
			"∀U:set(num → real). " +
			"∀r:((num → real) → A). " +
			"∀δ:real. " +
			"∀W:set(prod(A, A)). " +
			"∀k:num. " +
			"∀s:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
		Hypotheses: []string{
			"smooth_manifold_embedding(M, euclidean_manifold(N), i)",
			"U ∈ euclidean_topology(N)",
			"image(i, ⋃M.topology) ⊆ U",
			"smooth_manifold_map(euclidean_open_manifold(N, U), M, r)",
			"∀x:A. x ∈ ⋃M.topology ⇒ r(i(x)) = x",
			"&0 < δ",
			"W ∈ product_manifold(M, M).topology",
			"smooth_manifold_diffeomorphism(«disk manifold»(M, N, i, δ), " +
				"    «diagonal target manifold»(M, W), " +
				"    diagonal_neighbourhood_map(M, N, i, r))",
			"s ∈ de_rham_cohomology_module(M, k).carrier",
		},
		Conclusion: "de_rham_pullback(«diagonal target manifold»(M, W), M, k, fst)(s) = " +
			"de_rham_pullback(«diagonal target manifold»(M, W), M, k, snd)(s)",
	},
		"Let Φ = diagonal_neighbourhood_map(M, N, i, r) : D_δ → W. DiagonalHomotopy supplies a "+
			"smooth fiber-scaling homotopy H : D_δ × ℝ → D_δ with H(p, 0) = tangent_zero_section(fst(p)) "+
			"and H(p, 1) = p. Composing with snd ∘ Φ gives a smooth homotopy on D_δ × ℝ from fst ∘ Φ "+
			"(since snd(Φ(x, 0)) = x = fst(Φ(x, v)) by DiagonalMapZeroSection and diagonalMapDef) to snd "+
			"∘ Φ. de_rham.HomotopyInvariance gives (fst ∘ Φ)* s = (snd ∘ Φ)* s in H^k(D_δ). By "+
			"PullbackCochain and cochain_complex.CohomologyMapCompose, Φ*(fst* s) = Φ*(snd* s). Pulling "+
			"back by the smooth inverse Φ⁻¹ (DiffeomorphismInverse) and applying CohomologyMapCompose, "+
			"CohomologyMapIdentity, and CohomologyMapCongruence cancels Φ* and yields fst* s = snd* s."),
})}
