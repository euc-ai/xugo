// Equivalent positive atlases give the same metric predicate and Euler form.

package riemannian

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/form_integral"
	"github.com/euc-ai/xugo/library/registry"
)

var EulerAtlasInvariant = eulerAtlasInvariantThm{family.Add(registry.ProofEntry{
	Name: "EulerAtlasInvariant",
	Key:  "prop_f8d135b4b5fdf57b",
	Deps: []registry.EntryLike{
		MetricAtlasInvariant,
		EulerFormDef,
		eulerRepresentativeDef,
		EulerRepresentativeExistsUnique,
		PositiveFrameDef,
		form_integral.OrientedAtlasChange,
		differential_form.FormOnDef,
	},
	Reading: "The second atlas is itself an oriented atlas on the same topology and " +
		"consists of positive charts for the first. A mere positive subfamily without " +
		"the covering manifold condition would not determine the same global form.",
	Build: family.Card(Statement{
		Binders: "∀M:oriented_manifold_on(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀ℬ:set(prod(set(A), A → num → real)).",
		Hypotheses: []string{
			"riemannian_metric_on(M, g)",
			"oriented_manifold_on(mk_manifold(M.dim, M.topology, ℬ))",
			"∀c:prod(set(A), A → num → real). c ∈ ℬ ⇒ positive_manifold_chart(M, c)",
		},
		Conclusion: "riemannian_metric_on(mk_manifold(M.dim, M.topology, ℬ), g) ∧ " +
			"riemannian_euler_form(M, g) = riemannian_euler_form(mk_manifold(M.dim, M.topology, ℬ), g)",
	},
		"OrientedAtlasChange identifies both compatible and positive chart "+
			"predicates. MetricAtlasInvariant transfers the metric, and these identical "+
			"predicates also identify positive frames and Euler representatives as "+
			"literal normalized families, so the chosen Euler forms coincide."),
})}
