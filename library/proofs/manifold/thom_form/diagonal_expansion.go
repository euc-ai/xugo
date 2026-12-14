package thom_form

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/module_dimension"
	"github.com/euc-ai/xugo/library/proofs/manifold/de_rham_cover"
	"github.com/euc-ai/xugo/library/registry"
)

var DiagonalExpansionReproducing = diagonalExpansionReproducingThm{family.Add(registry.ProofEntry{
	Name: "DiagonalExpansionReproducing",
	Key:  "prop_3ae0f8cdc50006be",
	Deps: []registry.EntryLike{DiagonalReproducing},
	Reading: "The supplied expansion is homogeneous in total degree M.dim, and every " +
		"representative is closed. No linear independence of its summands is needed.",
	Build: family.Card(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀η:(prod(set(prod(A, A)), prod(A, A) → num → real) → (num → real) → (num → num → real) → real). " +
				"∀r p:num. " +
				"∀d e:(num → num). " +
				"∀a b:(num → (prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)). " +
				"∀α:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real).",
			Hypotheses: []string{
				"manifold_diagonal_form(M, η)",
				"∀j:num. " +
					"    j < r ⇒ " +
					"    d(j) + e(j) = M.dim ∧ " +
					"    a(j) ∈ cocycles(de_rham_complex(M), d(j)) ∧ " +
					"    b(j) ∈ cocycles(de_rham_complex(M), e(j))",
				"de_rham_class(product_manifold(M, M), M.dim, η) = " +
					"module_sum(de_rham_cohomology_module(product_manifold(M, M), M.dim).add, " +
					"    de_rham_cohomology_module(product_manifold(M, M), M.dim).zero, " +
					"    {j:num | j < r}, " +
					"    (λj:num. " +
					"        de_rham_external_product(M, " +
					"            M, " +
					"            d(j), " +
					"            e(j), " +
					"            de_rham_class(M, d(j), a(j)), " +
					"            de_rham_class(M, e(j), b(j)))))",
				"α ∈ cocycles(de_rham_complex(M), p)",
			},
			Conclusion: "de_rham_class(M, p, α) = " +
				"module_sum(de_rham_cohomology_module(M, p).add, " +
				"    de_rham_cohomology_module(M, p).zero, " +
				"    {j:num | j < r ∧ d(j) = p}, " +
				"    (λj:num. " +
				"        de_rham_cohomology_module(M, p).smul( " +
				"            (-&1)^p * manifold_form_integral(M, manifold_form_wedge(M, p, e(j), α, b(j))), " +
				"            de_rham_class(M, p, a(j)))))",
		},
		"Insert the finite external-product expansion into DiagonalReproducing. Fiber "+
			"integration keeps precisely the summands whose first degree is p; commuting the "+
			"degree-p second-factor form past that first-factor form contributes (−1)^(p²)=(−1)^p."),
})}

var DiagonalDegreeTrace = diagonalDegreeTraceThm{family.Add(registry.ProofEntry{
	Name: "DiagonalDegreeTrace",
	Key:  "prop_d3f41525a23a99a",
	Deps: []registry.EntryLike{
		DiagonalExpansionReproducing,
		de_rham_cover.CompactManifoldFiniteCohomology,
		module_dimension.TraceFromBasis,
		module_dimension.BasisCoordinateDelta,
		module_dimension.TraceAdd,
	},
	Build: family.Card(
		Statement{
			Binders: "∀M:manifold_ops(A). " +
				"∀η:(prod(set(prod(A, A)), prod(A, A) → num → real) → (num → real) → (num → num → real) → real). " +
				"∀r p:num. " +
				"∀d e:(num → num). " +
				"∀a b:(num → (prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)).",
			Hypotheses: []string{
				"manifold_diagonal_form(M, η)",
				"∀j:num. " +
					"    j < r ⇒ " +
					"    d(j) + e(j) = M.dim ∧ " +
					"    a(j) ∈ cocycles(de_rham_complex(M), d(j)) ∧ " +
					"    b(j) ∈ cocycles(de_rham_complex(M), e(j))",
				"de_rham_class(product_manifold(M, M), M.dim, η) = " +
					"module_sum(de_rham_cohomology_module(product_manifold(M, M), M.dim).add, " +
					"    de_rham_cohomology_module(product_manifold(M, M), M.dim).zero, " +
					"    {j:num | j < r}, " +
					"    (λj:num. " +
					"        de_rham_external_product(M, " +
					"            M, " +
					"            d(j), " +
					"            e(j), " +
					"            de_rham_class(M, d(j), a(j)), " +
					"            de_rham_class(M, e(j), b(j)))))",
			},
			Conclusion: "&de_rham_betti(M, p) = " +
				"(-&1)^p * " +
				"real_sum({j:num | j < r ∧ d(j) = p}, " +
				"    λj:num. manifold_form_integral(M, manifold_form_wedge(M, p, e(j), a(j), b(j))))",
		},
		"Take the trace of the finite-rank reproduction identity on H^p. "+
			"TraceFromBasis gives the identity trace as dimension, BasisCoordinateDelta "+
			"gives trace(x↦φ(x)a)=φ(a), and TraceAdd sums the rank-one terms."),
})}
