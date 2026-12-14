package analytic_index

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/analysis/fredholm"
	"github.com/euc-ai/xugo/library/proofs/analysis/hilbert_space"
	"github.com/euc-ai/xugo/library/proofs/analysis/torus_fourier"
	"github.com/euc-ai/xugo/library/proofs/analysis/torus_pseudo_differential"
	"github.com/euc-ai/xugo/library/proofs/manifold/manifold_cotangent"
	"github.com/euc-ai/xugo/library/proofs/manifold/pseudo_differential"
	"github.com/euc-ai/xugo/library/proofs/manifold/riemannian"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_projection_bundle"
	"github.com/euc-ai/xugo/library/proofs/manifold/sobolev_section"
	"github.com/euc-ai/xugo/library/proofs/topology/k_compact_support"
	"github.com/euc-ai/xugo/library/proofs/topology/projection_bundle"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_integral"
	"github.com/euc-ai/xugo/library/registry"
)

var SymbolExtensionExists = symbolExtensionExistsThm{family.Add(registry.ProofEntry{
	Name: "SymbolExtensionExists",
	Key:  "prop_d492f5803418c1",
	Deps: []registry.EntryLike{
		smooth_projection_bundle.SmoothBundleContinuous,
		manifold_cotangent.CotangentManifold,
		manifold_cotangent.ProjectionSmooth,
		manifold_cotangent.CoordinateReconstruction,
		manifold_cotangent.MetricIdentification,
		riemannian.RiemannianMetricExists,
		projection_bundle.PullbackBundle,
		smooth_manifold.FunctionContinuous,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E F:projection_bundle_ops(A). " +
			"∀m:int. " +
			"∀σ:(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex).",
		Hypotheses: []string{"compact_in(M.topology, ⋃M.topology)", "ps_elliptic_symbol(M, E, F, m, σ)"},
		Conclusion: "∃τ:(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex). " +
			"    ps_symbol_extension(M, E, F, σ, τ) ∧ " +
			"    kc_triple(cotangent_manifold(M).topology, " +
			"        mk_kc_triple(projection_pullback(cotangent_manifold(M).topology, " +
			"                λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p), " +
			"                E), " +
			"            projection_pullback(cotangent_manifold(M).topology, " +
			"                λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p), " +
			"                F), " +
			"            τ))",
	},
		"Multiply σ by a smooth cutoff on the cotangent manifold that vanishes near the zero "+
			"section and equals one off a compact K: the product equals σ off K, is smooth and so "+
			"continuous (CoordinateReconstruction, FunctionContinuous), and is invertible off K by "+
			"ellipticity. The pulled-back bundles are continuous (SmoothBundleContinuous, "+
			"ProjectionSmooth, PullbackBundle) over ⋃cotangent_manifold(M).topology, the cotangent "+
			"bundle (CotangentManifold). The cutoff is the filler's promotion: over a compact base "+
			"a Riemannian metric (RiemannianMetricExists) carried to T*M by MetricIdentification "+
			"has compact closed disk bundles, and a radial bump of its norm is the cutoff."),
})}

var SymbolExtensionIndependent = symbolExtensionIndependentThm{family.Add(registry.ProofEntry{
	Name: "SymbolExtensionIndependent",
	Key:  "prop_ff37aa766ac9a85f",
	Deps: []registry.EntryLike{SymbolExtensionExists},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E F:projection_bundle_ops(A). " +
			"∀m:int. " +
			"∀σ τ υ:(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex).",
		Hypotheses: []string{
			"compact_in(M.topology, ⋃M.topology)",
			"ps_elliptic_symbol(M, E, F, m, σ)",
			"ps_symbol_extension(M, E, F, σ, τ)",
			"ps_symbol_extension(M, E, F, σ, υ)",
		},
		Conclusion: "kc_class(cotangent_manifold(M).topology, " +
			"    mk_kc_triple(projection_pullback(cotangent_manifold(M).topology, " +
			"            λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p), " +
			"            E), " +
			"        projection_pullback(cotangent_manifold(M).topology, " +
			"            λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p), " +
			"            F), " +
			"        τ)) = " +
			"kc_class(cotangent_manifold(M).topology, " +
			"    mk_kc_triple(projection_pullback(cotangent_manifold(M).topology, " +
			"            λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p), " +
			"            E), " +
			"        projection_pullback(cotangent_manifold(M).topology, " +
			"            λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p), " +
			"            F), " +
			"        υ)) ∧ " +
			"kc_class(cotangent_manifold(M).topology, " +
			"    mk_kc_triple(projection_pullback(cotangent_manifold(M).topology, " +
			"            λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p), " +
			"            E), " +
			"        projection_pullback(cotangent_manifold(M).topology, " +
			"            λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p), " +
			"            F), " +
			"        τ)) = " +
			"ps_symbol_class(M, E, F, σ)",
	},
		"Both extensions agree with the homogeneous symbol outside the union of two compact "+
			"sets, so their straight-line homotopy has uniformly compact singular support."),
})}

var SymbolClassRealization = symbolClassRealizationThm{family.Add(registry.ProofEntry{
	Name: "SymbolClassRealization",
	Key:  "prop_51e711ae1623bd71",
	Deps: []registry.EntryLike{
		SymbolExtensionExists,
		SymbolExtensionIndependent,
		pseudo_differential.SymbolRealization,
		smooth_projection_bundle.SmoothBundleContinuous,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). " +
			"∀a:set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))).",
		Hypotheses: []string{
			"compact_in(M.topology, ⋃M.topology)",
			"a ∈ (kc_group(cotangent_manifold(M).topology)).carrier",
		},
		Conclusion: "∃E F:projection_bundle_ops(A). " +
			"∃σ:(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex). " +
			"∃D:((A → num → complex) → A → num → complex). " +
			"    pseudo_differential_operator(M, E, F, int_of_num(0), σ, D) ∧ " +
			"    ps_elliptic_symbol(M, E, F, int_of_num(0), σ) ∧ " +
			"    ps_symbol_class(M, E, F, σ) = a",
	},
		"Compress the compact singular support into a disk, identify its bundles with pullbacks from the "+
			"zero section, smooth the projection and bundle-map data, and radially extend the sphere map to "+
			"a homogeneous order-zero elliptic symbol σ. The smoothed map agrees with σ outside a compact "+
			"disk, so SymbolExtensionExists and SymbolExtensionIndependent identify ps_symbol_class(M, E, F, "+
			"σ) with a; SymbolRealization realizes σ by an order-zero pseudo-differential operator D."),
})}

var IndexSobolevIndependent = indexSobolevIndependentThm{family.Add(registry.ProofEntry{
	Name: "IndexSobolevIndependent",
	Key:  "prop_736f02e706c17839",
	Deps: []registry.EntryLike{
		pseudo_differential.EllipticRegularity,
		pseudo_differential.EllipticFredholm,
		pseudo_differential.RealizationOnSmooth,
		sobolev_section.SectionOrderInclusion,
		sobolev_section.SectionSmoothDense,
		hilbert_space.FiniteDimensionalClosed,
		hilbert_space.OrthogonalDecomposition,
		hilbert_space.ProjectionLinearContraction,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E F:projection_bundle_ops(A). " +
			"∀L:sobolev_localization(A). " +
			"∀m s t:int. " +
			"∀σ:(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex). " +
			"∀D:((A → num → complex) → A → num → complex).",
		Hypotheses: []string{
			"pseudo_differential_operator(M, E, F, m, σ, D)",
			"ps_elliptic_symbol(M, E, F, m, σ)",
			"sobolev_localization_on(M, L)",
		},
		Conclusion: "ps_operator_index(M, E, F, L, m, s, D) = ps_operator_index(M, E, F, L, m, t, D)",
	},
		"Without loss of generality take s ≤ t, and write D_s : Hˢ(E) → Hˢ⁻ᵐ(F) and D_t : Hᵗ(E) → "+
			"Hᵗ⁻ᵐ(F) for the realizations. By SectionOrderInclusion, Hᵗ(E) ⊆ Hˢ(E) and Hᵗ⁻ᵐ(F) ⊆ Hˢ⁻ᵐ(F) "+
			"continuously; D_s and D_t agree on smooth sections (RealizationOnSmooth), dense in Hᵗ(E) "+
			"(SectionSmoothDense), so D_s restricts to D_t. EllipticRegularity gives ker(D_s) = ker(D_t) "+
			"and im(D_t) = Hᵗ⁻ᵐ(F) ∩ im(D_s). By EllipticFredholm, im(D_s) is closed in Hˢ⁻ᵐ(F) with "+
			"finite-dimensional orthogonal complement C_s, and im(D_t) is closed in Hᵗ⁻ᵐ(F) with "+
			"complement C_t. Composing Hᵗ⁻ᵐ(F) ↪ Hˢ⁻ᵐ(F) with the orthogonal projection P : Hˢ⁻ᵐ(F) → C_s "+
			"(OrthogonalDecomposition, ProjectionLinearContraction) has kernel Hᵗ⁻ᵐ(F) ∩ im(D_s) = "+
			"im(D_t); its image is a finite-dimensional subspace of C_s, hence closed "+
			"(FiniteDimensionalClosed), and also dense in C_s because Hᵗ⁻ᵐ(F) contains all smooth sections "+
			"and is dense in Hˢ⁻ᵐ(F) (SectionSmoothDense). Hence P maps Hᵗ⁻ᵐ(F) onto C_s and restricts to "+
			"a linear isomorphism C_t ≅ C_s, so both kernel and cokernel dimensions agree at s and t."),
})}

var IndexLocalizationIndependent = indexLocalizationIndependentThm{family.Add(registry.ProofEntry{
	Name: "IndexLocalizationIndependent",
	Key:  "prop_b70cfcec23144f28",
	Deps: []registry.EntryLike{sobolev_section.SectionCoordinateIsomorphism},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E F:projection_bundle_ops(A). " +
			"∀L₁ L₂:sobolev_localization(A). " +
			"∀m s:int. " +
			"∀σ:(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex). " +
			"∀D:((A → num → complex) → A → num → complex).",
		Hypotheses: []string{
			"pseudo_differential_operator(M, E, F, m, σ, D)",
			"ps_elliptic_symbol(M, E, F, m, σ)",
			"sobolev_localization_on(M, L₁)",
			"sobolev_localization_on(M, L₂)",
		},
		Conclusion: "ps_operator_index(M, E, F, L₁, m, s, D) = ps_operator_index(M, E, F, L₂, m, s, D)",
	},
		"Canonical bounded coordinate isomorphisms conjugate the two "+
			"realizations; their kernels and cokernels have the same dimensions."),
})}

var IndexSameSymbol = indexSameSymbolThm{family.Add(registry.ProofEntry{
	Name: "IndexSameSymbol",
	Key:  "prop_bc160024fd04afa",
	Deps: []registry.EntryLike{
		pseudo_differential.SamePrincipalLowerOrder,
		pseudo_differential.NegativeOrderCompact,
		fredholm.CompactPerturbation,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E F:projection_bundle_ops(A). " +
			"∀L:sobolev_localization(A). " +
			"∀m s:int. " +
			"∀σ:(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex). " +
			"∀D₁ D₂:((A → num → complex) → A → num → complex).",
		Hypotheses: []string{
			"pseudo_differential_operator(M, E, F, m, σ, D₁)",
			"ps_elliptic_symbol(M, E, F, m, σ)",
			"sobolev_localization_on(M, L)",
			"pseudo_differential_operator(M, E, F, m, σ, D₂)",
		},
		Conclusion: "ps_operator_index(M, E, F, L, m, s, D₁) = ps_operator_index(M, E, F, L, m, s, D₂)",
	},
		"The difference lowers order by one and is compact in the common Sobolev "+
			"realization; Fredholm index is invariant under compact perturbation."),
})}

var IndexClassIndependent = indexClassIndependentThm{family.Add(registry.ProofEntry{
	Name: "IndexClassIndependent",
	Key:  "prop_5838cb0bdf2619e0",
	Deps: []registry.EntryLike{
		IndexSameSymbol,
		IndexLocalizationIndependent,
		k_compact_support.Equivalence,
		pseudo_differential.EllipticFredholm,
		fredholm.FredholmOpenIndexLocallyConstant,
		fredholm.IndexDirectSum,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E₁ F₁ E₂ F₂:projection_bundle_ops(A). " +
			"∀L₁ L₂:sobolev_localization(A). " +
			"∀σ τ:(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex). " +
			"∀D₁ D₂:((A → num → complex) → A → num → complex).",
		Hypotheses: []string{
			"sobolev_localization_on(M, L₁)",
			"sobolev_localization_on(M, L₂)",
			"pseudo_differential_operator(M, E₁, F₁, int_of_num(0), σ, D₁)",
			"ps_elliptic_symbol(M, E₁, F₁, int_of_num(0), σ)",
			"pseudo_differential_operator(M, E₂, F₂, int_of_num(0), τ, D₂)",
			"ps_elliptic_symbol(M, E₂, F₂, int_of_num(0), τ)",
			"ps_symbol_class(M, E₁, F₁, σ) = ps_symbol_class(M, E₂, F₂, τ)",
		},
		Conclusion: "ps_operator_index(M, E₁, F₁, L₁, int_of_num(0), int_of_num(0), D₁) = " +
			"ps_operator_index(M, E₂, F₂, L₂, int_of_num(0), int_of_num(0), D₂)",
	},
		"Follow the generators of the relative triple relation. Smooth uniformly supported "+
			"homotopies, quantize continuously in operator norm, use local constancy, additivity and the "+
			"zero index of degenerate triples; stable projection isomorphisms give bounded conjugacies."),
})}

var AnalyticIndexOnOperators = analyticIndexOnOperatorsThm{family.Add(registry.ProofEntry{
	Name: "AnalyticIndexOnOperators",
	Key:  "prop_7dd3bd9f1f98212d",
	Deps: []registry.EntryLike{IndexClassIndependent},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E F:projection_bundle_ops(A). " +
			"∀L:sobolev_localization(A). " +
			"∀σ:(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex). " +
			"∀D:((A → num → complex) → A → num → complex).",
		Hypotheses: []string{
			"sobolev_localization_on(M, L)",
			"pseudo_differential_operator(M, E, F, int_of_num(0), σ, D)",
			"ps_elliptic_symbol(M, E, F, int_of_num(0), σ)",
		},
		Conclusion: "analytic_index(M, ps_symbol_class(M, E, F, σ)) = " +
			"ps_operator_index(M, E, F, L, int_of_num(0), int_of_num(0), D)",
	}, "Every choice in the definition has the same integer by class independence."),
})}

var AnalyticIndexHomomorphism = analyticIndexHomomorphismThm{family.Add(registry.ProofEntry{
	Name: "AnalyticIndexHomomorphism",
	Key:  "prop_a91c6e6987b80c8",
	Deps: []registry.EntryLike{
		SymbolClassRealization,
		AnalyticIndexOnOperators,
		fredholm.IndexDirectSum,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A).",
		Hypotheses: []string{"compact_in(M.topology, ⋃M.topology)"},
		Conclusion: "group_homomorphism(kc_group(cotangent_manifold(M).topology), " +
			"    additive_group(int_ring), " +
			"    analytic_index(M))",
	},
		"Direct sum of elliptic realizations realizes the sum of symbol "+
			"triples and adds Fredholm indices; every class has a realization."),
})}

var OrderReduction = orderReductionThm{family.Add(registry.ProofEntry{
	Name: "OrderReduction",
	Key:  "prop_a0f9178549353933",
	Deps: []registry.EntryLike{
		AnalyticIndexOnOperators,
		IndexSobolevIndependent,
		IndexSameSymbol,
		SymbolExtensionExists,
		SymbolExtensionIndependent,
		pseudo_differential.PrincipalSymbolCompose,
		pseudo_differential.EllipticFredholm,
		pseudo_differential.EllipticRegularity,
		pseudo_differential.SymbolRealization,
		pseudo_differential.InverseSymbol,
		pseudo_differential.RealizationOnSmooth,
		fredholm.IndexComposition,
		sobolev_section.SectionOrderInclusion,
		sobolev_section.SectionSmoothDense,
		torus_fourier.SmoothParseval,
		torus_pseudo_differential.PrincipalSymbolCompose,
		torus_pseudo_differential.CoordinateChange,
		torus_pseudo_differential.Pseudolocality,
		torus_pseudo_differential.FirstOrderQuantization,
		smooth_manifold.FunctionReciprocal,
		vec_integral.ChangeOfVariables,
	},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀E F:projection_bundle_ops(A). " +
			"∀L:sobolev_localization(A). " +
			"∀m s:int. " +
			"∀σ:(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex). " +
			"∀D:((A → num → complex) → A → num → complex).",
		Hypotheses: []string{
			"pseudo_differential_operator(M, E, F, m, σ, D)",
			"ps_elliptic_symbol(M, E, F, m, σ)",
			"sobolev_localization_on(M, L)",
		},
		Conclusion: "analytic_index(M, ps_symbol_class(M, E, F, σ)) = " +
			"ps_operator_index(M, E, F, L, m, s, D)",
	},
		"Build an explicit order −1 positive elliptic operator Λ₋₁ on E matched to L's order-0 inner "+
			"product. Write c_l = L.charts(l), φ_l = L.partition(l), and in each chart let ρ_l(x) = Σ_{k < "+
			"L.count} φ_k(x)² |det D(c_k ∘ c_l⁻¹)(c_l(x))| > 0 be the smooth density of the localization "+
			"measure dμ_L = Σ_k φ_k² dy_k (FunctionReciprocal, ChangeOfVariables). Let T be the torus "+
			"Fourier multiplier with symbol (1 + |ξ|²)^(−1/2) (order −1, principal part |ξ|⁻¹), and set (Λ₋₁ "+
			"f)(x) = E.projection(x) · Σ_{l < L.count} ρ_l(x)⁻¹ φ_l(x) T((φ_l f) ∘ c_l⁻¹)(c_l(x)). By "+
			"torus_pseudo_differential FirstOrderQuantization, PrincipalSymbolCompose, CoordinateChange, and "+
			"Pseudolocality, Λ₋₁ is an order −1 elliptic operator on E with positive scalar principal symbol "+
			"σ₋₁(x, ξ) = λ(x, ξ) E.projection(x), where λ(x, ξ) = Σ_l φ_l(x)² ρ_l(x)⁻¹ |ξ(c_l)|⁻¹ > 0. By "+
			"SmoothParseval and ChangeOfVariables, ρ_l⁻¹ cancels ρ_l in ⟨localize_section(Λ₋₁ f), "+
			"localize_section(g)⟩_{L,0}, yielding the exact Fourier identity ⟨Λ₋₁ u, v⟩_{L,0} = Σ_z (1 + "+
			"|z.freq|²)^(−1/2) u(z) conj(v(z)) on smooth sections and hence on H⁰(E) by RealizationOnSmooth, "+
			"SectionSmoothDense, and SectionOrderInclusion. On H⁻¹(E) → H⁰(E), EllipticRegularity puts "+
			"ker(Λ₋₁) inside H⁰(E), where ⟨Λ₋₁ u, u⟩_{L,0} = 0 forces u = 0; and any v ∈ H⁰(E) orthogonal to "+
			"im(Λ₋₁) lies in H⁻¹(E) (SectionOrderInclusion), so ⟨Λ₋₁ v, v⟩_{L,0} = 0 likewise forces v = 0. "+
			"Thus ps_operator_index(Λ₋₁) = 0 at s = −1 and hence at every order (IndexSobolevIndependent). "+
			"Realize σ₊₁ = λ⁻¹ E.projection (InverseSymbol, SymbolRealization) as an order +1 elliptic "+
			"operator Λ₊₁; Λ₊₁ ∘ Λ₋₁ has order 0 and identity symbol E.projection (PrincipalSymbolCompose), "+
			"so IndexSameSymbol against the identity operator gives ind(Λ₊₁ ∘ Λ₋₁) = 0, and "+
			"fredholm.IndexComposition (with EllipticFredholm) gives ind(Λ₊₁) = 0. Iterated right "+
			"composition with Λ₋₁ (for m > 0) or Λ₊₁ (for m < 0) reduces D to order 0 without changing the "+
			"index (fredholm.IndexComposition, PrincipalSymbolCompose), while positive scalar rescaling of σ "+
			"preserves ps_symbol_class by a straight-line homotopy of extensions (SymbolExtensionExists, "+
			"SymbolExtensionIndependent); AnalyticIndexOnOperators and IndexSobolevIndependent finish."),
})}
