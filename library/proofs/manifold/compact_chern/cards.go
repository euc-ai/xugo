package compact_chern

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/cochain_complex"
	"github.com/euc-ai/xugo/library/proofs/manifold/chern_weil"
	"github.com/euc-ai/xugo/library/proofs/manifold/compact_de_rham"
	"github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_manifold"
	"github.com/euc-ai/xugo/library/proofs/manifold/smooth_projection_bundle"
	"github.com/euc-ai/xugo/library/proofs/topology/compact"
	"github.com/euc-ai/xugo/library/proofs/topology/k_compact_support"
	"github.com/euc-ai/xugo/library/registry"
)

var SmoothRepresentative = smoothRepresentativeThm{family.Add(registry.ProofEntry{
	Name: "SmoothRepresentative",
	Key:  "prop_27ca2e2db25a9b60",
	Deps: []registry.EntryLike{
		k_compact_support.Equivalence,
		smooth_manifold.PartitionOfUnity,
		smooth_manifold.FunctionBump,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀a:set(relative_triple(A)).",
		Hypotheses: []string{"a ∈ kc_group(M.topology).carrier"},
		Conclusion: "∃t:relative_triple(A). smooth_kc_triple(M, t) ∧ a = kc_class(M.topology, t)",
	},
		"The smoothing is the filler's promotion. Approximate the projections and the map by smooth "+
			"data, on an exhaustion of M.topology by compact sets so that the error is small on each "+
			"(smooth_manifold.PartitionOfUnity, FunctionBump), retract the spectra of the approximating "+
			"projections to projections and compress the map between them; a small enough error keeps the "+
			"map invertible off a compact neighbourhood of the singular support. The straight-line homotopy, "+
			"retracted the same way, is a kc triple on M.topology × [0, 1] invertible off that compact set, "+
			"so the homotopy generator of kc_equivalent (k_compact_support.Equivalence) keeps the class."),
})}

var AdaptedConnectionsExist = adaptedConnectionsExistThm{family.Add(registry.ProofEntry{
	Name: "AdaptedConnectionsExist",
	Key:  "prop_336b4ecddea6ffe0",
	Deps: []registry.EntryLike{
		chern_weil.GrassmannConnection,
		chern_weil.MatrixProductForm,
		smooth_projection_bundle.SmoothNormalizedInverse,
		smooth_manifold.FunctionBump,
		smooth_manifold.FunctionLocal,
		compact.CompactClosed,
		differential_form.FunctionForm,
		differential_form.ExteriorDerivativeForm,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:manifold_ops(A). ∀t:relative_triple(A).",
		Hypotheses: []string{"smooth_kc_triple(M, t)"},
		Conclusion: "∃K:set(A). " +
			"∃Γ Δ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"    relative_chern_connections(M, t, K, Γ, Δ)",
	},
		"For t = mk_kc_triple(P, Q, σ), kc_triple gives a compact K₀ off which σ is invertible; "+
			"FunctionBump on K₀ ⊆ ⋃M.topology gives f with compact support K, equal to one on an open "+
			"V ⊇ K₀, so kc_supported_in(M.topology, K, t) holds. Take Γ = 0 (GrassmannConnection) and "+
			"Δ = −(1 − f)·Q(dσ)τ, with Δ = 0 on V, where τ = PτQ is the inverse of σ at each point of "+
			"the open set off K₀ (CompactClosed), unique once normalized; SmoothNormalizedInverse in "+
			"each chart makes τ smooth there, FunctionLocal glues Δ smooth, and MatrixProductForm "+
			"with FunctionForm and ExteriorDerivativeForm makes it a projected matrix of one-forms. "+
			"Off K, f = 0 and Q(dσ)P + Δσ − σΓ = Q(dσ)P − Q(dσ)τσ = 0, since τσ = P."),
})}

var CompactCharacterForm = compactCharacterFormThm{family.Add(registry.ProofEntry{
	Name: "CompactCharacterForm",
	Key:  "prop_7b819197dd6e9a53",
	Deps: []registry.EntryLike{chern_weil.ChernClosed},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀t:relative_triple(A). " +
			"∀K:set(A). " +
			"∀Γ Δ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀k:num.",
		Hypotheses: []string{"relative_chern_connections(M, t, K, Γ, Δ)"},
		Conclusion: "manifold_form_on(M, " +
			"    2 * k, " +
			"    (λc:prod(set(A), A → num → real). λy:(num → real). λV:(num → num → real). " +
			"        chern_character_form(M, t.source, Γ, k, c, y, V) - " +
			"        chern_character_form(M, t.target, Δ, k, c, y, V))) ∧ " +
			"compact_in(M.topology, " +
			"    manifold_form_support(M, " +
			"        (λc:prod(set(A), A → num → real). λy:(num → real). λV:(num → num → real). " +
			"            chern_character_form(M, t.source, Γ, k, c, y, V) - " +
			"            chern_character_form(M, t.target, Δ, k, c, y, V)))) ∧ " +
			"manifold_exterior_derivative(M, " +
			"    2 * k, " +
			"    (λc:prod(set(A), A → num → real). λy:(num → real). λV:(num → num → real). " +
			"        chern_character_form(M, t.source, Γ, k, c, y, V) - " +
			"        chern_character_form(M, t.target, Δ, k, c, y, V))) = " +
			"(λc:prod(set(A), A → num → real). λy:(num → real). λV:(num → num → real). &0)",
	},
		"Intertwining makes the curvatures conjugate off K, so their invariant "+
			"traces agree there. Bianchi closes both Chern character forms."),
})}

var ConnectionsIndependent = connectionsIndependentThm{family.Add(registry.ProofEntry{
	Name: "ConnectionsIndependent",
	Key:  "prop_e7a6324e8d62bc9f",
	Deps: []registry.EntryLike{CompactCharacterForm, chern_weil.ChernConnectionIndependent},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀t:relative_triple(A). " +
			"∀K L:set(A). " +
			"∀Γ Δ Γ₁ Δ₁:(num → " +
			"        num → " +
			"        prod(set(A), A → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        complex). " +
			"∀k:num.",
		Hypotheses: []string{
			"relative_chern_connections(M, t, K, Γ, Δ)",
			"relative_chern_connections(M, t, L, Γ₁, Δ₁)",
		},
		Conclusion: "compact_de_rham_class(M, " +
			"    2 * k, " +
			"    (λc:prod(set(A), A → num → real). λy:(num → real). λV:(num → num → real). " +
			"        chern_character_form(M, t.source, Γ, k, c, y, V) - " +
			"        chern_character_form(M, t.target, Δ, k, c, y, V))) = " +
			"compact_de_rham_class(M, " +
			"    2 * k, " +
			"    (λc:prod(set(A), A → num → real). λy:(num → real). λV:(num → num → real). " +
			"        chern_character_form(M, t.source, Γ₁, k, c, y, V) - " +
			"        chern_character_form(M, t.target, Δ₁, k, c, y, V)))",
	},
		"Interpolate both adapted pairs simultaneously. Off the union of compact supports "+
			"their transgression traces intertwine, so the difference primitive is compact."),
})}

var RelativeRelations = relativeRelationsThm{family.Add(registry.ProofEntry{
	Name: "RelativeRelations",
	Key:  "prop_e69212060063bde7",
	Deps: []registry.EntryLike{ConnectionsIndependent},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀t u:relative_triple(A). " +
			"∀K L:set(A). " +
			"∀Γ Δ Γ₁ Δ₁:(num → " +
			"        num → " +
			"        prod(set(A), A → num → real) → " +
			"        (num → real) → " +
			"        (num → num → real) → " +
			"        complex). " +
			"∀k:num.",
		Hypotheses: []string{
			"relative_chern_connections(M, t, K, Γ, Δ)",
			"relative_chern_connections(M, u, L, Γ₁, Δ₁)",
			"kc_equivalent(M.topology, t, u)",
		},
		Conclusion: "compact_de_rham_class(M, " +
			"    2 * k, " +
			"    (λc:prod(set(A), A → num → real). λy:(num → real). λV:(num → num → real). " +
			"        chern_character_form(M, t.source, Γ, k, c, y, V) - " +
			"        chern_character_form(M, t.target, Δ, k, c, y, V))) = " +
			"compact_de_rham_class(M, " +
			"    2 * k, " +
			"    (λc:prod(set(A), A → num → real). λy:(num → real). λV:(num → num → real). " +
			"        chern_character_form(M, u.source, Γ₁, k, c, y, V) - " +
			"        chern_character_form(M, u.target, Δ₁, k, c, y, V)))",
	},
		"Verify the actual relative generators: degenerate triples have matching connections "+
			"everywhere; direct sums add traces; compact homotopies have one compact support and "+
			"an integrated compact transgression. Smooth replacement preserves these relations."),
})}

var CharacterOnTriple = characterOnTripleThm{family.Add(registry.ProofEntry{
	Name: "CharacterOnTriple",
	Key:  "prop_c2f7209023c7c555",
	Deps: []registry.EntryLike{RelativeRelations, AdaptedConnectionsExist},
	Build: family.Card(Statement{
		Binders: "∀M:manifold_ops(A). " +
			"∀t:relative_triple(A). " +
			"∀K:set(A). " +
			"∀Γ Δ:(num → num → prod(set(A), A → num → real) → (num → real) → (num → num → real) → complex). " +
			"∀k:num.",
		Hypotheses: []string{"relative_chern_connections(M, t, K, Γ, Δ)"},
		Conclusion: "compact_chern_character(M, kc_class(M.topology, t), k) = " +
			"compact_de_rham_class(M, " +
			"    2 * k, " +
			"    (λc:prod(set(A), A → num → real). λy:(num → real). λV:(num → num → real). " +
			"        chern_character_form(M, t.source, Γ, k, c, y, V) - " +
			"        chern_character_form(M, t.target, Δ, k, c, y, V)))",
	},
		"Existence supplies a geometric witness, and invariance under the "+
			"relative relation makes every witness give the same quotient class."),
})}

var CharacterCarrier = characterCarrierThm{family.Add(registry.ProofEntry{
	Name: "CharacterCarrier",
	Key:  "prop_d3590eabdd86ce41",
	Deps: []registry.EntryLike{
		CharacterOnTriple,
		SmoothRepresentative,
		CompactCharacterForm,
		AdaptedConnectionsExist,
		compact_de_rham.Complex,
		compact_de_rham.CompactCocyclesCoboundaries,
		compact_de_rham.ClassDef,
		compact_de_rham.ModuleDef,
		cochain_complex.CocycleOwnClass,
		cochain_complex.CohomologyClassCarrier,
	},
	Build: family.Card(Statement{
		Binders:    "∀M:smooth_manifold_on(A). ∀a:set(relative_triple(A)). ∀k:num.",
		Hypotheses: []string{"a ∈ kc_group(M.topology).carrier"},
		Conclusion: "compact_chern_character(M, a, k) ∈ compact_de_rham_module(M, 2 * k).carrier",
	},
		"Choose a smooth representative (SmoothRepresentative) and adapted connections "+
			"(AdaptedConnectionsExist); CompactCharacterForm makes their Chern difference a "+
			"closed compactly supported 2k-form, hence a cocycle of compact_de_rham_complex(M) "+
			"(compact_de_rham.CompactCocyclesCoboundaries). By compact_de_rham.Complex, "+
			"cochain_complex.CocycleOwnClass, and cochain_complex.CohomologyClassCarrier (via "+
			"ClassDef and ModuleDef), its class lies in compact_de_rham_module(M, 2 * k).carrier, "+
			"and CharacterOnTriple identifies it with compact_chern_character(M, a, k)."),
})}

var CharacterAdditive = characterAdditiveThm{family.Add(registry.ProofEntry{
	Name: "CharacterAdditive",
	Key:  "prop_90ae6cb2129bf0a3",
	Deps: []registry.EntryLike{
		CharacterOnTriple,
		chern_weil.ChernDirectSum,
		SmoothRepresentative,
		AdaptedConnectionsExist,
	},
	Build: family.Card(Statement{
		Binders: "∀M:smooth_manifold_on(A). ∀a b:set(relative_triple(A)). ∀k:num.",
		Hypotheses: []string{
			"a ∈ kc_group(M.topology).carrier",
			"b ∈ kc_group(M.topology).carrier",
		},
		Conclusion: "compact_chern_character(M, kc_group(M.topology).mul(a, b), k) = " +
			"compact_de_rham_module(M, 2 * k).add(compact_chern_character(M, a, k), " +
			"    compact_chern_character(M, b, k))",
	}, "Take direct-sum adapted connections and split their curvature traces."),
})}
