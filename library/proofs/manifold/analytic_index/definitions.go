package analytic_index

import (
	"github.com/euc-ai/xugo/library/registry"
)

var extensionDef = extensionDefThm{family.Define(registry.DefEntry{
	Name:  "extensionDef",
	Key:   "prop_40d1f03d1fe960e3",
	Const: "ps_symbol_extension",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex) → " +
		"(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex) → " +
		"bool",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E F:projection_bundle_ops(A). " +
			"∀σ τ:(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex). " +
			"    ps_symbol_extension(M, E, F, σ, τ) ⇔ " +
			"    continuous_projection_map(cotangent_manifold(M).topology, " +
			"        projection_pullback(cotangent_manifold(M).topology, " +
			"            λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p), " +
			"            E), " +
			"        projection_pullback(cotangent_manifold(M).topology, " +
			"            λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p), " +
			"            F), " +
			"        τ) ∧ " +
			"    ∃K:set(prod(A, prod(set(A), A → num → real) → num → real)). " +
			"        compact_in(cotangent_manifold(M).topology, K) ∧ " +
			"        (∀p:prod(A, prod(set(A), A → num → real) → num → real). ∀i j:num. " +
			"            p ∈ cotangent_bundle(M) ∧ p ∉ K ⇒ τ(p, i, j) = σ(p, i, j))",
	},
})}

var tripleDef = tripleDefThm{family.Define(registry.DefEntry{
	Name:  "tripleDef",
	Key:   "prop_fec2c3577a08bbb3",
	Deps:  []registry.EntryLike{extensionDef},
	Const: "ps_symbol_triple",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex) → " +
		"relative_triple(prod(A, prod(set(A), A → num → real) → num → real))",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E F:projection_bundle_ops(A). " +
			"∀σ:(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex). " +
			"    ps_symbol_triple(M, E, F, σ) = " +
			"    mk_kc_triple(projection_pullback(cotangent_manifold(M).topology, " +
			"            λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p), " +
			"            E), " +
			"        projection_pullback(cotangent_manifold(M).topology, " +
			"            λp:prod(A, prod(set(A), A → num → real) → num → real). fst(p), " +
			"            F), " +
			"        ετ:(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex). " +
			"            ps_symbol_extension(M, E, F, σ, τ))",
	},
})}

var classDef = classDefThm{family.Define(registry.DefEntry{
	Name:  "classDef",
	Key:   "prop_3220da1ebb0baf10",
	Deps:  []registry.EntryLike{tripleDef},
	Const: "ps_symbol_class",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex) → " +
		"set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real)))",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E F:projection_bundle_ops(A). " +
			"∀σ:(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex). " +
			"    ps_symbol_class(M, E, F, σ) = " +
			"    kc_class(cotangent_manifold(M).topology, ps_symbol_triple(M, E, F, σ))",
	},
})}

var OperatorIndexDef = operatorIndexDefThm{family.Define(registry.DefEntry{
	Name:  "OperatorIndexDef",
	Key:   "prop_937b8f8f122d1c7",
	Const: "ps_operator_index",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"sobolev_localization(A) → " +
		"int → " +
		"int → " +
		"((A → num → complex) → A → num → complex) → " +
		"int",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E F:projection_bundle_ops(A). " +
			"∀L:sobolev_localization(A). " +
			"∀m s:int. " +
			"∀D:((A → num → complex) → A → num → complex). " +
			"    ps_operator_index(M, E, F, L, m, s, D) = " +
			"    fredholm_index(section_sobolev_module(M, E, L, s), " +
			"        section_sobolev_module(M, F, L, s - m), " +
			"        localization_sequence_inner(M.dim, F.size, L.count, s - m), " +
			"        ps_realization(M, E, F, L, m, s, D))",
	},
})}

var EllipticOperatorIndexDef = ellipticOperatorIndexDefThm{family.Define(registry.DefEntry{
	Name: "EllipticOperatorIndexDef",
	Key:  "prop_d15ed725b58dea0",
	Reading: "The choice picks any Sobolev localization on M and evaluates the operator index at " +
		"Sobolev order 0. LocalizationExists, IndexLocalizationIndependent, and IndexSobolevIndependent " +
		"justify that the value depends neither on the localization nor on the Sobolev order.",
	Deps:  []registry.EntryLike{OperatorIndexDef},
	Const: "elliptic_operator_index",
	Type: "manifold_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"projection_bundle_ops(A) → " +
		"int → " +
		"((A → num → complex) → A → num → complex) → " +
		"int",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀E F:projection_bundle_ops(A). " +
			"∀m:int. " +
			"∀D:((A → num → complex) → A → num → complex). " +
			"    elliptic_operator_index(M, E, F, m, D) = " +
			"    εz:int. ∃L:sobolev_localization(A). " +
			"        sobolev_localization_on(M, L) ∧ z = ps_operator_index(M, E, F, L, m, int_of_num(0), D)",
	},
})}

var AnalyticIndexDef = analyticIndexDefThm{family.Define(registry.DefEntry{
	Name: "AnalyticIndexDef",
	Key:  "prop_92e2181dfd2604ae",
	Reading: "The choice ranges over concrete zero-order elliptic realizations. " +
		"Its value is justified by SymbolClassRealization and IndexClassIndependent.",
	Deps:  []registry.EntryLike{classDef, OperatorIndexDef},
	Const: "analytic_index",
	Type: "manifold_ops(A) → " +
		"set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))) → " +
		"int",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀a:set(relative_triple(prod(A, prod(set(A), A → num → real) → num → real))). " +
			"    analytic_index(M, a) = " +
			"    εz:int. " +
			"    ∃E F:projection_bundle_ops(A). " +
			"    ∃L:sobolev_localization(A). " +
			"    ∃σ:(prod(A, prod(set(A), A → num → real) → num → real) → num → num → complex). " +
			"    ∃D:((A → num → complex) → A → num → complex). " +
			"        sobolev_localization_on(M, L) ∧ " +
			"        pseudo_differential_operator(M, E, F, int_of_num(0), σ, D) ∧ " +
			"        ps_elliptic_symbol(M, E, F, int_of_num(0), σ) ∧ " +
			"        ps_symbol_class(M, E, F, σ) = a ∧ " +
			"        ps_operator_index(M, E, F, L, int_of_num(0), int_of_num(0), D) = z",
	},
})}
