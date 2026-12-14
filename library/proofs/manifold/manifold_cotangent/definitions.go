package manifold_cotangent

import (
	"github.com/euc-ai/xugo/library/registry"
)

var CovectorDef = covectorDefThm{family.Define(registry.DefEntry{
	Name:  "CovectorDef",
	Key:   "prop_9a3f159da90a27b0",
	Const: "cotangent_covector",
	Type:  "manifold_ops(A) → A → (prod(set(A), A → num → real) → num → real) → bool",
	Equations: []string{
		"∀M:manifold_ops(A). ∀x:A. ∀ξ:(prod(set(A), A → num → real) → num → real). " +
			"    cotangent_covector(M, x, ξ) ⇔ " +
			"    smooth_manifold_on(M) ∧ " +
			"    x ∈ ⋃M.topology ∧ " +
			"    (∀c:prod(set(A), A → num → real). vec⟨M.dim⟩(&0, ξ(c))) ∧ " +
			"    (∀c:prod(set(A), A → num → real). " +
			"        ¬(compatible_chart(M, c) ∧ x ∈ fst(c)) ⇒ ξ(c) = (λi:num. &0)) ∧ " +
			"    (∀c d:prod(set(A), A → num → real). ∀v:(prod(set(A), A → num → real) → num → real). " +
			"        compatible_chart(M, c) ∧ " +
			"        x ∈ fst(c) ∧ " +
			"        compatible_chart(M, d) ∧ " +
			"        x ∈ fst(d) ∧ " +
			"        tangent_vector_on(M, x, v) ⇒ " +
			"        real_sum({i:num | i < M.dim}, λi:num. ξ(c, i) * v(c, i)) = " +
			"        real_sum({i:num | i < M.dim}, λi:num. ξ(d, i) * v(d, i)))",
	},
})}

var BundleDef = bundleDefThm{family.Define(registry.DefEntry{
	Name:  "BundleDef",
	Key:   "prop_6ac4c095a0114e47",
	Deps:  []registry.EntryLike{CovectorDef},
	Const: "cotangent_bundle",
	Type:  "manifold_ops(A) → set(prod(A, prod(set(A), A → num → real) → num → real))",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"    cotangent_bundle(M) = " +
			"    {p:prod(A, prod(set(A), A → num → real) → num → real) | " +
			"        cotangent_covector(M, fst(p), snd(p))}",
	},
})}

var FromChartDef = fromChartDefThm{family.Define(registry.DefEntry{
	Name:  "FromChartDef",
	Key:   "prop_c551afe009ed3bd1",
	Const: "cotangent_from_chart",
	Type: "manifold_ops(A) → " +
		"prod(set(A), A → num → real) → " +
		"A → " +
		"(num → real) → " +
		"prod(set(A), A → num → real) → " +
		"num → " +
		"real",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀x:A. " +
			"∀u:(num → real). " +
			"∀d:prod(set(A), A → num → real). " +
			"∀i:num. " +
			"    cotangent_from_chart(M, c, x, u, d, i) = " +
			"    COND(compatible_chart(M, c) ∧ " +
			"        x ∈ fst(c) ∧ " +
			"        compatible_chart(M, d) ∧ " +
			"        x ∈ fst(d) ∧ " +
			"        vec⟨M.dim⟩(&0, u) ∧ " +
			"        i < M.dim, " +
			"        real_sum({j:num | j < M.dim}, " +
			"            λj:num. " +
			"                vec_jacobian_matrix⟨M.dim, M.dim⟩(snd(c) ∘ inverse_on(fst(d), snd(d)), " +
			"                    snd(d)(x), " +
			"                    j, " +
			"                    i) * " +
			"                u(j)), " +
			"        &0)",
	},
})}

var chartDef = chartDefThm{family.Define(registry.DefEntry{
	Name:  "chartDef",
	Key:   "prop_b5eaab8d5e5e905b",
	Deps:  []registry.EntryLike{BundleDef},
	Const: "cotangent_chart",
	Type: "manifold_ops(A) → " +
		"prod(set(A), A → num → real) → " +
		"prod(set(prod(A, prod(set(A), A → num → real) → num → real)), " +
		"    prod(A, prod(set(A), A → num → real) → num → real) → num → real)",
	Equations: []string{
		"∀M:manifold_ops(A). ∀c:prod(set(A), A → num → real). " +
			"    cotangent_chart(M, c) = " +
			"    ({p:prod(A, prod(set(A), A → num → real) → num → real) | " +
			"            p ∈ cotangent_bundle(M) ∧ fst(p) ∈ fst(c)}, " +
			"        λp:prod(A, prod(set(A), A → num → real) → num → real). λi:num. " +
			"            COND(i < M.dim, snd(c)(fst(p), i), COND(i < 2 * M.dim, snd(p)(c, i - M.dim), &0)))",
	},
})}

var CotangentManifoldDef = cotangentManifoldDefThm{family.Define(registry.DefEntry{
	Name:  "CotangentManifoldDef",
	Key:   "prop_f9a71092a2e8f473",
	Deps:  []registry.EntryLike{BundleDef, chartDef},
	Const: "cotangent_manifold",
	Type:  "manifold_ops(A) → manifold_ops(prod(A, prod(set(A), A → num → real) → num → real))",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"    cotangent_manifold(M) = " +
			"    mk_manifold(2 * M.dim, " +
			"        {W:set(prod(A, prod(set(A), A → num → real) → num → real)) | " +
			"            W ⊆ cotangent_bundle(M) ∧ " +
			"            (∀c:prod(set(A), A → num → real). " +
			"                compatible_chart(M, c) ⇒ " +
			"                image(snd(cotangent_chart(M, c)), W ∩ fst(cotangent_chart(M, c))) ∈ " +
			"                euclidean_topology(2 * M.dim))}, " +
			"        image(cotangent_chart(M), {c:prod(set(A), A → num → real) | compatible_chart(M, c)}))",
	},
})}

var MetricFlatDef = metricFlatDefThm{family.Define(registry.DefEntry{
	Name:  "MetricFlatDef",
	Key:   "prop_98c24be84c8d0876",
	Const: "cotangent_metric_flat",
	Type: "manifold_ops(A) → " +
		"(prod(set(A), A → num → real) → (num → real) → num → num → real) → " +
		"prod(A, prod(set(A), A → num → real) → num → real) → " +
		"prod(A, prod(set(A), A → num → real) → num → real)",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀p:prod(A, prod(set(A), A → num → real) → num → real). " +
			"    cotangent_metric_flat(M, g, p) = " +
			"    (fst(p), " +
			"        λc:prod(set(A), A → num → real). λi:num. " +
			"            COND(p ∈ tangent_bundle(M) ∧ compatible_chart(M, c) ∧ fst(p) ∈ fst(c) ∧ i < M.dim, " +
			"                real_sum({j:num | j < M.dim}, " +
			"                    λj:num. g(c, snd(c)(fst(p)), i, j) * snd(p)(c, j)), " +
			"                &0))",
	},
})}

var ScaleDef = scaleDefThm{family.Define(registry.DefEntry{
	Name:  "ScaleDef",
	Key:   "prop_adc53b6f542c665a",
	Const: "cotangent_scale",
	Type: "real → " +
		"prod(A, prod(set(A), A → num → real) → num → real) → " +
		"prod(A, prod(set(A), A → num → real) → num → real)",
	Equations: []string{
		"∀t:real. ∀p:prod(A, prod(set(A), A → num → real) → num → real). " +
			"    cotangent_scale(t, p) = (fst(p), λc:prod(set(A), A → num → real). λi:num. t * snd(p)(c, i))",
	},
})}
