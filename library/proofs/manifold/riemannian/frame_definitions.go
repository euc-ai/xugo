// Euclidean local metrics and orthonormal frames, chart-level positive frames, and dual coframes.

package riemannian

import (
	"github.com/euc-ai/xugo/library/registry"
)

var LocalMetricDef = localMetricDefThm{family.Define(registry.DefEntry{
	Name:       "LocalMetricDef",
	Key:        "prop_d2d83e8d4f46ec74",
	Const:      "riemannian_local_metric",
	Type:       "num → set(num → real) → ((num → real) → num → num → real) → bool",
	Dimensions: []string{"n"},
	Reading: "A smooth symmetric positive definite matrix field on an " +
		"open Euclidean set U. Values outside U are unconstrained so a local " +
		"metric restricts directly to any open subset without re-normalization.",
	Equations: []string{
		"∀n:num. ∀U:set(num → real). ∀G:((num → real) → num → num → real). " +
			"    riemannian_local_metric⟨n⟩(U, G) ⇔ " +
			"    U ∈ euclidean_topology(n) ∧ " +
			"    (∀y:(num → real). matrix⟨n, n⟩(G(y))) ∧ " +
			"    (∀i j:num. i < n ∧ j < n ⇒ vec_smooth_on⟨n⟩(U, λy:(num → real). G(y, i, j))) ∧ " +
			"    (∀y:(num → real). " +
			"        y ∈ U ⇒ " +
			"        transpose(G(y)) = G(y) ∧ " +
			"        (∀v:(num → real). vec⟨n⟩(v) ∧ v ≠ (λi:num. &0) ⇒ &0 < ⟪v, matrix_act⟨n⟩(G(y), v)⟫_n))",
	},
})}

var LocalFrameDef = localFrameDefThm{family.Define(registry.DefEntry{
	Name:  "LocalFrameDef",
	Key:   "prop_15d68881d721bd08",
	Const: "riemannian_local_frame",
	Type: "num → " +
		"set(num → real) → " +
		"((num → real) → num → num → real) → " +
		"((num → real) → num → num → real) → " +
		"bool",
	Dimensions: []string{"n"},
	Deps:       []registry.EntryLike{LocalMetricDef},
	Reading: "A smooth G-orthonormal matrix field on an open Euclidean set U, with no " +
		"determinant-sign or exterior-zero restriction. It restricts directly to any open " +
		"subset of U and applies to both positively and negatively oriented local frames.",
	Equations: []string{
		"∀n:num. ∀U:set(num → real). ∀G E:((num → real) → num → num → real). " +
			"    riemannian_local_frame⟨n⟩(U, G, E) ⇔ " +
			"    riemannian_local_metric⟨n⟩(U, G) ∧ " +
			"    (∀y:(num → real). matrix⟨n, n⟩(E(y))) ∧ " +
			"    (∀i j:num. i < n ∧ j < n ⇒ vec_smooth_on⟨n⟩(U, λy:(num → real). E(y, i, j))) ∧ " +
			"    (∀y:(num → real). " +
			"        y ∈ U ⇒ " +
			"        matrix_product(real_ring, " +
			"            n, " +
			"            transpose(E(y)), " +
			"            matrix_product(real_ring, n, G(y), E(y))) = " +
			"        matrix_identity(real_ring, n))",
	},
})}

var PositiveFrameDef = positiveFrameDefThm{family.Define(registry.DefEntry{
	Name:  "PositiveFrameDef",
	Key:   "prop_a87f62c83b72c858",
	Const: "riemannian_positive_frame",
	Type: "manifold_ops(A) → " +
		"(prod(set(A), A → num → real) → (num → real) → num → num → real) → " +
		"prod(set(A), A → num → real) → " +
		"((num → real) → num → num → real) → " +
		"bool",
	Deps: []registry.EntryLike{MetricDef},
	Reading: "The columns are orthonormal for g in chart c, and positive relative to " +
		"the ordered coordinate basis of c. Thus they agree with a manifold orientation when " +
		"c is a positive chart; no orientation of the manifold is implicit in this predicate. " +
		"Values outside the coordinate image are zero, with no boundary smoothness requirement.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀c:prod(set(A), A → num → real). " +
			"∀E:((num → real) → num → num → real). " +
			"    riemannian_positive_frame(M, g, c, E) ⇔ " +
			"    riemannian_metric_on(M, g) ∧ " +
			"    compatible_chart(M, c) ∧ " +
			"    (∀y:(num → real). " +
			"        matrix⟨M.dim, M.dim⟩(E(y)) ∧ (y ∉ «chart image»(c) ⇒ E(y) = «zero real matrix»)) ∧ " +
			"    (∀i j:num. " +
			"        i < M.dim ∧ j < M.dim ⇒ " +
			"        vec_smooth_on⟨M.dim⟩(«chart image»(c), λy:(num → real). E(y, i, j))) ∧ " +
			"    (∀y:(num → real). " +
			"        y ∈ «chart image»(c) ⇒ " +
			"        matrix_product(real_ring, " +
			"            M.dim, " +
			"            transpose(E(y)), " +
			"            matrix_product(real_ring, M.dim, g(c, y), E(y))) = " +
			"        matrix_identity(real_ring, M.dim) ∧ " +
			"        &0 < determinant(real_ring, M.dim, E(y)))",
	},
})}

var coframeDef = coframeDefThm{family.Define(registry.DefEntry{
	Name:  "coframeDef",
	Key:   "prop_2d836faa4e91f1f0",
	Const: "riemannian_coframe",
	Type: "num → " +
		"set(num → real) → " +
		"((num → real) → num → num → real) → " +
		"((num → real) → num → num → real) → " +
		"(num → num → (num → real) → (num → num → real) → real)",
	Dimensions: []string{"n"},
	Reading: "The coframe on an open Euclidean set U is an n by 1 matrix of " +
		"one-forms. Its coefficient matrix is E-transpose times G; for an " +
		"orthonormal frame this is the inverse of E. The definition does not choose " +
		"a matrix inverse and reads only the first vector column of the form argument.",
	Equations: []string{
		"∀n:num. " +
			"∀U:set(num → real). " +
			"∀G E:((num → real) → num → num → real). " +
			"∀a b:num. " +
			"∀y:(num → real). " +
			"∀P:(num → num → real). " +
			"    riemannian_coframe⟨n⟩(U, G, E, a, b, y, P) = " +
			"    COND(a < n ∧ b = 0 ∧ y ∈ U, Σ_{i<n} «dual matrix»(n, G, E, y, a, i) * P(i, 0), &0)",
	},
})}
