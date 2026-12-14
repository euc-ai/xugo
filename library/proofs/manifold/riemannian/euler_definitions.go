// The local Euler Pfaffian extends uniquely from positive charts to a normalized manifold form.

package riemannian

import (
	_ "github.com/euc-ai/xugo/library/proofs/manifold/differential_form"
	_ "github.com/euc-ai/xugo/library/proofs/manifold/form_integral"
	_ "github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/registry"
)

var localEulerDef = localEulerDefThm{family.Define(registry.DefEntry{
	Name:  "localEulerDef",
	Key:   "prop_4085cd8d6912455d",
	Const: "riemannian_local_euler_form",
	Type: "num → " +
		"set(num → real) → " +
		"((num → real) → num → num → real) → " +
		"((num → real) → num → num → real) → " +
		"((num → real) → (num → num → real) → real)",
	Dimensions: []string{"n"},
	Deps:       []registry.EntryLike{ConnectionDef},
	Reading: "The matrix order and form degree are n on an open Euclidean set U. Each " +
		"curvature entry is multiplied by 1/(2π) before taking the Pfaffian. Thus order 2m " +
		"contributes (2π)^(-m), odd orders give zero, and order zero gives the normalized unit.",
	Equations: []string{
		"∀n:num. ∀U:set(num → real). ∀G E:((num → real) → num → num → real). " +
			"    riemannian_local_euler_form⟨n⟩(U, G, E) = " +
			"    vec_form_pfaffian⟨n⟩(U, " +
			"        n, " +
			"        (λi:num. λj:num. λy:(num → real). λP:(num → num → real). " +
			"            (&1 / (&2 * π)) * " +
			"            vec_form_curvature⟨n⟩(U, n, riemannian_connection⟨n⟩(U, G, E))(i, j, y, P)))",
	},
})}

var eulerRepresentativeDef = eulerRepresentativeDefThm{family.Define(registry.DefEntry{
	Name:  "eulerRepresentativeDef",
	Key:   "prop_a5c625938edaf3f5",
	Const: "riemannian_euler_representative",
	Type: "manifold_ops(A) → " +
		"(prod(set(A), A → num → real) → (num → real) → num → num → real) → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"bool",
	Deps: []registry.EntryLike{MetricDef, PositiveFrameDef, localEulerDef},
	Reading: "A representative is a normalized M.dim-form on all compatible " +
		"charts whose value on every positive chart equals the local curvature Pfaffian " +
		"for every positive frame. Incompatible charts are zero by the form predicate; " +
		"negatively oriented compatible charts are determined by overlap pullback, not " +
		"forced to zero. The predicate includes the orientation and metric assumptions.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"∀ω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    riemannian_euler_representative(M, g, ω) ⇔ " +
			"    oriented_manifold_on(M) ∧ " +
			"    riemannian_metric_on(M, g) ∧ " +
			"    manifold_form_on(M, M.dim, ω) ∧ " +
			"    (∀c:prod(set(A), A → num → real). ∀E:((num → real) → num → num → real). " +
			"        positive_manifold_chart(M, c) ∧ riemannian_positive_frame(M, g, c, E) ⇒ " +
			"        ω(c) = riemannian_local_euler_form⟨M.dim⟩(«chart image»(c), g(c), E))",
	},
})}

var EulerFormDef = eulerFormDefThm{family.Define(registry.DefEntry{
	Name:  "EulerFormDef",
	Key:   "prop_71a1463e745bb3bc",
	Const: "riemannian_euler_form",
	Type: "manifold_ops(A) → " +
		"(prod(set(A), A → num → real) → (num → real) → num → num → real) → " +
		"(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real)",
	Deps: []registry.EntryLike{MetricDef, eulerRepresentativeDef},
	Reading: "For an oriented Riemannian manifold this selects the unique Euler representative. " +
		"Invalid orientation or metric inputs give the zero family. The definition requires no " +
		"compactness, and uniqueness makes it independent of every local frame or extension choice.",
	Equations: []string{
		"∀M:manifold_ops(A). ∀g:(prod(set(A), A → num → real) → (num → real) → num → num → real). " +
			"    riemannian_euler_form(M, g) = " +
			"    COND(oriented_manifold_on(M) ∧ riemannian_metric_on(M, g), " +
			"        (εω:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"            riemannian_euler_representative(M, g, ω)), " +
			"        (λc:prod(set(A), A → num → real). «zero»))",
	},
})}
