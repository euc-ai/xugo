package thom_form

import (
	"github.com/euc-ai/xugo/library/registry"
)

var DiagonalFormDef = diagonalFormDefThm{family.Define(registry.DefEntry{
	Name:  "DiagonalFormDef",
	Key:   "prop_872d6230726d1fac",
	Const: "manifold_diagonal_form",
	Type: "manifold_ops(A) → " +
		"(prod(set(prod(A, A)), prod(A, A) → num → real) → (num → real) → (num → num → real) → real) → " +
		"bool",
	Reading: "Support lies inside an open neighbourhood W where the two projection pullbacks " +
		"agree in every degree. Because the support is closed and lies in W, a primitive on W " +
		"multiplied by η extends by zero to M × M; compactness of M is what the fiber-integral " +
		"laws ask of the fiber. The reproducing conclusion is not a defining condition.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀η:(prod(set(prod(A, A)), prod(A, A) → num → real) → (num → real) → (num → num → real) → real). " +
			"    manifold_diagonal_form(M, η) ⇔ " +
			"    oriented_manifold_on(M) ∧ " +
			"    compact_in(M.topology, ⋃M.topology) ∧ " +
			"    η ∈ cocycles(de_rham_complex(product_manifold(M, M)), M.dim) ∧ " +
			"    manifold_fiber_integral(M, M, 0, η) = manifold_form_unit(M) ∧ " +
			"    (∃W:set(prod(A, A)). " +
			"        W ∈ product_manifold(M, M).topology ∧ " +
			"        manifold_form_support(product_manifold(M, M), η) ⊆ W ∧ " +
			"        (∀k:num. " +
			"        ∀s:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"            s ∈ de_rham_cohomology_module(M, k).carrier ⇒ " +
			"            de_rham_pullback(open_submanifold(product_manifold(M, M), W), M, k, fst)(s) = " +
			"            de_rham_pullback(open_submanifold(product_manifold(M, M), W), M, k, snd)(s)))",
	},
})}

var pairingDef = pairingDefThm{family.Define(registry.DefEntry{
	Name:  "pairingDef",
	Key:   "prop_228a84d9f8e92d6e",
	Const: "de_rham_integral_pairing",
	Type: "manifold_ops(A) → " +
		"num → " +
		"num → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"real",
	Reading: "Both arguments are zeroed outside their cohomology carriers. Representatives " +
		"are chosen among cocycles, and Stokes makes the value independent of these choices.",
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀p q:num. " +
			"∀s t:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    de_rham_integral_pairing(M, p, q, s, t) = " +
			"    COND(p + q = M.dim ∧ " +
			"        s ∈ de_rham_cohomology_module(M, p).carrier ∧ " +
			"        t ∈ de_rham_cohomology_module(M, q).carrier, " +
			"        manifold_form_integral(M, " +
			"            manifold_form_wedge(M, " +
			"                p, " +
			"                q, " +
			"                (εα:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"                    α ∈ s ∧ α ∈ cocycles(de_rham_complex(M), p)), " +
			"                (εβ:(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"                    β ∈ t ∧ β ∈ cocycles(de_rham_complex(M), q)))), " +
			"        &0)",
	},
})}

var DualityMapDef = dualityMapDefThm{family.Define(registry.DefEntry{
	Name:  "DualityMapDef",
	Key:   "prop_596df524a561a883",
	Const: "de_rham_duality_map",
	Type: "manifold_ops(A) → " +
		"num → " +
		"num → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real) → " +
		"real",
	Deps: []registry.EntryLike{pairingDef},
	Equations: []string{
		"∀M:manifold_ops(A). " +
			"∀p q:num. " +
			"∀s t:set(prod(set(A), A → num → real) → (num → real) → (num → num → real) → real). " +
			"    de_rham_duality_map(M, p, q, s, t) = de_rham_integral_pairing(M, p, q, s, t)",
	},
})}
