package tensor_envelope

import (
	"github.com/euc-ai/xugo/library/registry"
)

var TensorMinorantDef = tensorMinorantDefThm{family.Define(registry.DefEntry{
	Name:  "TensorMinorantDef",
	Key:   "prop_b9333b507c0ec795",
	Deps:  []registry.EntryLike{},
	Const: "tensor_minorant",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"real → " +
		"(site_tensor(complex, num → real) → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀t:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:(site_tensor(complex, num → real) → real). " +
			"    tensor_minorant(K, P, t, H, p) ⇔ " +
			"    p(site_unit⟨A:complex, B:num → real⟩(complex_ring)) = &0 ∧ " +
			"    (∀S:set(num → real). ∀T:site_tensor(complex, num → real). " +
			"        S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∧ " +
			"        S ≠ ∅ ∧ " +
			"        site_tensor_on(field_ring(K), S, T) ∧ " +
			"        site_nonzero(field_ring(K), T) ⇒ " +
			"        (∀z:complex. " +
			"            z ∈ K.carrier ∧ z ≠ complex_of_real(real_of_num(0)) ⇒ " +
			"            p(modular_scale(z, T)) = p(T) + t * nf_log_abs(K, P, z)) ∧ " +
			"        p(T) ≤ tensor_local_cost(K, P, t, H, S, T)) ∧ " +
			"    (∀S:set(num → real). " +
			"    ∀T:site_tensor(complex, num → real). " +
			"    ∀U:site_tensor(complex, num → real). " +
			"        S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∧ " +
			"        S ≠ ∅ ∧ " +
			"        site_tensor_on(field_ring(K), S, T) ∧ " +
			"        site_nonzero(field_ring(K), T) ∧ " +
			"        site_tensor_on(field_ring(K), S, U) ∧ " +
			"        site_nonzero(field_ring(K), U) ⇒ " +
			"        p(site_product(complex_ring, T, U)) = p(T) + p(U) ∧ " +
			"        (integral_restriction(K, P, S, T, U) ⇒ p(T) ≤ p(U)) ∧ " +
			"        (T.labels = U.labels ∧ site_nonzero(complex_ring, site_sum(complex_ring, T, U)) ⇒ " +
			"            p(site_sum(complex_ring, T, U)) ≤ local_tensor_soft(plane_width(S), p(T), p(U))))",
	},
})}

var TensorHullCostsDef = tensorHullCostsDefThm{family.Define(registry.DefEntry{
	Name:  "TensorHullCostsDef",
	Key:   "prop_d3c0155a2a35363",
	Deps:  []registry.EntryLike{},
	Const: "tensor_hull_costs",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"real → " +
		"(site_tensor(complex, num → real) → real) → " +
		"set(num → real) → " +
		"real → " +
		"site_tensor(complex, num → real) → " +
		"set(real)",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀t:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀S:set(num → real). " +
			"∀w:real. " +
			"∀T:site_tensor(complex, num → real). " +
			"    tensor_hull_costs(K, P, t, H, S, w, T) = " +
			"    {real_sum({i:num | i < n}, λi:num. exp(tensor_local_cost(K, P, t, H, S, X(i)) / w)):real | " +
			"        n:num, " +
			"        X:(num → site_tensor(complex, num → real)) | " +
			"        (∀i:num. " +
			"            i < n ⇒ " +
			"            site_tensor_on(field_ring(K), S, X(i)) ∧ " +
			"            site_nonzero(complex_ring, X(i)) ∧ " +
			"            X(i).labels = T.labels) ∧ " +
			"        (∀x:((num → real) → num → num). " +
			"            T.coeff(x) = " +
			"            module_sum(complex_add, " +
			"                complex_of_real(&0), " +
			"                {i:num | i < n}, " +
			"                λi:num. X(i).coeff(x)))}",
	},
})}

var TensorHullDef = tensorHullDefThm{family.Define(registry.DefEntry{
	Name: "TensorHullDef",
	Key:  "prop_e8d664e3b9557ad9",
	Deps: []registry.EntryLike{
		TensorHullCostsDef,
	},
	Const: "tensor_hull",
	Type: "field_ops(complex) → " +
		"set(complex) → " +
		"real → " +
		"(site_tensor(complex, num → real) → real) → " +
		"set(num → real) → " +
		"real → " +
		"site_tensor(complex, num → real) → " +
		"real",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀P:set(complex). " +
			"∀t:real. " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀S:set(num → real). " +
			"∀w:real. " +
			"∀T:site_tensor(complex, num → real). " +
			"    tensor_hull(K, P, t, H, S, w, T) = inf(tensor_hull_costs(K, P, t, H, S, w, T))",
	},
})}

var TensorTightDef = tensorTightDefThm{family.Define(registry.DefEntry{
	Name:  "TensorTightDef",
	Key:   "prop_b6751ededc4448b0",
	Deps:  []registry.EntryLike{},
	Const: "tensor_tight",
	Type: "(site_tensor(complex, num → real) → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"num → " +
		"bool",
	Equations: []string{
		"∀H:(site_tensor(complex, num → real) → real). " +
			"∀p:(site_tensor(complex, num → real) → real). " +
			"∀d:num. " +
			"    tensor_tight(H, p, d) ⇔ " +
			"    ∀S:set(num → real). ∀n:num. " +
			"        finite(S) ∧ " +
			"        S ≠ ∅ ∧ " +
			"        S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∧ " +
			"        0 < n ∧ " +
			"        (d = 0 ∨ card(S) ≤ d) ⇒ " +
			"        p(site_diagonal(complex_ring, S, number_labels(n))) = " +
			"        H(site_diagonal(complex_ring, S, number_labels(n)))",
	},
})}

var CapZeroMaskDef = capZeroMaskDefThm{family.Define(registry.DefEntry{
	Name:  "CapZeroMaskDef",
	Key:   "prop_17663e8061a230a9",
	Deps:  []registry.EntryLike{},
	Const: "cap_zero_mask",
	Type:  "num → num → (num → num) → (num → num) → (num → num) → (num → num) → bool",
	Equations: []string{
		"∀k:num. ∀m:num. ∀h:(num → num). ∀u:(num → num). ∀v:(num → num). ∀g:(num → num). " +
			"    cap_zero_mask(k, m, h, u, v, g) ⇔ " +
			"    (∀i:num. i < k ⇒ rem(g(i) + v(i), 4 * m) = rem(h(i) + u(i), 4 * m)) ∧ " +
			"    rem(nat_sum({i:num | i < k}, λi:num. g(i) * g(i)) + " +
			"        2 * nat_sum({i:num | i < k}, λi:num. h(i) * v(i)), " +
			"        k * m ^ 2 + 1) = " +
			"    rem(nat_sum({i:num | i < k}, λi:num. h(i) * h(i)) + " +
			"        2 * nat_sum({i:num | i < k}, λi:num. h(i) * u(i)), " +
			"        k * m ^ 2 + 1)",
	},
})}
