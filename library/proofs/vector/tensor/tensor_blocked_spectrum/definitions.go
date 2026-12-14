package tensor_blocked_spectrum

import (
	"github.com/euc-ai/xugo/library/registry"
)

var ModularSeedDef = modularSeedDefThm{family.Define(registry.DefEntry{
	Name:  "ModularSeedDef",
	Key:   "prop_540432d0634bfe90",
	Deps:  []registry.EntryLike{},
	Const: "modular_seed",
	Type:  "num → num → (num → num) → bool",
	Equations: []string{
		"∀n:num. ∀b:num. ∀s:(num → num). " +
			"    modular_seed(n, b, s) ⇔ ∀i:num. i < n ⇒ s(i) < n ∧ card({j:num | j < n ∧ s(j) = s(i)}) ≤ b",
	},
})}

var ModularPieceDef = modularPieceDefThm{family.Define(registry.DefEntry{
	Name:  "ModularPieceDef",
	Key:   "prop_7f00549b6ccd390a",
	Deps:  []registry.EntryLike{},
	Const: "modular_piece",
	Type:  "(num → num) → num → num → (num → num) → (num → num)",
	Equations: []string{
		"∀p:(num → num). ∀n:num. ∀i:num. ∀x:(num → num). " +
			"    modular_piece(p, n, i, x) = " +
			"    λk:num. " +
			"        COND(num_pair_fst(k) < n ∧ p(num_pair_fst(k)) = i, " +
			"            modular_digit(x, num_pair_fst(k), num_pair_snd(k)), " +
			"            0)",
	},
})}

var ModularBlockWordDef = modularBlockWordDefThm{family.Define(registry.DefEntry{
	Name:  "ModularBlockWordDef",
	Key:   "prop_81bec51949c91efd",
	Deps:  []registry.EntryLike{},
	Const: "modular_block_word",
	Type:  "(num → num) → num → num → (num → num) → (num → num)",
	Equations: []string{
		"∀p:(num → num). ∀n:num. ∀i:num. ∀x:(num → num). " +
			"    modular_block_word(p, n, i, x) = " +
			"    λk:num. " +
			"        nat_sum( " +
			"            {j:num | j < n ∧ p(j) = i ∧ card({a:num | a < j ∧ p(a) = i}) = num_pair_fst(k)}, " +
			"            λj:num. modular_digit(x, j, num_pair_snd(k)))",
	},
})}

var ModularBlockMapDef = modularBlockMapDefThm{family.Define(registry.DefEntry{
	Name: "ModularBlockMapDef",
	Key:  "prop_47a71edcdc6a4809",
	Deps: []registry.EntryLike{
		ModularBlockWordDef,
		ModularSeedDef,
	},
	Const: "modular_block_map",
	Type: "set(B) → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"set((B → (num → num) → (num → num) → complex)) → " +
		"(B → (num → num) → (num → num) → complex) → " +
		"bool",
	Equations: []string{
		"∀S:set(B). " +
			"∀n:num. " +
			"∀b:num. " +
			"∀s:(num → num). " +
			"∀D:set((B → (num → num) → (num → num) → complex)). " +
			"∀L:(B → (num → num) → (num → num) → complex). " +
			"    modular_block_map(S, n, b, s, D, L) ⇔ " +
			"    ∃p:(num → num). ∃f:(num → (B → (num → num) → (num → num) → complex)). " +
			"        modular_seed(n, b, p) ∧ " +
			"        (∀i j:num. i < n ∧ j < n ∧ s(i) = s(j) ⇒ p(i) = p(j)) ∧ " +
			"        (∀i:num. i ∈ image(p, {j:num | j < n}) ⇒ f(i) ∈ D) ∧ " +
			"        (∀u:B. ∀x y:(num → num). " +
			"            u ∈ S ⇒ " +
			"            L(u, x, y) = " +
			"            module_sum(complex_mul, " +
			"                complex_of_real(&1), " +
			"                image(p, {j:num | j < n}), " +
			"                λi:num. f(i, u, modular_block_word(p, n, i, x), modular_block_word(p, n, i, y))))",
	},
})}

var BlockedPreorderDef = blockedPreorderDefThm{family.Define(registry.DefEntry{
	Name: "BlockedPreorderDef",
	Key:  "prop_e57659dd4d932c02",
	Deps: []registry.EntryLike{
		ModularBlockMapDef,
		ModularSeedDef,
	},
	Const: "blocked_preorder",
	Type:  "field_ops(complex) → set(B) → site_tensor(complex, B) → site_tensor(complex, B) → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀S:set(B). ∀X:site_tensor(complex, B). ∀Y:site_tensor(complex, B). " +
			"    blocked_preorder(K, S, X, Y) ⇔ " +
			"    ∀c b:num. ∀e:real. " +
			"        0 < c ∧ 0 < b ∧ &0 < e ⇒ " +
			"        ∃h N d:num. ∃D:set((B → (num → num) → (num → num) → complex)). " +
			"            finite(D) ∧ " +
			"            (∀f:(B → (num → num) → (num → num) → complex). " +
			"                f ∈ D ⇒ " +
			"                ∀u:B. ∀x y:(num → num). u ∈ S ⇒ f(u, x, y) ∈ ring_of_integers(field_ring(K))) ∧ " +
			"            (∀n:num. " +
			"                N ≤ n ⇒ " +
			"                ∀s:(num → num). " +
			"                    modular_seed(n, b, s) ⇒ " +
			"                    modular_approx(K, S, X, Y, n, c, h, e, modular_block_map(S, n, d, s, D)))",
	},
})}

var BlockedPointDef = blockedPointDefThm{family.Define(registry.DefEntry{
	Name: "BlockedPointDef",
	Key:  "prop_5446736f97fb0bd2",
	Deps: []registry.EntryLike{
		BlockedPreorderDef,
	},
	Const: "blocked_point",
	Type:  "field_ops(complex) → set(B) → (site_tensor(complex, B) → real) → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀S:set(B). ∀p:(site_tensor(complex, B) → real). " +
			"    blocked_point(K, S, p) ⇔ " +
			"    asymptotic_spectrum(field_ring(K), S, p) ∧ " +
			"    (∀X Y:site_tensor(complex, B). " +
			"        2 ≤ card(S) ∧ " +
			"        site_tensor_on(field_ring(K), S, X) ∧ " +
			"        site_tensor_on(field_ring(K), S, Y) ∧ " +
			"        blocked_preorder(K, S, X, Y) ⇒ " +
			"        p(X) ≤ p(Y))",
	},
})}

var BlockedPlaneDef = blockedPlaneDefThm{family.Define(registry.DefEntry{
	Name: "BlockedPlaneDef",
	Key:  "prop_f32d4a700ae9b6c9",
	Deps: []registry.EntryLike{
		BlockedPreorderDef,
	},
	Const: "blocked_plane",
	Type:  "field_ops(complex) → (site_tensor(complex, num → real) → real) → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀H:(site_tensor(complex, num → real) → real). " +
			"    blocked_plane(K, H) ⇔ " +
			"    geom_price(field_ring(K), H) ∧ " +
			"    (∀S:set(num → real). ∀X Y:site_tensor(complex, num → real). " +
			"        S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∧ " +
			"        2 ≤ card(S) ∧ " +
			"        site_tensor_on(field_ring(K), S, X) ∧ " +
			"        site_tensor_on(field_ring(K), S, Y) ∧ " +
			"        site_nonzero(complex_ring, X) ∧ " +
			"        site_nonzero(complex_ring, Y) ∧ " +
			"        blocked_preorder(K, S, X, Y) ⇒ " +
			"        H(X) ≤ H(Y))",
	},
})}

var BlockedMinimalDef = blockedMinimalDefThm{family.Define(registry.DefEntry{
	Name: "BlockedMinimalDef",
	Key:  "prop_c4fc7ff768d07442",
	Deps: []registry.EntryLike{
		BlockedPlaneDef,
	},
	Const: "blocked_minimal",
	Type:  "field_ops(complex) → (site_tensor(complex, num → real) → real) → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀H:(site_tensor(complex, num → real) → real). " +
			"    blocked_minimal(K, H) ⇔ " +
			"    blocked_plane(K, H) ∧ " +
			"    (∀P:(site_tensor(complex, num → real) → real). " +
			"        blocked_plane(K, P) ∧ " +
			"        (∀S:set(num → real). ∀T:site_tensor(complex, num → real). " +
			"            S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∧ " +
			"            site_tensor_on(field_ring(K), S, T) ∧ " +
			"            site_nonzero(field_ring(K), T) ⇒ " +
			"            P(T) ≤ H(T)) ⇒ " +
			"        (∀S:set(num → real). ∀T:site_tensor(complex, num → real). " +
			"            S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∧ " +
			"            site_tensor_on(field_ring(K), S, T) ∧ " +
			"            site_nonzero(field_ring(K), T) ⇒ " +
			"            P(T) = H(T)))",
	},
})}

var AlgebraicTensorRingDef = algebraicTensorRingDefThm{family.Define(registry.DefEntry{
	Name:  "AlgebraicTensorRingDef",
	Key:   "prop_c2de588e80c085c3",
	Deps:  []registry.EntryLike{},
	Const: "algebraic_tensor_ring",
	Type:  "ring_ops(complex)",
	Equations: []string{
		"algebraic_tensor_ring = " +
			"restrict_ring(complex_ring, " +
			"    {x:complex | algebraic_over(complex_field_ops, rational_image(complex_field_ops), x)})",
	},
})}

var AlgebraicTensorQuoteDef = algebraicTensorQuoteDefThm{family.Define(registry.DefEntry{
	Name: "AlgebraicTensorQuoteDef",
	Key:  "prop_81ca8afe93645f9f",
	Deps: []registry.EntryLike{
		AlgebraicTensorRingDef,
	},
	Const: "algebraic_tensor_quote",
	Type:  "set(num → real) → site_tensor(complex, num → real) → real → bool",
	Equations: []string{
		"∀S:set(num → real). ∀T:site_tensor(complex, num → real). ∀b:real. " +
			"    algebraic_tensor_quote(S, T, b) ⇔ " +
			"    ∀R:(set(num → real) → site_tensor(complex, num → real) → real → bool). " +
			"        (∀I:set(num → real). ∀n:num. " +
			"            I ⊆ S ∧ I ≠ ∅ ∧ 0 < n ⇒ " +
			"            R(I, " +
			"                site_diagonal(algebraic_tensor_ring, I, number_labels(n)), " +
			"                plane_width(I) * log(&n) / log(real_of_num(2)))) ∧ " +
			"        (∀I J:set(num → real). ∀X Y:site_tensor(complex, num → real). ∀a:real. " +
			"            I ⊆ J ∧ " +
			"            J ⊆ S ∧ " +
			"            I ≠ ∅ ∧ " +
			"            R(I, X, a) ∧ " +
			"            site_restriction(algebraic_tensor_ring, J, Y, X) ∧ " +
			"            site_nonzero(complex_ring, Y) ⇒ " +
			"            R(J, Y, a)) ∧ " +
			"        (∀I J:set(num → real). ∀X Y:site_tensor(complex, num → real). ∀a b:real. " +
			"            I ⊆ S ∧ J ⊆ S ∧ R(I, X, a) ∧ R(J, Y, b) ⇒ " +
			"            R(I ∪ J, site_product(complex_ring, X, Y), a + b) ∧ " +
			"            (I = J ∧ " +
			"                X.labels = Y.labels ∧ " +
			"                site_nonzero(complex_ring, site_sum(complex_ring, X, Y)) ⇒ " +
			"                R(I, " +
			"                    site_sum(complex_ring, X, Y), " +
			"                    local_tensor_soft(plane_width(I), " +
			"                        a * log(real_of_num(2)), " +
			"                        b * log(real_of_num(2))) / " +
			"                    log(real_of_num(2))))) ∧ " +
			"        (∀I:set(num → real). ∀X:site_tensor(complex, num → real). ∀n:num. ∀a:real. " +
			"            I ⊆ S ∧ " +
			"            site_tensor_on(algebraic_tensor_ring, I, X) ∧ " +
			"            site_nonzero(complex_ring, X) ∧ " +
			"            0 < n ∧ " +
			"            R(I, modular_power(X, n), a) ⇒ " +
			"            R(I, X, a / &n)) ⇒ " +
			"        R(S, T, b)",
	},
})}
