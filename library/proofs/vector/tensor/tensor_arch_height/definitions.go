package tensor_arch_height

import (
	"github.com/euc-ai/xugo/library/registry"
)

var TensorArchLiftsDef = tensorArchLiftsDefThm{family.Define(registry.DefEntry{
	Name:  "TensorArchLiftsDef",
	Key:   "prop_943e3a811d7aeb23",
	Deps:  []registry.EntryLike{},
	Const: "tensor_arch_lifts",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"((complex → complex) → complex → complex) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀L:field_ops(complex). ∀f:((complex → complex) → complex → complex). " +
			"    tensor_arch_lifts(K, L, f) ⇔ " +
			"    ∀u:(complex → complex). " +
			"        u ∈ nf_arch(K) ⇒ f(u) ∈ nf_embeddings(L) ∧ (∀x:complex. x ∈ K.carrier ⇒ f(u, x) = u(x))",
	},
})}

var ArchOnlyDef = archOnlyDefThm{family.Define(registry.DefEntry{
	Name:  "ArchOnlyDef",
	Key:   "prop_d59eb6cf356c1f28",
	Deps:  []registry.EntryLike{},
	Const: "arch_only",
	Type:  "field_ops(complex) → (site_tensor(complex, num → real) → real) → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀H:(site_tensor(complex, num → real) → real). " +
			"    arch_only(K, H) ⇔ " +
			"    geom_price(field_ring(K), H) ∧ " +
			"    (∀S:set(num → real). ∀T:site_tensor(complex, num → real). " +
			"        S ⊆ vec_plane ∧ " +
			"        S ≠ ∅ ∧ " +
			"        site_tensor_on(field_ring(K), S, T) ∧ " +
			"        site_nonzero(field_ring(K), T) ∧ " +
			"        site_tensor_on(nf_integers(K), S, T) ⇒ " +
			"        ¬tensor_arch_counterexample(K, S, T, H))",
	},
})}

var ArchWordDef = archWordDefThm{family.Define(registry.DefEntry{
	Name:  "ArchWordDef",
	Key:   "prop_4d27051eff12eabf",
	Deps:  []registry.EntryLike{},
	Const: "arch_word",
	Type:  "num → (num → site_tensor(complex, num → real)) → site_tensor(complex, num → real)",
	Equations: []string{
		"∀n:num. ∀f:(num → site_tensor(complex, num → real)). " +
			"    arch_word(n, f) = " +
			"    εP:site_tensor(complex, num → real). ∃g:(num → site_tensor(complex, num → real)). " +
			"        g(n) = site_unit(complex_ring) ∧ " +
			"        g(0) = P ∧ " +
			"        (∀i:num. i < n ⇒ g(i) = site_product(complex_ring, f(i), g(i + 1)))",
	},
})}

var ArchTileWordDef = archTileWordDefThm{family.Define(registry.DefEntry{
	Name:  "ArchTileWordDef",
	Key:   "prop_caaca2d8b3a0ba72",
	Deps:  []registry.EntryLike{},
	Const: "arch_tile_word",
	Type: "set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"site_tensor(complex, num → real) → " +
		"num → " +
		"num → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"(num → ((num → real) → num → real)) → " +
		"(num → bool) → " +
		"num → " +
		"site_tensor(complex, num → real)",
	Equations: []string{
		"∀S:set(num → real). " +
			"∀X:site_tensor(complex, num → real). " +
			"∀Z:site_tensor(complex, num → real). " +
			"∀N:num. " +
			"∀J:num. " +
			"∀U:set(num → real). " +
			"∀F:site_tensor(complex, num → real). " +
			"∀f:(num → ((num → real) → num → real)). " +
			"∀B:set(num). " +
			"∀t:num. " +
			"    arch_tile_word(S, X, Z, N, J, U, F, f, B, t) = " +
			"    εP:site_tensor(complex, num → real). ∃g:(num → site_tensor(complex, num → real)). " +
			"        g(0) = F ∧ " +
			"        g(N * J) = P ∧ " +
			"        (∀i:num. " +
			"            i < N * J ⇒ " +
			"            g(i + 1) = " +
			"            site_product(complex_ring, " +
			"                g(i), " +
			"                cube_relabel(S, f(i), COND(t * (N * J) + i ∈ B, Z, X))))",
	},
})}

var ArchEntryDef = archEntryDefThm{family.Define(registry.DefEntry{
	Name:  "ArchEntryDef",
	Key:   "prop_fbc200af1c7479c2",
	Deps:  []registry.EntryLike{},
	Const: "arch_entry",
	Type: "set(num → real) → " +
		"num → " +
		"(num → num) → " +
		"(num → ((num → real) → (num → num) → (num → num) → complex)) → " +
		"((num → real) → num → num) → " +
		"((num → real) → num → num) → " +
		"num → " +
		"complex",
	Equations: []string{
		"∀S:set(num → real). " +
			"∀n:num. " +
			"∀p:(num → num). " +
			"∀f:(num → ((num → real) → (num → num) → (num → num) → complex)). " +
			"∀x:((num → real) → num → num). " +
			"∀y:((num → real) → num → num). " +
			"∀j:num. " +
			"    arch_entry(S, n, p, f, x, y, j) = " +
			"    module_sum(complex_mul, " +
			"        complex_of_real(&1), " +
			"        S, " +
			"        λu:(num → real). " +
			"            f(j, u, modular_block_word(p, n, j, x(u)), modular_block_word(p, n, j, y(u))))",
	},
})}

var ArchTableOverDef = archTableOverDefThm{family.Define(registry.DefEntry{
	Name:  "ArchTableOverDef",
	Key:   "prop_4323a59538ca9d9c",
	Deps:  []registry.EntryLike{},
	Const: "arch_table_over",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"set(((num → real) → (num → num) → (num → num) → complex)) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀A:set(((num → real) → (num → num) → (num → num) → complex)). " +
			"    arch_table_over(K, S, A) ⇔ " +
			"    finite(A) ∧ " +
			"    (∀f:((num → real) → (num → num) → (num → num) → complex). " +
			"        f ∈ A ⇒ ∀u:(num → real). ∀x y:(num → num). u ∈ S ⇒ f(u, x, y) ∈ K.carrier)",
	},
})}

var ArchFactorDef = archFactorDefThm{family.Define(registry.DefEntry{
	Name:  "ArchFactorDef",
	Key:   "prop_271226a8d56d06af",
	Deps:  []registry.EntryLike{},
	Const: "arch_factor",
	Type: "set(num → real) → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"set(((num → real) → (num → num) → (num → num) → complex)) → " +
		"((num → real) → (num → num) → (num → num) → complex) → " +
		"bool",
	Equations: []string{
		"∀S:set(num → real). " +
			"∀n:num. " +
			"∀d:num. " +
			"∀p:(num → num). " +
			"∀A:set(((num → real) → (num → num) → (num → num) → complex)). " +
			"∀f:((num → real) → (num → num) → (num → num) → complex). " +
			"    arch_factor(S, n, d, p, A, f) ⇔ " +
			"    modular_seed(n, 3 * d, p) ∧ " +
			"    (∃g:(num → ((num → real) → (num → num) → (num → num) → complex)). " +
			"        (∀j:num. j ∈ image(p, {j:num | j < n}) ⇒ g(j) ∈ A) ∧ " +
			"        (∀u:(num → real). ∀x y:(num → num). " +
			"            u ∈ S ⇒ " +
			"            f(u, x, y) = " +
			"            module_sum(complex_mul, " +
			"                complex_of_real(&1), " +
			"                image(p, {j:num | j < n}), " +
			"                λj:num. " +
			"                    g(j, u, modular_block_word(p, n, j, x), modular_block_word(p, n, j, y)))))",
	},
})}

var ArchActionDef = archActionDefThm{family.Define(registry.DefEntry{
	Name:  "ArchActionDef",
	Key:   "prop_dbac5340ade3888e",
	Deps:  []registry.EntryLike{},
	Const: "arch_action",
	Type: "set(num → real) → " +
		"num → " +
		"(num → ((num → real) → (num → num) → (num → num) → complex)) → " +
		"(num → complex) → " +
		"site_tensor(complex, num → real) → " +
		"((num → real) → num → num) → " +
		"complex",
	Equations: []string{
		"∀S:set(num → real). " +
			"∀k:num. " +
			"∀F:(num → ((num → real) → (num → num) → (num → num) → complex)). " +
			"∀a:(num → complex). " +
			"∀R:site_tensor(complex, num → real). " +
			"∀x:((num → real) → num → num). " +
			"    arch_action(S, k, F, a, R, x) = " +
			"    module_sum(complex_add, " +
			"        complex_of_real(&0), " +
			"        {j:num | j < k}, " +
			"        λj:num. a(j) * modular_term(S, R, F(j), x))",
	},
})}

var ArchTraceColumnsDef = archTraceColumnsDefThm{family.Define(registry.DefEntry{
	Name:  "ArchTraceColumnsDef",
	Key:   "prop_f89c3bf834fd4192",
	Deps:  []registry.EntryLike{},
	Const: "arch_trace_columns",
	Type: "field_ops(complex) → " +
		"field_ops(complex) → " +
		"((complex → complex) → complex → complex) → " +
		"site_tensor(complex, num → real) → " +
		"site_tensor(complex, num → real) → " +
		"set(num → real) → " +
		"num → " +
		"num → " +
		"site_tensor(complex, num → real) → " +
		"(num → site_tensor(complex, num → real)) → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"real → " +
		"(num → num) → " +
		"set(((num → real) → (num → num) → (num → num) → complex)) → " +
		"(site_tensor(complex, num → real) → ((num → real) → num → num) → complex) → " +
		"(site_tensor(complex, num → real) → ((num → real) → num → num) → complex) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀L:field_ops(complex). " +
			"∀f:((complex → complex) → complex → complex). " +
			"∀D:site_tensor(complex, num → real). " +
			"∀Y:site_tensor(complex, num → real). " +
			"∀S:set(num → real). " +
			"∀J:num. " +
			"∀a:num. " +
			"∀R:site_tensor(complex, num → real). " +
			"∀W:(num → site_tensor(complex, num → real)). " +
			"∀n:num. " +
			"∀c:num. " +
			"∀d:num. " +
			"∀H:num. " +
			"∀ε:real. " +
			"∀s:(num → num). " +
			"∀A:set(((num → real) → (num → num) → (num → num) → complex)). " +
			"∀P:(site_tensor(complex, num → real) → ((num → real) → num → num) → complex). " +
			"∀Q:(site_tensor(complex, num → real) → ((num → real) → num → num) → complex). " +
			"    arch_trace_columns(K, L, f, D, Y, S, J, a, R, W, n, c, d, H, ε, s, A, P, Q) ⇔ " +
			"    ∃k:num. " +
			"    ∃F:(num → ((num → real) → (num → num) → (num → num) → complex)). " +
			"    ∃t:(num → (complex → complex) → complex). " +
			"    ∃y:(num → complex). " +
			"        &k ≤ exp(ε * &n) ∧ " +
			"        (∀j:num. " +
			"            j < k ⇒ " +
			"            modular_block_map(S, n, d, s, A, F(j)) ∧ " +
			"            modular_maps(K, S, H * n, F(j)) ∧ " +
			"            modular_window(K, H * n, y(j)) ∧ " +
			"            (∀u:(complex → complex). " +
			"                u ∈ nf_arch(K) ⇒ " +
			"                |u(y(j)) + t(j, u)| ≤ real_of_num(1) / &2 ^ (((c + 4) * J) * n))) ∧ " +
			"        (∀x:((num → real) → num → num). " +
			"            x ∈ modular_indices(S, modular_power(modular_power(D, J), n)) ⇒ " +
			"            (∃z:complex. " +
			"                z ∈ ring_of_integers(field_ring(K)) ∧ " +
			"                field_trace(L, K.carrier, Q(modular_power(R, n), x)) = " +
			"                complex_of_real(&2 ^ (((c + 4) * J) * n)) * z) ∧ " +
			"            modular_error(K, " +
			"                (c + 1) * J * n, " +
			"                modular_power(modular_power(D, J), n).coeff(x) - " +
			"                module_sum(complex_add, " +
			"                    complex_of_real(&0), " +
			"                    {j:num | j < k}, " +
			"                    λj:num. " +
			"                        y(j) * " +
			"                        modular_term(S, modular_power(modular_power(Y, J), n), F(j), x))) ∧ " +
			"            (∀u:(complex → complex). " +
			"                u ∈ nf_arch(K) ⇒ " +
			"                module_sum(complex_add, " +
			"                    complex_of_real(&0), " +
			"                    {v:complex → complex | " +
			"                        v ∈ nf_embeddings(L) ∧ " +
			"                        (∀z:complex. z ∈ K.carrier ⇒ v(z) = u(z)) ∧ " +
			"                        v ≠ f(u)}, " +
			"                    λv:(complex → complex). v(Q(W(n), x))) = " +
			"                module_sum(complex_add, " +
			"                    complex_of_real(&0), " +
			"                    {j:num | j < k}, " +
			"                    λj:num. " +
			"                        t(j, u) * " +
			"                        u(modular_term(S, modular_power(modular_power(Y, J), n), F(j), x))) ∧ " +
			"                |u(modular_power(modular_power(D, J), n).coeff(x) - " +
			"                        module_sum(complex_add, " +
			"                            complex_of_real(&0), " +
			"                            {j:num | j < k}, " +
			"                            λj:num. " +
			"                                y(j) * " +
			"                                modular_term(S, " +
			"                                    modular_power(modular_power(Y, J), n), " +
			"                                    F(j), " +
			"                                    x)) - " +
			"                        field_trace(L, K.carrier, Q(modular_power(R, n), x))) - " +
			"                    u(modular_power(modular_power(D, J), n).coeff(x) - " +
			"                        P(modular_power(R, n), x))| ≤ " +
			"                real_of_num(1) / &2 ^ (((c + 4) * J) * n)))",
	},
})}

var ArchPartDef = archPartDefThm{family.Define(registry.DefEntry{
	Name: "ArchPartDef",
	Key:  "prop_11cd6087d35296ff",
	Deps: []registry.EntryLike{
		ArchTileWordDef,
		ArchWordDef,
	},
	Const: "arch_part",
	Type: "set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"site_tensor(complex, num → real) → " +
		"site_tensor(complex, num → real) → " +
		"num → " +
		"num → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"(num → ((num → real) → num → real)) → " +
		"num → " +
		"num → " +
		"real → " +
		"bool → " +
		"((num → real) → num → num) → " +
		"complex",
	Equations: []string{
		"∀S:set(num → real). " +
			"∀X:site_tensor(complex, num → real). " +
			"∀Z:site_tensor(complex, num → real). " +
			"∀Y:site_tensor(complex, num → real). " +
			"∀N:num. " +
			"∀J:num. " +
			"∀U:set(num → real). " +
			"∀F:site_tensor(complex, num → real). " +
			"∀f:(num → ((num → real) → num → real)). " +
			"∀m:num. " +
			"∀n:num. " +
			"∀α:real. " +
			"∀b:bool. " +
			"∀x:((num → real) → num → num). " +
			"    arch_part(S, X, Z, Y, N, J, U, F, f, m, n, α, b, x) = " +
			"    module_sum(complex_add, " +
			"        complex_of_real(&0), " +
			"        {B:set(num) | " +
			"            B ⊆ {i:num | i < m * N * J * n} ∧ ((α * &(m * N * J * n) ≤ &card(B)) ⇔ b)}, " +
			"        λB:(num → bool). " +
			"            arch_word(n, " +
			"                λi:num. " +
			"                    site_product(complex_ring, " +
			"                        arch_word(m, " +
			"                            λj:num. arch_tile_word(S, X, Z, N, J, U, F, f, B, i * m + j)), " +
			"                        modular_power(Y, J))).coeff(x))",
	},
})}

var ArchTruncateDef = archTruncateDefThm{family.Define(registry.DefEntry{
	Name: "ArchTruncateDef",
	Key:  "prop_617ecc8c0505feeb",
	Deps: []registry.EntryLike{
		ArchEntryDef,
	},
	Const: "arch_truncate",
	Type: "set(num → real) → " +
		"num → " +
		"(num → num) → " +
		"real → " +
		"(num → ((num → real) → (num → num) → (num → num) → complex)) → " +
		"(num → ((num → real) → (num → num) → (num → num) → complex)) → " +
		"((num → real) → num → num) → " +
		"((num → real) → num → num) → " +
		"complex",
	Equations: []string{
		"∀S:set(num → real). " +
			"∀n:num. " +
			"∀p:(num → num). " +
			"∀θ:real. " +
			"∀f:(num → ((num → real) → (num → num) → (num → num) → complex)). " +
			"∀g:(num → ((num → real) → (num → num) → (num → num) → complex)). " +
			"∀x:((num → real) → num → num). " +
			"∀y:((num → real) → num → num). " +
			"    arch_truncate(S, n, p, θ, f, g, x, y) = " +
			"    module_sum(complex_add, " +
			"        complex_of_real(&0), " +
			"        {U:set(num) | " +
			"            U ⊆ image(p, {j:num | j < n}) ∧ " +
			"            &nat_sum(U, λj:num. card({i:num | i < n ∧ p(i) = j})) ≤ θ * &n}, " +
			"        λU:set(num). " +
			"            module_sum(complex_mul, " +
			"                complex_of_real(&1), " +
			"                image(p, {j:num | j < n}), " +
			"                λj:num. " +
			"                    COND(j ∈ U, " +
			"                        arch_entry(S, n, p, f, x, y, j) - arch_entry(S, n, p, g, x, y, j), " +
			"                        arch_entry(S, n, p, g, x, y, j))))",
	},
})}

var ArchOriginalActionDef = archOriginalActionDefThm{family.Define(registry.DefEntry{
	Name: "ArchOriginalActionDef",
	Key:  "prop_ae3784e988f25d53",
	Deps: []registry.EntryLike{
		ArchActionDef,
	},
	Const: "arch_original_action",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"set(((num → real) → (num → num) → (num → num) → complex)) → " +
		"real → " +
		"real → " +
		"(site_tensor(complex, num → real) → ((num → real) → num → num) → complex) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀n:num. " +
			"∀b:num. " +
			"∀s:(num → num). " +
			"∀A:set(((num → real) → (num → num) → (num → num) → complex)). " +
			"∀C:real. " +
			"∀ε:real. " +
			"∀P:(site_tensor(complex, num → real) → ((num → real) → num → num) → complex). " +
			"    arch_original_action(K, S, n, b, s, A, C, ε, P) ⇔ " +
			"    ∃k:num. " +
			"    ∃F:(num → ((num → real) → (num → num) → (num → num) → complex)). " +
			"    ∃a:(num → complex). " +
			"        P = arch_action(S, k, F, a) ∧ " +
			"        &k ≤ exp(ε * &n) ∧ " +
			"        (∀j:num. " +
			"            j < k ⇒ " +
			"            a(j) ∈ K.carrier ∧ " +
			"            (∀v:(complex → complex). v ∈ nf_embeddings(K) ⇒ |v(a(j))| ≤ exp(C * &n)) ∧ " +
			"            modular_block_map(S, n, b, s, A, F(j)))",
	},
})}

var ArchPackingDef = archPackingDefThm{family.Define(registry.DefEntry{
	Name:  "ArchPackingDef",
	Key:   "prop_e985f0c4e93089b0",
	Deps:  []registry.EntryLike{},
	Const: "arch_packing",
	Type:  "num → num → (num → num) → (num → num) → bool",
	Equations: []string{
		"∀n:num. ∀d:num. ∀s:(num → num). ∀p:(num → num). " +
			"    arch_packing(n, d, s, p) ⇔ " +
			"    chunk_plan(n, 3 * d, s, p) ∧ " +
			"    (∀j:num. j ∈ image(p, {j:num | j < n}) ⇒ d ≤ card({i:num | i < n ∧ p(i) = j}))",
	},
})}

var ArchIntegralActionDef = archIntegralActionDefThm{family.Define(registry.DefEntry{
	Name: "ArchIntegralActionDef",
	Key:  "prop_4aa2697c2aedc20b",
	Deps: []registry.EntryLike{
		ArchActionDef,
		ArchFactorDef,
		ArchPackingDef,
	},
	Const: "arch_integral_action",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"set(((num → real) → (num → num) → (num → num) → complex)) → " +
		"real → " +
		"real → " +
		"(site_tensor(complex, num → real) → ((num → real) → num → num) → complex) → " +
		"bool",
	Equations: []string{
		"∀L:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀n:num. " +
			"∀d:num. " +
			"∀s:(num → num). " +
			"∀B:set(((num → real) → (num → num) → (num → num) → complex)). " +
			"∀h:real. " +
			"∀ε:real. " +
			"∀P:(site_tensor(complex, num → real) → ((num → real) → num → num) → complex). " +
			"    arch_integral_action(L, S, n, d, s, B, h, ε, P) ⇔ " +
			"    ∃k:num. " +
			"    ∃F:(num → ((num → real) → (num → num) → (num → num) → complex)). " +
			"    ∃a:(num → complex). " +
			"        P = arch_action(S, k, F, a) ∧ " +
			"        &k ≤ exp(&2 * ε * &n) ∧ " +
			"        (∀j:num. " +
			"            j < k ⇒ " +
			"            a(j) ∈ ring_of_integers(field_ring(L)) ∧ " +
			"            (∀v:(complex → complex). v ∈ nf_embeddings(L) ⇒ |v(a(j))| ≤ exp(h * &n)) ∧ " +
			"            (∃p:(num → num). arch_packing(n, d, s, p) ∧ arch_factor(S, n, d, p, B, F(j))))",
	},
})}

var ArchClosuresDef = archClosuresDefThm{family.Define(registry.DefEntry{
	Name: "ArchClosuresDef",
	Key:  "prop_ae6b5248a9d1bb9c",
	Deps: []registry.EntryLike{
		ArchFactorDef,
		ArchPackingDef,
		ArchTableOverDef,
	},
	Const: "arch_closures",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"site_tensor(complex, num → real) → " +
		"(num → site_tensor(complex, num → real)) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀B:set(num → real). " +
			"∀S:set(num → real). " +
			"∀D:site_tensor(complex, num → real). " +
			"∀Y:site_tensor(complex, num → real). " +
			"∀W:(num → site_tensor(complex, num → real)). " +
			"    arch_closures(K, B, S, D, Y, W) ⇔ " +
			"    ∀ε:real. " +
			"        &0 < ε ⇒ " +
			"        ∃b:num. ∀d:num. ∀A:set(((num → real) → (num → num) → (num → num) → complex)). " +
			"            b ≤ d ∧ arch_table_over(K, S, A) ⇒ " +
			"            ∃I:set(num). " +
			"            ∃X:(num → site_tensor(complex, num → real)). " +
			"            ∃l:(num → num). " +
			"            ∃w:(num → int). " +
			"                finite(I) ∧ " +
			"                (∀i:num. " +
			"                    i ∈ I ⇒ " +
			"                    0 < l(i) ∧ " +
			"                    l(i) ≤ 3 * d ∧ " +
			"                    site_tensor_on(field_ring(K), B, X(i)) ∧ " +
			"                    X(i).labels = modular_power(D, l(i)).labels) ∧ " +
			"                chunk_comparison(K, B, Y, I, X, l, w) ∧ " +
			"                (∀n:num. " +
			"                ∀s p:(num → num). " +
			"                ∀H:((num → real) → (num → num) → (num → num) → complex). " +
			"                    0 < n ∧ arch_packing(n, d, s, p) ∧ arch_factor(S, n, d, p, A, H) ⇒ " +
			"                    ∃m:num. ∃g:(num → num → num). " +
			"                        &m ≤ exp(ε * &n) ∧ " +
			"                        (∀t:num. " +
			"                            t < m ⇒ " +
			"                            (∀j:num. " +
			"                                j ∈ image(p, {j:num | j < n}) ⇒ " +
			"                                g(t, j) ∈ I ∧ l(g(t, j)) = card({i:num | i < n ∧ p(i) = j})) ∧ " +
			"                            int_of_num(0) ≤ " +
			"                            int_sum(image(p, {j:num | j < n}), λj:num. w(g(t, j)))) ∧ " +
			"                        (∀x:((num → real) → num → num). " +
			"                            x ∈ modular_indices(S, modular_power(D, n)) ⇒ " +
			"                            modular_term(S, W(n), H, x) = " +
			"                            module_sum(complex_add, " +
			"                                complex_of_real(&0), " +
			"                                {t:num | t < m}, " +
			"                                λt:num. " +
			"                                    module_sum(complex_mul, " +
			"                                        complex_of_real(&1), " +
			"                                        image(p, {j:num | j < n}), " +
			"                                        λj:num. " +
			"                                            X(g(t, j)).coeff( " +
			"                                                λi:(num → real). chunk_label(n, p, j, x(i)))))))",
	},
})}

var ArchSupplyDef = archSupplyDefThm{family.Define(registry.DefEntry{
	Name: "ArchSupplyDef",
	Key:  "prop_fcadea6cecbec7a4",
	Deps: []registry.EntryLike{
		ArchClosuresDef,
	},
	Const: "arch_supply",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"site_tensor(complex, num → real) → " +
		"set(num → real) → " +
		"num → " +
		"num → " +
		"site_tensor(complex, num → real) → " +
		"(num → site_tensor(complex, num → real)) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀B:set(num → real). " +
			"∀D:site_tensor(complex, num → real). " +
			"∀Y:site_tensor(complex, num → real). " +
			"∀S:set(num → real). " +
			"∀J:num. " +
			"∀a:num. " +
			"∀R:site_tensor(complex, num → real). " +
			"∀W:(num → site_tensor(complex, num → real)). " +
			"    arch_supply(K, B, D, Y, S, J, a, R, W) ⇔ " +
			"    0 < J ∧ " +
			"    B ⊆ S ∧ " +
			"    site_tensor_on(nf_integers(K), S, R) ∧ " +
			"    site_nonzero(complex_ring, R) ∧ " +
			"    (∀x:((num → real) → num → num). ∃z:complex. " +
			"        z ∈ ring_of_integers(field_ring(K)) ∧ R.coeff(x) = complex_of_real(&2 ^ a) * z) ∧ " +
			"    blocked_preorder(K, S, modular_power(D, J), R) ∧ " +
			"    (∀n:num. " +
			"        0 < n ⇒ " +
			"        ∃Z:site_tensor(complex, num → real). " +
			"            tensor_split(K, S, modular_power(R, n), W(n), Z) ∧ " +
			"            (∀u:(complex → complex). " +
			"                u ∈ nf_embeddings(K) ⇒ " +
			"                tensor_arch_norm(S, Z, u) ≤ exp(-real_of_num(10) * &(a * n)))) ∧ " +
			"    arch_closures(K, B, S, modular_power(D, J), modular_power(Y, J), W)",
	},
})}
