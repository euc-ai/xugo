package chunk_boundary

import (
	"github.com/euc-ai/xugo/library/registry"
)

var TensorSplitDef = tensorSplitDefThm{family.Define(registry.DefEntry{
	Name:  "TensorSplitDef",
	Key:   "prop_e766d684209cc00f",
	Deps:  []registry.EntryLike{},
	Const: "tensor_split",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"site_tensor(complex, num → real) → " +
		"site_tensor(complex, num → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀X:site_tensor(complex, num → real). " +
			"∀Z:site_tensor(complex, num → real). " +
			"    tensor_split(K, S, T, X, Z) ⇔ " +
			"    X.labels = T.labels ∧ " +
			"    Z.labels = T.labels ∧ " +
			"    site_tensor_on(field_ring(K), S, X) ∧ " +
			"    site_tensor_on(field_ring(K), S, Z) ∧ " +
			"    T = site_sum(complex_ring, X, Z)",
	},
})}

var TensorArchCounterexampleDef = tensorArchCounterexampleDefThm{family.Define(registry.DefEntry{
	Name: "TensorArchCounterexampleDef",
	Key:  "prop_10e133488248dbe4",
	Deps: []registry.EntryLike{
		TensorSplitDef,
	},
	Const: "tensor_arch_counterexample",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"    tensor_arch_counterexample(K, S, T, H) ⇔ " +
			"    ∀n:num. " +
			"        0 < n ⇒ " +
			"        ∃X Z:site_tensor(complex, num → real). " +
			"            tensor_split(K, S, modular_power(T, n), X, Z) ∧ " +
			"            (∀u:(complex → complex). " +
			"                u ∈ nf_embeddings(K) ⇒ tensor_arch_norm(S, X, u) ≤ exp(-real_of_num(n))) ∧ " +
			"            (site_nonzero(complex_ring, Z) ⇒ H(Z) ≤ &n * (H(T) - &1))",
	},
})}

var CubeGridProductDef = cubeGridProductDefThm{family.Define(registry.DefEntry{
	Name:  "CubeGridProductDef",
	Key:   "prop_196dae5412632e6",
	Deps:  []registry.EntryLike{},
	Const: "cube_grid_product",
	Type: "set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"num → " +
		"num → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"(num → (num → real) → num → real) → " +
		"site_tensor(complex, num → real)",
	Equations: []string{
		"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀N:num. " +
			"∀J:num. " +
			"∀U:set(num → real). " +
			"∀F:site_tensor(complex, num → real). " +
			"∀f:(num → (num → real) → num → real). " +
			"    cube_grid_product(S, T, N, J, U, F, f) = " +
			"    εG:site_tensor(complex, num → real). ∃g:(num → site_tensor(complex, num → real)). " +
			"        g(0) = F ∧ " +
			"        g(N * J) = G ∧ " +
			"        (∀i:num. " +
			"            i < N * J ⇒ g(i + 1) = site_product(complex_ring, g(i), cube_relabel(S, f(i), T)))",
	},
})}

var CubeBondDef = cubeBondDefThm{family.Define(registry.DefEntry{
	Name:  "CubeBondDef",
	Key:   "prop_3f2964754e088246",
	Deps:  []registry.EntryLike{},
	Const: "cube_bond",
	Type:  "field_ops(complex) → set(num → real) → site_tensor(complex, num → real) → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀B:set(num → real). ∀Y:site_tensor(complex, num → real). " +
			"    cube_bond(K, B, Y) ⇔ site_tensor_on(nf_integers(K), B, Y) ∧ site_nonzero(complex_ring, Y)",
	},
})}

var CubePricesSeparatedDef = cubePricesSeparatedDefThm{family.Define(registry.DefEntry{
	Name: "CubePricesSeparatedDef",
	Key:  "prop_40c4b33df3bb1efa",
	Deps: []registry.EntryLike{
		CubeBondDef,
	},
	Const: "cube_prices_separated",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"set(site_tensor(complex, num → real)) → " +
		"real → " +
		"real → " +
		"real → " +
		"num → " +
		"site_tensor(complex, num → real) → " +
		"site_tensor(complex, num → real) → " +
		"site_tensor(complex, num → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀B:set(num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀A:set(site_tensor(complex, num → real)). " +
			"∀e:real. " +
			"∀κ:real. " +
			"∀M:real. " +
			"∀m:num. " +
			"∀Z:site_tensor(complex, num → real). " +
			"∀D:site_tensor(complex, num → real). " +
			"∀Y:site_tensor(complex, num → real). " +
			"    cube_prices_separated(K, B, H, A, e, κ, M, m, Z, D, Y) ⇔ " +
			"    0 < m ∧ " +
			"    cube_bond(K, B, Z) ∧ " +
			"    cube_bond(K, B, D) ∧ " +
			"    cube_bond(K, B, Y) ∧ " +
			"    H(Y) < H(D) ∧ " +
			"    (∀p:(site_tensor(complex, num → real) → real). " +
			"        cube_price(K, B, p, ⊥) ∧ cube_normalized(B, p) ⇒ " +
			"        p(D) - p(Z) < &m * (κ - &1) ∧ " +
			"        &m * (κ - &10) < p(Y) - p(Z) ∧ " +
			"        (¬cube_boundary_near(K, B, H, A, e, p) ⇒ p(D) < p(Z) ∧ &m * M < p(Y) - p(Z)))",
	},
})}

var ChunkTableDef = chunkTableDefThm{family.Define(registry.DefEntry{
	Name:  "ChunkTableDef",
	Key:   "prop_1e0698c5da7159fd",
	Deps:  []registry.EntryLike{},
	Const: "chunk_table",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"set(((num → real) → (num → num) → (num → num) → complex)) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀A:set(((num → real) → (num → num) → (num → num) → complex)). " +
			"∀h:real. " +
			"    chunk_table(K, S, A, h) ⇔ " +
			"    finite(A) ∧ " +
			"    (∀f:((num → real) → (num → num) → (num → num) → complex). " +
			"        f ∈ A ⇒ " +
			"        ∀i:(num → real). ∀x y:(num → num). " +
			"            i ∈ S ⇒ " +
			"            f(i, x, y) ∈ ring_of_integers(field_ring(K)) ∧ " +
			"            (∀u:(complex → complex). u ∈ nf_embeddings(K) ⇒ |u(f(i, x, y))| ≤ exp(h)))",
	},
})}

var ChunkLabelDef = chunkLabelDefThm{family.Define(registry.DefEntry{
	Name:  "ChunkLabelDef",
	Key:   "prop_cf945719c1446378",
	Deps:  []registry.EntryLike{},
	Const: "chunk_label",
	Type:  "num → (num → num) → num → (num → num) → (num → num)",
	Equations: []string{
		"∀n:num. ∀p:(num → num). ∀j:num. ∀x:(num → num). " +
			"    chunk_label(n, p, j, x) = λk:num. modular_block_word(p, n, j, x, k + 1)",
	},
})}

var ChunkCoarsensDef = chunkCoarsensDefThm{family.Define(registry.DefEntry{
	Name:  "ChunkCoarsensDef",
	Key:   "prop_7efeca8dcc734ac6",
	Deps:  []registry.EntryLike{},
	Const: "chunk_coarsens",
	Type:  "num → (num → num) → (num → num) → bool",
	Equations: []string{
		"∀n:num. ∀s:(num → num). ∀p:(num → num). " +
			"    chunk_coarsens(n, s, p) ⇔ ∀i j:num. i < n ∧ j < n ∧ s(i) = s(j) ⇒ p(i) = p(j)",
	},
})}

var ChunkMapsDef = chunkMapsDefThm{family.Define(registry.DefEntry{
	Name:  "ChunkMapsDef",
	Key:   "prop_83ec1ef08173db85",
	Deps:  []registry.EntryLike{},
	Const: "chunk_maps",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"site_tensor(complex, num → real) → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"set(((num → real) → (num → num) → (num → num) → complex)) → " +
		"real → " +
		"real → " +
		"(((num → real) → num → num) → complex) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀D:site_tensor(complex, num → real). " +
			"∀Y:site_tensor(complex, num → real). " +
			"∀n:num. " +
			"∀b:num. " +
			"∀p:(num → num). " +
			"∀A:set(((num → real) → (num → num) → (num → num) → complex)). " +
			"∀h:real. " +
			"∀m:real. " +
			"∀P:(((num → real) → num → num) → complex). " +
			"    chunk_maps(K, S, D, Y, n, b, p, A, h, m, P) ⇔ " +
			"    ∃k:num. " +
			"    ∃a:(num → complex). " +
			"    ∃f:(num → ((num → real) → (num → num) → (num → num) → complex)). " +
			"        &k ≤ m ∧ " +
			"        (∀j:num. " +
			"            j < k ⇒ " +
			"            a(j) ∈ K.carrier ∧ " +
			"            (∀v:(complex → complex). v ∈ nf_embeddings(K) ⇒ |v(a(j))| ≤ exp(h * &n)) ∧ " +
			"            modular_block_map(S, n, b, p, A, f(j))) ∧ " +
			"        (∀x:((num → real) → num → num). " +
			"            x ∈ modular_indices(S, modular_power(D, n)) ⇒ " +
			"            P(x) = " +
			"            module_sum(complex_add, " +
			"                complex_of_real(&0), " +
			"                {j:num | j < k}, " +
			"                λj:num. a(j) * modular_term(S, modular_power(Y, n), f(j), x)))",
	},
})}

var ChunkProductDef = chunkProductDefThm{family.Define(registry.DefEntry{
	Name:  "ChunkProductDef",
	Key:   "prop_402c051c7b64121a",
	Deps:  []registry.EntryLike{},
	Const: "chunk_product",
	Type: "(num → site_tensor(complex, num → real)) → " +
		"num → " +
		"(num → num) → " +
		"site_tensor(complex, num → real) → " +
		"bool",
	Equations: []string{
		"∀X:(num → site_tensor(complex, num → real)). " +
			"∀h:num. " +
			"∀f:(num → num). " +
			"∀P:site_tensor(complex, num → real). " +
			"    chunk_product(X, h, f, P) ⇔ " +
			"    ∃g:(num → site_tensor(complex, num → real)). " +
			"        g(0) = site_unit(complex_ring) ∧ " +
			"        g(h) = P ∧ " +
			"        (∀i:num. i < h ⇒ g(i + 1) = site_product(complex_ring, g(i), X(f(i))))",
	},
})}

var ChunkPlanDef = chunkPlanDefThm{family.Define(registry.DefEntry{
	Name: "ChunkPlanDef",
	Key:  "prop_ea1f6ed6713a88b0",
	Deps: []registry.EntryLike{
		ChunkCoarsensDef,
	},
	Const: "chunk_plan",
	Type:  "num → num → (num → num) → (num → num) → bool",
	Equations: []string{
		"∀n:num. ∀b:num. ∀s:(num → num). ∀p:(num → num). " +
			"    chunk_plan(n, b, s, p) ⇔ modular_seed(n, b, p) ∧ chunk_coarsens(n, s, p)",
	},
})}

var ChunkComparisonDef = chunkComparisonDefThm{family.Define(registry.DefEntry{
	Name: "ChunkComparisonDef",
	Key:  "prop_2604cbc483f0d250",
	Deps: []registry.EntryLike{
		ChunkProductDef,
	},
	Const: "chunk_comparison",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"(num → bool) → " +
		"(num → site_tensor(complex, num → real)) → " +
		"(num → num) → " +
		"(num → int) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀Y:site_tensor(complex, num → real). " +
			"∀I:set(num). " +
			"∀X:(num → site_tensor(complex, num → real)). " +
			"∀l:(num → num). " +
			"∀w:(num → int). " +
			"    chunk_comparison(K, S, Y, I, X, l, w) ⇔ " +
			"    ∀h:num. ∀f:(num → num). ∀P:site_tensor(complex, num → real). " +
			"        0 < h ∧ " +
			"        image(f, {i:num | i < h}) ⊆ I ∧ " +
			"        int_of_num(0) ≤ int_sum({i:num | i < h}, λi:num. w(f(i))) ∧ " +
			"        chunk_product(X, h, f, P) ∧ " +
			"        site_nonzero(complex_ring, P) ⇒ " +
			"        ∀p:(site_tensor(complex, num → real) → real). " +
			"            p ∈ compact_spectrum(field_ring(K), S) ⇒ " +
			"            p(P) < p(modular_power(Y, nat_sum({i:num | i < h}, λi:num. l(f(i)))))",
	},
})}

var TensorAffordableDef = tensorAffordableDefThm{family.Define(registry.DefEntry{
	Name: "TensorAffordableDef",
	Key:  "prop_614cec9a06fc7402",
	Deps: []registry.EntryLike{
		TensorSplitDef,
	},
	Const: "tensor_affordable",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"set(set(complex)) → " +
		"(set(complex) → real) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀V:set(set(complex)). " +
			"∀a:(set(complex) → real). " +
			"∀d:real. " +
			"    tensor_affordable(K, S, T, H, V, a, d) ⇔ " +
			"    ∀N:num. ∃n:num. " +
			"        N ≤ n ∧ " +
			"        (∀P:set(complex). " +
			"            P ∈ V ⇒ " +
			"            ∃X Z:site_tensor(complex, num → real). " +
			"                tensor_split(K, S, modular_power(T, n), X, Z) ∧ " +
			"                tensor_place_norm(K, P, S, X) ≤ exp(&n * a(P)) ∧ " +
			"                (site_nonzero(complex_ring, Z) ⇒ H(Z) ≤ &n * (H(T) - d)))",
	},
})}

var HeightComparisonDef = heightComparisonDefThm{family.Define(registry.DefEntry{
	Name: "HeightComparisonDef",
	Key:  "prop_ca3096f149e504c2",
	Deps: []registry.EntryLike{
		TensorAffordableDef,
	},
	Const: "height_comparison",
	Type:  "field_ops(complex) → (site_tensor(complex, num → real) → real) → bool",
	Equations: []string{
		"∀K:field_ops(complex). ∀H:(site_tensor(complex, num → real) → real). " +
			"    height_comparison(K, H) ⇔ " +
			"    geom_price(field_ring(K), H) ∧ " +
			"    (∀S:set(num → real). " +
			"    ∀T:site_tensor(complex, num → real). " +
			"    ∀V:set(set(complex)). " +
			"    ∀a:(set(complex) → real). " +
			"    ∀d:real. " +
			"        S ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∧ " +
			"        S ≠ ∅ ∧ " +
			"        site_tensor_on(field_ring(K), S, T) ∧ " +
			"        site_nonzero(field_ring(K), T) ∧ " +
			"        site_tensor_on(nf_integers(K), S, T) ∧ " +
			"        finite(V) ∧ " +
			"        (∀P:set(complex). P ∈ V ⇒ nf_prime(K, P)) ∧ " +
			"        &0 < d ∧ " +
			"        tensor_affordable(K, S, T, H, V, a, d) ⇒ " +
			"        &0 ≤ real_sum(V, λP:set(complex). nf_weight(K, P) * a(P)) + tensor_arch_cost(K, S, T))",
	},
})}
