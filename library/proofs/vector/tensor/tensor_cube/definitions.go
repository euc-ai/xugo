package tensor_cube

import (
	"github.com/euc-ai/xugo/library/registry"
)

var TensorCubePointsDef = tensorCubePointsDefThm{family.Define(registry.DefEntry{
	Name:  "TensorCubePointsDef",
	Key:   "prop_bb3b377f8893b803",
	Deps:  []registry.EntryLike{},
	Const: "tensor_cube_points",
	Type:  "num → num → set(num → num)",
	Equations: []string{
		"∀k:num. ∀N:num. " +
			"    tensor_cube_points(k, N) = " +
			"    indexed_functions({i:num | i < k}, λi:num. 0, λi:num. {j:num | j < N})",
	},
})}

var CubeRelabelDef = cubeRelabelDefThm{family.Define(registry.DefEntry{
	Name:  "CubeRelabelDef",
	Key:   "prop_59c4912f968230e",
	Deps:  []registry.EntryLike{},
	Const: "cube_relabel",
	Type: "set(num → real) → " +
		"((num → real) → num → real) → " +
		"site_tensor(complex, num → real) → " +
		"site_tensor(complex, num → real)",
	Equations: []string{
		"∀S:set(num → real). ∀f:((num → real) → num → real). ∀T:site_tensor(complex, num → real). " +
			"    cube_relabel(S, f, T) = " +
			"    site_tensor_of( " +
			"        λu:(num → real). COND(u ∈ image(f, S), T.labels(inverse_on(S, f, u)), {λk:num. 0}), " +
			"        λy:((num → real) → num → num). " +
			"            COND(∀u:(num → real). u ∉ image(f, S) ⇒ y(u) = (λk:num. 0), " +
			"                T.coeff(λi:(num → real). COND(i ∈ S, y(f(i)), λk:num. 0)), " +
			"                complex_of_real(&0)))",
	},
})}

var CubeBoundaryNearDef = cubeBoundaryNearDefThm{family.Define(registry.DefEntry{
	Name:  "CubeBoundaryNearDef",
	Key:   "prop_3ac44cffe5dcd2a6",
	Deps:  []registry.EntryLike{},
	Const: "cube_boundary_near",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"set(site_tensor(complex, num → real)) → " +
		"real → " +
		"(site_tensor(complex, num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀B:set(num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀A:set(site_tensor(complex, num → real)). " +
			"∀e:real. " +
			"∀p:(site_tensor(complex, num → real) → real). " +
			"    cube_boundary_near(K, B, H, A, e, p) ⇔ " +
			"    ∀X:site_tensor(complex, num → real). X ∈ A ⇒ |p(X) - H(X)| < e",
	},
})}

var CubeBoundaryDef = cubeBoundaryDefThm{family.Define(registry.DefEntry{
	Name:  "CubeBoundaryDef",
	Key:   "prop_c03e8162c08f6a08",
	Deps:  []registry.EntryLike{},
	Const: "cube_boundary",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"set(site_tensor(complex, num → real)) → " +
		"real → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀B:set(num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀A:set(site_tensor(complex, num → real)). " +
			"∀e:real. " +
			"    cube_boundary(K, B, H, A, e) ⇔ " +
			"    finite(B) ∧ " +
			"    2 ≤ card(B) ∧ " +
			"    B ⊆ {x:num → real | vec⟨2⟩(real_of_num(0), x)} ∧ " +
			"    finite(A) ∧ " +
			"    (∀X:site_tensor(complex, num → real). " +
			"        X ∈ A ⇒ site_tensor_on(field_ring(K), B, X) ∧ site_nonzero(complex_ring, X)) ∧ " +
			"    &0 < e",
	},
})}

var CubePriceDef = cubePriceDefThm{family.Define(registry.DefEntry{
	Name:  "CubePriceDef",
	Key:   "prop_226d65553011efe",
	Deps:  []registry.EntryLike{},
	Const: "cube_price",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"bool → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀B:set(num → real). " +
			"∀p:(site_tensor(complex, num → real) → real). " +
			"∀m:bool. " +
			"    cube_price(K, B, p, m) ⇔ " +
			"    ∃q:(site_tensor(complex, num → real) → real). ∃c:real. " +
			"        &0 < c ∧ " +
			"        asymptotic_spectrum(field_ring(K), B, q) ∧ " +
			"        (m ⇒ blocked_point(K, B, q)) ∧ " +
			"        (∀X:site_tensor(complex, num → real). " +
			"            site_tensor_on(field_ring(K), B, X) ∧ site_nonzero(complex_ring, X) ⇒ " +
			"            p(X) = c * log(q(X)))",
	},
})}

var CubeNormalizedDef = cubeNormalizedDefThm{family.Define(registry.DefEntry{
	Name:  "CubeNormalizedDef",
	Key:   "prop_9e7a29ac3af4a051",
	Deps:  []registry.EntryLike{},
	Const: "cube_normalized",
	Type:  "set(num → real) → (site_tensor(complex, num → real) → real) → bool",
	Equations: []string{
		"∀B:set(num → real). ∀p:(site_tensor(complex, num → real) → real). " +
			"    cube_normalized(B, p) ⇔ " +
			"    p(site_diagonal(complex_ring, B, number_labels(2))) = plane_width(B) * log(real_of_num(2))",
	},
})}

var CubeExtendsDef = cubeExtendsDefThm{family.Define(registry.DefEntry{
	Name:  "CubeExtendsDef",
	Key:   "prop_769f3f85ba71a614",
	Deps:  []registry.EntryLike{},
	Const: "cube_extends",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀B:set(num → real). " +
			"∀p:(site_tensor(complex, num → real) → real). " +
			"∀q:(site_tensor(complex, num → real) → real). " +
			"    cube_extends(K, B, p, q) ⇔ " +
			"    ∀X:site_tensor(complex, num → real). " +
			"        site_tensor_on(field_ring(K), B, X) ∧ site_nonzero(complex_ring, X) ⇒ q(X) = p(X)",
	},
})}

var CubeScaffoldDef = cubeScaffoldDefThm{family.Define(registry.DefEntry{
	Name:  "CubeScaffoldDef",
	Key:   "prop_923f18bb8073b366",
	Deps:  []registry.EntryLike{},
	Const: "cube_scaffold",
	Type: "set(num → real) → " +
		"set(num → real) → " +
		"num → " +
		"num → " +
		"num → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"(num → (num → real) → num → real) → " +
		"bool",
	Equations: []string{
		"∀S:set(num → real). " +
			"∀B:set(num → real). " +
			"∀C:num. " +
			"∀N:num. " +
			"∀J:num. " +
			"∀U:set(num → real). " +
			"∀F:site_tensor(complex, num → real). " +
			"∀f:(num → (num → real) → num → real). " +
			"    cube_scaffold(S, B, C, N, J, U, F, f) ⇔ " +
			"    0 < N ∧ " +
			"    0 < J ∧ " +
			"    finite(U) ∧ " +
			"    B ⊆ U ∧ " +
			"    (∀i:num. i < N * J ⇒ injective_on(S, f(i)) ∧ image(f(i), S) ⊆ U ∖ B) ∧ " +
			"    site_tensor_on(complex_ring, U, F) ∧ " +
			"    site_nonzero(complex_ring, F) ∧ " +
			"    (∀x:((num → real) → num → num). " +
			"        F.coeff(x) = complex_of_real(&0) ∨ F.coeff(x) = complex_of_real(&1)) ∧ " +
			"    card({x:((num → real) → num → num) | F.coeff(x) ≠ complex_of_real(&0)}) ≤ 2 ^ (C * J)",
	},
})}

var CubeUpperDef = cubeUpperDefThm{family.Define(registry.DefEntry{
	Name: "CubeUpperDef",
	Key:  "prop_49e6b80a4868ea20",
	Deps: []registry.EntryLike{
		CubeBoundaryNearDef,
		CubeExtendsDef,
		CubeNormalizedDef,
		CubePriceDef,
		CubeRelabelDef,
		CubeScaffoldDef,
	},
	Const: "cube_upper",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"set(site_tensor(complex, num → real)) → " +
		"real → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"set(site_tensor(complex, num → real)) → " +
		"real → " +
		"num → " +
		"num → " +
		"num → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"(num → (num → real) → num → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀B:set(num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀A:set(site_tensor(complex, num → real)). " +
			"∀e:real. " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀L:set(site_tensor(complex, num → real)). " +
			"∀β:real. " +
			"∀C:num. " +
			"∀N:num. " +
			"∀J:num. " +
			"∀U:set(num → real). " +
			"∀F:site_tensor(complex, num → real). " +
			"∀f:(num → (num → real) → num → real). " +
			"    cube_upper(K, B, H, A, e, S, T, L, β, C, N, J, U, F, f) ⇔ " +
			"    cube_scaffold(S, B, C, N, J, U, F, f) ∧ " +
			"    T ∈ L ∧ " +
			"    (∀p:(site_tensor(complex, num → real) → real). " +
			"        cube_price(K, B, p, ⊥) ∧ cube_normalized(B, p) ⇒ " +
			"        ∃q:(site_tensor(complex, num → real) → real). " +
			"            cube_price(K, U, q, ⊥) ∧ " +
			"            cube_extends(K, B, p, q) ∧ " +
			"            (cube_boundary_near(K, B, H, A, e, p) ⇒ " +
			"                q(F) ≤ &J * (β + &1) ∧ " +
			"                (∃r:(num → real). " +
			"                    real_sum({i:num | i < N * J}, r) ≤ &(N * J) ∧ " +
			"                    (∀i:num. " +
			"                        i < N * J ⇒ " +
			"                        &0 ≤ r(i) ∧ " +
			"                        (∀X:site_tensor(complex, num → real). " +
			"                            X ∈ L ⇒ &N * q(cube_relabel(S, f(i), X)) ≤ H(X) + r(i))))) ∧ " +
			"            (¬cube_boundary_near(K, B, H, A, e, p) ⇒ " +
			"                q(F) ≤ &(C * J) * plane_width(B) * log(real_of_num(2)) ∧ " +
			"                (∀i:num. " +
			"                    i < N * J ⇒ " +
			"                    ∀X:site_tensor(complex, num → real). " +
			"                        X ∈ L ⇒ q(cube_relabel(S, f(i), X)) = &0)))",
	},
})}

var CubeLowerDef = cubeLowerDefThm{family.Define(registry.DefEntry{
	Name: "CubeLowerDef",
	Key:  "prop_c576a75bad2db26",
	Deps: []registry.EntryLike{
		CubeBoundaryNearDef,
		CubeNormalizedDef,
		CubePriceDef,
		CubeRelabelDef,
		CubeUpperDef,
	},
	Const: "cube_lower",
	Type: "field_ops(complex) → " +
		"set(num → real) → " +
		"(site_tensor(complex, num → real) → real) → " +
		"set(site_tensor(complex, num → real)) → " +
		"real → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"set(site_tensor(complex, num → real)) → " +
		"real → " +
		"num → " +
		"num → " +
		"num → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"(num → (num → real) → num → real) → " +
		"bool",
	Equations: []string{
		"∀K:field_ops(complex). " +
			"∀B:set(num → real). " +
			"∀H:(site_tensor(complex, num → real) → real). " +
			"∀A:set(site_tensor(complex, num → real)). " +
			"∀e:real. " +
			"∀S:set(num → real). " +
			"∀T:site_tensor(complex, num → real). " +
			"∀L:set(site_tensor(complex, num → real)). " +
			"∀β:real. " +
			"∀C:num. " +
			"∀N:num. " +
			"∀J:num. " +
			"∀U:set(num → real). " +
			"∀F:site_tensor(complex, num → real). " +
			"∀f:(num → (num → real) → num → real). " +
			"    cube_lower(K, B, H, A, e, S, T, L, β, C, N, J, U, F, f) ⇔ " +
			"    cube_upper(K, B, H, A, e, S, T, L, β, C, N, J, U, F, f) ∧ " +
			"    (∀p:(site_tensor(complex, num → real) → real). " +
			"        cube_price(K, U, p, ⊤) ∧ cube_normalized(B, p) ∧ cube_boundary_near(K, B, H, A, e, p) ⇒ " +
			"        &J * (β + H(T) - &1) ≤ " +
			"        p(F) + real_sum({i:num | i < N * J}, λi:num. p(cube_relabel(S, f(i), T))))",
	},
})}

var CubePositionDef = cubePositionDefThm{family.Define(registry.DefEntry{
	Name:  "CubePositionDef",
	Key:   "prop_19d7fe5162c8a66f",
	Deps:  []registry.EntryLike{},
	Const: "cube_position",
	Type:  "num → (num → (num → real)) → num → (num → num) → (num → real)",
	Equations: []string{
		"∀k:num. ∀v:(num → (num → real)). ∀m:num. ∀x:(num → num). " +
			"    cube_position(k, v, m, x) = λq:num. real_sum({i:num | i < k}, λi:num. &x(i) * v(i, q)) / &m",
	},
})}

var CubeShiftDef = cubeShiftDefThm{family.Define(registry.DefEntry{
	Name:  "CubeShiftDef",
	Key:   "prop_cff3da1f860f6f77",
	Deps:  []registry.EntryLike{},
	Const: "cube_shift",
	Type:  "(num → num) → num → num → (num → num)",
	Equations: []string{
		"∀x:(num → num). ∀i:num. ∀s:num. cube_shift(x, i, s) = λj:num. x(j) + COND(i = j, s, 0)",
	},
})}

var CubeCellDef = cubeCellDefThm{family.Define(registry.DefEntry{
	Name:  "CubeCellDef",
	Key:   "prop_36b095d3f1a21b00",
	Deps:  []registry.EntryLike{},
	Const: "cube_cell",
	Type:  "num → (num → num) → (num → num)",
	Equations: []string{
		"∀b:num. ∀x:(num → num). cube_cell(b, x) = λi:num. div(x(i), b)",
	},
})}

var CubeBeaconDef = cubeBeaconDefThm{family.Define(registry.DefEntry{
	Name:  "CubeBeaconDef",
	Key:   "prop_6f513d3879c8ff1c",
	Deps:  []registry.EntryLike{},
	Const: "cube_beacon",
	Type:  "num → (num → real) → (num → real)",
	Equations: []string{
		"∀R:num. ∀u:(num → real). cube_beacon(R, u) = λq:num. &R * u(q)",
	},
})}

var CubeDistanceDef = cubeDistanceDefThm{family.Define(registry.DefEntry{
	Name:  "CubeDistanceDef",
	Key:   "prop_e6a00436d5aa6da9",
	Deps:  []registry.EntryLike{},
	Const: "cube_distance",
	Type:  "(site_tensor(complex, num → real) → real) → (num → real) → (num → real) → real",
	Equations: []string{
		"∀p:(site_tensor(complex, num → real) → real). ∀x:(num → real). ∀y:(num → real). " +
			"    cube_distance(p, x, y) = " +
			"    p(site_diagonal(complex_ring, {x, y}, number_labels(2))) / log(real_of_num(2))",
	},
})}

var CubeExtentDef = cubeExtentDefThm{family.Define(registry.DefEntry{
	Name:  "CubeExtentDef",
	Key:   "prop_e38a6c1838289760",
	Deps:  []registry.EntryLike{},
	Const: "cube_extent",
	Type:  "num → (num → (num → real)) → real",
	Equations: []string{
		"∀k:num. ∀v:(num → (num → real)). cube_extent(k, v) = real_sum({i:num | i < k}, λi:num. ‖v(i)‖_2)",
	},
})}

var CubePaddingDef = cubePaddingDefThm{family.Define(registry.DefEntry{
	Name:  "CubePaddingDef",
	Key:   "prop_f2982e3cd5ae1d84",
	Deps:  []registry.EntryLike{},
	Const: "cube_padding",
	Type:  "num → num → (num → num) → set(num → num)",
	Equations: []string{
		"∀k:num. ∀m:num. ∀s:(num → num). " +
			"    cube_padding(k, m, s) = " +
			"    indexed_functions({i:num | i < k}, λi:num. 0, λi:num. {j:num | j < m + s(i)})",
	},
})}

var CubePinsDef = cubePinsDefThm{family.Define(registry.DefEntry{
	Name: "CubePinsDef",
	Key:  "prop_3cb711e6121a9a38",
	Deps: []registry.EntryLike{
		CubePositionDef,
		TensorCubePointsDef,
	},
	Const: "cube_pins",
	Type:  "num → (num → (num → real)) → num → (num → num) → set(num → real)",
	Equations: []string{
		"∀k:num. ∀v:(num → (num → real)). ∀R:num. ∀c:(num → num). " +
			"    cube_pins(k, v, R, c) = " +
			"    image(λu:(num → num). cube_position(k, v, R ^ 2, λi:num. c(i) + u(i)), " +
			"        tensor_cube_points(k, 2))",
	},
})}

var CubeRegularDef = cubeRegularDefThm{family.Define(registry.DefEntry{
	Name: "CubeRegularDef",
	Key:  "prop_e213ad74b5af97fc",
	Deps: []registry.EntryLike{
		CubePositionDef,
		CubeShiftDef,
		TensorCubePointsDef,
	},
	Const: "cube_regular",
	Type: "set(A) → " +
		"(A → A → real) → " +
		"num → " +
		"(num → (num → real)) → " +
		"num → " +
		"num → " +
		"num → " +
		"real → " +
		"(num → A) → " +
		"((num → num) → A) → " +
		"bool",
	Equations: []string{
		"∀M:set(A). " +
			"∀d:(A → A → real). " +
			"∀k:num. " +
			"∀v:(num → (num → real)). " +
			"∀N:num. " +
			"∀m:num. " +
			"∀R:num. " +
			"∀t:real. " +
			"∀F:(num → A). " +
			"∀g:((num → num) → A). " +
			"    cube_regular(M, d, k, v, N, m, R, t, F, g) ⇔ " +
			"    cat_space(M, d) ∧ " +
			"    0 < k ∧ " +
			"    0 < N ∧ " +
			"    N ≤ 2 * m ∧ " +
			"    m ≤ N ∧ " +
			"    2 ≤ R ∧ " +
			"    &1 ≤ &R * t ∧ " +
			"    (∀i:num. i < k ⇒ F(i) ∈ M ∧ vec⟨2⟩(real_of_num(0), v(i))) ∧ " +
			"    (∀i j:num. i < k ∧ j < k ⇒ d(F(i), F(j)) ≤ &R * (‖λq:num. v(i, q) - v(j, q)‖_2 + t)) ∧ " +
			"    (∀x:(num → num). " +
			"        x ∈ tensor_cube_points(k, m + 1) ⇒ " +
			"        g(x) ∈ M ∧ " +
			"        (∀i:num. i < k ∧ x(i) < m ⇒ &N * d(g(x), g(cube_shift(x, i, 1))) ≤ ‖v(i)‖_2 + t) ∧ " +
			"        (∀i:num. " +
			"            i < k ⇒ " +
			"            |d(g(x), F(i)) - ‖λq:num. cube_position(k, v, N, x, q) - &R * v(i, q)‖_2| ≤ t))",
	},
})}

var CubeBillDef = cubeBillDefThm{family.Define(registry.DefEntry{
	Name: "CubeBillDef",
	Key:  "prop_e2db21173fafeb4d",
	Deps: []registry.EntryLike{
		CubeShiftDef,
	},
	Const: "cube_bill",
	Type: "(A → A → real) → " +
		"num → " +
		"(num → (num → real)) → " +
		"num → " +
		"((num → num) → A) → " +
		"((num → num) → num → A) → " +
		"(num → num) → " +
		"real",
	Equations: []string{
		"∀d:(A → A → real). " +
			"∀k:num. " +
			"∀v:(num → (num → real)). " +
			"∀N:num. " +
			"∀g:((num → num) → A). " +
			"∀y:((num → num) → num → A). " +
			"∀x:(num → num). " +
			"    cube_bill(d, k, v, N, g, y, x) = " +
			"    real_sum({i:num | i < k}, " +
			"        λi:num. " +
			"            &N * d(g(cube_shift(x, i, 1)), y(x, i)) + " +
			"            real_sum({j:num | j < k}, " +
			"                λj:num. (&N * d(y(x, i), y(x, j)) - ‖λq:num. v(i, q) - v(j, q)‖_2) ^ 2))",
	},
})}

var CubeBeaconRadiusDef = cubeBeaconRadiusDefThm{family.Define(registry.DefEntry{
	Name: "CubeBeaconRadiusDef",
	Key:  "prop_cef607ae07eea72c",
	Deps: []registry.EntryLike{
		CubeExtentDef,
	},
	Const: "cube_beacon_radius",
	Type:  "num → (num → (num → real)) → real → num → real",
	Equations: []string{
		"∀k:num. ∀v:(num → (num → real)). ∀t:real. ∀i:num. " +
			"    cube_beacon_radius(k, v, t, i) = ‖v(i)‖_2 + t * cube_extent(k, v) + t ^ 2",
	},
})}

var CubeSmoothingDef = cubeSmoothingDefThm{family.Define(registry.DefEntry{
	Name: "CubeSmoothingDef",
	Key:  "prop_23aee8e68b1aa65e",
	Deps: []registry.EntryLike{
		CubePaddingDef,
		CubeShiftDef,
	},
	Const: "cube_smoothing",
	Type: "set(A) → " +
		"(A → A → real) → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"((num → num) → A) → " +
		"(num → num → num) → " +
		"(num → num) → " +
		"(num → ((num → num) → A)) → " +
		"bool",
	Equations: []string{
		"∀M:set(A). " +
			"∀d:(A → A → real). " +
			"∀k:num. " +
			"∀m:num. " +
			"∀l:num. " +
			"∀h:num. " +
			"∀g:((num → num) → A). " +
			"∀s:(num → num → num). " +
			"∀a:(num → num). " +
			"∀f:(num → ((num → num) → A)). " +
			"    cube_smoothing(M, d, k, m, l, h, g, s, a, f) ⇔ " +
			"    (∀i:num. i < k ⇒ s(0, i) = l ∧ s(k * h, i) = 1) ∧ " +
			"    (∀j:num. " +
			"        j < k * h ⇒ " +
			"        a(j) < k ∧ " +
			"        (∀i:num. i < k ⇒ s(j, i) = COND(i = a(j), 2, 1) * s(j + 1, i)) ∧ " +
			"        (∀x:(num → num). " +
			"            x ∈ cube_padding(k, m, s(j + 1)) ⇒ " +
			"            metric_interpolant(M, " +
			"                d, " +
			"                f(j, x), " +
			"                f(j, cube_shift(x, a(j), s(j + 1, a(j)))), " +
			"                real_of_num(1) / &2, " +
			"                f(j + 1, x)))) ∧ " +
			"    g = f(k * h)",
	},
})}

var CubeBaselineDef = cubeBaselineDefThm{family.Define(registry.DefEntry{
	Name: "CubeBaselineDef",
	Key:  "prop_15afdc032852c453",
	Deps: []registry.EntryLike{
		CubePinsDef,
		TensorCubePointsDef,
	},
	Const: "cube_baseline",
	Type:  "num → (num → (num → real)) → num → (site_tensor(complex, num → real) → real) → real",
	Equations: []string{
		"∀k:num. ∀v:(num → (num → real)). ∀R:num. ∀p:(site_tensor(complex, num → real) → real). " +
			"    cube_baseline(k, v, R, p) = " +
			"    &R ^ 2 * " +
			"    real_sum(tensor_cube_points(k, R ^ 2 + 1), " +
			"        λc:(num → num). p(site_diagonal(complex_ring, cube_pins(k, v, R, c), number_labels(2))))",
	},
})}

var CubeMeshDef = cubeMeshDefThm{family.Define(registry.DefEntry{
	Name: "CubeMeshDef",
	Key:  "prop_b71c75e958e410cb",
	Deps: []registry.EntryLike{
		CubeCellDef,
		CubePinsDef,
		CubeScaffoldDef,
		CubeShiftDef,
		TensorCubePointsDef,
	},
	Const: "cube_mesh",
	Type: "set(num → real) → " +
		"set(num → real) → " +
		"num → " +
		"(num → (num → real)) → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"set(num → real) → " +
		"site_tensor(complex, num → real) → " +
		"(num → ((num → real) → num → real)) → " +
		"((num → num) → num → real) → " +
		"bool",
	Equations: []string{
		"∀S:set(num → real). " +
			"∀B:set(num → real). " +
			"∀k:num. " +
			"∀v:(num → (num → real)). " +
			"∀R:num. " +
			"∀b:num. " +
			"∀C:num. " +
			"∀N:num. " +
			"∀J:num. " +
			"∀U:set(num → real). " +
			"∀F:site_tensor(complex, num → real). " +
			"∀f:(num → ((num → real) → num → real)). " +
			"∀z:((num → num) → num → real). " +
			"    cube_mesh(S, B, k, v, R, b, C, N, J, U, F, f, z) ⇔ " +
			"    N = R ^ 2 * b ∧ " +
			"    J = N ^ (k - 1) ∧ " +
			"    C = R ^ 2 * (R ^ 2 + 1) ^ k ∧ " +
			"    cube_scaffold(S, B, C, N, J, U, F, f) ∧ " +
			"    injective_on(tensor_cube_points(k, N + 1), z) ∧ " +
			"    image(z, tensor_cube_points(k, N + 1)) = U ∖ B ∧ " +
			"    (∃o:(num → num → num). " +
			"        image(o, {i:num | i < N * J}) = tensor_cube_points(k, N) ∧ " +
			"        injective_on({i:num | i < N * J}, o) ∧ " +
			"        (∀j i:num. j < N * J ∧ i < k ⇒ f(j, v(i)) = z(cube_shift(o(j), i, 1)))) ∧ " +
			"    (∃y:(num → num → num). ∃G:(num → site_tensor(complex, num → real)). " +
			"        image(y, {i:num | i < (R ^ 2 + 1) ^ k}) = tensor_cube_points(k, R ^ 2 + 1) ∧ " +
			"        G(0) = site_unit(complex_ring) ∧ " +
			"        G((R ^ 2 + 1) ^ k) = F ∧ " +
			"        (∀i:num. " +
			"            i < (R ^ 2 + 1) ^ k ⇒ " +
			"            G(i + 1) = " +
			"            site_product(complex_ring, " +
			"                G(i), " +
			"                modular_power(site_diagonal(complex_ring, " +
			"                        cube_pins(k, v, R, y(i)) ∪ " +
			"                        image(z, " +
			"                            {x:num → num | " +
			"                                x ∈ tensor_cube_points(k, N + 1) ∧ cube_cell(b, x) = y(i)}), " +
			"                        number_labels(2)), " +
			"                    R ^ 2 * J))))",
	},
})}

var CubePotentialErrorDef = cubePotentialErrorDefThm{family.Define(registry.DefEntry{
	Name: "CubePotentialErrorDef",
	Key:  "prop_7e9c80bfdfd6a9c3",
	Deps: []registry.EntryLike{
		CubeBeaconRadiusDef,
		CubeExtentDef,
	},
	Const: "cube_potential_error",
	Type:  "num → (num → (num → real)) → real → num → real",
	Equations: []string{
		"∀k:num. ∀v:(num → (num → real)). ∀t:real. ∀i:num. " +
			"    cube_potential_error(k, v, t, i) = " +
			"    &2 * t * cube_beacon_radius(k, v, t, i) + t * cube_extent(k, v) ^ 2",
	},
})}

var CubeChordLossDef = cubeChordLossDefThm{family.Define(registry.DefEntry{
	Name: "CubeChordLossDef",
	Key:  "prop_7c601511e0b367e",
	Deps: []registry.EntryLike{
		CubeBeaconRadiusDef,
		CubePotentialErrorDef,
	},
	Const: "cube_chord_loss",
	Type:  "num → (num → (num → real)) → real → num → real",
	Equations: []string{
		"∀k:num. ∀v:(num → (num → real)). ∀t:real. ∀i:num. " +
			"    cube_chord_loss(k, v, t, i) = " +
			"    real_sqrt((‖v(i)‖_2 + t) ^ 2 + " +
			"        cube_beacon_radius(k, v, t, i) ^ 2 - " +
			"        &2 * ‖v(i)‖_2 ^ 2 + " +
			"        &4 * cube_potential_error(k, v, t, i))",
	},
})}

var CubeAverageBoundDef = cubeAverageBoundDefThm{family.Define(registry.DefEntry{
	Name: "CubeAverageBoundDef",
	Key:  "prop_6c55775f55122dc3",
	Deps: []registry.EntryLike{
		CubeChordLossDef,
		CubePotentialErrorDef,
	},
	Const: "cube_average_bound",
	Type:  "num → (num → (num → real)) → real → real",
	Equations: []string{
		"∀k:num. ∀v:(num → (num → real)). ∀t:real. " +
			"    cube_average_bound(k, v, t) = " +
			"    real_sum({i:num | i < k}, " +
			"        λi:num. " +
			"            cube_chord_loss(k, v, t, i) + " +
			"            real_sum({j:num | j < k}, " +
			"                λj:num. " +
			"                    (‖λq:num. v(i, q) - v(j, q)‖_2 + t) ^ 2 - " +
			"                    ‖λq:num. v(i, q) - v(j, q)‖_2 ^ 2 + &2 * (‖λq:num. v(i, q) - v(j, q)‖_2 + t) * (t + cube_chord_loss(k, v, t, i) + cube_chord_loss(k, v, t, j)) + &8 * (cube_potential_error(k, v, t, i) + cube_potential_error(k, v, t, j))))",
	},
})}
