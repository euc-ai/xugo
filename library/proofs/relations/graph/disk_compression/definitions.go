package disk_compression

import (
	"github.com/euc-ai/xugo/library/registry"
)

var DiskDyadicDef = diskDyadicDefThm{family.Define(registry.DefEntry{
	Name:  "DiskDyadicDef",
	Key:   "prop_e1615a14ceeaaccc",
	Deps:  []registry.EntryLike{},
	Const: "disk_dyadic",
	Type:  "num → real → bool",
	Equations: []string{
		"∀h:num. ∀x:real. disk_dyadic(h, x) ⇔ integer(&2 ^ h * x) ∧ |x| ≤ &2 ^ h",
	},
})}

var DiskNearDef = diskNearDefThm{family.Define(registry.DefEntry{
	Name:  "DiskNearDef",
	Key:   "prop_b80927c10b820297",
	Deps:  []registry.EntryLike{},
	Const: "disk_near",
	Type:  "num → real → real → real → bool",
	Equations: []string{
		"∀h:num. ∀e:real. ∀x:real. ∀y:real. " +
			"    disk_near(h, e, x, y) ⇔ ∃z:real. integer(z) ∧ |x - y - &2 ^ h * z| ≤ e",
	},
})}

var DiskCrossDef = diskCrossDefThm{family.Define(registry.DefEntry{
	Name:  "DiskCrossDef",
	Key:   "prop_bfc88f006da95c8",
	Deps:  []registry.EntryLike{},
	Const: "disk_cross",
	Type:  "(num → num) → real",
	Equations: []string{
		"∀x:(num → num). disk_cross(x) = COND(x(0) = x(2) ∧ x(1) = x(3), &1, &0)",
	},
})}

var DiskGridDef = diskGridDefThm{family.Define(registry.DefEntry{
	Name:  "DiskGridDef",
	Key:   "prop_4a97870c44bbd844",
	Deps:  []registry.EntryLike{},
	Const: "disk_grid",
	Type:  "num → num → (num → num → num → num → real) → (num → num) → real",
	Equations: []string{
		"∀a:num. ∀b:num. ∀f:(num → num → num → num → real). ∀x:(num → num). " +
			"    disk_grid(a, b, f, x) = " +
			"    real_sum(indexed_functions({i:num | i < 4}, " +
			"            λi:num. 0, " +
			"            λi:num. {j:num | j < 2 ^ COND(rem(i, 2) = 0, a, b)}), " +
			"        λy:(num → num). " +
			"            real_product({i:num | i < 4}, λi:num. f(i, x(i), y(rem(i + 3, 4)), y(i))))",
	},
})}

var DiskCrossingRuleDef = diskCrossingRuleDefThm{family.Define(registry.DefEntry{
	Name: "DiskCrossingRuleDef",
	Key:  "prop_9376d8a41d31f212",
	Deps: []registry.EntryLike{
		DiskCrossDef,
		DiskDyadicDef,
		DiskGridDef,
		DiskNearDef,
	},
	Const: "disk_crossing_rule",
	Type:  "bool",
	Equations: []string{
		"disk_crossing_rule ⇔ " +
			"∀A D:num. " +
			"    0 < A ∧ 0 < D ⇒ " +
			"    ∃C N:num. ∀w:num. " +
			"        N ≤ w ⇒ " +
			"        ∃m:num. ∃a b:(num → num). ∃f:(num → num → num → num → num → real). " +
			"            m ^ D ≤ 2 ^ w ∧ " +
			"            (∀j:num. " +
			"                j < m ⇒ " +
			"                a(j) + b(j) ≤ w ∧ (∀i x u v:num. disk_dyadic(C * w, f(j, i, x, u, v)))) ∧ " +
			"            (∀x:(num → num). " +
			"                (∀i:num. i < 4 ⇒ x(i) < 2 ^ w) ⇒ " +
			"                disk_near(A * w, " +
			"                    real_of_num(1) / &2 ^ (A * w), " +
			"                    disk_cross(x), " +
			"                    real_sum({j:num | j < m}, λj:num. disk_grid(a(j), b(j), f(j), x))))",
	},
})}

var DiskBoundaryValueDef = diskBoundaryValueDefThm{family.Define(registry.DefEntry{
	Name:  "DiskBoundaryValueDef",
	Key:   "prop_6192d6f1988bf626",
	Deps:  []registry.EntryLike{},
	Const: "disk_boundary_value",
	Type: "(num → bool) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"num → " +
		"(num → prod(num, num)) → " +
		"num → " +
		"(num → (num → num) → int) → " +
		"(num → num) → " +
		"int",
	Equations: []string{
		"∀V:(num → bool). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀n:num. " +
			"∀b:(num → prod(num, num)). " +
			"∀w:num. " +
			"∀f:(num → (num → num) → int). " +
			"∀x:(num → num). " +
			"    disk_boundary_value(V, σ, n, b, w, f, x) = " +
			"    port_contract(V, σ, 2 ^ w, f, λd:prod(num, num). nat_sum({i:num | i < n ∧ b(i) = d}, x))",
	},
})}

var DiskPieceDef = diskPieceDefThm{family.Define(registry.DefEntry{
	Name: "DiskPieceDef",
	Key:  "prop_ef5584cd20573fa3",
	Deps: []registry.EntryLike{
		DiskBoundaryValueDef,
	},
	Const: "disk_piece",
	Type:  "num → num → num → ((num → num) → int) → bool",
	Equations: []string{
		"∀m:num. ∀n:num. ∀w:num. ∀f:((num → num) → int). " +
			"    disk_piece(m, n, w, f) ⇔ " +
			"    ∃V:set(num). " +
			"    ∃σ:(prod(num, num) → prod(num, num)). " +
			"    ∃b:(num → prod(num, num)). " +
			"    ∃g:(num → (num → num) → int). " +
			"        port_map_on(V, σ) ∧ " +
			"        card(V) ≤ m ∧ " +
			"        injective_on({i:num | i < n}, b) ∧ " +
			"        port_boundary(n, b) ⊆ port_open(V, σ) ∧ " +
			"        port_disk(V, σ, n, b) ∧ " +
			"        f = disk_boundary_value(V, σ, n, b, w, g)",
	},
})}

var PolygonLoadDef = polygonLoadDefThm{family.Define(registry.DefEntry{
	Name:  "PolygonLoadDef",
	Key:   "prop_544afdf5cb2d2b29",
	Deps:  []registry.EntryLike{},
	Const: "polygon_load",
	Type:  "num → (prod(num, num) → num) → num → num",
	Equations: []string{
		"∀N:num. ∀u:(prod(num, num) → num). ∀i:num. " +
			"    polygon_load(N, u, i) = nat_sum({j:num | j < N}, λj:num. u((i, j)))",
	},
})}

var PolygonEnergyDef = polygonEnergyDefThm{family.Define(registry.DefEntry{
	Name:  "PolygonEnergyDef",
	Key:   "prop_4fd8f70ee914883d",
	Deps:  []registry.EntryLike{},
	Const: "polygon_energy",
	Type:  "num → (prod(num, num) → num) → num",
	Equations: []string{
		"∀N:num. ∀u:(prod(num, num) → num). " +
			"    polygon_energy(N, u) = " +
			"    nat_sum({i:num | i < N}, " +
			"        λi:num. nat_sum({j:num | i < j ∧ j < N}, λj:num. u((i, j)) * (j - i) * (N - (j - i))))",
	},
})}

var PolygonValueDef = polygonValueDefThm{family.Define(registry.DefEntry{
	Name:  "PolygonValueDef",
	Key:   "prop_ec81abc553ceda00",
	Deps:  []registry.EntryLike{},
	Const: "polygon_value",
	Type: "num → " +
		"num → " +
		"num → " +
		"(prod(num, num) → num) → " +
		"(num → num → (num → num) → real) → " +
		"(num → num) → " +
		"real",
	Equations: []string{
		"∀N:num. " +
			"∀s:num. " +
			"∀w:num. " +
			"∀u:(prod(num, num) → num). " +
			"∀g:(num → num → (num → num) → real). " +
			"∀x:(num → num). " +
			"    polygon_value(N, s, w, u, g, x) = " +
			"    real_sum({a:prod(num, num) → num | " +
			"            a ∈ " +
			"            indexed_functions(set_cross({i:num | i < N}, {i:num | i < N}), " +
			"                λp:prod(num, num). 0, " +
			"                λp:prod(num, num). {z:num | z < 2 ^ u(p)}) ∧ " +
			"            (∀i j:num. i < N ∧ j < N ⇒ a((i, j)) = a((j, i)))}, " +
			"        λa:(prod(num, num) → num). " +
			"            real_product({i:num | i < N}, λi:num. g(i, COND(i < s, x(i), 0), λj:num. a((i, j)))))",
	},
})}

var PolygonStraightDef = polygonStraightDefThm{family.Define(registry.DefEntry{
	Name:  "PolygonStraightDef",
	Key:   "prop_80dc85231e58123d",
	Deps:  []registry.EntryLike{},
	Const: "polygon_straight",
	Type:  "num → num → (prod(num, num) → num) → bool",
	Equations: []string{
		"∀N:num. ∀k:num. ∀u:(prod(num, num) → num). " +
			"    polygon_straight(N, k, u) ⇔ " +
			"    ∀a b c d:num. a < b ∧ b < c ∧ c < d ∧ d < N ⇒ u((a, c)) < k ∨ u((b, d)) < k",
	},
})}

var DiskBoundedPieceDef = diskBoundedPieceDefThm{family.Define(registry.DefEntry{
	Name: "DiskBoundedPieceDef",
	Key:  "prop_8f1711545cb8c623",
	Deps: []registry.EntryLike{
		DiskBoundaryValueDef,
	},
	Const: "disk_bounded_piece",
	Type:  "num → num → num → ((num → num) → int) → bool",
	Equations: []string{
		"∀s:num. ∀w:num. ∀h:num. ∀F:((num → num) → int). " +
			"    disk_bounded_piece(s, w, h, F) ⇔ " +
			"    ∃V:set(num). " +
			"    ∃σ:(prod(num, num) → prod(num, num)). " +
			"    ∃b:(num → prod(num, num)). " +
			"    ∃f:(num → (num → num) → int). " +
			"        port_map_on(V, σ) ∧ " +
			"        card(V) ≤ 3 * s ∧ " +
			"        injective_on({i:num | i < s}, b) ∧ " +
			"        port_boundary(s, b) ⊆ port_open(V, σ) ∧ " +
			"        port_disk(V, σ, s, b) ∧ " +
			"        (∀v:num. ∀x:(num → num). v ∈ V ⇒ |f(v, x)| ≤ int_of_num(2 ^ h)) ∧ " +
			"        (∀x:(num → num). " +
			"            F(x) = " +
			"            COND(∀i:num. i < s ⇒ x(i) < 2 ^ w, " +
			"                disk_boundary_value(V, σ, s, b, h, f, x), " +
			"                int_of_num(0)))",
	},
})}

var DiskSlabDef = diskSlabDefThm{family.Define(registry.DefEntry{
	Name: "DiskSlabDef",
	Key:  "prop_9a2bf71f70cf498f",
	Deps: []registry.EntryLike{
		DiskBoundaryValueDef,
	},
	Const: "disk_slab",
	Type:  "num → num → num → ((num → num) → int) → bool",
	Equations: []string{
		"∀K:num. ∀s:num. ∀w:num. ∀F:((num → num) → int). " +
			"    disk_slab(K, s, w, F) ⇔ " +
			"    ∃V:set(num). " +
			"    ∃σ:(prod(num, num) → prod(num, num)). " +
			"    ∃b:(num → prod(num, num)). " +
			"    ∃f:(num → (num → num) → int). " +
			"        port_map_on(V, σ) ∧ " +
			"        card(V) ≤ K ∧ " +
			"        graph_connected(V, port_simple(σ)) ∧ " +
			"        0 < s ∧ " +
			"        injective_on({i:num | i < s}, b) ∧ " +
			"        port_boundary(s, b) ⊆ port_open(V, σ) ∧ " +
			"        port_disk(V, σ, s, b) ∧ " +
			"        (∀v:num. ∀x:(num → num). v ∈ V ⇒ |f(v, x)| ≤ int_of_num(2 ^ w)) ∧ " +
			"        F = disk_boundary_value(V, σ, s, b, w, f)",
	},
})}

var DiskRecordsDef = diskRecordsDefThm{family.Define(registry.DefEntry{
	Name:  "DiskRecordsDef",
	Key:   "prop_1619658342abbdbc",
	Deps:  []registry.EntryLike{},
	Const: "disk_records",
	Type: "num → " +
		"num → " +
		"num → " +
		"(num → bool) → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num → int) → " +
		"(num → num → int) → " +
		"(num → num → num → int) → " +
		"(num → num → num → int) → " +
		"(num → num → num → int) → " +
		"bool",
	Equations: []string{
		"∀W:num. " +
			"∀H:num. " +
			"∀d:num. " +
			"∀I:set(num). " +
			"∀s:(num → num). " +
			"∀r:(num → num). " +
			"∀e:(num → num → int). " +
			"∀g:(num → num → int). " +
			"∀u:(num → num → num → int). " +
			"∀v:(num → num → num → int). " +
			"∀c:(num → num → num → int). " +
			"    disk_records(W, H, d, I, s, r, e, g, u, v, c) ⇔ " +
			"    d ≤ H ∧ " +
			"    (∀i:num. " +
			"        i ∈ I ⇒ " +
			"        s(i) ≤ 2 ^ W ∧ " +
			"        r(i) ≤ 2 ^ W ∧ " +
			"        (∀j:num. " +
			"            j < r(i) ⇒ " +
			"            |g(i, j)| ≤ int_of_num(1) ∧ " +
			"            |e(i, j)| ≤ int_of_num(2 ^ H) ∧ " +
			"            (∀k:num. " +
			"                |c(i, j, k)| ≤ int_of_num(2 ^ H) ∧ " +
			"                |u(i, j, k)| ≤ int_of_num(1) ∧ " +
			"                |v(i, j, k)| ≤ int_of_num(1)) ∧ " +
			"            card({k:num | k < 2 ^ W ∧ u(i, j, k) ≠ int_of_num(0)}) + " +
			"            card({k:num | k < 2 * s(i) ∧ v(i, j, k) ≠ int_of_num(0)}) ≤ " +
			"            H))",
	},
})}

var DiskRecordSumDef = diskRecordSumDefThm{family.Define(registry.DefEntry{
	Name:  "DiskRecordSumDef",
	Key:   "prop_fb3c7e3349ea2ff",
	Deps:  []registry.EntryLike{},
	Const: "disk_record_sum",
	Type:  "(num → bool) → (num → num) → (num → num) → (num → num → num) → (num → num → int) → int",
	Equations: []string{
		"∀J:(num → bool). ∀a:(num → num). ∀r:(num → num). ∀m:(num → num → num). ∀f:(num → num → int). " +
			"    disk_record_sum(J, a, r, m, f) = " +
			"    int_sum(J, λi:num. int_sum({j:num | j < r(a(i))}, λj:num. int_of_num(m(i, j)) * f(a(i), j)))",
	},
})}

var DiskAttachedDef = diskAttachedDefThm{family.Define(registry.DefEntry{
	Name:  "DiskAttachedDef",
	Key:   "prop_5b4a7aa7d1085725",
	Deps:  []registry.EntryLike{},
	Const: "disk_attached",
	Type: "num → " +
		"num → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num → num → int) → " +
		"(num → num → num → int) → " +
		"(num → bool) → " +
		"(num → num) → " +
		"(num → num → num) → " +
		"(num → num → num) → " +
		"bool",
	Equations: []string{
		"∀W:num. " +
			"∀M:num. " +
			"∀s:(num → num). " +
			"∀r:(num → num). " +
			"∀u:(num → num → num → int). " +
			"∀v:(num → num → num → int). " +
			"∀J:set(num). " +
			"∀a:(num → num). " +
			"∀x:(num → num → num). " +
			"∀m:(num → num → num). " +
			"    disk_attached(W, M, s, r, u, v, J, a, x, m) ⇔ " +
			"    m ∈ " +
			"    indexed_functions(J, " +
			"        λi:num. λj:num. 0, " +
			"        λi:num. indexed_functions({j:num | j < r(a(i))}, λj:num. 0, λj:num. {h:num | h ≤ M})) ∧ " +
			"    nat_sum(J, λi:num. nat_sum({j:num | j < r(a(i))}, m(i))) ≤ M ∧ " +
			"    (∀i:num. " +
			"        i ∈ J ⇒ " +
			"        (∀k:num. " +
			"            k < 2 ^ W ⇒ " +
			"            int_sum({j:num | j < r(a(i))}, λj:num. int_of_num(m(i, j)) * u(a(i), j, k)) = " +
			"            int_of_num(0)) ∧ " +
			"        (∀k:num. " +
			"            k < 2 * s(a(i)) ⇒ " +
			"            int_sum({j:num | j < r(a(i))}, λj:num. int_of_num(m(i, j)) * v(a(i), j, k)) = " +
			"            int_of_num(bit_value(rem(k, 2) = x(i, div(k, 2))))))",
	},
})}

var PolygonWebDef = polygonWebDefThm{family.Define(registry.DefEntry{
	Name: "PolygonWebDef",
	Key:  "prop_a79e3d33fdf92cd",
	Deps: []registry.EntryLike{
		DiskDyadicDef,
		PolygonLoadDef,
	},
	Const: "polygon_web",
	Type: "num → " +
		"num → " +
		"num → " +
		"(prod(num, num) → num) → " +
		"(num → num → (num → num) → real) → " +
		"num → " +
		"bool",
	Equations: []string{
		"∀N:num. ∀s:num. ∀w:num. ∀u:(prod(num, num) → num). ∀g:(num → num → (num → num) → real). ∀C:num. " +
			"    polygon_web(N, s, w, u, g, C) ⇔ " +
			"    0 < s ∧ " +
			"    s ≤ N ∧ " +
			"    (∀i:num. " +
			"        i < N ⇒ " +
			"        polygon_load(N, u, i) ≤ 32 * w ∧ " +
			"        u((i, i)) = 0 ∧ " +
			"        (∀j:num. j < N ⇒ u((i, j)) = u((j, i))) ∧ " +
			"        (∀z:num. ∀v:(num → num). disk_dyadic(C * w, g(i, z, v))))",
	},
})}

var DiskBatchDef = diskBatchDefThm{family.Define(registry.DefEntry{
	Name: "DiskBatchDef",
	Key:  "prop_afcbd1c9a9f2430f",
	Deps: []registry.EntryLike{
		DiskSlabDef,
	},
	Const: "disk_batch",
	Type:  "num → num → (num → bool) → (num → num) → (num → (num → num) → int) → bool",
	Equations: []string{
		"∀K:num. ∀w:num. ∀I:set(num). ∀s:(num → num). ∀F:(num → (num → num) → int). " +
			"    disk_batch(K, w, I, s, F) ⇔ finite(I) ∧ (∀i:num. i ∈ I ⇒ disk_slab(K, s(i), w, F(i)))",
	},
})}

var DiskBundleDef = diskBundleDefThm{family.Define(registry.DefEntry{
	Name: "DiskBundleDef",
	Key:  "prop_b1f04b6cd683d0e4",
	Deps: []registry.EntryLike{
		DiskAttachedDef,
		DiskRecordSumDef,
	},
	Const: "disk_bundle",
	Type: "num → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"(num → num) → " +
		"(num → num → int) → " +
		"(num → num → int) → " +
		"(num → num → num → int) → " +
		"(num → num → num → int) → " +
		"(num → num → num → int) → " +
		"(num → int) → " +
		"(num → int) → " +
		"(num → bool) → " +
		"(num → num) → " +
		"(num → num → num) → " +
		"int → " +
		"real",
	Equations: []string{
		"∀W:num. " +
			"∀M:num. " +
			"∀D:num. " +
			"∀d:num. " +
			"∀s:(num → num). " +
			"∀r:(num → num). " +
			"∀e:(num → num → int). " +
			"∀g:(num → num → int). " +
			"∀u:(num → num → num → int). " +
			"∀v:(num → num → num → int). " +
			"∀c:(num → num → num → int). " +
			"∀l:(num → int). " +
			"∀h:(num → int). " +
			"∀J:(num → bool). " +
			"∀a:(num → num). " +
			"∀x:(num → num → num). " +
			"∀b:int. " +
			"    disk_bundle(W, M, D, d, s, r, e, g, u, v, c, l, h, J, a, x, b) = " +
			"    real_sum({m:num → num → num | " +
			"            disk_attached(W, M, s, r, u, v, J, a, x, m) ∧ " +
			"            -int_of_num(D) ≤ b + disk_record_sum(J, a, r, m, e) ∧ " +
			"            b + disk_record_sum(J, a, r, m, e) ≤ int_of_num(0) ∧ " +
			"            (∀k:num. " +
			"                k < d ⇒ " +
			"                b * l(k) + disk_record_sum(J, a, r, m, λi:num. λj:num. c(i, j, k)) ≤ h(k))}, " +
			"        λm:(num → num → num). " +
			"            real_zpow(real_of_num(2), b + disk_record_sum(J, a, r, m, e)) * " +
			"            real_of_int(int_product(J, " +
			"                    λi:num. int_product({j:num | j < r(a(i))}, λj:num. g(a(i), j) ^ m(i, j)))))",
	},
})}
