package wire_geometry

import (
	"github.com/euc-ai/xugo/library/registry"
)

var OccupationCountDef = occupationCountDefThm{family.Define(registry.DefEntry{
	Name:  "OccupationCountDef",
	Key:   "prop_51ffb7bda8e77f8b",
	Deps:  []registry.EntryLike{},
	Const: "occupation_count",
	Type:  "real → num",
	Equations: []string{
		"∀h:real. occupation_count(h) = card(occupation_states(h))",
	},
})}

var CrossingMatricesDef = crossingMatricesDefThm{family.Define(registry.DefEntry{
	Name:  "CrossingMatricesDef",
	Key:   "prop_8c30bb9e9e16760d",
	Deps:  []registry.EntryLike{},
	Const: "crossing_matrices",
	Type:  "num → num → num → num → bool",
	Equations: []string{
		"∀a b p q:num. " +
			"    crossing_matrices(a, b, p, q) ⇔ " +
			"    ∃F G H K:(num → num → num → int). ∀i j k l:num. " +
			"        i < a ∧ k < a ∧ j < b ∧ l < b ⇒ " +
			"        COND(i = k ∧ j = l, int_of_num(1), int_of_num(0)) = " +
			"        (Σ_{s<p} F(i, j, s) * G(k, l, s)) + (Σ_{s<q} H(i, l, s) * K(k, j, s))",
	},
})}

var WireCrossingDef = wireCrossingDefThm{family.Define(registry.DefEntry{
	Name:  "WireCrossingDef",
	Key:   "prop_4fc65ccfb1427678",
	Deps:  []registry.EntryLike{},
	Const: "wire_crossing",
	Type:  "num → (num → num → real) → bool",
	Equations: []string{
		"∀n:num. ∀d:(num → num → real). " +
			"    wire_crossing(n, d) ⇔ " +
			"    ∀x y z w a b c e:num. ∀t u s:real. " +
			"        x < n ∧ " +
			"        y < n ∧ " +
			"        z < n ∧ " +
			"        w < n ∧ " +
			"        a < n ∧ " +
			"        b < n ∧ " +
			"        c < n ∧ " +
			"        e < n ∧ " +
			"        &0 < t ∧ " +
			"        &0 < u ∧ " +
			"        |s| < t ^ 2 + u ^ 2 ⇒ " +
			"        t * d(x, z) + u * d(y, w) ≤ " +
			"        max(t * (d(x, a) + d(z, b)) + " +
			"            u * (d(y, a) + d(w, b)) + " +
			"            real_sqrt(t ^ 2 + u ^ 2 + s) * d(a, b), " +
			"            t * (d(x, c) + d(z, e)) + " +
			"            u * (d(w, c) + d(y, e)) + " +
			"            real_sqrt(t ^ 2 + u ^ 2 - s) * d(c, e))",
	},
})}

var WireFamilyDef = wireFamilyDefThm{family.Define(registry.DefEntry{
	Name: "WireFamilyDef",
	Key:  "prop_1e44bec1976706ce",
	Deps: []registry.EntryLike{
		WireCrossingDef,
	},
	Const: "wire_family",
	Type:  "(num → (num → num → real) → bool) → bool",
	Equations: []string{
		"∀W:(num → (num → num → real) → bool). " +
			"    wire_family(W) ⇔ " +
			"    (∀n:num. ∀d:(num → num → real). " +
			"        W(n, d) ⇒ " +
			"        wire_crossing(n, d) ∧ " +
			"        (∀x y z u v w:num. ∀t:real. " +
			"            x < n ∧ " +
			"            y < n ∧ " +
			"            z < n ∧ " +
			"            u < n ∧ " +
			"            v < n ∧ " +
			"            w < n ∧ " +
			"            &0 ≤ t ∧ " +
			"            t ≤ &1 ∧ " +
			"            d(x,z) = t * d(x,y) ∧ " +
			"            d(z,y) = (&1 - t) * d(x,y) ∧ " +
			"            d(u,w) = t * d(u,v) ∧ " +
			"            d(w,v) = (&1 - t) * d(u,v) ⇒ " +
			"            d(z,w) ≤ (&1 - t) * d(x,u) + t * d(y,v)) ∧ " +
			"        (∀x y z:num. " +
			"            x < n ∧ y < n ∧ z < n ⇒ " +
			"            &0 ≤ d(x, y) ∧ d(x, x) = &0 ∧ d(x, y) = d(y, x) ∧ d(x, z) ≤ d(x, y) + d(y, z)) ∧ " +
			"        (∀m:num. ∀f:(num → num). ∀a:real. " +
			"            &0 < a ∧ (∀i:num. i < m ⇒ f(i) < n) ⇒ W(m, λi j:num. a * d(f(i), f(j)))) ∧ " +
			"        (∀x y:num. ∀t:real. " +
			"            x < n ∧ y < n ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
			"            ∃D:(num → num → real). " +
			"                W(n + 1, D) ∧ " +
			"                (∀i j:num. i < n ∧ j < n ⇒ D(i, j) = d(i, j)) ∧ " +
			"                D(x, n) = t * d(x, y) ∧ " +
			"                D(n, y) = (&1 - t) * d(x, y))) ∧ " +
			"    (∀n:num. ∀d:(num → num → real). " +
			"        (∀e:real. " +
			"            &0 < e ⇒ " +
			"            ∃D:(num → num → real). " +
			"                W(n, D) ∧ (∀i j:num. i < n ∧ j < n ⇒ |d(i, j) - D(i, j)| < e)) ⇒ " +
			"        W(n, d))",
	},
})}

var WireFlatDef = wireFlatDefThm{family.Define(registry.DefEntry{
	Name:  "WireFlatDef",
	Key:   "prop_1f3219c82cee94a2",
	Deps:  []registry.EntryLike{},
	Const: "wire_flat",
	Type:  "(num → (num → num → real) → bool) → bool",
	Equations: []string{
		"∀W:(num → (num → num → real) → bool). " +
			"    wire_flat(W) ⇔ " +
			"    ∀n:num. ∀x:(num → num → real). " +
			"        (∀i:num. i < n ⇒ vec⟨2⟩(real_of_num(0), x(i))) ⇒ " +
			"        W(n, λi:num. λj:num. dist⟨2⟩(x(i), x(j)))",
	},
})}

var MarkedWiresDef = markedWiresDefThm{family.Define(registry.DefEntry{
	Name: "MarkedWiresDef",
	Key:  "prop_e3523ba30925aa38",
	Deps: []registry.EntryLike{
		WireFamilyDef,
	},
	Const: "marked_wires",
	Type: "(num → (num → num → real) → bool) → " +
		"(num → (num → num → real) → (A → num) → bool) → " +
		"bool",
	Equations: []string{
		"∀W:(num → (num → num → real) → bool). ∀C:(num → (num → num → real) → (A → num) → bool). " +
			"    marked_wires(W, C) ⇔ " +
			"    wire_family(W) ∧ " +
			"    (∀n:num. ∀d:(num → num → real). ∀p:(A → num). " +
			"        C(n, d, p) ⇒ " +
			"        W(n, d) ∧ " +
			"        (∀z:A. p(z) < n) ∧ " +
			"        (∀m:num. ∀f:(num → num). ∀u:(A → num). " +
			"            (∀i:num. i < m ⇒ f(i) < n) ∧ (∀z:A. u(z) < m ∧ f(u(z)) = p(z)) ⇒ " +
			"            C(m, λi:num. λj:num. d(f(i), f(j)), u)) ∧ " +
			"        (∀x y:num. ∀t:real. " +
			"            x < n ∧ y < n ∧ &0 ≤ t ∧ t ≤ &1 ⇒ " +
			"            ∃D:(num → num → real). " +
			"                C(n + 1, D, p) ∧ " +
			"                (∀i j:num. i < n ∧ j < n ⇒ D(i, j) = d(i, j)) ∧ " +
			"                D(x, n) = t * d(x, y) ∧ " +
			"                D(n, y) = (&1 - t) * d(x, y))) ∧ " +
			"    (∀n:num. ∀d:(num → num → real). ∀p:(A → num). " +
			"        (∀e:real. " +
			"            &0 < e ⇒ " +
			"            ∃D:(num → num → real). " +
			"                C(n, D, p) ∧ (∀i j:num. i < n ∧ j < n ⇒ |d(i, j) - D(i, j)| < e)) ⇒ " +
			"        C(n, d, p))",
	},
})}
