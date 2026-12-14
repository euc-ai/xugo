package tensor_diagonal

import (
	"github.com/euc-ai/xugo/library/registry"
)

var DiagCableAssemblyDef = diagCableAssemblyDefThm{family.Define(registry.DefEntry{
	Name:  "DiagCableAssemblyDef",
	Key:   "prop_60c61f6d6831c822",
	Deps:  []registry.EntryLike{},
	Const: "diag_cable_assembly",
	Type: "(num → bool) → " +
		"(prod(num, num) → prod(num, num)) → " +
		"(num → num) → " +
		"num → " +
		"num → " +
		"(num → num → prod(num, num)) → " +
		"bool",
	Equations: []string{
		"∀V:set(num). " +
			"∀σ:(prod(num, num) → prod(num, num)). " +
			"∀p:(num → num). " +
			"∀L:num. " +
			"∀n:num. " +
			"∀b:(num → num → prod(num, num)). " +
			"    diag_cable_assembly(V, σ, p, L, n, b) ⇔ " +
			"    (∀u:num. u ∈ V ⇒ p(u) < 2 ^ L) ∧ " +
			"    (∀i:num. " +
			"        i < 2 ^ L ⇒ " +
			"        injective_on({j:num | j < L * n}, b(i)) ∧ " +
			"        port_disk(({u:num | u ∈ V ∧ p(u) = i}), " +
			"            port_internal(({u:num | u ∈ V ∧ p(u) = i}), σ), " +
			"            L * n, " +
			"            b(i)) ∧ " +
			"        port_boundary(L * n, b(i)) = " +
			"        {d:prod(num, num) | d ∈ port_darts(({u:num | u ∈ V ∧ p(u) = i})) ∧ p(fst(σ(d))) ≠ i} ∧ " +
			"        (∀j r:num. " +
			"            j < L ∧ r < n ⇒ σ(b(i, j * n + r)) = b(cable_flip(L, j, i), j * n + (n - 1 - r))))",
	},
})}

var SlabDistributionDef = slabDistributionDefThm{family.Define(registry.DefEntry{
	Name:  "SlabDistributionDef",
	Key:   "prop_e30fa688f29ee52a",
	Deps:  []registry.EntryLike{},
	Const: "slab_distribution",
	Type: "(num → bool) → " +
		"(num → bool) → " +
		"(num → num) → " +
		"(num → num → int) → " +
		"(num → int) → " +
		"num → " +
		"(num → num) → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"bool",
	Equations: []string{
		"∀R:set(num). " +
			"∀C:set(num). " +
			"∀p:(num → num). " +
			"∀c:(num → num → int). " +
			"∀e:(num → int). " +
			"∀j:num. " +
			"∀m:(num → num). " +
			"∀h:num. " +
			"∀w:num. " +
			"∀y:(num → num). " +
			"    slab_distribution(R, C, p, c, e, j, m, h, w, y) ⇔ " +
			"    ∃u:(num → num). ∃v:(num → int). " +
			"        (∀a:num. " +
			"            a ∈ C ⇒ " +
			"            v(a) = int_sum({i:num | i ∈ R ∧ p(i) = j}, λi:num. int_of_num(m(i)) * c(i, a))) ∧ " +
			"        image(u, {i:num | i < h}) = {a:num | a ∈ C ∧ v(a) ≠ int_of_num(0)} ∧ " +
			"        (∀i k:num. i < k ∧ k < h ⇒ u(i) < u(k)) ∧ " +
			"        (∀i:num. " +
			"            i < w ⇒ " +
			"            (word_bit(i, nat_sum({i:num | i ∈ R ∧ p(i) = j}, m)) ⇔ y(i) = 1) ∧ " +
			"            (word_bit(i, " +
			"                    word_of_int(w, " +
			"                        int_sum({i:num | i ∈ R ∧ p(i) = j}, " +
			"                            λk:num. int_of_num(m(k)) * e(k)))) ⇔ " +
			"                y(w + i) = 1) ∧ " +
			"            (∀a:num. " +
			"                a < h ⇒ " +
			"                (word_bit(i, u(a)) ⇔ y((2 + 2 * a) * w + i) = 1) ∧ " +
			"                (word_bit(i, word_of_int(w, v(u(a)))) ⇔ y((3 + 2 * a) * w + i) = 1)))",
	},
})}

var SlabSignedCountDef = slabSignedCountDefThm{family.Define(registry.DefEntry{
	Name: "SlabSignedCountDef",
	Key:  "prop_d7d8e5d96c117c6d",
	Deps: []registry.EntryLike{
		SlabDistributionDef,
	},
	Const: "slab_signed_count",
	Type: "(num → bool) → " +
		"(num → bool) → " +
		"(num → num) → " +
		"(num → num → int) → " +
		"(num → int) → " +
		"(num → int) → " +
		"num → " +
		"num → " +
		"num → " +
		"num → " +
		"(num → num) → " +
		"int",
	Equations: []string{
		"∀R:set(num). " +
			"∀C:(num → bool). " +
			"∀p:(num → num). " +
			"∀c:(num → num → int). " +
			"∀e:(num → int). " +
			"∀g:(num → int). " +
			"∀j:num. " +
			"∀h:num. " +
			"∀w:num. " +
			"∀M:num. " +
			"∀y:(num → num). " +
			"    slab_signed_count(R, C, p, c, e, g, j, h, w, M, y) = " +
			"    int_sum({m:num → num | " +
			"            m ∈ " +
			"            indexed_functions({i:num | i ∈ R ∧ p(i) = j}, λi:num. 0, λi:num. {n:num | n ≤ M}) ∧ " +
			"            0 < nat_sum({i:num | i ∈ R ∧ p(i) = j}, m) ∧ " +
			"            nat_sum({i:num | i ∈ R ∧ p(i) = j}, m) ≤ M ∧ " +
			"            slab_distribution(R, C, p, c, e, j, m, h, w, y)}, " +
			"        λm:(num → num). int_product({i:num | i ∈ R ∧ p(i) = j}, λi:num. g(i) ^ m(i)))",
	},
})}
