package strassen_preorder

import (
	"github.com/euc-ai/xugo/library/registry"
)

var StrassenOrderDef = strassenOrderDefThm{family.Define(registry.DefEntry{
	Name:  "StrassenOrderDef",
	Key:   "prop_d08a414b4226d8cd",
	Deps:  []registry.EntryLike{},
	Const: "strassen_order",
	Type:  "set(A) → (A → A → A) → (A → A → A) → A → A → (A → A → bool) → bool",
	Equations: []string{
		"∀M:set(A). ∀a m:(A → A → A). ∀z u:A. ∀r:(A → A → bool). " +
			"    strassen_order(M, a, m, z, u, r) ⇔ " +
			"    comm_monoid_on(M, a, z) ∧ " +
			"    comm_monoid_on(M, m, u) ∧ " +
			"    (∀x:A. " +
			"        x ∈ M ⇒ " +
			"        m(x, z) = z ∧ r(x, x) ∧ (x ≠ z ⇒ r(u, x)) ∧ (∃n:num. r(x, monoid_pow(a, z, u, n)))) ∧ " +
			"    (∀x y t:A. " +
			"        x ∈ M ∧ y ∈ M ∧ t ∈ M ⇒ " +
			"        m(x, a(y, t)) = a(m(x, y), m(x, t)) ∧ " +
			"        r(x, a(x, y)) ∧ " +
			"        (r(x, y) ∧ r(y, t) ⇒ r(x, t)) ∧ " +
			"        (r(x, y) ⇒ r(a(x, t), a(y, t)) ∧ r(m(x, t), m(y, t)))) ∧ " +
			"    (∀i j:num. r(monoid_pow(a, z, u, i), monoid_pow(a, z, u, j)) ⇔ i ≤ j)",
	},
})}

var StrassenCharacterDef = strassenCharacterDefThm{family.Define(registry.DefEntry{
	Name:  "StrassenCharacterDef",
	Key:   "prop_bdb09c890001102f",
	Deps:  []registry.EntryLike{},
	Const: "strassen_character",
	Type:  "set(A) → (A → A → A) → (A → A → A) → A → A → (A → A → bool) → (A → real) → bool",
	Equations: []string{
		"∀M:set(A). ∀a m:(A → A → A). ∀z u:A. ∀r:(A → A → bool). ∀f:(A → real). " +
			"    strassen_character(M, a, m, z, u, r, f) ⇔ " +
			"    f(z) = &0 ∧ " +
			"    f(u) = &1 ∧ " +
			"    (∀x y:A. " +
			"        x ∈ M ∧ y ∈ M ⇒ " +
			"        &0 ≤ f(x) ∧ " +
			"        f(a(x, y)) = f(x) + f(y) ∧ " +
			"        f(m(x, y)) = f(x) * f(y) ∧ " +
			"        (r(x, y) ⇒ f(x) ≤ f(y)))",
	},
})}

var SubexpCopiesDef = subexpCopiesDefThm{family.Define(registry.DefEntry{
	Name:  "SubexpCopiesDef",
	Key:   "prop_dc40bb2c7a618039",
	Deps:  []registry.EntryLike{},
	Const: "subexp_copies",
	Type:  "set(A) → (A → A → A) → (A → A → A) → A → A → (A → A → bool) → A → A → bool",
	Equations: []string{
		"∀M:set(A). ∀a m:(A → A → A). ∀z u:A. ∀r:(A → A → bool). ∀x y:A. " +
			"    subexp_copies(M, a, m, z, u, r, x, y) ⇔ " +
			"    ∀e:real. " +
			"        &0 < e ⇒ " +
			"        ∃N:num. ∀n:num. " +
			"            N ≤ n ⇒ " +
			"            ∃k:num. " +
			"                0 < k ∧ " +
			"                log(&k) ≤ e * &n ∧ " +
			"                r(monoid_pow(m, u, x, n), m(monoid_pow(a, z, u, k), monoid_pow(m, u, y, n)))",
	},
})}
