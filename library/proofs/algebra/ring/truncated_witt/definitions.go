package truncated_witt

import (
	"github.com/euc-ai/xugo/library/registry"
)

var WittAdditionDef = wittAdditionDefThm{family.Define(registry.DefEntry{
	Name:  "WittAdditionDef",
	Key:   "prop_a71ff0e82164c45e",
	Deps:  []registry.EntryLike{},
	Const: "witt_addition",
	Type:  "field_ops(A) → num → num → group_ops(num → A) → bool",
	Equations: []string{
		"∀F:field_ops(A). ∀q e:num. ∀G:group_ops(num → A). " +
			"    witt_addition(F, q, e, G) ⇔ " +
			"    abelian_group_on(G) ∧ " +
			"    G.carrier = indexed_functions({i:num | i < e}, λi:num. F.zero, λi:num. F.carrier) ∧ " +
			"    G.one = (λi:num. F.zero) ∧ " +
			"    (∀z:(num → A). " +
			"        z ∈ G.carrier ⇒ " +
			"        monoid_pow(G.mul, G.one, z, q) = " +
			"        (λi:num. COND(i = 0 ∨ e ≤ i, F.zero, monoid_pow(F.mul, F.one, z(i - 1), q)))) ∧ " +
			"    (∀a:A. " +
			"        a ∈ F.carrier ⇒ " +
			"        group_homomorphism(G, " +
			"            G, " +
			"            λz:(num → A). λi:num. F.mul(monoid_pow(F.mul, F.one, a, q ^ i), z(i))))",
	},
})}
