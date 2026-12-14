package herbrand_quotient

import (
	"github.com/euc-ai/xugo/library/registry"
)

var HerbrandActionDef = herbrandActionDefThm{family.Define(registry.DefEntry{
	Name:  "HerbrandActionDef",
	Key:   "prop_a0f312da3dfab4a4",
	Deps:  []registry.EntryLike{},
	Const: "herbrand_action",
	Type:  "group_ops(A) → A → group_ops(B) → (A → B → B) → bool",
	Equations: []string{
		"∀G:group_ops(A). ∀s:A. ∀M:group_ops(B). ∀a:(A → B → B). " +
			"    herbrand_action(G, s, M, a) ⇔ " +
			"    group_on(G) ∧ " +
			"    finite(G.carrier) ∧ " +
			"    s ∈ G.carrier ∧ " +
			"    cyclic_subgroup(G, s) = G.carrier ∧ " +
			"    abelian_group_on(M) ∧ " +
			"    group_action(G, M.carrier, a) ∧ " +
			"    (∀g:A. g ∈ G.carrier ⇒ group_homomorphism(M, M, a(g)))",
	},
})}

var HerbrandQuotientDef = herbrandQuotientDefThm{family.Define(registry.DefEntry{
	Name: "HerbrandQuotientDef",
	Key:  "prop_123c988cbf73a91b",
	Deps: []registry.EntryLike{
		HerbrandActionDef,
	},
	Const: "herbrand_quotient",
	Type:  "group_ops(A) → A → group_ops(B) → (A → B → B) → real → bool",
	Equations: []string{
		"∀G:group_ops(A). ∀s:A. ∀M:group_ops(B). ∀a:(A → B → B). ∀q:real. " +
			"    herbrand_quotient(G, s, M, a, q) ⇔ " +
			"    herbrand_action(G, s, M, a) ∧ " +
			"    (∃X Y:set(set(B)). " +
			"        X = " +
			"        left_cosets(M.mul, " +
			"            group_invariants(G, M.carrier, a), " +
			"            image(λx:B. module_sum(M.mul, M.one, G.carrier, λg:A. a(g, x)), M.carrier)) ∧ " +
			"        Y = " +
			"        left_cosets(M.mul, " +
			"            {x:B | x ∈ M.carrier ∧ module_sum(M.mul, M.one, G.carrier, λg:A. a(g, x)) = M.one}, " +
			"            image(λx:B. M.mul(a(s, x), M.inv(x)), M.carrier)) ∧ " +
			"        finite(X) ∧ " +
			"        finite(Y) ∧ " +
			"        q = real_of_num(card(X)) / &card(Y))",
	},
})}
