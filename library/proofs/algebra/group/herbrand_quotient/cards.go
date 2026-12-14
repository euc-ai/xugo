package herbrand_quotient

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_group/finite_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/finite_group_cohomology"
	"github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	"github.com/euc-ai/xugo/library/registry"
)

var HerbrandQuotient = herbrandQuotientThm{family.Add(registry.ProofEntry{
	Name: "HerbrandQuotient",
	Key:  "prop_bbed7dcfc299bae2",
	Reading: "The cyclic Herbrand quotient is multiplicative in short exact sequences with finite " +
		"cohomology quotients. It equals one on finite modules and has the permutation lattice formula.",
	Deps: []registry.EntryLike{
		finite_group.Lagrange,
		finite_group_cohomology.CyclicGroupCohomology,
		finite_group_cohomology.CyclicPeriodicity,
		group_cohomology.GroupCohomologyLongExact,
	},
	Build: family.Card(Statement{
		Binders: "∀G:group_ops(A). ∀s:A. ∀M:group_ops(B). ∀a:(A → B → B).",
		Hypotheses: []string{
			"herbrand_action(G, s, M, a)",
		},
		Conclusion: "(finite(M.carrier) ⇒ herbrand_quotient(G, s, M, a, &1)) ∧ " +
			"(∀L:group_ops(C). " +
			"∀N:group_ops(D). " +
			"∀b:(A → C → C). " +
			"∀c:(A → D → D). " +
			"∀u:(C → B). " +
			"∀v:(B → D). " +
			"∀r t:real. " +
			"    herbrand_quotient(G, s, L, b, r) ∧ " +
			"    herbrand_quotient(G, s, N, c, t) ∧ " +
			"    group_homomorphism(L, M, u) ∧ " +
			"    group_homomorphism(M, N, v) ∧ " +
			"    injective_on(L.carrier, u) ∧ " +
			"    image(u, L.carrier) = group_kernel(N.one, M.carrier, v) ∧ " +
			"    image(v, M.carrier) = N.carrier ∧ " +
			"    (∀g:A. ∀x:C. g ∈ G.carrier ∧ x ∈ L.carrier ⇒ u(b(g, x)) = a(g, u(x))) ∧ " +
			"    (∀g:A. ∀x:B. g ∈ G.carrier ∧ x ∈ M.carrier ⇒ v(a(g, x)) = c(g, v(x))) ⇒ " +
			"    herbrand_quotient(G, s, M, a, r * t)) ∧ " +
			"(∀X:set(C). ∀t:(A → C → C). " +
			"    finite(X) ∧ group_action(G, X, t) ⇒ " +
			"    herbrand_quotient(G, " +
			"        s, " +
			"        mk_group(λu:(C → int). λv:(C → int). λx:C. u(x) + v(x), " +
			"            λx:C. int_of_num(0), " +
			"            λu:(C → int). λx:C. -u(x), " +
			"            {u:C → int | ∀x:C. x ∉ X ⇒ u(x) = int_of_num(0)}), " +
			"        λg:A. λu:(C → int). λx:C. COND(x ∈ X, u(t(G.inv(g), x)), int_of_num(0)), " +
			"        real_product(image(group_orbit(G, t), X), " +
			"            λO:set(C). real_of_num(card(G.carrier)) / &card(O))))",
	},
		"H20 · §3 · Arith/Herbrand. Join the degree-zero Tate quotient and norm-kernel quotient to "+
			"cyclic cohomology using the connecting maps. Check finiteness along the periodic exact "+
			"sequence and take alternating products of orders. Compute each transitive orbit separately."),
})}
