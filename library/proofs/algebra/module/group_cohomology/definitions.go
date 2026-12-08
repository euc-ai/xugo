// definitions.go — the complex of inhomogeneous cochains of a module of a
// group on one host type, its cohomology, and the pullback of cochains
// along a group map.

package group_cohomology

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group_action"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/submodule"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	_ "github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupTuplesDef — The n-tuples of members of a group, as sequences padded with the identity.
var GroupTuplesDef = groupTuplesDefThm{family.Define(registry.DefEntry{
	Name:  "GroupTuplesDef",
	Key:   "prop_cceebca1cf62ebf1",
	Const: "group_tuples",
	Type:  "group_ops(C) → num → set(num → C)",
	Equations: []string{
		"∀G:group_ops(C). ∀n:num. " +
			"    group_tuples(G, n) = " +
			"    {t:(num → C) | (∀i:num. i < n ⇒ t(i) ∈ G.carrier) ∧ (∀i:num. n ≤ i ⇒ t(i) = G.one)}",
	},
	Reading: "One sequence for each n-tuple, so a function on tuples is a function on " +
		"these sequences. At n = 0 the only tuple is the constant sequence of the identity.",
})}

// GroupTupleFaceDef — The i-th face of an (n+1)-tuple: two neighbours multiplied, or the last entry dropped.
var GroupTupleFaceDef = groupTupleFaceDefThm{family.Define(registry.DefEntry{
	Name:  "GroupTupleFaceDef",
	Key:   "prop_173996cfac258212",
	Const: "group_tuple_face",
	Type:  "group_ops(C) → num → num → (num → C) → num → C",
	Equations: []string{
		"∀G:group_ops(C). ∀n i:num. ∀t:(num → C). ∀j:num. " +
			"    group_tuple_face(G, n, i, t, j) = " +
			"    COND(j < i, t(j), COND(i < n, COND(j = i, G.mul(t(i), t(i + 1)), t(j + 1)), G.one))",
	},
	Reading: "For i < n the entries at i and i + 1 of t are replaced by " +
		"their product and the later ones move down; at i = n the entry at n is " +
		"replaced by the identity. Either way an (n+1)-tuple gives an n-tuple.",
})}

// GroupCoboundaryDef — The coboundary of an inhomogeneous n-cochain, read at one (n+1)-tuple.
var GroupCoboundaryDef = groupCoboundaryDefThm{family.Define(registry.DefEntry{
	Name:  "GroupCoboundaryDef",
	Key:   "prop_bc7c0b3045d6e197",
	Const: "group_coboundary",
	Type: "ring_ops(A) → " +
		"group_ops(C) → " +
		"module_ops(A, B) → " +
		"(C → B → B) → " +
		"num → " +
		"((num → C) → B) → " +
		"(num → C) → " +
		"B",
	Equations: []string{
		"∀R:ring_ops(A). " +
			"∀G:group_ops(C). " +
			"∀M:module_ops(A, B). " +
			"∀act:(C → B → B). " +
			"∀n:num. " +
			"∀c:((num → C) → B). " +
			"∀t:(num → C). " +
			"    group_coboundary(R, G, M, act, n, c, t) = " +
			"    COND(t ∈ group_tuples(G, n + 1), " +
			"        M.add(act(t(0), c(tuple_drop(1, t))), " +
			"            module_sum(M.add, " +
			"                M.zero, " +
			"                {i:num | i ≤ n}, " +
			"                λi:num. " +
			"                    M.smul(alternating_sign(R.one, R.neg, i + 1), " +
			"                        c(group_tuple_face(G, n, i, t))))), " +
			"        M.zero)",
	},
	Deps: []registry.EntryLike{GroupTuplesDef, GroupTupleFaceDef},
	Reading: "On a tuple (g₀, …, gₙ) the value is g₀·c(g₁, …, gₙ) plus the sum over i " +
		"≤ n of (−1)^(i+1) times c at the i-th face. The ring enters only through the signs. " +
		"Off the (n+1)-tuples the value is zero, which keeps the coboundary in the cochains.",
})}

// GroupCochainComplexDef — The complex of inhomogeneous cochains of a group with values in a module it acts on.
var GroupCochainComplexDef = groupCochainComplexDefThm{family.Define(registry.DefEntry{
	Name:  "GroupCochainComplexDef",
	Key:   "prop_2cf5e3ba7280df33",
	Const: "group_cochain_complex",
	Type: "ring_ops(A) → " +
		"group_ops(C) → " +
		"module_ops(A, B) → " +
		"(C → B → B) → " +
		"complex_ops(A, (num → C) → B)",
	Equations: []string{
		"∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). " +
			"    group_cochain_complex(R, G, M, act) = " +
			"    pack_complex(fun_add⟨D:num → C⟩(M.add), " +
			"        fun_zero⟨D:num → C⟩(M.zero), " +
			"        fun_neg⟨D:num → C⟩(M.neg), " +
			"        fun_smul⟨D:num → C⟩(M.smul), " +
			"        λn:num. fun_module(M.zero, M.carrier, group_tuples(G, n)), " +
			"        λn:num. group_coboundary(R, G, M, act, n))",
	},
	Deps: []registry.EntryLike{GroupTuplesDef, GroupCoboundaryDef},
	Reading: "Every degree lives in the one host type of functions on sequences of group " +
		"members. The n-cochains are the functions with values in the module that vanish off " +
		"the n-tuples, so the module of degree n is function_module(M, group_tuples(G, n)); " +
		"the 0-cochains are the functions supported at the one 0-tuple, a copy of the module. " +
		"For a subgroup H the complex of H is the one of restrict_group(G, H).",
})}

// GroupCohomologyDef — The cohomology of a group with values in a module, as a module.
var GroupCohomologyDef = groupCohomologyDefThm{family.Define(registry.DefEntry{
	Name:  "GroupCohomologyDef",
	Key:   "prop_a5dfdf23639ee5db",
	Const: "group_cohomology",
	Type: "ring_ops(A) → " +
		"group_ops(C) → " +
		"module_ops(A, B) → " +
		"(C → B → B) → " +
		"num → " +
		"module_ops(A, set((num → C) → B))",
	Equations: []string{
		"∀R:ring_ops(A). ∀G:group_ops(C). ∀M:module_ops(A, B). ∀act:(C → B → B). ∀n:num. " +
			"    group_cohomology(R, G, M, act, n) = cohomology_module(group_cochain_complex(R, G, M, act), n)",
	},
	Deps: []registry.EntryLike{GroupCochainComplexDef},
	Reading: "Its carrier is cohomology(group_cochain_complex(R, G, M, act), n), " +
		"the cosets of the coboundaries in the cocycles, and its zero is the set of " +
		"coboundaries. The cohomology vanishes in degree n exactly when the cocycles of " +
		"degree n are the coboundaries, which is how the vanishing theorems are stated.",
})}

// GroupCochainPullbackDef — A cochain of one group read on the tuples of another through a map of groups.
var GroupCochainPullbackDef = groupCochainPullbackDefThm{family.Define(registry.DefEntry{
	Name:  "GroupCochainPullbackDef",
	Key:   "prop_7200097855743f2b",
	Const: "group_cochain_pullback",
	Type:  "group_ops(D) → module_ops(A, B) → (D → C) → num → ((num → C) → B) → (num → D) → B",
	Equations: []string{
		"∀H:group_ops(D). ∀M:module_ops(A, B). ∀f:(D → C). ∀n:num. ∀c:((num → C) → B). ∀t:(num → D). " +
			"    group_cochain_pullback(H, M, f, n, c, t) = " +
			"    COND(t ∈ group_tuples(H, n), c(λj:num. f(t(j))), M.zero)",
	},
	Deps: []registry.EntryLike{GroupTuplesDef},
	Reading: "H is the group whose tuples the result is read on and f a homomorphism from " +
		"it; the module enters only through its zero, the value off the tuples of H. Along the " +
		"inclusion of a subgroup, f the identity map and H its restrict_group, this is " +
		"restriction; along coset_map(G.mul, N) from G to quotient_group(G, N) it is inflation.",
})}
