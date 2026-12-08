// definitions.go — the cohomology of the Galois group of the separable
// closure with values in a module: the cochains that come from a finite
// Galois level.

package galois_cohomology

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/algebraic_closure"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field_automorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/galois_correspondence"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/quasi_closed_field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/roots_of_unity"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/separable_closure"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/chain_complex"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/function_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/group_cohomology"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_real_lift"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	_ "github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SeenAtLevelDef — A cochain of the Galois group of the separable closure is seen at a level L when its value depends only on the restrictions of its arguments to L and every value is fixed by the automorphisms that fix L.
var SeenAtLevelDef = seenAtLevelDefThm{family.Define(registry.DefEntry{
	Name:  "SeenAtLevelDef",
	Key:   "prop_b0d64408c8b77403",
	Const: "seen_at_level",
	Type: "field_ops(A) → " +
		"set(A) → " +
		"set(A) → " +
		"(permutation(A) → B → B) → " +
		"num → " +
		"((num → permutation(A)) → B) → " +
		"bool",
	Equations: []string{
		"∀M:field_ops(A). " +
			"∀K L:set(A). " +
			"∀act:(permutation(A) → B → B). " +
			"∀n:num. " +
			"∀c:((num → permutation(A)) → B). " +
			"    seen_at_level(M, K, L, act, n, c) ⇔ " +
			"    (∀t u:(num → permutation(A)). " +
			"        t ∈ group_tuples(«G», n) ∧ " +
			"        u ∈ group_tuples(«G», n) ∧ " +
			"        (∀j:num. ∀x:A. x ∈ L ⇒ permutation_map(t(j), x) = permutation_map(u(j), x)) ⇒ " +
			"        c(t) = c(u)) ∧ " +
			"    (∀t:(num → permutation(A)). ∀p:permutation(A). " +
			"        p ∈ field_automorphisms(M, L, separable_closure(M, K)) ⇒ act(p, c(t)) = c(t))",
	},
	Reading: "The cochain factors through restriction to L: through the quotient of " +
		"the Galois group by the automorphisms that fix L, which for L Galois over K is " +
		"the Galois group of L over K, with values in the part of the module fixed above L.",
})}

// GaloisCochainsDef — The cochains of the Galois group of the separable closure that are seen at some finite Galois level.
var GaloisCochainsDef = galoisCochainsDefThm{family.Define(registry.DefEntry{
	Name:  "GaloisCochainsDef",
	Key:   "prop_11e0f19ffa5a7d4b",
	Const: "galois_cochains",
	Type: "field_ops(A) → " +
		"set(A) → " +
		"module_ops(C, B) → " +
		"(permutation(A) → B → B) → " +
		"num → " +
		"set((num → permutation(A)) → B)",
	Equations: []string{
		"∀M:field_ops(A). ∀K:set(A). ∀N:module_ops(C, B). ∀act:(permutation(A) → B → B). ∀n:num. " +
			"    galois_cochains(M, K, N, act, n) = " +
			"    {c:((num → permutation(A)) → B) | " +
			"        c ∈ fun_module(N.zero, N.carrier, group_tuples(«G», n)) ∧ " +
			"        (∃L:set(A). " +
			"            subfield(M, L) ∧ K ⊆ L ∧ galois_over(M, K, L) ∧ seen_at_level(M, K, L, act, n, c))}",
	},
	Deps: []registry.EntryLike{SeenAtLevelDef},
	Reading: "No topology on the group is used: being seen at a finite Galois level is continuity " +
		"for the discrete module. As the level grows the cochains seen there form a directed union.",
})}

// GaloisCochainComplexDef — The cochains seen at a finite Galois level, with the operations and the coboundary of the group cochain complex of the Galois group of the separable closure.
var GaloisCochainComplexDef = galoisCochainComplexDefThm{family.Define(registry.DefEntry{
	Name:  "GaloisCochainComplexDef",
	Key:   "prop_441ea07e6a33a9b2",
	Const: "galois_cochain_complex",
	Type: "ring_ops(C) → " +
		"field_ops(A) → " +
		"set(A) → " +
		"module_ops(C, B) → " +
		"(permutation(A) → B → B) → " +
		"complex_ops(C, (num → permutation(A)) → B)",
	Equations: []string{
		"∀R:ring_ops(C). ∀M:field_ops(A). ∀K:set(A). ∀N:module_ops(C, B). ∀act:(permutation(A) → B → B). " +
			"    galois_cochain_complex(R, M, K, N, act) = " +
			"    pack_complex(group_cochain_complex(R, «G», N, act).add, " +
			"        group_cochain_complex(R, «G», N, act).zero, " +
			"        group_cochain_complex(R, «G», N, act).neg, " +
			"        group_cochain_complex(R, «G», N, act).smul, " +
			"        λn:num. galois_cochains(M, K, N, act, n), " +
			"        group_cochain_complex(R, «G», N, act).d)",
	},
	Deps: []registry.EntryLike{GaloisCochainsDef},
	Reading: "Only the terms are cut down from the group cochain complex of the " +
		"abstract group; GaloisCochainComplex shows the result is a cochain complex.",
})}

// GaloisCohomologyDef — The Galois cohomology of a field with values in a module of the Galois group of its separable closure.
var GaloisCohomologyDef = galoisCohomologyDefThm{family.Define(registry.DefEntry{
	Name:  "GaloisCohomologyDef",
	Key:   "prop_3e12ca8c63b24129",
	Const: "galois_cohomology",
	Type: "ring_ops(C) → " +
		"field_ops(A) → " +
		"set(A) → " +
		"module_ops(C, B) → " +
		"(permutation(A) → B → B) → " +
		"num → " +
		"module_ops(C, set((num → permutation(A)) → B))",
	Equations: []string{
		"∀R:ring_ops(C). " +
			"∀M:field_ops(A). " +
			"∀K:set(A). " +
			"∀N:module_ops(C, B). " +
			"∀act:(permutation(A) → B → B). " +
			"∀n:num. " +
			"    galois_cohomology(R, M, K, N, act, n) = " +
			"    cohomology_module(galois_cochain_complex(R, M, K, N, act), n)",
	},
	Deps: []registry.EntryLike{GaloisCochainComplexDef},
	Reading: "A module on the cosets of the coboundaries in the cocycles of the " +
		"cochains from finite levels. The module N need not be discrete: a cochain from a " +
		"finite level takes its values in the members of N fixed above that level. For " +
		"the multiplicative group N is group_integer_module(field_units(restrict_field(M, " +
		"separable_closure(M, K)))) over int_ring with act the map permutation_map.",
})}

// GaloisDiscreteDef — A module of the Galois group of the separable closure is discrete when each of its members is fixed by the automorphisms that fix some finite Galois extension.
var GaloisDiscreteDef = galoisDiscreteDefThm{family.Define(registry.DefEntry{
	Name:  "GaloisDiscreteDef",
	Key:   "prop_499e0c47d82355fc",
	Const: "galois_discrete",
	Type:  "field_ops(A) → set(A) → module_ops(C, B) → (permutation(A) → B → B) → bool",
	Equations: []string{
		"∀M:field_ops(A). ∀K:set(A). ∀N:module_ops(C, B). ∀act:(permutation(A) → B → B). " +
			"    galois_discrete(M, K, N, act) ⇔ " +
			"    (∀x:B. " +
			"        x ∈ N.carrier ⇒ " +
			"        (∃L:set(A). " +
			"            subfield(M, L) ∧ " +
			"            K ⊆ L ∧ " +
			"            galois_over(M, K, L) ∧ " +
			"            (∀p:permutation(A). " +
			"                p ∈ field_automorphisms(M, L, separable_closure(M, K)) ⇒ act(p, x) = x)))",
	},
	Reading: "Continuity of the action for the discrete topology on N and the profinite " +
		"one on the group: the stabilizer of each member is open. A cochain seen at L takes " +
		"its values among the members fixed above L (seen_at_level), so the cochains of a " +
		"module are seen at finite levels however large the module; discreteness is what lets " +
		"the values of a cochain be lifted along a map onto a module (GaloisCochainsShortExact).",
})}
