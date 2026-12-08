// definitions.go — Kummer pairs of a curve held by two charts: an
// invertible lattice pair with a trivialization of its n-th power, their
// classes, the group of the classes and its transition maps.

package kummer_pair

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/tate_module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_ideal"
	_ "github.com/euc-ai/xugo/library/proofs/cartesian/pairs"
	_ "github.com/euc-ai/xugo/library/proofs/relations/equivalence"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/curve_degree"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/geometric_curve"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/invertible_lattice_pair"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/lattice_pair"
	_ "github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// KummerPairDef — An invertible lattice pair I with a nonzero function f whose multiples are the n-th power of I.
var KummerPairDef = kummerPairDefThm{family.Define(registry.DefEntry{
	Name:  "KummerPairDef",
	Key:   "prop_4a23ba059e8c4b4d",
	Const: "kummer_pair",
	Type:  "field_ops(A) → set(A) → set(A) → set(A) → num → prod(prod(set(A), set(A)), A) → bool",
	Equations: []string{
		"∀F:field_ops(A). ∀A₀ A₁ A₀₁:set(A). ∀n:num. ∀P:prod(prod(set(A), set(A)), A). " +
			"    kummer_pair(F, A₀, A₁, A₀₁, n, P) ⇔ " +
			"    invertible_lattice_pair(field_ring(F), A₀, A₁, A₀₁, fst(P)) ∧ " +
			"    snd(P) ∈ F.carrier ∧ " +
			"    snd(P) ≠ F.zero ∧ " +
			"    monoid_pow(lattice_pair_mul(field_ring(F), A₀, A₁), (A₀, A₁), fst(P), n) = " +
			"    lattice_pair_scale(F.mul, snd(P), (A₀, A₁))",
	},
	Reading: "The pair of the structure sheaf scaled by f is the trivial pair " +
		"with the generator f, so the equation says f generates the n-th tensor " +
		"power of I on both charts: a trivialization of that power. At n = 0 the " +
		"power is the structure pair and f is a unit of both charts, I arbitrary.",
})}

// KummerPairMultipleDef — Two Kummer pairs are equivalent when one is the other with I scaled by g and f by the n-th power of g.
var KummerPairMultipleDef = kummerPairMultipleDefThm{family.Define(registry.DefEntry{
	Name:  "KummerPairMultipleDef",
	Key:   "prop_3ee3dc458080669c",
	Const: "kummer_pair_multiple",
	Type: "field_ops(A) → " +
		"num → " +
		"prod(prod(set(A), set(A)), A) → " +
		"prod(prod(set(A), set(A)), A) → " +
		"bool",
	Equations: []string{
		"∀F:field_ops(A). ∀n:num. ∀P Q:prod(prod(set(A), set(A)), A). " +
			"    kummer_pair_multiple(F, n, P, Q) ⇔ " +
			"    ∃g:A. " +
			"        g ∈ F.carrier ∧ " +
			"        g ≠ F.zero ∧ " +
			"        fst(Q) = lattice_pair_scale(F.mul, g, fst(P)) ∧ " +
			"        snd(Q) = F.mul(monoid_pow(F.mul, F.one, g, n), snd(P))",
	},
	Reading: "Multiplication by g is an isomorphism from I to " +
		"gI, and it carries the trivialization f of the n-th power to " +
		"gⁿf: the relation is isomorphism of pairs with trivialization.",
})}

// KummerPairClassDef — The class of a Kummer pair.
var KummerPairClassDef = kummerPairClassDefThm{family.Define(registry.DefEntry{
	Name:  "KummerPairClassDef",
	Key:   "prop_b6ab0c2dd7af1111",
	Const: "kummer_pair_class",
	Type: "field_ops(A) → " +
		"num → " +
		"prod(prod(set(A), set(A)), A) → " +
		"set(prod(prod(set(A), set(A)), A))",
	Equations: []string{
		"∀F:field_ops(A). ∀n:num. ∀P:prod(prod(set(A), set(A)), A). " +
			"    kummer_pair_class(F, n, P) = equivalence_class(kummer_pair_multiple(F, n), P)",
	},
	Deps: []registry.EntryLike{KummerPairMultipleDef},
	Reading: "The class is taken among all pairs of the type; a multiple of a " +
		"Kummer pair is a Kummer pair, so the class of one holds only Kummer pairs.",
})}

// KummerPairGroupDef — The group of Kummer pairs of level n, multiplied and inverted componentwise, with the structure pair and the function 1 as identity.
var KummerPairGroupDef = kummerPairGroupDefThm{family.Define(registry.DefEntry{
	Name:  "KummerPairGroupDef",
	Key:   "prop_ed12b3b9c82c0447",
	Const: "kummer_pair_group",
	Type: "field_ops(A) → " +
		"set(A) → " +
		"set(A) → " +
		"set(A) → " +
		"num → " +
		"group_ops(prod(prod(set(A), set(A)), A))",
	Equations: []string{
		"∀F:field_ops(A). ∀A₀ A₁ A₀₁:set(A). ∀n:num. " +
			"    kummer_pair_group(F, A₀, A₁, A₀₁, n) = " +
			"    mk_group(λP:prod(prod(set(A), set(A)), A). λQ:prod(prod(set(A), set(A)), A). " +
			"            (lattice_pair_mul(field_ring(F), A₀, A₁, fst(P), fst(Q)), F.mul(snd(P), snd(Q))), " +
			"        ((A₀, A₁), F.one), " +
			"        λP:prod(prod(set(A), set(A)), A). " +
			"            (lattice_pair_inverse(field_ring(F), A₀, A₁, fst(P)), F.inv(snd(P))), " +
			"        {P:prod(prod(set(A), set(A)), A) | kummer_pair(F, A₀, A₁, A₀₁, n, P)})",
	},
	Deps: []registry.EntryLike{KummerPairDef},
	Reading: "A Kummer pair is an invertible pair I with a unit f such that Iⁿ is the principal " +
		"pair of f, so over a biaffine datum the Kummer pairs form the fiber product of the n-th power " +
		"on invertible pairs and the principal pair map on the units, an abelian group " +
		"(KummerPresentation). The classes of Kummer pairs are its quotient by the principal Kummer pairs.",
})}

// PrincipalKummerPairsDef — The principal Kummer pairs of level n: the principal pair of a unit u with the n-th power of u.
var PrincipalKummerPairsDef = principalKummerPairsDefThm{family.Define(registry.DefEntry{
	Name:  "PrincipalKummerPairsDef",
	Key:   "prop_d738df1f510f461c",
	Const: "principal_kummer_pairs",
	Type:  "field_ops(A) → set(A) → set(A) → num → set(prod(prod(set(A), set(A)), A))",
	Equations: []string{
		"∀F:field_ops(A). ∀A₀ A₁:set(A). ∀n:num. " +
			"    principal_kummer_pairs(F, A₀, A₁, n) = " +
			"    image(λu:A. (lattice_pair_scale(F.mul, u, (A₀, A₁)), monoid_pow(F.mul, F.one, u, n)), " +
			"        F.carrier ∖ {F.zero})",
	},
	Reading: "The pair (u·(A₀, A₁), uⁿ) is the structure pair with its " +
		"trivialization 1 scaled by u, so the principal Kummer pairs are the Kummer pairs " +
		"equivalent to it, and their cosets are the Kummer classes (KummerPresentation).",
})}

// KummerClassGroupDef — The group of classes of Kummer pairs, multiplied and inverted componentwise.
var KummerClassGroupDef = kummerClassGroupDefThm{family.Define(registry.DefEntry{
	Name:  "KummerClassGroupDef",
	Key:   "prop_aea49d53c89cfdae",
	Const: "kummer_class_group",
	Type: "field_ops(A) → " +
		"set(A) → " +
		"set(A) → " +
		"set(A) → " +
		"num → " +
		"group_ops(set(prod(prod(set(A), set(A)), A)))",
	Equations: []string{
		"∀F:field_ops(A). ∀A₀ A₁ A₀₁:set(A). ∀n:num. " +
			"    kummer_class_group(F, A₀, A₁, A₀₁, n) = " +
			"    mk_group(λX:set(prod(prod(set(A), set(A)), A)). λY:set(prod(prod(set(A), set(A)), A)). " +
			"            {(lattice_pair_mul(field_ring(F), A₀, A₁, fst(P), fst(Q)), F.mul(snd(P), snd(Q))) | " +
			"                P:prod(prod(set(A), set(A)), A), " +
			"                Q:prod(prod(set(A), set(A)), A) | " +
			"                P ∈ X ∧ Q ∈ Y}, " +
			"        kummer_pair_class(F, n, ((A₀, A₁), F.one)), " +
			"        λX:set(prod(prod(set(A), set(A)), A)). " +
			"            {(lattice_pair_inverse(field_ring(F), A₀, A₁, fst(P)), F.inv(snd(P))) | " +
			"                P:prod(prod(set(A), set(A)), A) | " +
			"                P ∈ X}, " +
			"        quotient_on({P:prod(prod(set(A), set(A)), A) | kummer_pair(F, A₀, A₁, A₀₁, n, P)}, " +
			"            kummer_pair_multiple(F, n)))",
	},
	Deps: []registry.EntryLike{KummerPairDef, KummerPairMultipleDef, KummerPairClassDef},
	Reading: "The operations are the setwise product and inverse of classes, as " +
		"curve_class_mul and curve_class_inverse are for classes of pairs: the product " +
		"of two classes is a whole class because the scaling factors multiply. This " +
		"group is H¹ of the n-th roots of unity in the model of lattice pairs.",
})}

// KummerTransitionDef — The map of classes that raises I to the l-th power and keeps f, from level l·n to level n.
var KummerTransitionDef = kummerTransitionDefThm{family.Define(registry.DefEntry{
	Name:  "KummerTransitionDef",
	Key:   "prop_ecf7949d273a2fcb",
	Const: "kummer_transition",
	Type: "field_ops(A) → " +
		"set(A) → " +
		"set(A) → " +
		"num → " +
		"num → " +
		"set(prod(prod(set(A), set(A)), A)) → " +
		"set(prod(prod(set(A), set(A)), A))",
	Equations: []string{
		"∀F:field_ops(A). ∀A₀ A₁:set(A). ∀n l:num. ∀X:set(prod(prod(set(A), set(A)), A)). " +
			"    kummer_transition(F, A₀, A₁, n, l, X) = " +
			"    {Q:prod(prod(set(A), set(A)), A) | " +
			"        ∃P:prod(prod(set(A), set(A)), A). " +
			"            P ∈ X ∧ " +
			"            kummer_pair_multiple(F, " +
			"                n, " +
			"                (monoid_pow(lattice_pair_mul(field_ring(F), A₀, A₁), (A₀, A₁), fst(P), l), " +
			"                    snd(P)), " +
			"                Q)}",
	},
	Deps: []registry.EntryLike{KummerPairMultipleDef},
	Reading: "If f trivializes the (l·n)-th power of I it trivializes the n-th power of the l-th " +
		"power of I. The pairs (I^l, f) with (I, f) in one class of level l·n fill only part of a class " +
		"of level n, the scalings by l-th powers, so the value is the class they lie in. It corresponds " +
		"to the map from the (l·n)-th roots of unity to the n-th that raises to the l-th power.",
})}

// KummerPairImageDef — The transport of a pair with trivialization along a map of the field.
var KummerPairImageDef = kummerPairImageDefThm{family.Define(registry.DefEntry{
	Name:  "KummerPairImageDef",
	Key:   "prop_bb49b492db2f3f35",
	Const: "kummer_pair_image",
	Type:  "(A → B) → prod(prod(set(A), set(A)), A) → prod(prod(set(B), set(B)), B)",
	Equations: []string{
		"∀f:(A → B). ∀P:prod(prod(set(A), set(A)), A). " +
			"    kummer_pair_image(f, P) = (lattice_pair_image(f, fst(P)), f(snd(P)))",
	},
	Reading: "The pair goes to the pair of images and the function to its value. " +
		"For a field automorphism that keeps the two charts this carries Kummer pairs " +
		"of level n to Kummer pairs of level n and multiples to multiples, so " +
		"image(kummer_pair_image(f)) is a map of classes. Nothing is asked of f here.",
})}
