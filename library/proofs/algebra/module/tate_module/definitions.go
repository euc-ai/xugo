// definitions.go — an abelian group as a module over the integers, and the
// ℓ-adic Tate module: the inverse limit of the ℓ^k-torsion under the ℓ-th
// power, a module over the ℓ-adic integers, with the map a homomorphism
// of groups induces on it.

package tate_module

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group_isomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/derived_limit"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/linear_determinant"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/linear_independence"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_homomorphism"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/module/module_record"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/adic_integers"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	_ "github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	_ "github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	_ "github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	_ "github.com/euc-ai/xugo/library/proofs/sets/functions"
	_ "github.com/euc-ai/xugo/library/proofs/vector/determinant"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupIntegerModuleDef — A group read as a module over the integers: an integer acts by the power.
var GroupIntegerModuleDef = groupIntegerModuleDefThm{family.Define(registry.DefEntry{
	Name:  "GroupIntegerModuleDef",
	Key:   "prop_e87442ff20145099",
	Const: "group_integer_module",
	Type:  "group_ops(A) → module_ops(int, A)",
	Equations: []string{
		"∀G:group_ops(A). " +
			"    group_integer_module(G) = " +
			"    mk_module(G.mul, " +
			"        G.one, " +
			"        G.inv, " +
			"        λz:int. λx:A. " +
			"            COND(0 ≤ z, " +
			"                monoid_pow(G.mul, G.one, x, num_of_int(z)), " +
			"                G.inv(monoid_pow(G.mul, G.one, x, num_of_int(-z)))), " +
			"        G.carrier)",
	},
	Reading: "The group is written multiplicatively, so the module's sum is the product, " +
		"its zero the unit, and z acts as the z-th power, the inverse of the (−z)-th for " +
		"negative z. It is a module over the ring of integers exactly when the group is abelian.",
})}

// TateModuleDef — The ℓ-adic Tate module of a group: the inverse limit of its ℓ^k-torsion under the ℓ-th power.
var TateModuleDef = tateModuleDefThm{family.Define(registry.DefEntry{
	Name:  "TateModuleDef",
	Key:   "prop_ce608476353b0ff9",
	Const: "tate_module",
	Type:  "group_ops(A) → num → module_ops(num → int, num → A)",
	Equations: []string{
		"∀G:group_ops(A). ∀l:num. " +
			"    tate_module(G, l) = " +
			"    adic_limit_module( " +
			"        λk:num. restrict_module(group_integer_module(G), group_torsion(G, l ^ k)), " +
			"        λk:num. λx:A. monoid_pow(G.mul, G.one, x, l))",
	},
	Deps: []registry.EntryLike{GroupIntegerModuleDef},
	Reading: "A member is a sequence s with s(k) in the ℓ^k-torsion and s(k) the " +
		"ℓ-th power of s(k + 1); its term at 0 is the unit. The sum is the coordinatewise " +
		"product, and a residue sequence a acts by raising s(k) to the power a(k). For an " +
		"abelian group and ℓ ≥ 1 it is a module over adic_integer_ring(ℓ).",
})}

// TateModuleMapDef — The map of sequences a map of groups induces, applied coordinate by coordinate.
var TateModuleMapDef = tateModuleMapDefThm{family.Define(registry.DefEntry{
	Name:  "TateModuleMapDef",
	Key:   "prop_cea805d634b34ed6",
	Const: "tate_module_map",
	Type:  "(A → B) → (num → A) → num → B",
	Equations: []string{
		"∀ψ:(A → B). ∀s:(num → A). ∀k:num. tate_module_map(ψ, s, k) = ψ(s(k))",
	},
	Reading: "The definition reads no group and no ℓ. A composite of maps induces the " +
		"composite of the induced maps and the identity the identity, by the definition alone.",
})}
