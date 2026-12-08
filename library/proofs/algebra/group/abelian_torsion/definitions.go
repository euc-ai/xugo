// definitions.go — the n-torsion of a group, its p-primary part and its
// ℓ-divisible part, and the model group (ℤ/n)^s.

package abelian_torsion

import (
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	_ "github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	_ "github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupTorsionDef — The n-torsion of a group: the members whose n-th power is the unit.
var GroupTorsionDef = groupTorsionDefThm{family.Define(registry.DefEntry{
	Name:  "GroupTorsionDef",
	Key:   "prop_cc030dd65a80f44c",
	Const: "group_torsion",
	Type:  "group_ops(A) → num → set(A)",
	Equations: []string{
		"∀G:group_ops(A). ∀n:num. " +
			"    group_torsion(G, n) = {x:A | x ∈ G.carrier ∧ monoid_pow(G.mul, G.one, x, n) = G.one}",
	},
	Reading: "At n = 0 it is the whole carrier and at n = 1 the unit alone. " +
		"In an abelian group it is a subgroup, the kernel of the n-th power.",
})}

// GroupPrimaryPartDef — The p-primary part of a group: the members of p-power order.
var GroupPrimaryPartDef = groupPrimaryPartDefThm{family.Define(registry.DefEntry{
	Name:  "GroupPrimaryPartDef",
	Key:   "prop_b2b1a2fdfd5a1618",
	Const: "group_primary_part",
	Type:  "group_ops(A) → num → set(A)",
	Equations: []string{
		"∀G:group_ops(A). ∀p:num. " +
			"    group_primary_part(G, p) = " +
			"    {x:A | x ∈ G.carrier ∧ (∃j:num. monoid_pow(G.mul, G.one, x, p ^ j) = G.one)}",
	},
	Reading: "The members some power p^j of which is the unit: the union over j of the " +
		"p^j-torsion. p is any number here, a prime where the part is used; at p = 0 it is " +
		"the whole carrier and at p = 1 the unit alone. In an abelian group it is a subgroup " +
		"(GroupPrimaryPartSubgroup), in a finite abelian group the Sylow p-subgroup " +
		"(sylow.AbelianPrimaryPartSylow), and restricting an abelian group to its ℓ-primary " +
		"part keeps its ℓ-torsion and its Tate module (tate_module.TateModulePrimaryPart).",
})}

// GroupDivisiblePartDef — The members of a group that are an ℓ^k-th power for every k.
var GroupDivisiblePartDef = groupDivisiblePartDefThm{family.Define(registry.DefEntry{
	Name:  "GroupDivisiblePartDef",
	Key:   "prop_15de1fed85448939",
	Const: "group_divisible_part",
	Type:  "group_ops(A) → num → set(A)",
	Equations: []string{
		"∀G:group_ops(A). ∀l:num. " +
			"    group_divisible_part(G, l) = " +
			"    {x:A | " +
			"        x ∈ G.carrier ∧ (∀k:num. ∃y:A. y ∈ G.carrier ∧ monoid_pow(G.mul, G.one, y, l ^ k) = x)}",
	},
	Reading: "The intersection of the images of the ℓ^k-th powers. In general it need not be " +
		"divisible by ℓ; in an abelian group whose members have ℓ-power order and whose ℓ-torsion " +
		"is finite it is the largest divisible subgroup. At ℓ = 1 it is the whole carrier.",
})}

// CyclicPowerGroupDef — The group (ℤ/n)^s on the sequences of s residues modulo n.
var CyclicPowerGroupDef = cyclicPowerGroupDefThm{family.Define(registry.DefEntry{
	Name:  "CyclicPowerGroupDef",
	Key:   "prop_e6ed95a9d4a207ff",
	Const: "cyclic_power_group",
	Type:  "num → num → group_ops(num → num)",
	Equations: []string{
		"∀n s:num. " +
			"    cyclic_power_group(n, s) = " +
			"    mk_group(λa:(num → num). λb:(num → num). λi:num. COND(i < s, rem(a(i) + b(i), n), 0), " +
			"        λi:num. 0, " +
			"        λa:(num → num). λi:num. COND(i < s, rem(n - a(i), n), 0), " +
			"        {a:(num → num) | (∀i:num. i < s ⇒ a(i) < n) ∧ (∀i:num. s ≤ i ⇒ a(i) = 0)})",
	},
	Reading: "A member has s coordinates below n and zero beyond them, and the " +
		"group adds coordinate by coordinate modulo n; it is written with the " +
		"multiplicative field names of a group record. For n ≥ 1 it has n^s members; " +
		"at s = 0 it is the trivial group, and at n = 0 with s ≥ 1 the carrier is empty.",
})}
