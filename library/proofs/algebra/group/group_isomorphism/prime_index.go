package group_isomorphism

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/quotient_group"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/registry"
)

// PrimeOrderDividesIndex — in an abelian group, if x lies in H but not in its
// subgroup N while xᵖ does, p prime, then p divides the finite index [H : N]:
// the class of x in H/N has order p, and the order of an element divides the
// order of the group.
var PrimeOrderDividesIndex = primeOrderDividesIndexThm{family.Add(registry.ProofEntry{
	Name: "PrimeOrderDividesIndex",
	Key:  "prop_5e26775ff60f3bc2",
	Build: family.Theorem(Statement{
		Binders: "∀G:abelian_group_on(A). ∀H N:set(A). ∀x:A. ∀p:num.",
		Hypotheses: []string{
			"subgroup(G, H)",
			"subgroup(G, N)",
			"N ⊆ H",
			"finite(left_cosets(H, N))",
			"nat_prime(p)",
			"x ∈ H",
			"x ∉ N",
			"monoid_pow(G.mul, G.one, x, p) ∈ N",
		},
		Conclusion: "p ∣ card(left_cosets(H, N))",
	}, func(
		a *Argument,
		G abelian_group.AbelianGroupFact[on.G],
		H, N *Expr[Set[A]],
		x *Expr[A],
		p *Expr[Nat],
		subgroupH, subgroupN, inside, finite, prime, xIn, xOut, powerIn Fact,
	) {
		restricted := a.Have(
			"H is an abelian group",
			"abelian_group_on(restrict_group(G, H))",
			By(subgroupH, abelian_group.SubgroupAbelian.Read(G)))
		subgroupInH := a.Have(
			"with N a subgroup",
			"subgroup(restrict_group(G, H), N)",
			By(subgroupN, inside, SubgroupRestrict))
		quotient := a.Have(
			"so H/N is an abelian group",
			"abelian_group_on(quotient_group(restrict_group(G, H), N))",
			By(subgroupInH, quotient_group.QuotientAbelianGroupOn.Read(restricted)))
		groupH := abelian_group.GroupOn.Read(restricted)
		groupQ := abelian_group.GroupOn.Read(quotient)
		projection := a.Have(
			"onto which H projects by its cosets",
			"group_homomorphism(restrict_group(G, H), "+
				"    quotient_group(restrict_group(G, H), N), "+
				"    coset_map(G.mul, N))",
			By(
				subgroupInH,
				abelian_group.SubgroupNormal.Read(restricted),
				quotient_group.QuotientProjectionOn.Read(groupH),
				group.RestrictGroupDef))
		class := a.Have(
			"the class of x is an element of H/N",
			"left_coset(G.mul, x, N) ∈ quotient_group(restrict_group(G, H), N).carrier",
			By(
				xIn,
				inside,
				quotient_group.LeftCosetInLeftCosets.Read(groupH),
				quotient_group.QuotientGroupDef,
				group.RestrictGroupDef))

		powerInH := a.Have(
			"xᵖ lies in H",
			"monoid_pow(G.mul, G.one, x, p) ∈ H",
			BySets(powerIn, inside))
		powerClass := a.Have(
			"so the class of xᵖ is N",
			"left_coset(G.mul, monoid_pow(G.mul, G.one, x, p), N) = N",
			By(powerInH, powerIn, subgroupInH, quotient_group.LeftCosetIsSubgroupIffIn.Read(groupH)))
		projectedPower := a.Simplified(
			a.Have(
				"the projection carries xᵖ to the p-th power of the class of x",
				"coset_map(G.mul, N, monoid_pow(restrict_group(G, H).mul, restrict_group(G, H).one, x, p)) = "+
					"monoid_pow(quotient_group(restrict_group(G, H), N).mul, "+
					"    quotient_group(restrict_group(G, H), N).one, "+
					"    coset_map(G.mul, N, x), "+
					"    p)",
				By(
					xIn,
					projection,
					At(
						group_homomorphism.MapPow,
						a.TermAs[group.GroupOps[A]]("restrict_group(G, H)"),
						a.TermAs[group.GroupOps[Set[A]]]("quotient_group(restrict_group(G, H), N)"),
						a.TermAs[Fun[A, Set[A]]]("coset_map(G.mul, N)"),
						x,
						p))),
			Fwd(group.CosetMapDef),
			Fwd(group.RestrictGroupDef))
		classPower := a.Have(
			"so the p-th power of the class of x is the identity N of H/N",
			"monoid_pow(quotient_group(restrict_group(G, H), N).mul, "+
				"    quotient_group(restrict_group(G, H), N).one, "+
				"    left_coset(G.mul, x, N), "+
				"    p) = "+
				"quotient_group(restrict_group(G, H), N).one",
			By(Normalized, powerClass, projectedPower, quotient_group.QuotientGroupDef))
		nontrivial := a.Have(
			"while the class of x is not the identity, x lying outside N",
			"left_coset(G.mul, x, N) ≠ quotient_group(restrict_group(G, H), N).one",
			By(
				Normalized,
				xIn,
				xOut,
				subgroupInH,
				quotient_group.LeftCosetIsSubgroupIffIn.Read(groupH),
				quotient_group.QuotientGroupDef))

		orderDivides := a.Have(
			"so the order of the class divides p",
			"group_element_order(quotient_group(restrict_group(G, H), N), left_coset(G.mul, x, N)) ∣ p",
			By(class, classPower, cyclic_group.OrderDividesIff.Read(groupQ)))
		firstPower := a.Have(
			"and the first power of the class is the class",
			"monoid_pow(quotient_group(restrict_group(G, H), N).mul, "+
				"    quotient_group(restrict_group(G, H), N).one, "+
				"    left_coset(G.mul, x, N), "+
				"    1) = "+
				"left_coset(G.mul, x, N)",
			By(class, group.PowOne.Read(groupQ)))
		order := a.Have(
			"so the order is p, not 1",
			"group_element_order(quotient_group(restrict_group(G, H), N), left_coset(G.mul, x, N)) = p",
			By(orderDivides, prime, nontrivial, firstPower, nat_prime.PrimeDef, cyclic_group.PowOrderIsOne))
		a.Show(
			"the order of an element divides the order of the finite group H/N",
			By(
				Normalized,
				order,
				class,
				finite,
				cyclic_group.OrderDividesCard.Read(groupQ),
				quotient_group.QuotientGroupDef,
				group.RestrictGroupDef))
	}),
})}
