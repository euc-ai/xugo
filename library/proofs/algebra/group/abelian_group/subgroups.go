// subgroups.go — the subgroups of an abelian group.

package abelian_group

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// SubgroupNormal — every subgroup of an abelian group is normal: the
// product commutes, so conjugation by a point of the carrier fixes every
// point of the subgroup.
var SubgroupNormal = subgroupNormalThm{family.Add(registry.ProofEntry{
	Name: "SubgroupNormal",
	Key:  "prop_ccfd484640d82ed3",
	Build: AbelianGroupOn.Law(Statement{
		Binders:    "∀N:set(A).",
		Hypotheses: []string{"subgroup(G, N)"},
		Conclusion: "normal_subgroup(G, N)",
	}, func(a *Argument, abelian AbelianGroupFact[on.G], N *Expr[Set[A]], subgroup Fact) {
		grp := GroupOn.Read(abelian)
		inG := a.Have(
			"the subgroup lies in the carrier",
			"N ⊆ G.carrier",
			By(group.SubgroupSubset.Read(subgroup)))
		a.Show(
			"conjugation fixes every element of the subgroup",
			Unfold(group.NormalSubgroupDef),
			SplitConj(Case(
				"N is a subgroup",
				By(subgroup)),
				Case(
					"every conjugate of x equals x",
					Derive(func(b *Argument) {
						g, x := b.FixAs[A]("g"), b.FixAs[A]("x")
						members := b.Assume()
						xIn := b.Have(
							"x also lies in G",
							"x ∈ G.carrier",
							By(members, inG, set_basic.SubsetDef))
						exchange := b.Have(
							"g and x commute",
							"g * x = x * g",
							By(members, xIn, CommOn.Read(abelian).AsFact().At(g, x)))
						cancel := b.Have(
							"g cancels with its inverse",
							"(x * g) * G.inv(g) = x",
							By(xIn, members, group.MulInvCancelRightOn.Read(grp).AsFact().At(g, x)))
						b.Show(
							"the conjugate belongs to N",
							exchange.Rw(),
							cancel.Rw(),
							By(members))
					}))))
	}),
})}

// SubgroupAbelian — a subgroup of an abelian group is an abelian group: the
// group restricted to it is a group on it, and its product commutes there as
// it does on the whole carrier.
var SubgroupAbelian = subgroupAbelianThm{family.Add(registry.ProofEntry{
	Name: "SubgroupAbelian",
	Key:  "prop_488bdf5c88dd0db0",
	Build: AbelianGroupOn.Law(Statement{
		Binders:    "∀h:set(A).",
		Hypotheses: []string{"subgroup(G, h)"},
		Conclusion: "abelian_group_on(restrict_group(G, h))",
	}, func(a *Argument, abelian AbelianGroupFact[on.G], h *Expr[Set[A]], subgroup Fact) {
		a.Show(
			"the restriction is a group on h, and two points of h "+
				"are points of the carrier, where the product commutes",
			Simp(Fwd(AbelianGroupOn)),
			BySets(
				subgroup,
				group.SubgroupGroupOn.Read(GroupOn.Read(abelian)).At(h),
				CommOn.Read(abelian).AsFact()))
	}),
})}
