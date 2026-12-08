// The p-primary part of a finite abelian group is its Sylow p-subgroup.

package sylow

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_torsion"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/cyclic_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_group/finite_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/proofs/sets/cardinality"
	"github.com/euc-ai/xugo/library/proofs/sets/finite_set"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// AbelianPrimaryPartSylow — in a finite abelian group the p-primary part
// is the Sylow p-subgroup. Take a Sylow p-subgroup P. A member of p-power
// order generates a p-subgroup, which P, normal as every subgroup of an
// abelian group is, holds (PSubgroupInNormalSylow); and the order of P, a
// power of p (SylowOrder), kills each member of P.
var AbelianPrimaryPartSylow = abelianPrimaryPartSylowThm{family.Add(registry.ProofEntry{
	Name: "AbelianPrimaryPartSylow",
	Key:  "prop_977d30e78cc58eb9",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀p:num.",
		Hypotheses: []string{"nat_prime(p)", "abelian_group_on(G)", "finite(G.carrier)"},
		Conclusion: "sylow_subgroup(G, p, group_primary_part(G, p))",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		p *Expr[Nat],
		prime Fact,
		abelian abelian_group.AbelianGroupFact[on.G],
		finite Fact,
	) {
		grp := abelian_group.GroupOn.Read(abelian)
		carrier := a.TermAs[Set[A]]("G.carrier")
		P, syl := a.ObtainAs[Set[A]](
			"take a Sylow subgroup",
			"∃P:set(A). sylow_subgroup(G, p, P)",
			By(finite, prime, SylowExists.Read(grp).At(p)))
		sub := a.Have(
			"P is a subgroup",
			"subgroup(G, P)",
			By(SylowSubgroupSubgroup.Read(syl)))
		included := a.Have(
			"the subgroup belongs to the carrier",
			"P ⊆ G.carrier",
			By(group.SubgroupSubset.Read(sub)))
		finiteP := a.Have(
			"a subgroup of a finite group is finite",
			"finite(P)",
			By(finite, included, finite_set.FiniteSubset.At(P, carrier)))
		order := a.Have(
			"Sylow identifies the p-part of the group order",
			"card(P) = p ^ nat_multiplicity(p, card(G.carrier))",
			By(sub, syl, finite, prime, nat_prime.PrimeAtLeastTwo.At(p), SylowOrder.Read(grp).At(p, P)))
		normal := a.Have(
			"P is normal because the group is abelian",
			"normal_subgroup(G, P)",
			By(sub, abelian_group.SubgroupNormal.Read(abelian).At(P)))
		primary := a.Have(
			"P consists of precisely the elements of prime-power order",
			"group_primary_part(G, p) = P",
			Simp(Fwd(abelian_torsion.GroupPrimaryPartDef), Fwd(set_basic.Extension)),
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				b.Iff()
				b.Forward(
					"the cyclic subgroup of x is a p-subgroup, so P holds it",
					func(c *Argument, member Fact) {
						inG := c.Have(
							"x belongs to G",
							"x ∈ G.carrier",
							By(member))
						xm := c.MemberOf[on.G](x, inG)
						j, killed := c.ObtainAs[Nat](
							"a prime power kills x",
							"∃j:num. monoid_pow(G.mul, G.one, x, p ^ j) = G.one",
							By(member))
						cyclic := c.TermAs[Set[A]]("cyclic_subgroup(G, x)")
						confined := c.Have(
							"the order of x divides this prime power",
							"group_element_order(G, x) ∣ p ^ j",
							By(killed, cyclic_group.OrderDividesIff.Read(grp).At(xm, c.TermAs[Nat]("p ^ j"))))
						positive := c.Have(
							"x has positive order",
							"0 < group_element_order(G, x)",
							By(finite, cyclic_group.FiniteOrderPositive.Read(grp).At(xm)))
						size := c.Have(
							"the finite cyclic group has the order of x",
							"finite(cyclic_subgroup(G, x)) ∧ card(cyclic_subgroup(G, x)) = group_element_order(G, x)",
							By(positive, cyclic_group.CardCyclicSubgroup.Read(grp).At(xm), cardinality.HasSizeDef))
						cyclicSubgroup := c.Have(
							"powers of x form a subgroup",
							"subgroup(G, cyclic_subgroup(G, x))",
							By(cyclic_group.CyclicSubgroupSubgroup.Read(grp).At(xm)))
						restricted := c.TermAs[GroupOps[A]]("restrict_group(G, cyclic_subgroup(G, x))")
						cyclicGroup := c.Have(
							"the cyclic subgroup is a group",
							"group_on(restrict_group(G, cyclic_subgroup(G, x)))",
							By(cyclicSubgroup, group.SubgroupGroupOn.Read(grp).At(cyclic)))
						pSubgroup := c.Have(
							"the cyclic subgroup is a p-subgroup",
							"p_subgroup(G, p, cyclic_subgroup(G, x))",
							By(
								Normalized,
								prime,
								size,
								confined,
								cyclicSubgroup,
								cyclicGroup,
								finite_group.PSubgroupDef.At(G, p, cyclic),
								PGroupOfOrderDividing.At(restricted, p, j)))
						inP := c.Have(
							"so P, a normal Sylow p-subgroup, holds it",
							"cyclic_subgroup(G, x) ⊆ P",
							By(finite, prime, syl, normal, pSubgroup, PSubgroupInNormalSylow.Read(grp).At(p, P, cyclic)))
						inCyclic := c.Have(
							"the first power of x belongs to its cyclic subgroup",
							"x ∈ cyclic_subgroup(G, x)",
							BySets(cyclic_group.CyclicSubgroupDef.At(G, x), group.PowOne.Read(grp).At(xm)))
						c.Show(
							"x therefore belongs to P",
							BySets(inCyclic, inP))
					})
				b.Backward(
					"the order of P kills each of its elements",
					func(c *Argument, member Fact) {
						exponent := c.TermAs[Nat]("nat_multiplicity(p, card(G.carrier))")
						pGroup := c.TermAs[GroupOps[A]]("restrict_group(G, P)")
						all := c.Have(
							"raising x to the order of P gives the identity",
							"monoid_pow(G.mul, G.one, x, card(P)) = G.one",
							By(
								sub,
								member,
								finiteP,
								group.SubgroupGroupOn.Read(grp).At(P),
								cyclic_group.PowCardIsOne.At(pGroup, x)))
						killed := c.Have(
							"the multiplicity is a killing exponent",
							"∃j:num. monoid_pow(G.mul, G.one, x, p ^ j) = G.one",
							Witness(exponent),
							By(Normalized, order, all))
						c.Show(
							"x is a primary element of G",
							BySets(member, included, killed))
					})
			}))
		a.Show(
			"so the p-primary part is the Sylow subgroup P",
			primary.Rw(),
			By(syl))
	}),
})}
