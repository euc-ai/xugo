// subgroups.go — the torsion subgroups of an abelian group: its n-torsion and p-primary part, carried into their
// counterparts by a homomorphism, and the p-primary part reflected by a one-to-one homomorphism.

package abelian_torsion

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// GroupTorsionKernel — the n-torsion of a group is the kernel of its n-th
// power: both are the members whose n-th power is the unit.
var GroupTorsionKernel = groupTorsionKernelThm{family.Add(registry.ProofEntry{
	Name: "GroupTorsionKernel",
	Key:  "prop_3185158646107c33",
	Build: family.Theorem(
		"∀G:group_ops(A). ∀n:num. "+
			"    group_torsion(G, n) = group_kernel(G.one, G.carrier, λx:A. monoid_pow(G.mul, G.one, x, n))",
		func(a *Argument, G *Expr[GroupOps[A]], n *Expr[Nat]) {
			a.Show(
				"both sets are cut out of the carrier by the n-th power being the unit",
				Simp(Fwd(GroupTorsionDef), Fwd(group_homomorphism.GroupKernelDef)),
				Refl())
		}),
})}

// GroupTorsionSubgroup — the n-torsion of an abelian group is a subgroup: it
// is the kernel of the n-th power, which is a homomorphism because the group
// is abelian.
var GroupTorsionSubgroup = groupTorsionSubgroupThm{family.Add(registry.ProofEntry{
	Name: "GroupTorsionSubgroup",
	Key:  "prop_a72123bf6d0f5890",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀n:num.",
		Hypotheses: []string{"abelian_group_on(G)"},
		Conclusion: "subgroup(G, group_torsion(G, n))",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		n *Expr[Nat],
		abelian abelian_group.AbelianGroupFact[on.G],
	) {
		power := a.TermAs[Fun[A, A]]("λx:A. monoid_pow(G.mul, G.one, x, n)")
		a.Show(
			"the kernel of a homomorphism is a subgroup",
			By(
				GroupTorsionKernel.At(G, n),
				group_homomorphism.PowerHomomorphism.Read(abelian).At(n),
				group_homomorphism.KernelSubgroup.At(G, G, power)))
	}),
})}

// GroupPrimaryPartSubgroup — the p-primary part of an abelian group is a
// subgroup: it is the union of the p^i-torsion subgroups, which grow with i,
// so two of its members lie in a common one, which holds their product, and
// a member's inverse lies in the subgroup that holds the member.
var GroupPrimaryPartSubgroup = groupPrimaryPartSubgroupThm{family.Add(registry.ProofEntry{
	Name: "GroupPrimaryPartSubgroup",
	Key:  "prop_5992660e22ba7dae",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀p:num.",
		Hypotheses: []string{"abelian_group_on(G)"},
		Conclusion: "subgroup(G, group_primary_part(G, p))",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		p *Expr[Nat],
		abelian abelian_group.AbelianGroupFact[on.G],
	) {
		grp := abelian_group.GroupOn.Read(abelian)
		member := a.Have(
			"the p-primary part is the union of the p^i-torsion",
			"∀x:A. x ∈ group_primary_part(G, p) ⇔ (∃i:num. x ∈ group_torsion(G, p ^ i))",
			BySets(GroupPrimaryPartDef.At(G, p), GroupTorsionDef.AsFact().At(G)))
		grows := a.Have(
			"every layer lies in each layer with a larger exponent",
			"∀x:A. ∀i j:num. x ∈ group_torsion(G, p ^ i) ⇒ x ∈ group_torsion(G, p ^ (i + j))",
			Derive(func(b *Argument) {
				b.FixAs[A]("x")
				i := b.FixAs[Nat]("i")
				b.FixAs[Nat]("j")
				given := b.Assume()
				sum := b.TermAs[Nat]("i + j")
				divides := b.Have(
					"p^i divides p^(i + j)",
					"p ^ i ∣ p ^ (i + j)",
					ByArith(nat_divides.PowDividesPow.At(p, i, sum)))
				b.Show(
					"so the p^i-torsion lies in the p^(i + j)-torsion",
					BySets(
						given,
						grp,
						divides,
						TorsionLayerInclusion.At(G, b.TermAs[Nat]("p ^ i"), b.TermAs[Nat]("p ^ (i + j)"))))
			}))
		a.Show(
			"the union of the torsion layers is closed under the group operations",
			Unfold(group.SubgroupDef),
			SplitConjAll(
				Case(
					"primary elements lie in the group",
					BySets(GroupPrimaryPartDef.At(G, p))),
				Case(
					"the unit belongs to the zeroth layer",
					BySets(
						member,
						GroupTorsionSubgroup.Read(abelian).At(a.TermAs[Nat]("p ^ 0")),
						group.SubgroupOne.At(G, a.TermAs[Set[A]]("group_torsion(G, p ^ 0)")))),
				Case(
					"two primary elements lie in a common layer",
					Derive(func(b *Argument) {
						x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
						given := b.Assume()
						i, xi := b.ObtainAs[Nat](
							"choose a layer containing x",
							"∃i:num. x ∈ group_torsion(G, p ^ i)",
							By(given, member.At(x)))
						j, yj := b.ObtainAs[Nat](
							"choose a layer containing y",
							"∃j:num. y ∈ group_torsion(G, p ^ j)",
							By(given, member.At(y)))
						power := b.TermAs[Nat]("p ^ (i + j)")
						both := b.TermAs[Set[A]]("group_torsion(G, p ^ (i + j))")
						inBoth := b.Have(
							"both lie in the layer i + j",
							"x ∈ group_torsion(G, p ^ (i + j)) ∧ y ∈ group_torsion(G, p ^ (i + j))",
							By(Normalized, xi, yj, grows.At(x, i, j), grows.At(y, j, i), nat_arith.AddSym.At(i, j)))
						b.Show(
							"that layer also contains their product",
							By(
								inBoth,
								GroupTorsionSubgroup.Read(abelian).At(power),
								group.SubgroupMul.At(G, both, x, y),
								member.At(b.TermAs[A]("G.mul(x, y)"))))
					})),
				Case(
					"the inverse stays in the same layer",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						given := b.Assume()
						_, data := b.ObtainAs[Nat](
							"choose a layer containing x",
							"∃i:num. x ∈ group_torsion(G, p ^ i)",
							By(given, member.At(x)))
						n := b.TermAs[Nat]("p ^ i")
						h := b.TermAs[Set[A]]("group_torsion(G, p ^ i)")
						b.Show(
							"its inverse belongs to that subgroup",
							By(
								Normalized,
								data,
								GroupTorsionSubgroup.Read(abelian).At(n),
								group.SubgroupInv.At(G, h, x),
								member.At(b.TermAs[A]("G.inv(x)"))))
					}))))
	}),
})}

// HomomorphismKeepsTorsion — a homomorphism of groups carries the n-torsion of its source into the n-torsion
// of its target: it carries the n-th power of a point to the n-th power of the image, and the unit to the unit.
var HomomorphismKeepsTorsion = homomorphismKeepsTorsionThm{family.Add(registry.ProofEntry{
	Name: "HomomorphismKeepsTorsion",
	Key:  "prop_2683e63b7999f682",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀H:group_ops(B). ∀f:(A → B). ∀n:num. ∀x:A.",
		Hypotheses: []string{"group_homomorphism(G, H, f)", "x ∈ group_torsion(G, n)"},
		Conclusion: "f(x) ∈ group_torsion(H, n)",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		H *Expr[GroupOps[B]],
		f *Arrow[A, B],
		n *Expr[Nat],
		x *Expr[A],
		hom, torsionPoint Fact,
	) {
		point := a.Have(
			"x lies in G and its n-th power is the unit",
			"x ∈ G.carrier ∧ monoid_pow(G.mul, G.one, x, n) = G.one",
			BySets(torsionPoint, GroupTorsionDef.At(G, n)))
		image := a.Have(
			"the n-th power of f(x) is the image of the n-th power of x, the unit",
			"monoid_pow(H.mul, H.one, f(x), n) = H.one",
			By(hom, point, group_homomorphism.MapPow.At(G, H, f, x, n), group_homomorphism.MapOne.At(G, H, f)))
		a.Show(
			"f(x) lies in H and its n-th power is the unit",
			BySets(hom, point, image, group_homomorphism.MapIn.At(G, H, f, x), GroupTorsionDef.At(H, n)))
	}),
})}

// HomomorphismKeepsPrimaryPart — a homomorphism of groups carries the p-primary part of its source into the
// p-primary part of its target: the power p^j that kills a point kills its image.
var HomomorphismKeepsPrimaryPart = homomorphismKeepsPrimaryPartThm{family.Add(registry.ProofEntry{
	Name: "HomomorphismKeepsPrimaryPart",
	Key:  "prop_b742b7475fafc8e6",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀H:group_ops(B). ∀f:(A → B). ∀p:num. ∀x:A.",
		Hypotheses: []string{"group_homomorphism(G, H, f)", "x ∈ group_primary_part(G, p)"},
		Conclusion: "f(x) ∈ group_primary_part(H, p)",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		H *Expr[GroupOps[B]],
		f *Arrow[A, B],
		p *Expr[Nat],
		x *Expr[A],
		hom, primaryPoint Fact,
	) {
		point := a.Have(
			"x lies in G and some p^j-th power of it is the unit",
			"x ∈ G.carrier ∧ (∃j:num. monoid_pow(G.mul, G.one, x, p ^ j) = G.one)",
			BySets(primaryPoint, GroupPrimaryPartDef.At(G, p)))
		j, power := a.ObtainAs[Nat](
			"take such an exponent j",
			"∃j:num. monoid_pow(G.mul, G.one, x, p ^ j) = G.one",
			By(point))
		killed := a.Have(
			"the p^j-th power of f(x) is the image of the unit",
			"∃j:num. monoid_pow(H.mul, H.one, f(x), p ^ j) = H.one",
			Witness(j),
			By(
				hom,
				point,
				power,
				group_homomorphism.MapPow.At(G, H, f, x, a.TermAs[Nat]("p ^ j")),
				group_homomorphism.MapOne.At(G, H, f)))
		a.Show(
			"f(x) lies in H and has p-power order",
			BySets(hom, point, killed, group_homomorphism.MapIn.At(G, H, f, x), GroupPrimaryPartDef.At(H, p)))
	}),
})}

// InjectiveHomomorphismPrimaryPart — a one-to-one homomorphism of groups puts a point in the p-primary part of
// its target exactly when the point lies in the p-primary part of its source: it keeps the p-primary part, and
// a power of the image is the unit only where the same power of the point has the image of the unit, so is the
// unit.
var InjectiveHomomorphismPrimaryPart = injectiveHomomorphismPrimaryPartThm{family.Add(registry.ProofEntry{
	Name: "InjectiveHomomorphismPrimaryPart",
	Key:  "prop_9fde6df208076dec",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀H:group_ops(B). ∀f:(A → B). ∀p:num. ∀x:A.",
		Hypotheses: []string{"group_homomorphism(G, H, f)", "injective_on(G.carrier, f)", "x ∈ G.carrier"},
		Conclusion: "f(x) ∈ group_primary_part(H, p) ⇔ x ∈ group_primary_part(G, p)",
	}, func(
		a *Argument,
		G *Expr[GroupOps[A]],
		H *Expr[GroupOps[B]],
		f *Arrow[A, B],
		p *Expr[Nat],
		x *Expr[A],
		hom, injective, point Fact,
	) {
		a.Iff()
		a.Forward(
			"a power of the image is the unit only if the same power of x is the unit",
			func(c *Argument, isPrimary Fact) {
				j, period := c.ObtainAs[Nat](
					"take a power p^j killing the image",
					"∃j:num. monoid_pow(H.mul, H.one, f(x), p ^ j) = H.one",
					BySets(isPrimary, GroupPrimaryPartDef.At(H, p)))
				n := c.TermAs[Nat]("p ^ j")
				grp := c.Have(
					"the source is a group",
					"group_on(G)",
					By(group_homomorphism.Source.Read(hom)))
				inside := c.Have(
					"the power of x and the unit lie in G",
					"monoid_pow(G.mul, G.one, x, p ^ j) ∈ G.carrier ∧ G.one ∈ G.carrier",
					By(point, grp, group.PowIn.At(G, x, n), group.OneIn.At(G)))
				same := c.Have(
					"they have the same image",
					"f(monoid_pow(G.mul, G.one, x, p ^ j)) = f(G.one)",
					By(
						hom,
						point,
						period,
						group_homomorphism.MapPow.At(G, H, f, x, n),
						group_homomorphism.MapOne.At(G, H, f)))
				killed := c.Have(
					"so the same power of x is the unit",
					"∃j:num. monoid_pow(G.mul, G.one, x, p ^ j) = G.one",
					Witness(j),
					By(injective, inside, same, functions.InjectiveOnDef.At(c.TermAs[Set[A]]("G.carrier"), f)))
				c.Show(
					"x has p-power order",
					BySets(point, killed, GroupPrimaryPartDef.At(G, p)))
			})
		a.Backward(
			"a homomorphism keeps the p-primary part",
			func(c *Argument, isPrimary Fact) {
				c.Show(
					"the image of a point of p-power order has p-power order",
					By(hom, isPrimary, HomomorphismKeepsPrimaryPart.At(G, H, f, p, x)))
			})
	}),
})}
