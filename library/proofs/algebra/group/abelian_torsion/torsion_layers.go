// torsion_layers.go — how the torsion layers of a group sit: the m-torsion lies in the n-torsion when m
// divides n (TorsionLayerInclusion), restricting a group to a part of it that holds its n-torsion keeps the
// n-torsion (RestrictGroupTorsion), and restricting it to its ℓ-primary part keeps every ℓ^j-torsion layer,
// which covers the part.

package abelian_torsion

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_divides"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// TorsionLayerInclusion — the m-torsion of a group lies in its n-torsion when m divides n: n is m times a
// cofactor k, so the n-th power is the k-th power of the m-th, and a power of the identity is the identity.
var TorsionLayerInclusion = torsionLayerInclusionThm{family.Add(registry.ProofEntry{
	Name: "TorsionLayerInclusion",
	Key:  "prop_f030ce7df7195acc",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀m n:num.",
		Hypotheses: []string{"group_on(G)", "m ∣ n"},
		Conclusion: "group_torsion(G, m) ⊆ group_torsion(G, n)",
	}, func(a *Argument, G *Expr[GroupOps[A]], m, n *Expr[Nat], h Fact) {
		k, cofactor := a.ObtainAs[Nat](
			"n is m times a cofactor k",
			"∃k:num. n = m * k",
			By(h, nat_divides.DividesFactor.At(m, n)))
		killed := a.Have(
			"the n-th power kills each member of the m-torsion",
			"∀x:A. x ∈ group_torsion(G, m) ⇒ monoid_pow(G.mul, G.one, x, n) = G.one",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				member := b.Assume()
				lower := b.Have(
					"membership gives the m-th power equation",
					"x ∈ G.carrier ∧ monoid_pow(G.mul, G.one, x, m) = G.one",
					BySets(member, GroupTorsionDef.At(G, m)))
				b.Show(
					"the n-th power is the k-th power of the m-th, and a power of the identity is the identity",
					By(Normalized, lower, h, cofactor, group.PowPow.At(G, x, m, k), group.OnePow.At(G, k)))
			}))
		a.Show(
			"the n-torsion contains the m-torsion",
			BySets(killed, GroupTorsionDef.At(G, m), GroupTorsionDef.At(G, n)))
	}),
})}

// RestrictGroupTorsion — restricting a group to a subset of its carrier that
// holds its n-torsion keeps the n-torsion: the restriction keeps the power
// and the unit, and the members of G whose n-th power is the unit lie in D.
var RestrictGroupTorsion = restrictGroupTorsionThm{family.Add(registry.ProofEntry{
	Name: "RestrictGroupTorsion",
	Key:  "prop_f8c424a4995d95fc",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀D:set(A). ∀n:num.",
		Hypotheses: []string{"D ⊆ G.carrier", "group_torsion(G, n) ⊆ D"},
		Conclusion: "group_torsion(restrict_group(G, D), n) = group_torsion(G, n)",
	}, func(a *Argument, G *Expr[GroupOps[A]], D *Expr[Set[A]], n *Expr[Nat], h Fact) {
		a.Show(
			"both are the points of D, so of G, whose n-th power under G's product is G's unit",
			Simp(Fwd(GroupTorsionDef), Fwd(group.RestrictGroupDef)),
			BySets(h, GroupTorsionDef.At(G, n)))
	}),
})}

// PrimaryTorsionLayer — restricting a group to its l-primary part keeps
// each l^j-torsion layer: a member killed by l^j has l-power order, so it
// lies in the part.
var PrimaryTorsionLayer = primaryTorsionLayerThm{family.Add(registry.ProofEntry{
	Name: "PrimaryTorsionLayer",
	Key:  "prop_8f359ffe2a6e8d99",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀l j:num.",
		Conclusion: "group_torsion(«part», l ^ j) = group_torsion(G, l ^ j)",
		Abbrev: Abbrev{
			{Name: "part", Text: "restrict_group(G, group_primary_part(G, l))"},
		},
	}, func(a *Argument, G *Expr[GroupOps[A]], l, j *Expr[Nat]) {
		a.Show(
			"the same power vanishes in both groups",
			Simp(
				Fwd(set_basic.Extension),
				Fwd(GroupTorsionDef),
				Fwd(GroupPrimaryPartDef),
				Fwd(set_basic.SetComprehensionDef),
				Fwd(set_basic.ComprehensionSpecDef),
				Fwd(set_basic.SetMemberDef),
				Fwd(group.RestrictGroupDef)),
			Derive(func(c *Argument) {
				c.FixAs[A]("x")
				c.Iff()
				c.Forward(
					"restricted torsion belongs to the original layer",
					func(d *Argument, h Fact) {
						d.Show(
							"read membership and the power equation",
							BySets(h))
					})
				c.Backward(
					"the current index witnesses primary membership",
					func(d *Argument, h Fact) {
						exists := d.Have(
							"take the index j",
							"∃i:num. monoid_pow(G.mul, G.one, x, l ^ i) = G.one",
							Witness(j),
							By(h))
						d.Show(
							"the element belongs to the restricted torsion layer",
							BySets(h, exists))
					})
			}))
	}),
})}

// PrimaryTorsionCover — the l-primary part, as a group, is its own l-primary
// part: each of its members lies in one of its l^j-torsion layers.
var PrimaryTorsionCover = primaryTorsionCoverThm{family.Add(registry.ProofEntry{
	Name: "PrimaryTorsionCover",
	Key:  "prop_90edd5570a29bd5b",
	Build: family.Theorem(Statement{
		Binders:    "∀G:group_ops(A). ∀l:num.",
		Conclusion: "«part».carrier ⊆ group_primary_part(«part», l)",
		Abbrev: Abbrev{
			{Name: "part", Text: "restrict_group(G, group_primary_part(G, l))"},
		},
	}, func(b *Argument, G *Expr[GroupOps[A]], l *Expr[Nat]) {
		b.Do(Unfold(set_basic.SubsetDef))
		b.FixAs[A]("x")
		member := b.Assume()
		b.Show(
			"an exponent that kills x in G kills it in the restriction, whose operations are G's",
			Simp(Fwd(GroupPrimaryPartDef), Fwd(group.RestrictGroupDef)),
			BySets(member, GroupPrimaryPartDef.At(G, l)))
	}),
})}
