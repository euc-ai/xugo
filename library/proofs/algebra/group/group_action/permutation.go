package group_action

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/symmetric_group"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// ActPermutes — acting by a member of the group permutes X: act(g) is
// one-to-one on X, since acting by G.inv(g) undoes it, and maps X onto X,
// the point x being the image of act(G.inv(g), x).
var ActPermutes = actPermutesThm{family.Add(registry.ProofEntry{
	Name: "ActPermutes",
	Key:  "prop_c2fb92aac6956c2",
	Build: GroupAction.Law(Statement{
		Binders: "∀g:A.",
		Hypotheses: []string{
			"g ∈ G.carrier",
		},
		Conclusion: "injective_on(X, act(g)) ∧ image(act(g), X) = X",
	},
		func(a *Argument, action Fact, g *Expr[A], gIn Fact) {
			acting := ActingGroup.Read(action)
			gm := a.MemberOf[on.Any](g, gIn)
			inverse := a.Have(
				"G.inv(g) is a member of G",
				"G.inv(g) ∈ G.carrier",
				By(group.InvIn.Read(acting).At(gm)))
			a.Show(
				"act(g) is a bijection of X",
				SplitConj(
					Case(
						"act(g) is one-to-one on X, acting by G.inv(g) undoing it",
						Unfold(functions.InjectiveOnDef),
						Derive(func(b *Argument) {
							x := b.FixAs[B]("x")
							y := b.FixAs[B]("y")
							given := b.Assume()
							parts := b.Conjuncts(
								given,
								"x lies in X",
								"y lies in X",
								"g moves x and y to one point")
							b.Show(
								"act(G.inv(g)) carries act(g, x) back to x and act(g, y) back to y",
								By(
									parts[2],
									InvActCancel.Read(action).At(gm, b.MemberOf[on.Any](x, parts[0])),
									InvActCancel.Read(action).At(gm, b.MemberOf[on.Any](y, parts[1]))))
						})),
					Case(
						"act(g) maps X onto X",
						Simp(Fwd(set_basic.Extension), Fwd(set_basic.InImage)),
						Derive(func(b *Argument) {
							x := b.FixAs[B]("x")
							b.Iff()
							b.Backward(
								"an image of a point of X lies in X",
								func(c *Argument, image Fact) {
									_, preimage := c.UnpackAs[B](image, "y")
									parts := c.Conjuncts(
										preimage,
										"x is act(g, y)",
										"y lies in X")
									c.Show(
										"acting keeps X",
										By(Normalized, parts[0], ActIn.Read(action).At(gm, c.MemberOf[on.Any](c.TermAs[B]("y"), parts[1]))))
								})
							b.Forward(
								"a point x of X is the image of act(G.inv(g), x)",
								func(c *Argument, xIn Fact) {
									xm := c.MemberOf[on.Any](x, xIn)
									inverseMember := c.MemberOf[on.Any](c.TermAs[A]("G.inv(g)"), inverse)
									c.Take(c.TermAs[B]("act(G.inv(g), x)"))
									c.Show(
										"act(G.inv(g), x) lies in X, and g carries it back to x",
										By(
											Normalized,
											ActIn.Read(action).At(inverseMember, xm),
											InvActCancel.Read(action).At(inverseMember, xm),
											group.InvInvOn.Read(acting).At(gm)))
								})
						})),
				))
		}),
})}

// PermutationGroupAction — a group of permutations, composed as maps with the
// identity as its unit, acts by evaluation on every set its elements keep:
// the identity fixes each point, and a composite acts as its two factors in
// turn.
var PermutationGroupAction = permutationGroupActionThm{family.Add(registry.ProofEntry{
	Name: "PermutationGroupAction",
	Key:  "prop_7a683aab11193cda",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_on(permutation(A)). ∀X:set(A).",
		Hypotheses: []string{
			"G.one = permutation_identity",
			"G.mul = permutation_compose",
			"∀g:permutation(A). ∀x:A. g ∈ G.carrier ∧ x ∈ X ⇒ permutation_map(g, x) ∈ X",
		},
		Conclusion: "group_action(G, X, permutation_map)",
	}, func(a *Argument, G group.GroupFact[on.G], X *Expr[Set[A]], unit, composition, kept Fact) {
		a.Show(
			"evaluation is an action: the identity fixes each "+
				"point and a composite acts as its factors in turn",
			Simp(Fwd(GroupAction)),
			By(G, kept, composition, unit, symmetric_group.MapIdentity, symmetric_group.MapCompose))
	}),
})}

// PermutationActionOnSets — a group of permutations, composed as maps with
// the identity as its unit, acts by images on every family of sets its
// elements keep: the identity fixes each set, and the image under a composite
// is the image under one factor of the image under the other.
var PermutationActionOnSets = permutationActionOnSetsThm{family.Add(registry.ProofEntry{
	Name: "PermutationActionOnSets",
	Key:  "prop_65feb4919b8f8984",
	Build: family.Theorem(Statement{
		Binders: "∀G:group_on(permutation(A)). ∀S:set(set(A)).",
		Hypotheses: []string{
			"G.one = permutation_identity",
			"G.mul = permutation_compose",
			"∀g:permutation(A). ∀V:set(A). g ∈ G.carrier ∧ V ∈ S ⇒ image(permutation_map(g), V) ∈ S",
		},
		Conclusion: "group_action(G, S, λg:permutation(A). λV:set(A). image(permutation_map(g), V))",
	}, func(a *Argument, G group.GroupFact[on.G], S *Expr[Set[Set[A]]], unit, composition, kept Fact) {
		identity := a.Have(
			"the identity permutation fixes every set",
			"∀V:set(A). image(permutation_map(permutation_identity), V) = V",
			BySets(symmetric_group.MapIdentity))
		a.Show(
			"images form an action: the identity fixes each set and a composite acts as its factors in turn",
			By(
				G,
				identity,
				kept,
				composition,
				unit,
				GroupAction.At(
					a.TermAs[group.GroupOps[Permutation[A]]]("G"),
					S,
					a.TermAs[Fun3[Permutation[A], Set[A], A, Bool]](
						"λg:permutation(A). λV:set(A). image(permutation_map(g), V)")),
				symmetric_group.PermutationImageCompose))
	}),
})}
