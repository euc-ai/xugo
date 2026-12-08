package group_action

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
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
