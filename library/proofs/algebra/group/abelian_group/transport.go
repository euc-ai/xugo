// transport.go — an abelian group carried along a one-to-one map
// onto a set makes an abelian group on that set.

package abelian_group

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/proofs/sets/set_basic"
	"github.com/euc-ai/xugo/library/registry"
)

// AbelianGroupTransport — an abelian group G mapped one-to-one onto a set S
// carries its structure to S: a point of S is the image of one point of G, its
// back, and the product of two points of S is the image of the product of their
// backs, the identity the image of the identity and an inverse the image of the
// inverse of the back. Each law of G, read at the backs, is the same law on S,
// since the back of the image of a point of G is the point.
var AbelianGroupTransport = abelianGroupTransportThm{family.Add(registry.ProofEntry{
	Name: "AbelianGroupTransport",
	Key:  "prop_8674d5e1f0b3c8fe",
	Reading: "An abelian group mapped one-to-one onto a set carries its " +
		"structure to the set: some abelian group has that set as its carrier.",
	Build: family.Theorem(Statement{
		Binders: "∀G:abelian_group_on(B). ∀S:set(A). ∀f:(B → A).",
		Hypotheses: []string{
			"injective_on(G.carrier, f)",
			"image(f, G.carrier) = S",
		},
		Conclusion: "∃H:group_ops(A). abelian_group_on(H) ∧ H.carrier = S",
		Abbrev: Abbrev{
			{Name: "back", Text: "λx:A. εb:B. b ∈ G.carrier ∧ f(b) = x"},
		},
	}, func(
		a *Argument,
		G AbelianGroupFact[on.G],
		S *Expr[Set[A]],
		f *Arrow[B, A],
		oneToOne, onto Fact,
	) {
		shape := a.Conjuncts(
			a.Unfolded(G, AbelianGroupOn),
			"G is a group",
			"G is commutative")
		laws := a.Conjuncts(
			a.Unfolded(shape[0], group.GroupOn),
			"the identity lies in G",
			"G is closed under its operation",
			"and under its inverse",
			"its operation associates",
			"its identity is neutral",
			"each point has an inverse")
		oneIn, mulIn, invIn, assoc, neutral, inverse := laws[0], laws[1], laws[2], laws[3], laws[4], laws[5]
		commutes := shape[1]
		backs := a.Have(
			"each point of S is the image of its back, a point of G",
			"∀x:A. x ∈ S ⇒ «back»(x) ∈ G.carrier ∧ f(«back»(x)) = x",
			By(onto, set_basic.InImage))
		images := a.Have(
			"the image of a point of G lies in S",
			"∀u:B. u ∈ G.carrier ⇒ f(u) ∈ S",
			By(onto, set_basic.InImage))
		returns := a.Have(
			"the back of the image of a point of G is the point",
			"∀u:B. u ∈ G.carrier ⇒ «back»(f(u)) = u",
			Derive(func(b *Argument) {
				b.FixAs[B]("u")
				member := b.Assume()
				image := b.Have(
					"its image lies in S",
					"f(u) ∈ S",
					By(images, member))
				b.Show(
					"f takes the point and the back of its image to one value, and is one-to-one",
					By(
						backs.At(b.Term("f(u)")),
						image,
						member,
						oneToOne,
						functions.InjectiveOnDef.At(b.TermAs[Set[B]]("G.carrier"), f)))
			}))
		a.Show(
			"the operations of G carried to S make an abelian group on S",
			Witness(a.TermAs[GroupOps[A]](
				"mk_group(λx:A. λy:A. f(G.mul(«back»(x), «back»(y))), f(G.one), λx:A. f(G.inv(«back»(x))), S)")),
			SplitConj(
				Case(
					"an abelian group",
					Unfold(AbelianGroupOn),
					SplitConj(
						Case(
							"a group",
							Unfold(group.GroupOn),
							SplitConjAll(
								Case(
									"the identity lies in S",
									By(images, oneIn)),
								Case(
									"S is closed under the carried operation",
									By(backs, images, mulIn)),
								Case(
									"and under the carried inverse",
									By(backs, images, invIn)),
								Case(
									"the carried operation associates",
									Derive(func(b *Argument) {
										b.FixAs[A]("x")
										b.FixAs[A]("y")
										b.FixAs[A]("z")
										members := b.Assume()
										points := b.Have(
											"the backs of x, y and z are points of G",
											"«back»(x) ∈ G.carrier ∧ «back»(y) ∈ G.carrier ∧ «back»(z) ∈ G.carrier",
											By(backs, members))
										inner := b.Have(
											"the products of the backs are points of G, their own backs",
											"«back»(f(G.mul(«back»(y), «back»(z)))) = G.mul(«back»(y), «back»(z)) ∧ "+
												"«back»(f(G.mul(«back»(x), «back»(y)))) = G.mul(«back»(x), «back»(y))",
											By(points, returns, mulIn))
										b.Show(
											"so it associates as the operation of G does",
											Simp(Fwd(inner)),
											By(points, assoc))
									})),
								Case(
									"the carried identity is neutral",
									By(backs, returns, oneIn, neutral)),
								Case(
									"each point of S has its carried inverse",
									By(backs, returns, invIn, inverse)))),
						Case(
							"the carried operation commutes",
							By(backs, commutes)))),
				Case(
					"on S",
					By(group.GroupCarrierDef))))
	}),
})}
