// bijections.go — multiplying on the right by an element of a group, and inverting, map the group
// one-to-one onto itself.

package group

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/sets/functions"
	"github.com/euc-ai/xugo/library/registry"
)

// MulRightBijectiveOn — multiplying on the right by an element a of the group maps the group
// one-to-one onto itself: multiplying by the inverse of a undoes it on either side, and neither
// product leaves the group.
var MulRightBijectiveOn = mulRightBijectiveOnThm{family.Add(registry.ProofEntry{
	Name: "MulRightBijectiveOn",
	Key:  "prop_752acbb0807bc5fc",
	Build: GroupOn.Law(Statement{
		Binders:    "∀a:A.",
		Hypotheses: []string{"a ∈ G.carrier"},
		Conclusion: "bijective_on(G.carrier, G.carrier, λx:A. x * a)",
	},
		func(arg *Argument, group GroupFact[on.G], a *Member[A, on.G]) {
			carrier := arg.TermAs[Set[A]]("G.carrier")
			right := arg.TermAs[Fun[A, A]]("λx:A. x * a")
			back := arg.TermAs[Fun[A, A]]("λx:A. x * G.inv(a)")
			inverses := arg.Have(
				"multiplying by a and then by its inverse, or the other way "+
					"round, gives an element back, and neither product leaves the group",
				Statement{
					Binders:    "∀x:A.",
					Hypotheses: []string{"x ∈ G.carrier"},
					Conclusion: "x * a * G.inv(a) = x ∧ " +
						"x * G.inv(a) * a = x ∧ " +
						"x * a ∈ G.carrier ∧ " +
						"x * G.inv(a) ∈ G.carrier",
				},
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					xm := b.MemberOf[on.G](x, b.Assume())
					inverse := b.TermAs[A]("G.inv(a)")
					inverseIn := b.Have(
						"the inverse of a lies in the group",
						"G.inv(a) ∈ G.carrier",
						By(InvIn, group, a))
					b.Show(
						"a cancels against its inverse on the right, and the group is closed under its product",
						By(
							MulInvCancelRightOn.Read(group).At(a, xm),
							InvMulCancelRightOn.Read(group).At(a, xm),
							MulIn.Read(group).At(xm, a),
							MulIn.Read(group).At(xm, b.MemberOf[on.G](inverse, inverseIn))))
				}))
			arg.Show(
				"so multiplying by a on the right is one-to-one on the group and onto it",
				Unfold(functions.BijectiveOnDef),
				By(inverses, functions.TwoSidedInverseBijection.At(carrier, carrier, right, back)))
		}),
})}

// InvBijectiveOn — inverting maps the group one-to-one onto itself: the inverse of an element
// lies in the group, and inverting twice gives the element back.
var InvBijectiveOn = invBijectiveOnThm{family.Add(registry.ProofEntry{
	Name: "InvBijectiveOn",
	Key:  "prop_45a2ae5542f63556",
	Build: GroupOn.Law("bijective_on(G.carrier, G.carrier, G.inv)",
		func(arg *Argument, group GroupFact[on.G]) {
			carrier := arg.TermAs[Set[A]]("G.carrier")
			inversion := arg.TermAs[Fun[A, A]]("G.inv")
			round := arg.Have(
				"the inverse of an element lies in the group, and inverting twice gives the element back",
				"∀x:A. x ∈ G.carrier ⇒ G.inv(x) ∈ G.carrier ∧ G.inv(G.inv(x)) = x",
				Derive(func(b *Argument) {
					x := b.FixAs[A]("x")
					xm := b.MemberOf[on.G](x, b.Assume())
					b.Show(
						"a group is closed under its inverse, which undoes itself",
						By(InvIn.Read(group).At(xm), InvInvOn.Read(group).At(xm)))
				}))
			arg.Show(
				"so inverting is one-to-one on the group and onto it, being its own inverse",
				Unfold(functions.BijectiveOnDef),
				By(round, functions.TwoSidedInverseBijection.At(carrier, carrier, inversion, inversion)))
		}),
})}
