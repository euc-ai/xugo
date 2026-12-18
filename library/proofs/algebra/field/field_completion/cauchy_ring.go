// cauchy_ring.go — what the Cauchy sequences of a field with an integer
// valuation are built on: the termwise ring of sequences in the field, and
// the balls about zero closed under addition and negation.

package field_completion

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/abelian_group"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/group"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/registry"
)

// AdicSequenceRingOn — the sequences in a field form a commutative ring
// under termwise operations: each ring law of the sequences is the law of
// the field read at every index.
var AdicSequenceRingOn = adicSequenceRingOnThm{family.Add(registry.ProofEntry{
	Name: "AdicSequenceRingOn",
	Key:  "prop_964c5a33b0d6cb54",
	Build: family.Theorem("∀F:field_on(A). comm_ring_on(adic_sequence_ring(F))",
		func(a *Argument, F field.FieldFact[on.F]) {
			a.Do(
				Unfold(comm_ring.CommRingOn),
				Unfold(ring.RingOn),
				Unfold(abelian_group.AbelianGroupOn),
				Unfold(group.GroupOn),
				Funext())
			laws := a.Unfolded(
				a.Unfolded(
					a.Unfolded(
						a.Unfolded(field.RingOn.Read(F), comm_ring.CommRingOn),
						ring.RingOn),
					abelian_group.AbelianGroupOn),
				group.GroupOn)
			a.Show(
				"termwise, each law is the law of F at every index",
				By(laws))
		}),
})}

// AdicBallClosed — a ball about zero is an additive subgroup of F: it holds
// x + y, −x and x − y with x and y, by the ultrametric inequality and since
// negation keeps the order.
var AdicBallClosed = adicBallClosedThm{family.Add(registry.ProofEntry{
	Name: "AdicBallClosed",
	Key:  "prop_3d7ac7ae51da5bd1",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀w:(A → int). ∀n:num. ∀x y:A.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"x ∈ adic_ball(F, w, n)",
			"y ∈ adic_ball(F, w, n)",
		},
		Conclusion: "F.add(x, y) ∈ adic_ball(F, w, n) ∧ " +
			"F.neg(x) ∈ adic_ball(F, w, n) ∧ " +
			"F.sub(x, y) ∈ adic_ball(F, w, n)",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		w *Arrow[A, Int],
		n *Expr[Nat],
		x, y *Expr[A],
		h Fact,
	) {
		parts := a.Conjuncts(
			h,
			"w is an order",
			"x lies in the ball",
			"y lies in the ball")
		xs := a.Conjuncts(
			a.Unfolded(parts[1], AdicBallDef),
			"x lies in F",
			"x is zero or of order at least n")
		ys := a.Conjuncts(
			a.Unfolded(parts[2], AdicBallDef),
			"y lies in F",
			"y is zero or of order at least n")
		ring := field.RingOn.Read(F)
		negation := a.Have(
			"negation keeps an element of F zero or of order at least n",
			Statement{
				Binders:    "∀z:A.",
				Hypotheses: []string{"z ∈ F.carrier", "z = F.zero ∨ &n ≤ w(z)"},
				Conclusion: "F.neg(z) ∈ F.carrier ∧ (F.neg(z) = F.zero ∨ &n ≤ w(F.neg(z)))",
			},
			Derive(func(b *Argument) {
				z := b.FixAs[A]("z")
				zs := b.Conjuncts(
					b.Assume(),
					"z lies in F",
					"z is zero or of order at least n")
				b.Cases(b.TermAs[Bool]("z = F.zero"))
				b.When(
					"z is zero, and so is −z",
					func(c *Argument, zero Fact) {
						c.Show(
							"−z = 0 lies in F",
							ByArith(F, zero, zs[0], comm_ring.NegIn.Read(ring)))
					})
				b.Otherwise(
					"z is not zero",
					func(c *Argument, nonzero Fact) {
						zm := c.MemberOf[on.F](z, zs[0])
						c.Show(
							"w(−z) = w(z) ≥ n",
							ByArith(
								F,
								parts[0],
								zs[1],
								nonzero,
								comm_ring.NegIn.Read(ring),
								valuation_order.NegationOrder.Read(F).At(w, zm)))
					})
			}))
		xm := a.MemberOf[on.F](x, xs[0])
		ym := a.MemberOf[on.F](y, ys[0])
		t := a.TermAs[Int]("&n")
		minusY := a.Conjuncts(
			GroupPremises(ys[0], ys[1], negation.At(y)),
			"−y lies in F",
			"−y is zero or of order at least n")
		mym := a.MemberOf[on.F](a.TermAs[A]("F.neg(y)"), minusY[0])
		sum := a.Have(
			"x + y stays in the ball",
			"F.add(x, y) ∈ adic_ball(F, w, n)",
			Simp(Fwd(AdicBallDef)),
			By(
				comm_ring.AddIn.Read(ring).At(xm, ym),
				valuation_order.OrderSumBound.Read(F).At(w, t, xm, ym),
				parts[0],
				xs[1],
				ys[1]))
		neg := a.Have(
			"−x stays in the ball",
			"F.neg(x) ∈ adic_ball(F, w, n)",
			Simp(Fwd(AdicBallDef)),
			By(negation.At(x), xs[0], xs[1]))
		difference := a.Have(
			"x − y = x + (−y) stays in the ball",
			"F.sub(x, y) ∈ adic_ball(F, w, n)",
			Simp(Fwd(AdicBallDef)),
			By(
				Normalized,
				comm_ring.SubAddNegOn.Read(ring).At(xm, ym),
				comm_ring.AddIn.Read(ring).At(xm, mym),
				valuation_order.OrderSumBound.Read(F).At(w, t, xm, mym),
				parts[0],
				xs[1],
				minusY[1]))
		a.Show(
			"the three memberships",
			By(sum, neg, difference))
	}),
})}
