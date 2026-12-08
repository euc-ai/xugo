// uniformizer.go — a homomorphism of valued fields that carries the elements of
// nonnegative order to elements of nonnegative order, and an element of order
// one to one of order one, keeps every order.

package valuation_order

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring_homomorphism"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/registry"
)

// UniformizerKeepsOrder — a homomorphism σ of fields valued by v and w, which
// sends the elements of nonnegative v-order to elements of nonnegative
// w-order and an element π of v-order one to one of w-order one, keeps every
// order. An element of v-order zero and its inverse both have nonnegative
// order, so their images do and the image has w-order zero; an element of
// v-order m ≥ 0 is such a unit times πᵐ; and an element of negative order is
// the inverse of one of positive order.
var UniformizerKeepsOrder = uniformizerKeepsOrderThm{family.Add(registry.ProofEntry{
	Name: "UniformizerKeepsOrder",
	Key:  "prop_a23fcc3f1f0c0754",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀G:field_on(B). ∀σ:(A → B). ∀v:(A → int). ∀w:(B → int). ∀π g:A.",
		Hypotheses: []string{
			"ring_homomorphism(field_ring(F), field_ring(G), σ)",
			"valuation_order(field_ring(F), v)",
			"valuation_order(field_ring(G), w)",
			"∀x:A. x ∈ F.carrier ∧ x ≠ F.zero ∧ &0 ≤ v(x) ⇒ &0 ≤ w(σ(x))",
			"π ∈ F.carrier",
			"π ≠ F.zero",
			"v(π) = &1",
			"w(σ(π)) = &1",
			"g ∈ F.carrier",
			"g ≠ F.zero",
		},
		Conclusion: "w(σ(g)) = v(g)",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		G field.FieldFact[on.G],
		σ *Arrow[A, B],
		v *Arrow[A, Int],
		w *Arrow[B, Int],
		π, g *Expr[A],
		hom, valuedF, valuedG, local, πIn, πNonzero, πOrder, σπOrder, gIn, gNonzero Fact,
	) {
		opsG := a.TermAs[FieldOps[B]]("G")
		powers := comm_monoid.PowIn.Read(comm_ring.MulMonoidOn.Read(field.RingOn.Read(F)))
		nonzero := a.Have(
			"σ is injective, so it keeps nonzero elements nonzero",
			"∀x:A. x ∈ F.carrier ∧ x ≠ F.zero ⇒ σ(x) ∈ G.carrier ∧ σ(x) ≠ G.zero",
			By(
				F,
				G,
				hom,
				ring_homomorphism.FieldHomomorphismInjective,
				ring_homomorphism.ZeroIffImageZero.Read(hom),
				ring_homomorphism.MapIn.Read(hom)))
		units := a.Have(
			"an element of order zero goes to one of order zero: it and "+
				"its inverse have nonnegative order, and so do their images",
			"∀x:A. x ∈ F.carrier ∧ x ≠ F.zero ∧ v(x) = &0 ⇒ w(σ(x)) = &0",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				unit := b.Assume()
				b.Show(
					"w(σ(x)) and w(σ(x⁻¹)) = −w(σ(x)) are both nonnegative",
					ByArith(
						F,
						G,
						unit,
						nonzero.At(x),
						local.At(x),
						local.At(b.TermAs[A]("F.inv(x)")),
						valuedF,
						valuedG,
						hom,
						InverseOrder.Read(F).At(v),
						InverseOrder.Read(G).At(w),
						ring_homomorphism.FieldHomomorphismMapInv.Read(F).AsFact().At(opsG, σ, x),
						field.InvIn.Read(F),
						field.InvEqZeroOn.Read(F)))
			}))
		nonnegative := a.Have(
			"an element of order m ≥ 0 is a unit times πᵐ, and σ(π)ᵐ has order m",
			"∀x:A. x ∈ F.carrier ∧ x ≠ F.zero ∧ &0 ≤ v(x) ⇒ w(σ(x)) = v(x)",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				given := b.Assume()
				m, order := b.ObtainAs[Nat](
					"the order of x is a natural number m",
					"∃m:num. v(x) = &m",
					By(given, int_embed.OfNumExists),
					Named("m"))
				power := b.Have(
					"πᵐ is a nonzero element of order m",
					"monoid_pow(F.mul, F.one, π, m) ∈ F.carrier ∧ "+
						"monoid_pow(F.mul, F.one, π, m) ≠ F.zero ∧ "+
						"v(monoid_pow(F.mul, F.one, π, m)) = &m",
					ByArith(
						πNonzero,
						πOrder,
						πIn,
						valuedF,
						PowerOrder.Read(F).At(v, b.MemberOf[on.F](π, πIn), m),
						powers.AsFact().At(π, m)))
				p, pDef := b.LetAs[A]("p", "monoid_pow(F.mul, F.one, π, m)")
				quotient := b.Have(
					"x·p⁻¹ is a nonzero element of F",
					"x * F.inv(p) ∈ F.carrier ∧ x * F.inv(p) ≠ F.zero",
					By(
						power,
						given,
						field.InvIn.Read(F).AsFact().At(p),
						field.InvEqZeroOn.Read(F).AsFact().At(p),
						field.MulEqZeroOn.Read(F).AsFact().At(x, b.TermAs[A]("F.inv(p)")),
						comm_ring.MulIn.Read(field.RingOn.Read(F)).AsFact().At(x, b.TermAs[A]("F.inv(p)"))))
				cancels := b.Have(
					"and x·p⁻¹·p = x",
					"x * F.inv(p) * p = x",
					ByArith(F, power, given))
				y := b.TermAs[A]("x * F.inv(p)")
				productF := b.Unfolded(valuedF, ValuationOrderDef)
				unit := b.Have(
					"so x·p⁻¹ has order m − m = 0",
					"v(x * F.inv(p)) = &0",
					ByArith(order, power, quotient, cancels, productF.At(y, p)))
				productG := b.Unfolded(valuedG, ValuationOrderDef)
				b.Show(
					"w(σ(x)) = w(σ(x·p⁻¹)) + w(σ(π)ᵐ) = 0 + m",
					ByArith(
						G,
						πNonzero,
						pDef,
						order,
						unit,
						σπOrder,
						πIn,
						valuedG,
						power,
						quotient,
						cancels,
						units.At(y),
						nonzero.At(y),
						nonzero.At(p),
						nonzero.At(π),
						productG.At(σ.Apply(y), σ.Apply(p)),
						ring_homomorphism.MapMul.Read(hom).AsFact().At(y, p),
						ring_homomorphism.RingMapPower.Read(hom).AsFact().At(m, π),
						PowerOrder.At(opsG, w, σ.Apply(π), m)))
			}))
		a.Cases(a.TermAs[Bool]("&0 ≤ v(g)"))
		a.When(
			"g of nonnegative order is the case above",
			func(b *Argument, nonneg Fact) {
				b.Show(
					"so w(σ(g)) = v(g)",
					By(gNonzero, nonneg, gIn, nonnegative.At(g)))
			})
		a.Otherwise(
			"g of negative order has an inverse of positive order, and σ(g⁻¹) = σ(g)⁻¹",
			func(b *Argument, negative Fact) {
				b.Show(
					"so −w(σ(g)) = w(σ(g⁻¹)) = v(g⁻¹) = −v(g)",
					ByArith(
						F,
						G,
						gNonzero,
						negative,
						gIn,
						valuedF,
						valuedG,
						hom,
						nonzero.At(g),
						nonnegative.At(b.TermAs[A]("F.inv(g)")),
						InverseOrder.Read(F).At(v),
						InverseOrder.Read(G).At(w),
						ring_homomorphism.FieldHomomorphismMapInv.Read(F).AsFact().At(opsG, σ, g),
						field.InvIn.Read(F).AsFact().At(g),
						field.InvEqZeroOn.Read(F).AsFact().At(g)))
			})
	}),
})}
