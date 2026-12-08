// signed_orders.go — the order of an integer power of a nonzero element of a
// field under a valuation.

package signed_power

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/registry"
)

// SignedPowerOrder — under a valuation on a field, the integer power of a
// nonzero element g at m, gᵐ for m ≥ 0 and (g⁻¹)⁻ᵐ for m < 0, has order
// m·v(g): a natural power multiplies the order of its base (PowerOrder), and
// g⁻¹ has the order opposite to that of g (InverseOrder).
var SignedPowerOrder = signedPowerOrderThm{family.Add(registry.ProofEntry{
	Name: "SignedPowerOrder",
	Key:  "prop_9147437e66735aaa",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀v:(A → int). ∀g:A. ∀m:int.",
		Hypotheses: []string{
			"valuation_order(field_ring(L), v)",
			"g ∈ L.carrier",
			"g ≠ L.zero",
		},
		Conclusion: "v(«signedPower»(m)) = m * v(g)",
		Abbrev: Abbrev{
			{Name: "signedPower", Text: "λn:int. " +
				"    COND(&0 ≤ n, " +
				"        monoid_pow(L.mul, L.one, g, num_of_int(n)), " +
				"        monoid_pow(L.mul, L.one, L.inv(g), num_of_int(-n)))"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		v *Arrow[A, Int],
		g *Expr[A],
		m *Expr[Int],
		valuation, gIn, gNonzero Fact,
	) {
		ambient := a.TermAs[FieldOps[A]]("L")
		gm := a.MemberOf[on.L](g, gIn)
		inverse := field.InvIn.Read(L).At(gm)
		opposite := a.Have(
			"g⁻¹ is not zero and has the order opposite to that of g",
			"L.inv(g) ≠ L.zero ∧ v(L.inv(g)) = -v(g)",
			By(
				valuation,
				gIn,
				gNonzero,
				field.InvEqZeroOn.Read(L).At(gm),
				At(valuation_order.InverseOrder, ambient, v)))
		a.Cases(a.TermAs[Bool]("&0 ≤ m"))
		a.When(
			"at m ≥ 0 the power is the natural power of g at m",
			func(b *Argument, nonnegative Fact) {
				b.Show(
					"its order is m times that of g",
					ByArith(
						nonnegative,
						valuation,
						gIn,
						gNonzero,
						At(valuation_order.PowerOrder.Read(L), v, g, b.TermAs[Nat]("num_of_int(m)")),
						int_embed.NumOfIntSection.At(m)))
			})
		a.Otherwise(
			"at m < 0 the power is the natural power of g⁻¹ at −m",
			func(b *Argument, negative Fact) {
				positive := b.Have(
					"−m is not negative",
					"&0 ≤ -m",
					ByArith(negative))
				b.Show(
					"its order is −m times that of g⁻¹, which is m times that of g",
					ByArith(
						negative,
						positive,
						valuation,
						inverse,
						opposite,
						At(valuation_order.PowerOrder.Read(L), v, b.TermAs[A]("L.inv(g)"), b.TermAs[Nat]("num_of_int(-m)")),
						int_embed.NumOfIntSection.At(b.TermAs[Int]("-m"))))
			})
	}),
})}
