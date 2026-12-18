// completion_order.go — the order on the completion: eventual orders of
// sequences add under products and bound sums from below, so the order
// read off representatives is a valuation of the completion.

package field_completion

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/registry"
)

// AdicEventualNotNull — a sequence eventually nonzero and of one order k is
// not null: from some index on its terms stay outside the ball of radius
// |k| + 1.
var AdicEventualNotNull = adicEventualNotNullThm{family.Add(registry.ProofEntry{
	Name: "AdicEventualNotNull",
	Key:  "prop_1752bc6179f5e990",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a:(num → complex). ∀k:int.",
		Hypotheses: []string{
			"adic_eventual_order(F, w, a, k)",
		},
		Conclusion: "a ∉ adic_null(F, w)",
	},
		func(
			arg *Argument,
			F field.FieldFact[on.F],
			w *Arrow[Complex, Int],
			a *Arrow[Nat, Complex],
			k *Expr[Int],
			eventual Fact,
		) {
			_, order := arg.UnpackAs[Nat](arg.Unfolded(eventual, AdicEventualOrderDef), "m")
			far := arg.Have(
				"past any index some term lies outside the ball of radius |k| + 1",
				"∀n:num. ∃i:num. n ≤ i ∧ a(i) ∉ adic_ball(F, w, num_of_int(abs(k)) + 1)",
				Derive(func(b *Argument) {
					b.FixAs[Nat]("n")
					late := b.TermAs[Nat]("n + m")
					b.Take(late)
					bounds := b.Have(
						"k is below |k| + 1, and n + m is past n and m",
						"k < &(num_of_int(abs(k)) + 1) ∧ n ≤ n + m ∧ m ≤ n + m",
						ByArith(int_embed.NumOfIntSection.At(b.TermAs[Int]("abs(k)"))))
					b.Show(
						"a(n + m) is nonzero, of order k below |k| + 1",
						Simp(Fwd(AdicBallDef)),
						ByArith(order.At(late), bounds))
				}))
			arg.Show(
				"the terms do not stay in that ball",
				Simp(Fwd(AdicNullDef)),
				By(far))
		}),
})}

// AdicEventualOrderArith — eventual orders follow the valuation: a product of
// sequences eventually of orders k and l is eventually of order k + l, an
// eventual order of their sum is at least min(k, l), and is min(k, l) when
// k ≠ l.
var AdicEventualOrderArith = adicEventualOrderArithThm{family.Add(registry.ProofEntry{
	Name: "AdicEventualOrderArith",
	Key:  "prop_4921cac95f223700",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(complex). ∀w:(complex → int). ∀a b:(num → complex). ∀k l:int.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"∀i:num. a(i) ∈ F.carrier",
			"∀i:num. b(i) ∈ F.carrier",
			"adic_eventual_order(F, w, a, k)",
			"adic_eventual_order(F, w, b, l)",
		},
		Conclusion: "adic_eventual_order(F, w, λi:num. F.mul(a(i), b(i)), k + l) ∧ " +
			"(∀j:int. adic_eventual_order(F, w, λi:num. F.add(a(i), b(i)), j) ⇒ COND(k ≤ l, k, l) ≤ j) ∧ " +
			"(k ≠ l ⇒ adic_eventual_order(F, w, λi:num. F.add(a(i), b(i)), COND(k ≤ l, k, l)))",
	},
		func(
			arg *Argument,
			F field.FieldFact[on.F],
			w *Arrow[Complex, Int],
			a, b *Arrow[Nat, Complex],
			k, l *Expr[Int],
			h Fact,
		) {
			parts := arg.Conjuncts(
				h,
				"w is an order",
				"a lies in F",
				"b lies in F",
				"a is eventually nonzero, of order k",
				"b is eventually nonzero, of order l")
			_, aOrder := arg.UnpackAs[Nat](arg.Unfolded(parts[3], AdicEventualOrderDef), "m₁")
			_, bOrder := arg.UnpackAs[Nat](arg.Unfolded(parts[4], AdicEventualOrderDef), "m₂")
			order := arg.Unfolded(parts[0], valuation_order.ValuationOrderDef)
			product := arg.Have(
				"past m₁ + m₂ the products are nonzero, of order k + l",
				"∃m:num. ∀i:num. m ≤ i ⇒ F.mul(a(i), b(i)) ≠ F.zero ∧ w(F.mul(a(i), b(i))) = k + l",
				Derive(func(c *Argument) {
					c.Take(c.TermAs[Nat]("m₁ + m₂"))
					i := c.FixAs[Nat]("i")
					late := c.Assume()
					past := c.Have(
						"i is past m₁ and m₂",
						"m₁ ≤ i ∧ m₂ ≤ i",
						ByArith(late))
					c.Show(
						"orders add under products",
						ByArith(
							F,
							order.At(a.Apply(i), b.Apply(i)),
							parts[1].At(i),
							parts[2].At(i),
							aOrder.At(i),
							bOrder.At(i),
							past))
				}))
			lower := arg.Have(
				"an eventual order of the sums is at least min(k, l)",
				Statement{
					Binders: "∀j:int.",
					Hypotheses: []string{
						"∃m:num. ∀i:num. m ≤ i ⇒ F.add(a(i), b(i)) ≠ F.zero ∧ w(F.add(a(i), b(i))) = j",
					},
					Conclusion: "COND(k ≤ l, k, l) ≤ j",
				},
				Derive(func(c *Argument) {
					c.FixAs[Int]("j")
					_, sum := c.UnpackAs[Nat](c.Assume(), "m₃")
					late := c.TermAs[Nat]("m₁ + m₂ + m₃")
					past := c.Have(
						"m₁ + m₂ + m₃ is past each",
						"m₁ ≤ m₁ + m₂ + m₃ ∧ m₂ ≤ m₁ + m₂ + m₃ ∧ m₃ ≤ m₁ + m₂ + m₃",
						ByArith())
					c.Show(
						"there the sum has order j, at least the smaller of k and l",
						ByArith(
							order.At(a.Apply(late), b.Apply(late)),
							parts[1].At(late),
							parts[2].At(late),
							aOrder.At(late),
							bOrder.At(late),
							sum.At(late),
							past))
				}))
			unequal := arg.Have(
				"for k ≠ l, past m₁ + m₂ the sums are nonzero, of order min(k, l)",
				Statement{
					Hypotheses: []string{"k ≠ l"},
					Conclusion: "∃m:num. ∀i:num. " +
						"    m ≤ i ⇒ F.add(a(i), b(i)) ≠ F.zero ∧ w(F.add(a(i), b(i))) = COND(k ≤ l, k, l)",
				},
				Derive(func(c *Argument) {
					apart := c.Assume()
					c.Take(c.TermAs[Nat]("m₁ + m₂"))
					i := c.FixAs[Nat]("i")
					late := c.Assume()
					past := c.Have(
						"i is past m₁ and m₂",
						"m₁ ≤ i ∧ m₂ ≤ i",
						ByArith(late))
					c.Show(
						"a sum of nonzero terms of two orders has the smaller one",
						ByArith(
							apart,
							order.At(a.Apply(i), b.Apply(i)),
							parts[1].At(i),
							parts[2].At(i),
							aOrder.At(i),
							bOrder.At(i),
							past))
				}))
			arg.Show(
				"the three laws",
				Simp(Fwd(AdicEventualOrderDef)),
				By(product, lower, unequal))
		}),
})}
