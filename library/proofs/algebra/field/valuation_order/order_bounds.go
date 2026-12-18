// order_bounds.go — the ultrametric bounds read against a threshold: sums,
// products, negation and finite sums of elements that are zero or of order
// at least a bound.

package valuation_order

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// OrderSumBound — the ultrametric inequality read against a threshold:
// where x and y are each zero or of order at least t, so is x + y, since
// the order of a nonzero sum is at least the smaller of the two orders.
var OrderSumBound = orderSumBoundThm{family.Add(registry.ProofEntry{
	Name: "OrderSumBound",
	Key:  "prop_549901890788a38b",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀w:(A → int). ∀t:int. ∀x y:A.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"x ∈ F.carrier",
			"y ∈ F.carrier",
			"x = F.zero ∨ t ≤ w(x)",
			"y = F.zero ∨ t ≤ w(y)",
		},
		Conclusion: "x + y = F.zero ∨ t ≤ w(x + y)",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		w *Arrow[A, Int],
		t *Expr[Int],
		x, y *Expr[A],
		h Fact,
	) {
		parts := a.Conjuncts(
			h,
			"w is an order",
			"x lies in F",
			"y lies in F",
			"x is small",
			"y is small")
		order := a.Unfolded(parts[0], ValuationOrderDef)
		a.Cases(a.TermAs[Bool]("x = F.zero"))
		a.When(
			"x is zero, so x + y is y",
			func(b *Argument, xZero Fact) {
				b.Show(
					"x + y is y, which is small",
					ByArith(F, xZero, parts[1], parts[2], parts[4]))
			})
		a.Otherwise(
			"x is not zero",
			func(b *Argument, xNonzero Fact) {
				b.Cases(b.TermAs[Bool]("y = F.zero"))
				b.When(
					"y is zero, so x + y is x",
					func(c *Argument, yZero Fact) {
						c.Show(
							"x + y is x, which is small",
							ByArith(F, yZero, parts[1], parts[2], parts[3]))
					})
				b.Otherwise(
					"both are nonzero",
					func(c *Argument, yNonzero Fact) {
						c.Show(
							"a nonzero x + y has order at least min(w(x), w(y)) ≥ t",
							ByArith(xNonzero, yNonzero, order.At(x, y), parts[1], parts[2], parts[3], parts[4]))
					})
			})
	}),
})}

// OrderProductBound — orders add under products, read against
// thresholds: where x is zero or of order at least s, and y zero or of
// order at least t, the product is zero or of order at least s + t.
var OrderProductBound = orderProductBoundThm{family.Add(registry.ProofEntry{
	Name: "OrderProductBound",
	Key:  "prop_7ed1f289455b44bd",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀w:(A → int). ∀s t:int. ∀x y:A.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"x ∈ F.carrier",
			"y ∈ F.carrier",
			"x = F.zero ∨ s ≤ w(x)",
			"y = F.zero ∨ t ≤ w(y)",
		},
		Conclusion: "x * y = F.zero ∨ s + t ≤ w(x * y)",
	}, func(
		a *Argument,
		F field.FieldFact[on.F],
		w *Arrow[A, Int],
		s, t *Expr[Int],
		x, y *Expr[A],
		h Fact,
	) {
		parts := a.Conjuncts(
			h,
			"w is an order",
			"x lies in F",
			"y lies in F",
			"x is small",
			"y is small")
		order := a.Unfolded(parts[0], ValuationOrderDef)
		a.Show(
			"a product with a zero factor is zero, and otherwise w(xy) = w(x) + w(y)",
			ByArith(F, order.At(x, y), parts[1], parts[2], parts[3], parts[4]))
	}),
})}

// OrderSumStrict — a sum whose larger-order summand is the smaller one keeps
// the order of the other: x + y ≠ 0 and w(x + y) = w(x) when y is zero or of
// order above w(x).
var OrderSumStrict = orderSumStrictThm{family.Add(registry.ProofEntry{
	Name: "OrderSumStrict",
	Key:  "prop_bbbb8884bca9d1f6",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀w:(A → int). ∀x y:A.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"x ∈ F.carrier",
			"y ∈ F.carrier",
			"x ≠ F.zero",
			"y = F.zero ∨ w(x) < w(y)",
		},
		Conclusion: "x + y ≠ F.zero ∧ w(x + y) = w(x)",
	},
		func(a *Argument, F field.FieldFact[on.F], w *Arrow[A, Int], x, y *Expr[A], h Fact) {
			parts := a.Conjuncts(
				h,
				"w is an order",
				"x lies in F",
				"y lies in F",
				"x is not zero",
				"y is zero or of order above w(x)")
			order := a.Unfolded(parts[0], ValuationOrderDef)
			a.Cases(a.TermAs[Bool]("y = F.zero"))
			a.When(
				"y is zero, so x + y is x",
				func(b *Argument, yZero Fact) {
					b.Show(
						"x + y is x, which is not zero",
						ByArith(F, yZero, parts[1], parts[2], parts[3]))
				})
			a.Otherwise(
				"y is not zero, so of order above w(x)",
				func(b *Argument, yNonzero Fact) {
					b.Show(
						"a sum of nonzero terms of two orders has the smaller one",
						ByArith(F, order.At(x, y), parts[1], parts[2], parts[3], yNonzero, parts[4]))
				})
		}),
})}

// NegationOrder — under a valuation the negative of a nonzero element is
// nonzero of the same order: were the orders of x and −x different, their
// sum 0 would be nonzero.
var NegationOrder = negationOrderThm{family.Add(registry.ProofEntry{
	Name: "NegationOrder",
	Key:  "prop_72c0176a3c69fb65",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀v:(A → int). ∀x:A.",
		Hypotheses: []string{
			"valuation_order(field_ring(L), v)",
			"x ∈ L.carrier",
			"x ≠ L.zero",
		},
		Conclusion: "L.neg(x) ≠ L.zero ∧ v(L.neg(x)) = v(x)",
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		v *Arrow[A, Int],
		x *Expr[A],
		order, xIn, nonzero Fact,
	) {
		laws := a.Unfolded(order, ValuationOrderDef)
		a.Show(
			"x + (−x) is 0",
			ByArith(
				L,
				xIn,
				nonzero,
				laws.At(x, a.TermAs[A]("L.neg(x)")),
				comm_ring.NegIn.Read(field.RingOn.Read(L)).AsFact().At(x)))
	}),
})}

// SumOrderBound — under a valuation v, a finite sum of terms each zero or
// with q·v at least t is again zero or with q·v at least t. The ring elements
// that are zero or so bounded hold the identity and, by the ultrametric
// inequality, the sum of two of them: a sum of nonzero terms that does not
// vanish has order at least the smaller of theirs, and q ≥ 0 keeps the bound.
// So they form a commutative monoid under the ring's addition, which holds
// every finite sum of its elements.
var SumOrderBound = sumOrderBoundThm{family.Add(registry.ProofEntry{
	Name: "SumOrderBound",
	Key:  "prop_1fc4baf5ad6a0c93",
	Build: family.Theorem(Statement{
		Binders: "∀R:comm_ring_on(A). ∀v:(A → int). ∀q:num. ∀t:int. ∀f:(B → A). ∀E:set(B).",
		Hypotheses: []string{
			"valuation_order(R, v)",
			"finite(E)",
			"∀j:B. j ∈ E ⇒ f(j) ∈ R.carrier ∧ (f(j) = R.zero ∨ t ≤ &q * v(f(j)))",
		},
		Conclusion: "module_sum(R.add, R.zero, E, f) = R.zero ∨ " +
			"t ≤ &q * v(module_sum(R.add, R.zero, E, f))",
		Abbrev: Abbrev{
			{Name: "ZeroOrAbove", Text: "{z:A | z ∈ R.carrier ∧ (z = R.zero ∨ t ≤ &q * v(z))}"},
		},
	}, func(
		a *Argument,
		R comm_ring.CommRingFact[on.R],
		v *Arrow[A, Int],
		q *Expr[Nat],
		t *Expr[Int],
		f *Arrow[B, A],
		E *Expr[Set[B]],
		valuation, finite, terms Fact,
	) {
		additive := comm_ring.AddMonoidOn.Read(R)
		laws := a.Unfolded(valuation, ValuationOrderDef)
		closed := a.Have(
			"the elements that are zero or so bounded are closed under addition",
			"∀x y:A. x ∈ «ZeroOrAbove» ∧ y ∈ «ZeroOrAbove» ⇒ x + y ∈ «ZeroOrAbove»",
			Derive(func(b *Argument) {
				x := b.FixAs[A]("x")
				y := b.FixAs[A]("y")
				members := b.Assume()
				nonzero := b.Assuming(
					b.TermAs[Bool]("¬(x = R.zero ∨ y = R.zero)"),
					"a zero summand leaves the other summand",
					Given(func(c *Argument, zero Fact) {
						c.Show(
							"the sum is the other summand",
							By(
								Normalized,
								members,
								zero,
								comm_monoid.LeftIdentityOn.Read(additive),
								comm_monoid.RightIdentityOn.Read(additive)))
					}))
				sum := b.TermAs[A]("x + y")
				b.Cases(b.TermAs[Bool]("v(x) ≤ v(y)"))
				b.When(
					"the smaller order is v(x), and q·v(x) ≤ q·v(x + y)",
					func(c *Argument, smaller Fact) {
						c.Show(
							"by the ultrametric inequality",
							ByArith(
								laws.At(x, y),
								smaller,
								nonzero,
								members,
								comm_monoid.OpIn.Read(additive).AsFact().At(x, y),
								int_ring.LessEqMulLeft.At(c.TermAs[Int]("&q"), v.Apply(x), v.Apply(sum))))
					})
				b.Otherwise(
					"the smaller order is v(y), and q·v(y) ≤ q·v(x + y)",
					func(c *Argument, larger Fact) {
						c.Show(
							"by the ultrametric inequality",
							ByArith(
								laws.At(x, y),
								larger,
								nonzero,
								members,
								comm_monoid.OpIn.Read(additive).AsFact().At(x, y),
								int_ring.LessEqMulLeft.At(c.TermAs[Int]("&q"), v.Apply(y), v.Apply(sum))))
					})
			}))
		monoid := a.Have(
			"so they are a commutative monoid under the ring's addition",
			"comm_monoid_on(«ZeroOrAbove», R.add, R.zero)",
			Unfold(comm_monoid.CommMonoidOn),
			By(
				closed,
				comm_monoid.IdentityIn.Read(additive),
				comm_monoid.CommOn.Read(additive),
				comm_monoid.AssocOn.Read(additive),
				comm_monoid.LeftIdentityOn.Read(additive)))
		a.Show(
			"which holds the finite sum of its elements",
			By(finite, terms, finite_sum.ModuleSumIn.Read(monoid).At(E, f)))
	}),
})}
