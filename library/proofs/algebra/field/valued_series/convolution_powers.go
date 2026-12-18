// convolution_powers.go — the orders of the coefficients of the convolution
// powers of a series whose terms grow in order with their degree.

package valued_series

import (
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/finite_sum"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/polynomial/polynomial"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/sets/num_segment"
	"github.com/euc-ai/xugo/library/proofs/vector/vec_space"
	"github.com/euc-ai/xugo/library/registry"
)

// ConvolutionPowerOrder — under a valuation v, let c be a sequence in L with
// c(0) = 0 whose term of degree i is zero or has q·v(c(i)) ≥ q·i·n − e·(i − 1).
// Then the coefficient of degree m of the k-th convolution power of c is zero
// or has q·v ≥ q·m·n − e·(m − k). By induction on k: the 0-th power is 1 at
// degree 0 and 0 elsewhere; the coefficient of degree m of the (k + 1)-th is
// the sum over i ≤ m of c(i) times the coefficient of degree m − i of the
// k-th, each term zero or with the orders of its factors adding up to the
// bound, and a finite sum keeps the bound.
var ConvolutionPowerOrder = convolutionPowerOrderThm{family.Add(registry.ProofEntry{
	Name: "ConvolutionPowerOrder",
	Key:  "prop_b6260df571e07bf2",
	Build: family.Theorem(Statement{
		Binders: "∀L:field_on(A). ∀v:(A → int). ∀c:(num → A). ∀q n e k m:num.",
		Hypotheses: []string{
			"valuation_order(field_ring(L), v)",
			"∀i:num. c(i) ∈ L.carrier",
			"c(0) = L.zero",
			"∀i:num. c(i) = L.zero ∨ &q * &i * &n ≤ &q * v(c(i)) + &e * (&i - &1)",
		},
		Conclusion: "«pow»(k, m) ∈ L.carrier ∧ " +
			"(«pow»(k, m) = L.zero ∨ &q * &m * &n ≤ &q * v(«pow»(k, m)) + &e * (&m - &k))",
		Abbrev: Abbrev{
			{Name: "pow", Text: "λk:num. λm:num. polynomial_pow(L.add, L.zero, L.mul, L.one, c, k, m)"},
		},
	}, func(
		a *Argument,
		L field.FieldFact[on.L],
		v *Arrow[A, Int],
		c *Arrow[Nat, A],
		q, n, e *Expr[Nat],
		h Fact,
	) {
		parts := a.Conjuncts(
			h,
			"v is an order",
			"every term lies in L",
			"the constant term vanishes",
			"the term of degree i is zero or of order at least (q·i·n − e·(i − 1))/q")
		ring := field.RingOn.Read(L)
		laws := a.Unfolded(parts[0], valuation_order.ValuationOrderDef)
		k := ext.As[Nat](a.Binder("k"))
		a.Induct(k)
		a.Base(
			"the 0-th power is 1 at degree 0 and 0 elsewhere",
			func(b *Argument) {
				b.FixAs[Nat]("m")
				unit := b.Have(
					"the 0-th power is the unit sequence",
					"«pow»(0, m) = COND(m = 0, L.one, L.zero)",
					By(L, polynomial.PolynomialPowZero.Read(ring).At(c), vec_space.BasisVectorDef))
				b.Cases(b.TermAs[Bool]("m = 0"))
				b.When(
					"at degree 0 the coefficient is 1, of order 0",
					func(d *Argument, zero Fact) {
						d.Show(
							"and 0 ≤ 0",
							ByArith(
								L,
								unit,
								zero,
								parts[0],
								valuation_order.InverseOrder.Read(L).At(v),
								comm_ring.OneIn.Read(ring),
								field.FieldRingDef))
					})
				b.Otherwise(
					"elsewhere the coefficient is 0",
					func(d *Argument, nonzero Fact) {
						d.Show(
							"which lies in L",
							By(L, nonzero, unit, comm_ring.ZeroIn.Read(ring), field.FieldRingDef))
					})
			})
		a.Step(
			"one factor c more convolves the coefficients with those of c",
			func(b *Argument, ih Fact) {
				m := b.FixAs[Nat]("m")
				convolution := b.Have(
					"the coefficient of degree m of the (k + 1)-th power is a sum over i ≤ m",
					"«pow»(suc(k), m) = "+
						"module_sum(L.add, L.zero, {i:num | i ≤ m}, λi:num. L.mul(c(i), «pow»(k, m - i)))",
					By(L, polynomial.PolynomialPowSuc.Read(ring).At(k, c), polynomial.PolynomialMulDef))
				terms := b.Have(
					"each term lies in L and is zero or of q-scaled order at least q·m·n − e·(m − (k + 1))",
					Statement{
						Binders:    "∀i:num.",
						Hypotheses: []string{"i ∈ {i:num | i ≤ m}"},
						Conclusion: "L.mul(c(i), «pow»(k, m - i)) ∈ L.carrier ∧ " +
							"(L.mul(c(i), «pow»(k, m - i)) = L.zero ∨ " +
							"    &q * &m * &n - &e * (&m - &suc(k)) ≤ &q * v(L.mul(c(i), «pow»(k, m - i))))",
					},
					Derive(func(d *Argument) {
						i := d.FixAs[Nat]("i")
						inRange := d.Assume()
						coefficient := d.TermAs[A]("«pow»(k, m - i)")
						factor := d.TermAs[A]("c(i)")
						shifted := d.TermAs[Nat]("m - i")
						product := comm_ring.MulIn.Read(ring).AsFact().At(factor, coefficient)
						nonzero := d.Assuming(
							d.TermAs[Bool]("¬(c(i) = L.zero ∨ «pow»(k, m - i) = L.zero)"),
							"a zero factor makes the term zero",
							Given(func(f *Argument, zero Fact) {
								f.Do(zero.SplitDisj(
									LeftHolds(
										"c(i) is zero",
										Given(func(g *Argument, left Fact) {
											g.Show(
												"so is the term",
												ByArith(L, parts[1].At(i), ih.At(shifted), left, product, field.FieldRingDef))
										})),
									RightHolds(
										"the coefficient of degree m − i of the k-th power is zero",
										Given(func(g *Argument, right Fact) {
											g.Show(
												"so is the term",
												ByArith(L, parts[1].At(i), ih.At(shifted), right, product, field.FieldRingDef))
										}))))
							}))
						orders := d.Have(
							"the order of the term is the sum of the orders of its factors",
							"v(L.mul(c(i), «pow»(k, m - i))) = v(c(i)) + v(«pow»(k, m - i))",
							By(nonzero, laws.At(factor, coefficient), parts[1].At(i), ih.At(shifted)))
						within := d.Have(
							"i ≤ m",
							"i ≤ m",
							BySets(inRange))
						cast := d.Have(
							"so m − i is the integer difference",
							"int_of_num(m - i) = int_of_num(m) - int_of_num(i)",
							By(within, int_embed.OfNumSub.At(i, m)))
						inner := d.Have(
							"the coefficient of degree m − i of the k-th power is "+
								"zero or of order at least (q·(m − i)·n − e·(m − i − k))/q",
							"«pow»(k, m - i) = L.zero ∨ "+
								"int_of_num(q) * int_of_num(m - i) * int_of_num(n) ≤ "+
								"int_of_num(q) * v(«pow»(k, m - i)) + int_of_num(e) * (int_of_num(m - i) - int_of_num(k))",
							By(ih.At(shifted)))
						d.Do(orders.Rw(), cast.Rw())
						d.Show(
							"the orders of the two factors add up to the bound",
							ByArith(
								L,
								nonzero,
								parts[1].At(i),
								ih.At(shifted),
								parts[3].At(i),
								inner,
								product,
								field.FieldRingDef))
					}))
				sumTerms := b.TermAs[Fun[Nat, A]]("λi:num. L.mul(c(i), «pow»(k, m - i))")
				below := b.TermAs[Set[Nat]]("{i:num | i ≤ m}")
				bound := b.Have(
					"a finite sum of such terms is zero or of q-scaled order at least that bound",
					"module_sum(L.add, L.zero, {i:num | i ≤ m}, λi:num. L.mul(c(i), «pow»(k, m - i))) = L.zero ∨ "+
						"int_of_num(q) * int_of_num(m) * int_of_num(n) - "+
						"int_of_num(e) * (int_of_num(m) - int_of_num(suc(k))) ≤ "+
						"int_of_num(q) * "+
						"v(module_sum(L.add, L.zero, {i:num | i ≤ m}, λi:num. L.mul(c(i), «pow»(k, m - i))))",
					By(
						L,
						terms,
						parts[0],
						num_segment.FiniteBelow.At(m),
						field.FieldRingDef,
						At(
							Read(valuation_order.SumOrderBound, ring),
							v,
							q,
							b.TermAs[Int](
								"int_of_num(q) * int_of_num(m) * int_of_num(n) - "+
									"int_of_num(e) * (int_of_num(m) - int_of_num(suc(k)))"),
							sumTerms,
							below)))
				inL := b.Have(
					"and it lies in L",
					"module_sum(L.add, L.zero, {i:num | i ≤ m}, λi:num. L.mul(c(i), «pow»(k, m - i))) ∈ L.carrier",
					By(
						terms,
						num_segment.FiniteBelow.At(m),
						field.FieldRingDef,
						At(finite_sum.ModuleSumIn.Read(comm_ring.AddMonoidOn.Read(ring)), below, sumTerms)))
				b.Do(convolution.Rw())
				b.Show(
					"which is the coefficient of degree m of the (k + 1)-th power",
					ByArith(bound, inL))
			})
	}),
})}
