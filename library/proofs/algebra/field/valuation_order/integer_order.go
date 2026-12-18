// integer_order.go — the order of an integer under a valuation that is
// positive at a prime p: it is the order of p times the multiplicity of p.

package valuation_order

import (
	"github.com/euc-ai/xugo/ext"
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_congruence"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_gcd"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_multiplicity"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_prime"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegerOrderNonnegative — under a valuation every nonzero integer has order
// at least 0. By induction: m + 1 is m plus one, the order of one is 0, and a
// sum of two terms each zero or of order at least 0 is again so.
var IntegerOrderNonnegative = integerOrderNonnegativeThm{family.Add(registry.ProofEntry{
	Name: "IntegerOrderNonnegative",
	Key:  "prop_f71c688d4d45987a",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀w:(A → int). ∀m:num.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
		},
		Conclusion: "integer_map(field_ring(F), &m) = F.zero ∨ &0 ≤ w(integer_map(field_ring(F), &m))",
	}, func(a *Argument, F field.FieldFact[on.F], w *Arrow[A, Int], order Fact) {
		fieldRing := field.RingOn.Read(F)
		integers := characteristic_zero.IntegerMapHom.Read(fieldRing)
		m := ext.As[Nat](a.Binder("m"))
		a.Induct(m)
		a.Base(
			"the integer 0 is the zero of F",
			By(integers))
		a.Step(
			"the integer m + 1 is m plus one, and both have order at least 0",
			func(b *Argument, ih Fact) {
				im := b.TermAs[A]("integer_map(field_ring(F), &m)")
				one := b.TermAs[A]("F.one")
				successor := b.Have(
					"the integer m + 1 is m plus one",
					"integer_map(field_ring(F), &suc(m)) = integer_map(field_ring(F), &m) + F.one",
					By(int_embed.OfNumSuc.At(m), integers, field.FieldRingDef))
				b.Show(
					"one has order 0, so the sum is zero or of order at least 0",
					ByArith(
						F,
						order,
						successor,
						ih,
						InverseOrder.Read(F).At(w),
						characteristic_zero.IntegerMapInCarrier.Read(fieldRing).At(b.TermAs[Int]("&m")),
						comm_ring.OneIn.Read(fieldRing),
						OrderSumBound.Read(F).AsFact().At(w, b.TermAs[Int]("int_of_num(0)"), im, one)))
			})
	}),
})}

// CoprimeIntegerOrder — an integer c prime to p is a unit of order 0 when
// the order of p is positive. Invert c modulo p: cb = tp + 1. The term tp
// vanishes or has positive order, so tp + 1 is nonzero of order 0; hence c
// and b are nonzero, their orders add to 0, and neither is negative.
var CoprimeIntegerOrder = coprimeIntegerOrderThm{family.Add(registry.ProofEntry{
	Name: "CoprimeIntegerOrder",
	Key:  "prop_be7fba7df4cf96d7",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀w:(A → int). ∀p c:num.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"nat_prime(p)",
			"integer_map(field_ring(F), &p) ≠ F.zero",
			"&0 < w(integer_map(field_ring(F), &p))",
			"¬(p ∣ c)",
		},
		Conclusion: "integer_map(field_ring(F), &c) ≠ F.zero ∧ w(integer_map(field_ring(F), &c)) = &0",
	}, func(a *Argument, F field.FieldFact[on.F], w *Arrow[A, Int], p, c *Expr[Nat], h Fact) {
		parts := a.Conjuncts(
			h,
			"w is an order",
			"p is prime",
			"p is nonzero in F",
			"p has positive order",
			"p does not divide c")
		fieldRing := field.RingOn.Read(F)
		integers := characteristic_zero.IntegerMapHom.Read(fieldRing)
		inF := characteristic_zero.IntegerMapInCarrier.Read(fieldRing)
		b, t, bezout := a.Obtain2As[Nat, Nat](
			"c is invertible modulo p: cb = tp + 1",
			"∃b t:num. c * b = t * p + 1",
			Derive(func(d *Argument) {
				atLeastTwo := d.Have(
					"a prime is at least 2",
					"2 ≤ p",
					By(parts[1], nat_prime.PrimeAtLeastTwo.At(p)))
				coprime := d.Have(
					"c is prime to p",
					"nat_coprime(c, p)",
					By(
						Normalized,
						parts[1],
						parts[4],
						nat_prime.PrimeCoprimeIffNotDivides.At(p),
						nat_gcd.CoprimeSym.At(p, c)))
				u, inverse := d.ObtainAs[Nat](
					"so c has an inverse u modulo p",
					"∃u:num. u < p ∧ c * u ≡ 1 (mod p)",
					ByArith(atLeastTwo, coprime, nat_congruence.InverseExists.At(p, c)))
				cu := d.TermAs[Nat]("c * u")
				one := d.TermAs[Nat]("1")
				d.Take(u)
				d.Take(d.TermAs[Nat]("div(c * u, p)"))
				d.Show(
					"cu leaves remainder 1 on division by p",
					ByArith(
						inverse,
						atLeastTwo,
						nat_congruence.CongDef.At(cu, one, p),
						nat_div_mod.ModLessThan.At(one, p),
						nat_div_mod.Division.At(cu, p)))
			}))
		it := a.TermAs[A]("integer_map(field_ring(F), &t)")
		ip := a.TermAs[A]("integer_map(field_ring(F), &p)")
		tp := a.TermAs[A]("integer_map(field_ring(F), &t) * integer_map(field_ring(F), &p)")
		inField := a.Have(
			"so cb = tp + 1 in F",
			"integer_map(field_ring(F), &c) * integer_map(field_ring(F), &b) = "+
				"integer_map(field_ring(F), &t) * integer_map(field_ring(F), &p) + F.one",
			By(
				bezout,
				int_embed.OfNumMul.At(c, b),
				int_embed.OfNumMul.At(t, p),
				int_embed.OfNumAdd.At(a.TermAs[Nat]("t * p"), a.TermAs[Nat]("1")),
				integers,
				field.FieldRingDef))
		tpBound := a.Have(
			"tp vanishes or has order at least that of p",
			"integer_map(field_ring(F), &t) * integer_map(field_ring(F), &p) = F.zero ∨ "+
				"w(integer_map(field_ring(F), &p)) ≤ "+
				"w(integer_map(field_ring(F), &t) * integer_map(field_ring(F), &p))",
			ByArith(
				F,
				parts[0],
				parts[2],
				Read(IntegerOrderNonnegative, F).At(w, t),
				inF.At(a.TermAs[Int]("&t")),
				inF.At(a.TermAs[Int]("&p")),
				OrderProductBound.Read(F).AsFact().At(
					w,
					a.TermAs[Int]("int_of_num(0)"),
					a.TermAs[Int]("w(integer_map(field_ring(F), &p))"),
					it,
					ip)))
		above := a.Have(
			"tp vanishes or has positive order, above that of one",
			"integer_map(field_ring(F), &t) * integer_map(field_ring(F), &p) = F.zero ∨ "+
				"w(F.one) < w(integer_map(field_ring(F), &t) * integer_map(field_ring(F), &p))",
			Derive(func(d *Argument) {
				d.Do(tpBound.SplitDisj(
					LeftHolds(
						"tp is zero",
						Given(func(e *Argument, zero Fact) {
							e.Show(
								"tp is zero",
								By(zero))
						})),
					RightHolds(
						"w(p) ≤ w(tp), and w(p) > 0 = w(1)",
						Given(func(e *Argument, large Fact) {
							e.Show(
								"w(tp) > 0 = w(1)",
								ByArith(F, parts[0], parts[3], large, InverseOrder.Read(F).At(w)))
						}))))
			}))
		one := a.TermAs[A]("F.one")
		unitSum := a.Have(
			"so 1 + tp is nonzero of the order of one",
			"F.one + integer_map(field_ring(F), &t) * integer_map(field_ring(F), &p) ≠ F.zero ∧ "+
				"w(F.one + integer_map(field_ring(F), &t) * integer_map(field_ring(F), &p)) = w(F.one)",
			By(
				F,
				parts[0],
				above,
				field.OneNotZeroOn.Read(F),
				comm_ring.OneIn.Read(fieldRing),
				comm_ring.MulIn.Read(fieldRing).AsFact().At(it, ip),
				inF,
				OrderSumStrict.Read(F).AsFact().At(w, one, tp)))
		swapped := a.Have(
			"tp + 1 is 1 + tp",
			"integer_map(field_ring(F), &t) * integer_map(field_ring(F), &p) + F.one = "+
				"F.one + integer_map(field_ring(F), &t) * integer_map(field_ring(F), &p)",
			ByArith(
				fieldRing,
				comm_ring.OneIn.Read(fieldRing),
				comm_ring.MulIn.Read(fieldRing).AsFact().At(it, ip),
				inF.At(a.TermAs[Int]("&t")),
				inF.At(a.TermAs[Int]("&p"))))
		product := a.Have(
			"so cb is nonzero of order 0",
			"integer_map(field_ring(F), &c) * integer_map(field_ring(F), &b) ≠ F.zero ∧ "+
				"w(integer_map(field_ring(F), &c) * integer_map(field_ring(F), &b)) = &0",
			By(F, parts[0], inField, swapped, unitSum, InverseOrder.Read(F).At(w)))
		nonzero := a.Have(
			"so neither c nor b is zero",
			"integer_map(field_ring(F), &c) ≠ F.zero ∧ integer_map(field_ring(F), &b) ≠ F.zero",
			By(product, comm_ring.MulLeftZeroOn.Read(fieldRing), comm_ring.MulRightZeroOn.Read(fieldRing), inF))
		orders := a.Have(
			"and their orders add up to that of cb",
			"w(integer_map(field_ring(F), &c) * integer_map(field_ring(F), &b)) = "+
				"w(integer_map(field_ring(F), &c)) + w(integer_map(field_ring(F), &b))",
			By(parts[0], nonzero, ValuationOrderDef, field.FieldRingDef, inF))
		nonnegative := a.Have(
			"neither order is negative",
			"&0 ≤ w(integer_map(field_ring(F), &c)) ∧ &0 ≤ w(integer_map(field_ring(F), &b))",
			By(
				F,
				parts[0],
				nonzero,
				Read(IntegerOrderNonnegative, F).At(w, c),
				Read(IntegerOrderNonnegative, F).At(w, b)))
		a.Show(
			"two orders at least 0 adding to 0 are both 0",
			ByArith(orders, nonzero, product, nonnegative))
	}),
})}

// IntegerOrderAtPrime — when the order of the prime p is positive, the order
// of a positive integer m is the multiplicity of p in m times the order of p.
// Write m = pᵃ·c with p ∤ c (a the multiplicity): pᵃ has a times the order of
// p, and c is a unit of order 0.
var IntegerOrderAtPrime = integerOrderAtPrimeThm{family.Add(registry.ProofEntry{
	Name: "IntegerOrderAtPrime",
	Key:  "prop_ddb5b52e9a2b909b",
	Build: family.Theorem(Statement{
		Binders: "∀F:field_on(A). ∀w:(A → int). ∀p m:num.",
		Hypotheses: []string{
			"valuation_order(field_ring(F), w)",
			"nat_prime(p)",
			"integer_map(field_ring(F), &p) ≠ F.zero",
			"&0 < w(integer_map(field_ring(F), &p))",
			"0 < m",
		},
		Conclusion: "integer_map(field_ring(F), &m) ≠ F.zero ∧ " +
			"w(integer_map(field_ring(F), &m)) = &nat_multiplicity(p, m) * w(integer_map(field_ring(F), &p))",
	}, func(a *Argument, F field.FieldFact[on.F], w *Arrow[A, Int], p, m *Expr[Nat], h Fact) {
		parts := a.Conjuncts(
			h,
			"w is an order",
			"p is prime",
			"p is nonzero in F",
			"p has positive order",
			"m is positive")
		fieldRing := field.RingOn.Read(F)
		inF := characteristic_zero.IntegerMapInCarrier.Read(fieldRing)
		multiplicity := a.TermAs[Nat]("nat_multiplicity(p, m)")
		c, cofactor := a.ObtainAs[Nat](
			"m is pᵃ times a cofactor c prime to p",
			"∃c:num. m = p ^ nat_multiplicity(p, m) * c ∧ ¬(p ∣ c)",
			ByArith(
				parts[1],
				parts[4],
				nat_prime.PrimeAtLeastTwo.At(p),
				nat_multiplicity.MultiplicityCofactor.At(p, m)))
		split := a.Conjuncts(
			cofactor,
			"m = pᵃ·c",
			"p does not divide c")
		ip := a.TermAs[A]("integer_map(field_ring(F), &p)")
		factored := a.Have(
			"so the integer m is the power pᵃ times c in F",
			"integer_map(field_ring(F), &m) = "+
				"monoid_pow(F.mul, F.one, integer_map(field_ring(F), &p), nat_multiplicity(p, m)) * "+
				"integer_map(field_ring(F), &c)",
			By(
				split[0],
				int_embed.OfNumMul.At(a.TermAs[Nat]("p ^ nat_multiplicity(p, m)"), c),
				int_pow.OfNumPow.At(p, multiplicity),
				characteristic_zero.IntegerMapPow.Read(fieldRing).At(a.TermAs[Int]("&p"), multiplicity),
				characteristic_zero.IntegerMapHom.Read(fieldRing),
				field.FieldRingDef))
		unit := a.Have(
			"c is a unit of order 0",
			"integer_map(field_ring(F), &c) ≠ F.zero ∧ w(integer_map(field_ring(F), &c)) = &0",
			By(F, h, split[1], Read(CoprimeIntegerOrder, F).At(w, p, c)))
		power := a.Have(
			"pᵃ is nonzero of a times the order of p",
			"monoid_pow(F.mul, F.one, integer_map(field_ring(F), &p), nat_multiplicity(p, m)) ≠ F.zero ∧ "+
				"w(monoid_pow(F.mul, F.one, integer_map(field_ring(F), &p), nat_multiplicity(p, m))) = "+
				"&nat_multiplicity(p, m) * w(integer_map(field_ring(F), &p))",
			By(
				F,
				parts[0],
				parts[2],
				inF.At(a.TermAs[Int]("&p")),
				PowerOrder.Read(F).AsFact().At(w, ip, multiplicity)))
		product := a.Have(
			"so the product is nonzero, and its order is the sum",
			"monoid_pow(F.mul, F.one, integer_map(field_ring(F), &p), nat_multiplicity(p, m)) * "+
				"integer_map(field_ring(F), &c) ≠ "+
				"F.zero ∧ "+
				"w(monoid_pow(F.mul, F.one, integer_map(field_ring(F), &p), nat_multiplicity(p, m)) * "+
				"    integer_map(field_ring(F), &c)) = "+
				"w(monoid_pow(F.mul, F.one, integer_map(field_ring(F), &p), nat_multiplicity(p, m))) + "+
				"w(integer_map(field_ring(F), &c))",
			By(
				parts[0],
				unit,
				power,
				ValuationOrderDef,
				field.FieldRingDef,
				field.MulEqZeroOn.Read(F),
				ring.PowIn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(ip, multiplicity),
				inF))
		a.Show(
			"the order of m is a times that of p, plus 0",
			ByArith(factored, unit, power, product))
	}),
})}
