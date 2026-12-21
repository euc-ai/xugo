// term_orders.go — the orders of the terms of the exponential and logarithm
// series: a power of x in the n-th ideal over a positive integer d with
// (p − 1)·v_p(d) below the exponent has (p − 1)-scaled order at least that
// of the term, and on a deep ideal it lies ⌊j/(p − 1)⌋ deeper than x; the
// coefficients 1/i! and (−1)ⁱ⁺¹/i read through the multiplicity bound; and
// the scaled bound kept by finite sums and by convolution powers.

package local_norm_index

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_completion"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/number_field_places/number_field_places"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/rational_image"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valued_series"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/formal_composition"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_embed"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_pow"
	"github.com/euc-ai/xugo/library/proofs/int_num/int_ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_div_mod"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_multiplicity"
	"github.com/euc-ai/xugo/library/proofs/real/real_int"
	"github.com/euc-ai/xugo/library/registry"
)

// QuotientTermOrder — in the completion of K at P, over the rational prime p
// with ramification index e, a power xⁱ of x in the n-th ideal divided by a
// positive integer d with (p − 1)·v_p(d) < i is zero or has order at least
// n·i − e(i − 1)/(p − 1). Its order is i·v(x) − e·v_p(d), and (p − 1)·v_p(d)
// is at most i − 1.
var QuotientTermOrder = quotientTermOrderThm{family.Add(registry.ProofEntry{
	Name: "QuotientTermOrder",
	Key:  "prop_605c1693f55bccd",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n i d:num. ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"x ∈ adic_ideal(K, P, n)",
			"0 < d",
			"(nf_below(K, P) - 1) * nat_multiplicity(nf_below(K, P), d) < i",
		},
		Conclusion: "«quotient» = adic_field(K, P).zero ∨ " +
			"&(nf_below(K, P) - 1) * &i * &n ≤ " +
			"&(nf_below(K, P) - 1) * adic_order(K, P, «quotient») + &nf_e(K, P) * (&i - &1)",
		Abbrev: Abbrev{
			{Name: "quotient", Text: "adic_field(K, P).div( " +
				"    monoid_pow(adic_field(K, P).mul, adic_field(K, P).one, x, i), " +
				"    integer_map(field_ring(adic_field(K, P)), &d))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		n, i, d *Expr[Nat],
		x *Expr[Complex],
		host, prime, xIn, positive, few Fact,
	) {
		model := a.Have(
			"the chosen completion is an adic model of K at P",
			"adic_model(K, P, adic_field(K, P), adic_order(K, P), adic_map(K, P))",
			By(host, prime, local_fields.AdicModelChosen.At(K, P)))
		completion := a.Conjuncts(
			a.Unfolded(model, local_fields.AdicModelDef),
			"the completion is a field",
			"its order is a valuation",
			"K embeds into it by a ring homomorphism",
			"the embedding carries the order at P",
			"K is dense in it",
			"it is complete")
		L := completion[0]
		fieldRing := field.RingOn.Read(L)
		order := a.TermAs[Fun[Complex, Int]]("adic_order(K, P)")
		dIn := characteristic_zero.IntegerMapInCarrier.Read(fieldRing).At(a.TermAs[Int]("&d"))
		divisor := a.Have(
			"d is nonzero in the completion, of order e·v_p(d)",
			"integer_map(field_ring(adic_field(K, P)), &d) ≠ adic_field(K, P).zero ∧ "+
				"adic_order(K, P, integer_map(field_ring(adic_field(K, P)), &d)) = "+
				"&(nf_e(K, P) * nat_multiplicity(nf_below(K, P), d))",
			By(host, prime, positive, At(AdicIntegerOrder, K, P, d)))
		xBall := a.Conjuncts(
			a.Simplified(xIn, Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
			"x lies in the completion",
			"x is zero or of order at least n")
		powerIn := ring.PowIn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(x, i)
		a.Cases(a.TermAs[Bool]("x = adic_field(K, P).zero"))
		a.When(
			"x is zero, and so is the quotient",
			func(b *Argument, zero Fact) {
				power := b.Have(
					"xⁱ is zero, as i is positive",
					"monoid_pow(adic_field(K, P).mul, adic_field(K, P).one, x, i) = adic_field(K, P).zero",
					ByArith(zero, few, comm_ring.ZeroPowOn.Read(fieldRing).At(i), field.FieldRingDef))
				b.Show(
					"0/d is zero",
					By(
						power,
						field.DivMulInvOn.Read(L),
						field.InvIn.Read(L),
						comm_ring.MulLeftZeroOn.Read(fieldRing),
						comm_ring.ZeroIn.Read(fieldRing),
						dIn))
			})
		a.Otherwise(
			"x is not zero: the quotient has order i·v(x) − e·v_p(d)",
			func(b *Argument, nonzero Fact) {
				large := b.Have(
					"x has order at least n",
					"&n ≤ adic_order(K, P, x)",
					By(nonzero, xBall[1]))
				power := b.Have(
					"xⁱ is nonzero of order i·v(x)",
					"monoid_pow(adic_field(K, P).mul, adic_field(K, P).one, x, i) ≠ adic_field(K, P).zero ∧ "+
						"adic_order(K, P, monoid_pow(adic_field(K, P).mul, adic_field(K, P).one, x, i)) = "+
						"&i * adic_order(K, P, x)",
					By(
						L,
						completion[1],
						nonzero,
						xBall[0],
						valuation_order.PowerOrder.Read(L).AsFact().At(order, x, i)))
				inverse := b.Have(
					"1/d is nonzero of order −e·v_p(d)",
					"adic_field(K, P).inv(integer_map(field_ring(adic_field(K, P)), &d)) ≠ adic_field(K, P).zero ∧ "+
						"adic_order(K, P, adic_field(K, P).inv(integer_map(field_ring(adic_field(K, P)), &d))) = "+
						"-adic_order(K, P, integer_map(field_ring(adic_field(K, P)), &d))",
					By(
						L,
						completion[1],
						divisor,
						valuation_order.InverseOrder.Read(L).At(order),
						field.MulLeftInverseOn.Read(L),
						field.OneNotZeroOn.Read(L),
						comm_ring.MulLeftZeroOn.Read(fieldRing),
						dIn))
				asProduct := b.Have(
					"the quotient is xⁱ times 1/d",
					"«quotient» = "+
						"adic_field(K, P).mul(monoid_pow(adic_field(K, P).mul, adic_field(K, P).one, x, i), "+
						"    adic_field(K, P).inv(integer_map(field_ring(adic_field(K, P)), &d)))",
					By(L, xBall[0], field.DivMulInvOn.Read(L), powerIn, dIn))
				product := b.Have(
					"so it is nonzero, and its order is the sum of the two",
					"«quotient» ≠ adic_field(K, P).zero ∧ "+
						"adic_order(K, P, «quotient») = "+
						"adic_order(K, P, monoid_pow(adic_field(K, P).mul, adic_field(K, P).one, x, i)) + "+
						"adic_order(K, P, adic_field(K, P).inv(integer_map(field_ring(adic_field(K, P)), &d)))",
					By(
						L,
						completion[1],
						asProduct,
						power,
						inverse,
						valuation_order.ValuationOrderDef,
						field.FieldRingDef,
						field.MulEqZeroOn.Read(L),
						field.InvIn.Read(L),
						xBall[0],
						powerIn,
						dIn))
				valuation := b.Have(
					"which is i·v(x) − e·v_p(d)",
					"adic_order(K, P, «quotient») = "+
						"&i * adic_order(K, P, x) - &(nf_e(K, P) * nat_multiplicity(nf_below(K, P), d))",
					ByArith(product, power, inverse, divisor))
				scaled := b.Have(
					"(p − 1)·v_p(d) ≤ i − 1, so (p − 1)·e·v_p(d) ≤ e(i − 1)",
					"int_of_num(nf_below(K, P) - 1) * int_of_num(nf_e(K, P) * nat_multiplicity(nf_below(K, P), d)) ≤ "+
						"int_of_num(nf_e(K, P)) * (int_of_num(i) - int_of_num(1))",
					ByArith(few, int_embed.EmbedNonneg.At(b.TermAs[Nat]("nf_e(K, P)"))))
				b.Show(
					"and (p − 1)·i·v(x) ≥ (p − 1)·i·n",
					ByArith(
						valuation,
						scaled,
						large,
						int_embed.EmbedNonneg.At(b.TermAs[Nat]("(nf_below(K, P) - 1) * i")),
						int_ring.LessEqMulLeft.At(
							b.TermAs[Int]("&((nf_below(K, P) - 1) * i)"),
							b.TermAs[Int]("&n"),
							b.TermAs[Int]("adic_order(K, P, x)"))))
			})
	}),
})}

// DeepQuotientOrder — on a deep ideal, n(p − 1) > e, a power x^(j+1) of x in
// the n-th ideal divided by a positive integer d with (p − 1)·v_p(d) ≤ j lies
// in the ideal of depth n + ⌊j/(p − 1)⌋. The quotient is zero or has
// (p − 1)-scaled order at least (p − 1)(j + 1)n − ej (QuotientTermOrder),
// and multiplying through by p − 1 the bounds e < n(p − 1) and
// (p − 1)·⌊j/(p − 1)⌋ ≤ j give (p − 1)(n + ⌊j/(p − 1)⌋) + ej ≤ (p − 1)(j + 1)n.
var DeepQuotientOrder = deepQuotientOrderThm{family.Add(registry.ProofEntry{
	Name: "DeepQuotientOrder",
	Key:  "prop_4a26be5193f23dc0",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n j d:num. ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"adic_deep(K, P, n)",
			"x ∈ adic_ideal(K, P, n)",
			"0 < d",
			"(nf_below(K, P) - 1) * nat_multiplicity(nf_below(K, P), d) ≤ j",
		},
		Conclusion: "«quotient» ∈ adic_ideal(K, P, n + div(j, nf_below(K, P) - 1))",
		Abbrev: Abbrev{
			{Name: "quotient", Text: "adic_field(K, P).div( " +
				"    monoid_pow(adic_field(K, P).mul, adic_field(K, P).one, x, j + 1), " +
				"    integer_map(field_ring(adic_field(K, P)), &d))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		n, j, d *Expr[Nat],
		x *Expr[Complex],
		h Fact,
	) {
		parts := a.Conjuncts(
			h,
			"K is a host number field",
			"n is deep at P",
			"x lies in the n-th ideal",
			"d is positive",
			"p divides d few times")
		deep := a.Conjuncts(
			a.Unfolded(parts[1], AdicDeepDef),
			"P is a nonzero prime",
			"e < n(p − 1)")
		scaled := a.Have(
			"the quotient is zero or has (p − 1)-scaled order at least (p − 1)(j + 1)n − ej",
			"«quotient» = adic_field(K, P).zero ∨ "+
				"&(nf_below(K, P) - 1) * &(j + 1) * &n ≤ "+
				"&(nf_below(K, P) - 1) * adic_order(K, P, «quotient») + &nf_e(K, P) * (&(j + 1) - &1)",
			By(
				parts[0],
				deep[0],
				parts[2],
				parts[3],
				a.Have(
					"(p − 1)·v_p(d) < j + 1",
					"(nf_below(K, P) - 1) * nat_multiplicity(nf_below(K, P), d) < j + 1",
					ByArith(parts[4])),
				QuotientTermOrder.At(K, P, n, a.TermAs[Nat]("j + 1"), d, x)))
		gain := a.Have(
			"the deep gain: (p − 1)(n + ⌊j/(p − 1)⌋) + ej ≤ (p − 1)(j + 1)n",
			"(nf_below(K, P) - 1) * (n + div(j, nf_below(K, P) - 1)) + nf_e(K, P) * j ≤ "+
				"(nf_below(K, P) - 1) * (j + 1) * n",
			ByArith(
				a.Have(
					"(e + 1)j ≤ n(p − 1)j and (p − 1)⌊j/(p − 1)⌋ ≤ j",
					"(nf_e(K, P) + 1) * j ≤ (n * (nf_below(K, P) - 1)) * j ∧ "+
						"(nf_below(K, P) - 1) * div(j, nf_below(K, P) - 1) ≤ j",
					ByArith(deep[1], nat_div_mod.DivMulLessEq.At(j, a.TermAs[Nat]("nf_below(K, P) - 1"))))))
		deeper := a.Have(
			"so the quotient is zero or has order at least n + ⌊j/(p − 1)⌋",
			"«quotient» = adic_field(K, P).zero ∨ "+
				"&(n + div(j, nf_below(K, P) - 1)) ≤ adic_order(K, P, «quotient»)",
			Derive(func(b *Argument) {
				b.Cases(b.TermAs[Bool]("«quotient» = adic_field(K, P).zero"))
				b.When(
					"the quotient is zero",
					func(c *Argument, zero Fact) {
						c.Show(
							"the first case",
							By(zero))
					})
				b.Otherwise(
					"the quotient is nonzero",
					func(c *Argument, nonzero Fact) {
						order := c.Have(
							"its (p − 1)-scaled order is at least (p − 1)(j + 1)n − ej",
							"&(nf_below(K, P) - 1) * &(j + 1) * &n ≤ "+
								"&(nf_below(K, P) - 1) * adic_order(K, P, «quotient») + &nf_e(K, P) * (&(j + 1) - &1)",
							By(scaled, nonzero))
						multiplied := c.Have(
							"so p − 1 times n + ⌊j/(p − 1)⌋ is at most p − 1 times its order",
							"&(nf_below(K, P) - 1) * &(n + div(j, nf_below(K, P) - 1)) ≤ "+
								"&(nf_below(K, P) - 1) * adic_order(K, P, «quotient»)",
							ByArith(
								order,
								gain,
								int_embed.OfNumLe.At(
									c.TermAs[Nat]("(nf_below(K, P) - 1) * (n + div(j, nf_below(K, P) - 1)) + nf_e(K, P) * j"),
									c.TermAs[Nat]("(nf_below(K, P) - 1) * (j + 1) * n"))))
						c.Show(
							"cancel the positive factor p − 1",
							ByArith(
								multiplied,
								int_embed.OfNumLt.At(c.TermAs[Nat]("0"), c.TermAs[Nat]("nf_below(K, P) - 1")),
								c.Have(
									"p − 1 is positive, as e < n(p − 1)",
									"0 < nf_below(K, P) - 1",
									ByArith(deep[1]))))
					})
			}))
		model := a.Have(
			"the chosen completion is an adic model of K at P",
			"adic_model(K, P, adic_field(K, P), adic_order(K, P), adic_map(K, P))",
			By(parts[0], deep[0], local_fields.AdicModelChosen.At(K, P)))
		L := a.Conjuncts(
			a.Unfolded(model, local_fields.AdicModelDef),
			"the completion is a field",
			"its order is a valuation",
			"K embeds into it by a ring homomorphism",
			"the embedding carries the order at P",
			"K is dense in it",
			"it is complete")[0]
		fieldRing := field.RingOn.Read(L)
		xIn := a.Conjuncts(
			a.Simplified(parts[2], Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
			"x lies in the completion",
			"x is zero or of order at least n")[0]
		a.Do(Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)))
		a.Show(
			"the quotient lies in the completion, and is zero or deep enough",
			By(
				L,
				deeper,
				xIn,
				field.DivIn.Read(L),
				ring.PowIn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(x, a.TermAs[Nat]("j + 1")),
				characteristic_zero.IntegerMapInCarrier.Read(fieldRing).At(a.TermAs[Int]("&d"))))
	}),
})}

// IntegerInverseOrder — in the completion of K at P, over the rational prime
// p with ramification index e, the inverse of a positive integer d is nonzero
// of order −e·v_p(d): d itself is nonzero of order e·v_p(d).
var IntegerInverseOrder = integerInverseOrderThm{family.Add(registry.ProofEntry{
	Name: "IntegerInverseOrder",
	Key:  "prop_c14b2f50a85b5df7",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀d:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"0 < d",
		},
		Conclusion: "«inverse» ≠ adic_field(K, P).zero ∧ " +
			"adic_order(K, P, «inverse») = -&(nf_e(K, P) * nat_multiplicity(nf_below(K, P), d))",
		Abbrev: Abbrev{
			{Name: "inverse", Text: "adic_field(K, P).inv(integer_map(field_ring(adic_field(K, P)), &d))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		d *Expr[Nat],
		host, prime, positive Fact,
	) {
		model := a.Have(
			"the chosen completion is an adic model of K at P",
			"adic_model(K, P, adic_field(K, P), adic_order(K, P), adic_map(K, P))",
			By(host, prime, local_fields.AdicModelChosen.At(K, P)))
		completion := a.Conjuncts(
			a.Unfolded(model, local_fields.AdicModelDef),
			"the completion is a field",
			"its order is a valuation",
			"K embeds into it by a ring homomorphism",
			"the embedding carries the order at P",
			"K is dense in it",
			"it is complete")
		L := completion[0]
		fieldRing := field.RingOn.Read(L)
		a.Show(
			"the order of an inverse is minus the order",
			By(
				L,
				completion[1],
				host,
				prime,
				positive,
				At(AdicIntegerOrder, K, P, d),
				valuation_order.InverseOrder.Read(L).At(a.TermAs[Fun[Complex, Int]]("adic_order(K, P)")),
				field.MulLeftInverseOn.Read(L),
				field.OneNotZeroOn.Read(L),
				comm_ring.MulLeftZeroOn.Read(fieldRing),
				characteristic_zero.IntegerMapInCarrier.Read(fieldRing).At(a.TermAs[Int]("&d"))))
	}),
})}

// ExponentialCoefficientOrder — in the completion of K at P, over the
// rational prime p with ramification index e, the coefficient 1/i! of the
// exponential series is zero or has order at least −e(i − 1)/(p − 1): at
// i = 0 it is 0, and otherwise its order is −e·v_p(i!), with
// (p − 1)·v_p(i!) < i.
var ExponentialCoefficientOrder = exponentialCoefficientOrderThm{family.Add(registry.ProofEntry{
	Name: "ExponentialCoefficientOrder",
	Key:  "prop_7b49655fee814094",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀i:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "«coefficient» = adic_field(K, P).zero ∨ " +
			"&0 ≤ &(nf_below(K, P) - 1) * adic_order(K, P, «coefficient») + &nf_e(K, P) * (&i - &1)",
		Abbrev: Abbrev{
			{Name: "coefficient", Text: "rational_map(adic_field(K, P), series_exp_tail(i))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		i *Expr[Nat],
		host, prime Fact,
	) {
		charZero := a.Have(
			"the completion has characteristic zero",
			"characteristic_zero(field_ring(adic_field(K, P)))",
			By(host, prime, At(AdicCharacteristicZero, K, P)))
		model := a.Have(
			"the chosen completion is an adic model of K at P",
			"adic_model(K, P, adic_field(K, P), adic_order(K, P), adic_map(K, P))",
			By(host, prime, local_fields.AdicModelChosen.At(K, P)))
		L := a.Conjuncts(
			a.Unfolded(model, local_fields.AdicModelDef),
			"the completion is a field",
			"its order is a valuation",
			"K embeds into it by a ring homomorphism",
			"the embedding carries the order at P",
			"K is dense in it",
			"it is complete")[0]
		fieldRing := field.RingOn.Read(L)
		a.Cases(a.TermAs[Bool]("i = 0"))
		a.When(
			"the coefficient at 0 is the image of 0, which is 0",
			func(b *Argument, zero Fact) {
				b.Show(
					"a rational integer maps to the integer it is",
					Simp(Fwd(formal_composition.SeriesExpTailDef)),
					By(
						zero,
						charZero,
						rational_image.RationalEmbedding.Read(L),
						real_int.OfNumBridge.At(b.TermAs[Nat]("0")),
						characteristic_zero.IntegerMapHom.Read(fieldRing)))
			})
		a.Otherwise(
			"a later coefficient is 1/i!, of order −e·v_p(i!)",
			func(b *Argument, nonzero Fact) {
				basis, integral := b.ObtainAs[Fun[Nat, Complex]](
					"K has an integral basis",
					"∃b:(num → complex). integral_basis(field_ring(K), nf_degree(K), b)",
					By(host, number_field_places.HostIntegralBasis.At(K)))
				below := b.Have(
					"P lies over the rational prime p",
					"nat_prime(nf_below(K, P))",
					By(host, prime, integral, number_field_places.Places.At(K, basis)))
				value := b.Have(
					"the coefficient is the inverse of i!",
					"«coefficient» = adic_field(K, P).inv(integer_map(field_ring(adic_field(K, P)), &factorial(i)))",
					Simp(Fwd(formal_composition.SeriesExpTailDef)),
					ByArith(
						L,
						charZero,
						nonzero,
						rational_image.RationalMapFraction.Read(L).At(
							b.TermAs[Int]("int_of_num(1)"), b.TermAs[Nat]("factorial(i)")),
						real_int.OfNumBridge.At(b.TermAs[Nat]("1")),
						characteristic_zero.IntegerMapHom.Read(fieldRing),
						characteristic_zero.IntegerMapInCarrier.Read(fieldRing).At(b.TermAs[Int]("&factorial(i)")),
						field.InvIn.Read(L),
						nat_arith.FactorialNonzero.At(i)))
				scaled := b.Have(
					"(p − 1)·v_p(i!) ≤ i − 1, so (p − 1)·e·v_p(i!) ≤ e(i − 1)",
					"int_of_num(nf_below(K, P) - 1) * "+
						"int_of_num(nf_e(K, P) * nat_multiplicity(nf_below(K, P), factorial(i))) ≤ "+
						"int_of_num(nf_e(K, P)) * (int_of_num(i) - int_of_num(1))",
					ByArith(
						below,
						nonzero,
						nat_multiplicity.FactorialMultiplicityBound.At(b.TermAs[Nat]("nf_below(K, P)"), i),
						int_embed.EmbedNonneg.At(b.TermAs[Nat]("nf_e(K, P)"))))
				inverse := b.Have(
					"which is nonzero of order −e·v_p(i!)",
					"adic_field(K, P).inv(integer_map(field_ring(adic_field(K, P)), &factorial(i))) ≠ "+
						"adic_field(K, P).zero ∧ "+
						"adic_order(K, "+
						"    P, "+
						"    adic_field(K, P).inv(integer_map(field_ring(adic_field(K, P)), &factorial(i)))) = "+
						"-&(nf_e(K, P) * nat_multiplicity(nf_below(K, P), factorial(i)))",
					ByArith(
						host,
						prime,
						nat_arith.FactorialNonzero.At(i),
						At(IntegerInverseOrder, K, P, b.TermAs[Nat]("factorial(i)"))))
				b.Do(value.Rw())
				b.Show(
					"so (p − 1) times its order is at least −e(i − 1)",
					ByArith(inverse, scaled))
			})
	}),
})}

// LogarithmCoefficientOrder — in the completion of K at P, over the rational
// prime p with ramification index e, the coefficient (−1)^(i+1)/i of the
// logarithm series is zero or has order at least −e(i − 1)/(p − 1): at i = 0
// it is 0, and otherwise it is ±1/i, of order −e·v_p(i), with
// (p − 1)·v_p(i) < i.
var LogarithmCoefficientOrder = logarithmCoefficientOrderThm{family.Add(registry.ProofEntry{
	Name: "LogarithmCoefficientOrder",
	Key:  "prop_fe4741974875b027",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀i:num.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "«coefficient» = adic_field(K, P).zero ∨ " +
			"&0 ≤ &(nf_below(K, P) - 1) * adic_order(K, P, «coefficient») + &nf_e(K, P) * (&i - &1)",
		Abbrev: Abbrev{
			{Name: "coefficient", Text: "rational_map(adic_field(K, P), series_log_tail(i))"},
			{Name: "inverse", Text: "adic_field(K, P).inv(integer_map(field_ring(adic_field(K, P)), &i))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		i *Expr[Nat],
		host, prime Fact,
	) {
		charZero := a.Have(
			"the completion has characteristic zero",
			"characteristic_zero(field_ring(adic_field(K, P)))",
			By(host, prime, At(AdicCharacteristicZero, K, P)))
		model := a.Have(
			"the chosen completion is an adic model of K at P",
			"adic_model(K, P, adic_field(K, P), adic_order(K, P), adic_map(K, P))",
			By(host, prime, local_fields.AdicModelChosen.At(K, P)))
		completion := a.Conjuncts(
			a.Unfolded(model, local_fields.AdicModelDef),
			"the completion is a field",
			"its order is a valuation",
			"K embeds into it by a ring homomorphism",
			"the embedding carries the order at P",
			"K is dense in it",
			"it is complete")
		L := completion[0]
		fieldRing := field.RingOn.Read(L)
		a.Cases(a.TermAs[Bool]("i = 0"))
		a.When(
			"the coefficient at 0 is the image of 0, which is 0",
			func(b *Argument, zero Fact) {
				b.Show(
					"a rational integer maps to the integer it is",
					Simp(Fwd(formal_composition.SeriesLogTailDef)),
					By(
						zero,
						charZero,
						rational_image.RationalEmbedding.Read(L),
						real_int.OfNumBridge.At(b.TermAs[Nat]("0")),
						characteristic_zero.IntegerMapHom.Read(fieldRing)))
			})
		a.Otherwise(
			"a later coefficient is ±1/i, of order −e·v_p(i)",
			func(b *Argument, nonzero Fact) {
				basis, integral := b.ObtainAs[Fun[Nat, Complex]](
					"K has an integral basis",
					"∃b:(num → complex). integral_basis(field_ring(K), nf_degree(K), b)",
					By(host, number_field_places.HostIntegralBasis.At(K)))
				below := b.Have(
					"P lies over the rational prime p",
					"nat_prime(nf_below(K, P))",
					By(host, prime, integral, number_field_places.Places.At(K, basis)))
				sign := b.TermAs[Int]("(-int_of_num(1)) ^ suc(i)")
				signReal := b.Have(
					"the real sign (−1)^(i+1) is the integer one",
					"real_of_int((-int_of_num(1)) ^ suc(i)) = (-&1) ^ suc(i)",
					By(
						real_int.PowBridge.At(b.TermAs[Int]("-int_of_num(1)"), b.TermAs[Nat]("suc(i)")),
						real_int.NegBridge.At(b.TermAs[Int]("int_of_num(1)")),
						real_int.OfNumBridge.At(b.TermAs[Nat]("1"))))
				value := b.Have(
					"so the coefficient is (−1)^(i+1) times the inverse of i",
					"«coefficient» = "+
						"adic_field(K, P).mul(integer_map(field_ring(adic_field(K, P)), (-int_of_num(1)) ^ suc(i)), "+
						"    «inverse»)",
					Simp(Fwd(formal_composition.SeriesLogTailDef)),
					signReal.RwRev(),
					ByArith(L, charZero, nonzero, rational_image.RationalMapFraction.Read(L).At(sign, i)))
				inverse := b.Have(
					"the inverse of i is nonzero of order −e·v_p(i)",
					"«inverse» ≠ adic_field(K, P).zero ∧ "+
						"adic_order(K, P, «inverse») = -&(nf_e(K, P) * nat_multiplicity(nf_below(K, P), i))",
					ByArith(host, prime, nonzero, At(IntegerInverseOrder, K, P, i)))
				scaled := b.Have(
					"(p − 1)·v_p(i) ≤ i − 1, so (p − 1)·e·v_p(i) ≤ e(i − 1)",
					"int_of_num(nf_below(K, P) - 1) * int_of_num(nf_e(K, P) * nat_multiplicity(nf_below(K, P), i)) ≤ "+
						"int_of_num(nf_e(K, P)) * (int_of_num(i) - int_of_num(1))",
					ByArith(
						below,
						nonzero,
						At(nat_multiplicity.MultiplicityBound, b.TermAs[Nat]("nf_below(K, P)"), i),
						int_embed.EmbedNonneg.At(b.TermAs[Nat]("nf_e(K, P)"))))
				inverseIn := b.Have(
					"the inverse of i lies in the completion",
					"«inverse» ∈ adic_field(K, P).carrier",
					By(
						L,
						field.InvIn.Read(L),
						characteristic_zero.IntegerMapInCarrier.Read(fieldRing).At(b.TermAs[Int]("&i"))))
				same := b.Have(
					"its negative is nonzero of the same order",
					"adic_field(K, P).neg(«inverse») ≠ adic_field(K, P).zero ∧ "+
						"adic_order(K, P, adic_field(K, P).neg(«inverse»)) = adic_order(K, P, «inverse»)",
					By(
						completion[1],
						inverseIn,
						inverse,
						At(
							Read(valuation_order.NegationOrder, L),
							b.TermAs[Fun[Complex, Int]]("adic_order(K, P)"),
							b.TermAs[Complex]("«inverse»"))))
				units := b.Conjuncts(
					b.Have(
						"the integers 1 and −1 are the one of the completion and its negative",
						"integer_map(field_ring(adic_field(K, P)), int_of_num(1)) = adic_field(K, P).one ∧ "+
							"integer_map(field_ring(adic_field(K, P)), -int_of_num(1)) = "+
							"adic_field(K, P).neg(adic_field(K, P).one)",
						By(characteristic_zero.IntegerMapHom.Read(fieldRing), field.FieldRingDef)),
					"the integer 1 is the one",
					"the integer −1 is its negative")
				signs := b.Have(
					"the sign (−1)^(i+1) is 1 or −1",
					"(-int_of_num(1)) ^ suc(i) = int_of_num(1) ∨ (-int_of_num(1)) ^ suc(i) = -int_of_num(1)",
					By(int_pow.NegOnePowValues.At(b.TermAs[Nat]("suc(i)"))))
				b.Do(signs.SplitDisj(
					LeftHolds(
						"the sign is 1: the coefficient is the inverse of i",
						Given(func(c *Argument, plus Fact) {
							term := c.Have(
								"the coefficient is 1/i",
								"«coefficient» = «inverse»",
								value.Rw(),
								plus.Rw(),
								units[0].Rw(),
								ByArith(L, inverseIn))
							c.Do(term.Rw())
							c.Show(
								"of order −e·v_p(i)",
								ByArith(inverse, scaled))
						})),
					RightHolds(
						"the sign is −1: the coefficient is minus the inverse of i",
						Given(func(c *Argument, minus Fact) {
							term := c.Have(
								"the coefficient is −1/i",
								"«coefficient» = adic_field(K, P).neg(«inverse»)",
								value.Rw(),
								minus.Rw(),
								units[1].Rw(),
								ByArith(L, inverseIn))
							c.Do(term.Rw())
							c.Show(
								"of order −e·v_p(i)",
								ByArith(same, inverse, scaled))
						}))))
			})
	}),
})}

// ExponentialTermOrder — in the completion of K at P, over the rational prime
// p with ramification index e, for x in the n-th ideal the term xⁱ/i! of the
// exponential series, taken as 0 at i = 0, is zero or has order at least
// n·i − e(i − 1)/(p − 1): p divides i! fewer than i/(p − 1) times.
var ExponentialTermOrder = exponentialTermOrderThm{family.Add(registry.ProofEntry{
	Name: "ExponentialTermOrder",
	Key:  "prop_f74fa7f8d1535421",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n i:num. ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"x ∈ adic_ideal(K, P, n)",
		},
		Conclusion: "«term» = adic_field(K, P).zero ∨ " +
			"&(nf_below(K, P) - 1) * &i * &n ≤ " +
			"&(nf_below(K, P) - 1) * adic_order(K, P, «term») + &nf_e(K, P) * (&i - &1)",
		Abbrev: Abbrev{
			{Name: "term", Text: "COND(i = 0, " +
				"    adic_field(K, P).zero, " +
				"    adic_exponential(adic_field(K, P), x, i))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		n, i *Expr[Nat],
		x *Expr[Complex],
		host, prime, xIn Fact,
	) {
		a.Cases(a.TermAs[Bool]("i = 0"))
		a.When(
			"the term at 0 is 0",
			func(b *Argument, zero Fact) {
				b.Show(
					"by definition",
					By(zero))
			})
		a.Otherwise(
			"a later term is xⁱ/i!",
			func(b *Argument, nonzero Fact) {
				basis, integral := b.ObtainAs[Fun[Nat, Complex]](
					"K has an integral basis",
					"∃b:(num → complex). integral_basis(field_ring(K), nf_degree(K), b)",
					By(host, number_field_places.HostIntegralBasis.At(K)))
				below := b.Have(
					"P lies over the rational prime p",
					"nat_prime(nf_below(K, P))",
					By(host, prime, integral, number_field_places.Places.At(K, basis)))
				few := b.Have(
					"p divides i! fewer than i/(p − 1) times",
					"(nf_below(K, P) - 1) * nat_multiplicity(nf_below(K, P), factorial(i)) < i",
					ByArith(
						below,
						nonzero,
						nat_multiplicity.FactorialMultiplicityBound.At(b.TermAs[Nat]("nf_below(K, P)"), i)))
				b.Show(
					"so the quotient xⁱ/i! is zero or of that order",
					Simp(Fwd(valued_series.AdicExponentialDef)),
					ByArith(
						host,
						prime,
						xIn,
						nonzero,
						few,
						nat_arith.FactorialNonzero.At(i),
						At(QuotientTermOrder, K, P, n, i, b.TermAs[Nat]("factorial(i)"), x)))
			})
	}),
})}

// LogarithmTermOrder — in the completion of K at P, over the rational prime p
// with ramification index e, for w in the n-th ideal the term ±wⁱ/i of the
// logarithm series at 1 + w is zero or has order at least
// n·i − e(i − 1)/(p − 1): p divides i no more often than i!, and the sign
// moves neither zero nor the order.
var LogarithmTermOrder = logarithmTermOrderThm{family.Add(registry.ProofEntry{
	Name: "LogarithmTermOrder",
	Key:  "prop_77696dd4b3e6b43e",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n i:num. ∀w:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
			"w ∈ adic_ideal(K, P, n)",
		},
		Conclusion: "«term» = adic_field(K, P).zero ∨ " +
			"&(nf_below(K, P) - 1) * &i * &n ≤ " +
			"&(nf_below(K, P) - 1) * adic_order(K, P, «term») + &nf_e(K, P) * (&i - &1)",
		Abbrev: Abbrev{
			{Name: "term", Text: "adic_logarithm(adic_field(K, P), " +
				"    adic_field(K, P).add(adic_field(K, P).one, w), " +
				"    i)"},
			{Name: "quotient", Text: "adic_field(K, P).div( " +
				"    monoid_pow(adic_field(K, P).mul, adic_field(K, P).one, w, i), " +
				"    integer_map(field_ring(adic_field(K, P)), &i))"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		n, i *Expr[Nat],
		w *Expr[Complex],
		host, prime, wIn Fact,
	) {
		a.Cases(a.TermAs[Bool]("i = 0"))
		a.When(
			"the term at 0 is 0",
			func(b *Argument, zero Fact) {
				b.Show(
					"by definition",
					Simp(Fwd(valued_series.AdicLogarithmDef)),
					By(zero))
			})
		a.Otherwise(
			"a later term is ±wⁱ/i",
			func(b *Argument, nonzero Fact) {
				basis, integral := b.ObtainAs[Fun[Nat, Complex]](
					"K has an integral basis",
					"∃b:(num → complex). integral_basis(field_ring(K), nf_degree(K), b)",
					By(host, number_field_places.HostIntegralBasis.At(K)))
				below := b.Have(
					"P lies over the rational prime p",
					"nat_prime(nf_below(K, P))",
					By(host, prime, integral, number_field_places.Places.At(K, basis)))
				few := b.Have(
					"p divides i fewer than i/(p − 1) times",
					"(nf_below(K, P) - 1) * nat_multiplicity(nf_below(K, P), i) < i",
					ByArith(below, nonzero, At(nat_multiplicity.MultiplicityBound, b.TermAs[Nat]("nf_below(K, P)"), i)))
				quotient := b.Have(
					"wⁱ/i is zero or of that order",
					"«quotient» = adic_field(K, P).zero ∨ "+
						"&(nf_below(K, P) - 1) * &i * &n ≤ "+
						"&(nf_below(K, P) - 1) * adic_order(K, P, «quotient») + &nf_e(K, P) * (&i - &1)",
					ByArith(host, prime, wIn, nonzero, few, At(QuotientTermOrder, K, P, n, i, i, w)))
				model := b.Have(
					"the chosen completion is an adic model of K at P",
					"adic_model(K, P, adic_field(K, P), adic_order(K, P), adic_map(K, P))",
					By(host, prime, local_fields.AdicModelChosen.At(K, P)))
				completion := b.Conjuncts(
					b.Unfolded(model, local_fields.AdicModelDef),
					"the completion is a field",
					"its order is a valuation",
					"K embeds into it by a ring homomorphism",
					"the embedding carries the order at P",
					"K is dense in it",
					"it is complete")
				L := completion[0]
				fieldRing := field.RingOn.Read(L)
				wCarrier := b.Conjuncts(
					b.Simplified(wIn, Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
					"w lies in the completion",
					"w is zero or of order at least n")[0]
				divisor := b.TermAs[Complex]("integer_map(field_ring(adic_field(K, P)), &i)")
				dIn := characteristic_zero.IntegerMapInCarrier.Read(fieldRing).At(b.TermAs[Int]("&i"))
				opened := b.Have(
					"the term at i > 0 is wⁱ over (−1)^(i+1)·i",
					"«term» = "+
						"adic_field(K, P).div(monoid_pow(adic_field(K, P).mul, adic_field(K, P).one, w, i), "+
						"    integer_map(field_ring(adic_field(K, P)), (-int_of_num(1)) ^ suc(i) * int_of_num(i)))",
					Simp(Fwd(valued_series.AdicLogarithmDef)),
					ByArith(L, nonzero, wCarrier))
				signs := b.Have(
					"the sign (−1)^(i+1) is 1 or −1",
					"(-int_of_num(1)) ^ suc(i) = int_of_num(1) ∨ (-int_of_num(1)) ^ suc(i) = -int_of_num(1)",
					By(int_pow.NegOnePowValues.At(b.TermAs[Nat]("suc(i)"))))
				b.Do(signs.SplitDisj(
					LeftHolds(
						"the sign is 1: the term is the quotient",
						Given(func(c *Argument, plus Fact) {
							term := c.Have(
								"the term is wⁱ/i",
								"«term» = «quotient»",
								ByArith(
									L,
									opened,
									plus,
									characteristic_zero.IntegerMapHom.Read(fieldRing),
									dIn,
									field.FieldRingDef))
							c.Do(term.Rw())
							c.Show(
								"which is zero or of that order",
								By(quotient))
						})),
					RightHolds(
						"the sign is −1: the term is minus the quotient",
						Given(func(c *Argument, minus Fact) {
							negative := c.Have(
								"the divisor is −i",
								"integer_map(field_ring(adic_field(K, P)), (-int_of_num(1)) ^ suc(i) * int_of_num(i)) = "+
									"adic_field(K, P).neg(integer_map(field_ring(adic_field(K, P)), int_of_num(i)))",
								ByArith(L, minus, characteristic_zero.IntegerMapHom.Read(fieldRing), dIn, field.FieldRingDef))
							powerIn := ring.PowIn.Read(comm_ring.RingOn.Read(fieldRing)).AsFact().At(w, i)
							term := c.Have(
								"the term is −wⁱ/i, as 1/(−i) is −1/i",
								"«term» = adic_field(K, P).neg(«quotient»)",
								opened.Rw(),
								negative.Rw(),
								ByArith(
									L,
									wCarrier,
									powerIn,
									dIn,
									field.FieldRingDef,
									Scaled(
										c.TermAs[Complex]("monoid_pow(adic_field(K, P).mul, adic_field(K, P).one, w, i)"),
										field.InvNegOn.Read(L).AsFact().At(divisor))))
							c.Do(term.Rw())
							quotientIn := c.Have(
								"the quotient lies in the completion",
								"«quotient» ∈ adic_field(K, P).carrier",
								By(L, wCarrier, powerIn, dIn, field.DivIn.Read(L)))
							nonzeroQuotient := c.Assuming(
								c.TermAs[Bool]("«quotient» ≠ adic_field(K, P).zero"),
								"a zero quotient has a zero negative",
								Given(func(d *Argument, zero Fact) {
									d.Show(
										"−0 is 0",
										ByArith(L, zero, quotientIn))
								}))
							c.Show(
								"a nonzero quotient and its negative have one order",
								By(
									quotient,
									nonzeroQuotient,
									At(
										Read(valuation_order.NegationOrder, L),
										c.TermAs[Fun[Complex, Int]]("adic_order(K, P)"),
										c.TermAs[Complex]("«quotient»")),
									completion[1],
									quotientIn))
						}))))
			})
	}),
})}
