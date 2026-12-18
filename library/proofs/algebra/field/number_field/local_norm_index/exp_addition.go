// exp_addition.go — the addition law of the exponential on a deep ideal:
// the Cauchy product of two series of integral terms in a valued field sums
// to the product of their sums, and the Cauchy product of the exponential
// series at x and at y is the exponential series at x + y.

package local_norm_index

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field_completion"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/number_field/local_fields"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valuation_order"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/valued_series"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/characteristic_zero"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/ring"
	"github.com/euc-ai/xugo/library/proofs/nat_num/nat_arith"
	"github.com/euc-ai/xugo/library/registry"
)

// AdicCharacteristicZero — the completion of a number field at a nonzero
// prime has characteristic zero: a positive integer has a finite order there,
// so it is not zero.
var AdicCharacteristicZero = adicCharacteristicZeroThm{family.Add(registry.ProofEntry{
	Name: "AdicCharacteristicZero",
	Key:  "prop_80290335a402b3fa",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex).",
		Hypotheses: []string{
			"nf_host(K)",
			"nf_prime(K, P)",
		},
		Conclusion: "characteristic_zero(field_ring(adic_field(K, P)))",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		host, prime Fact,
	) {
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
		a.Show(
			"every positive integer is nonzero in the completion",
			Simp(Fwd(ring.CharacteristicZeroDef)),
			Derive(func(b *Argument) {
				n := b.FixAs[Nat]("n")
				positive := b.Assume()
				b.Show(
					"a positive integer has an order, so it is not zero",
					By(
						host,
						prime,
						positive,
						AdicIntegerOrder.At(K, P, n),
						characteristic_zero.IntegerMapOfNum.Read(field.RingOn.Read(L)).At(n)))
			}))
	}),
})}

// DeepExponentialIntegral — for x in the n-th ideal of a deep n, every term
// of the exponential series at x has order at least 0: the first is 1, and
// the later ones lie in the n-th ideal.
var DeepExponentialIntegral = deepExponentialIntegralThm{family.Add(registry.ProofEntry{
	Name: "DeepExponentialIntegral",
	Key:  "prop_c8832f1f94e457d4",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n i:num. ∀x:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"adic_deep(K, P, n)",
			"x ∈ adic_ideal(K, P, n)",
		},
		Conclusion: "adic_exponential(adic_field(K, P), x, i) ∈ adic_ideal(K, P, 0)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		n, i *Expr[Nat],
		x *Expr[Complex],
		host, deep, xIn Fact,
	) {
		below := a.Conjuncts(
			GroupPremises(host, deep, DeepPrimeBelow.At(K, P, n)),
			"P is a nonzero prime",
			"p is prime",
			"p − 1 is positive")
		model := a.Have(
			"the chosen completion is an adic model of K at P",
			"adic_model(K, P, adic_field(K, P), adic_order(K, P), adic_map(K, P))",
			By(host, below[0], local_fields.AdicModelChosen.At(K, P)))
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
			"the first term is 1, of order 0",
			func(b *Argument, zero Fact) {
				b.Do(zero.Rw())
				oneInt := b.Have(
					"the integer 1 is the one of the completion",
					"integer_map(field_ring(adic_field(K, P)), int_of_num(1)) = adic_field(K, P).one",
					By(characteristic_zero.IntegerMapHom.Read(fieldRing), field.FieldRingDef))
				first := b.Have(
					"the first term is x⁰/0! = 1",
					"adic_exponential(adic_field(K, P), x, 0) = adic_field(K, P).one",
					Simp(Fwd(valued_series.AdicExponentialDef), Fwd(nat_arith.Factorial)),
					oneInt.Rw(),
					Simp(Fwd(comm_monoid.MonoidPowDef)),
					ByArith(L, field.InvOneOn.Read(L)))
				b.Do(first.Rw())
				b.Show(
					"1 lies in the completion, of order 0",
					Simp(Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
					ByArith(
						L,
						completion[1],
						comm_ring.OneIn.Read(fieldRing),
						valuation_order.InverseOrder.Read(L).At(b.TermAs[Fun[Complex, Int]]("adic_order(K, P)"))))
			})
		a.Otherwise(
			"a later term lies deeper than the n-th ideal",
			func(b *Argument, nonzero Fact) {
				back := b.Have(
					"i is (i − 1) + 1",
					"i - 1 + 1 = i",
					ByArith(nonzero))
				deeper := b.Have(
					"the term of degree (i − 1) + 1 lies at depth n + ⌊(i − 1)/(p − 1)⌋",
					"adic_exponential(adic_field(K, P), x, i) ∈ adic_ideal(K, P, n + div(i - 1, nf_below(K, P) - 1))",
					By(host, deep, xIn, back, DeepExponentialTerms.At(K, P, n, b.TermAs[Nat]("i - 1"), x)))
				b.Show(
					"so in the 0-th ideal",
					Simp(Fwd(local_fields.AdicIdealDef)),
					ByArith(
						b.Simplified(deeper, Fwd(local_fields.AdicIdealDef)),
						field_completion.AdicBallMono.At(
							b.TermAs[FieldOps[Complex]]("adic_field(K, P)"),
							b.TermAs[Fun[Complex, Int]]("adic_order(K, P)"),
							b.TermAs[Nat]("0"),
							b.TermAs[Nat]("n + div(i - 1, nf_below(K, P) - 1)"),
							b.TermAs[Complex]("adic_exponential(adic_field(K, P), x, i)"))))
			})
	}),
})}

// AdicExponentialAddition — for x and y in the n-th ideal of a deep n, when
// the exponential series at x and at y sum to a and b, the exponential series
// at x + y sums to ab: their terms have order at least 0, so the Cauchy
// product of the two series sums to ab, and its coefficients are the terms
// of the exponential series at x + y, the completion having characteristic
// zero.
var AdicExponentialAddition = adicExponentialAdditionThm{family.Add(registry.ProofEntry{
	Name: "AdicExponentialAddition",
	Key:  "prop_9598db746a975ff7",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(complex). ∀P:set(complex). ∀n:num. ∀x y a b:complex.",
		Hypotheses: []string{
			"nf_host(K)",
			"adic_deep(K, P, n)",
			"x ∈ adic_ideal(K, P, n)",
			"y ∈ adic_ideal(K, P, n)",
			"adic_series(adic_field(K, P), adic_order(K, P), adic_exponential(adic_field(K, P), x), a)",
			"adic_series(adic_field(K, P), adic_order(K, P), adic_exponential(adic_field(K, P), y), b)",
		},
		Conclusion: "adic_series(adic_field(K, P), " +
			"    adic_order(K, P), " +
			"    adic_exponential(adic_field(K, P), adic_field(K, P).add(x, y)), " +
			"    adic_field(K, P).mul(a, b))",
		Abbrev: Abbrev{
			{Name: "cauchy", Text: "λk:num. " +
				"    field_partial_sum(adic_field(K, P), " +
				"        λi:num. " +
				"            adic_field(K, P).mul(adic_exponential(adic_field(K, P), x, i), " +
				"                adic_exponential(adic_field(K, P), y, k - i)), " +
				"        k)"},
		},
	}, func(
		arg *Argument,
		K *Expr[FieldOps[Complex]],
		P *Expr[Set[Complex]],
		n *Expr[Nat],
		x, y, a, b *Expr[Complex],
		host, deep, xIn, yIn, seriesX, seriesY Fact,
	) {
		below := arg.Conjuncts(
			GroupPremises(host, deep, DeepPrimeBelow.At(K, P, n)),
			"P is a nonzero prime",
			"p is prime",
			"p − 1 is positive")
		model := arg.Have(
			"the chosen completion is an adic model of K at P",
			"adic_model(K, P, adic_field(K, P), adic_order(K, P), adic_map(K, P))",
			By(host, below[0], local_fields.AdicModelChosen.At(K, P)))
		completion := arg.Conjuncts(
			arg.Unfolded(model, local_fields.AdicModelDef),
			"the completion is a field",
			"its order is a valuation",
			"K embeds into it by a ring homomorphism",
			"the embedding carries the order at P",
			"K is dense in it",
			"it is complete")
		L := completion[0]
		order := arg.TermAs[Fun[Complex, Int]]("adic_order(K, P)")
		integralX := arg.Have(
			"every term of the exponential series at x has order at least 0",
			"∀i:num. "+
				"    adic_exponential(adic_field(K, P), x, i) ∈ adic_ball(adic_field(K, P), adic_order(K, P), 0)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				c.Show(
					"x lies in a deep ideal",
					By(host, deep, xIn, local_fields.AdicIdealDef, At(DeepExponentialIntegral, K, P, n, i, x)))
			}))
		integralY := arg.Have(
			"every term of the exponential series at y has order at least 0",
			"∀i:num. "+
				"    adic_exponential(adic_field(K, P), y, i) ∈ adic_ball(adic_field(K, P), adic_order(K, P), 0)",
			Derive(func(c *Argument) {
				i := c.FixAs[Nat]("i")
				c.Show(
					"y lies in a deep ideal",
					By(host, deep, yIn, local_fields.AdicIdealDef, At(DeepExponentialIntegral, K, P, n, i, y)))
			}))
		product := arg.Have(
			"so the Cauchy product of the two series sums to ab",
			"adic_series(adic_field(K, P), adic_order(K, P), «cauchy», adic_field(K, P).mul(a, b))",
			By(
				L,
				completion[1],
				integralX,
				integralY,
				seriesX,
				seriesY,
				At(
					Read(valued_series.CauchyProductSeries, L),
					order,
					arg.TermAs[Fun[Nat, Complex]]("adic_exponential(adic_field(K, P), x)"),
					arg.TermAs[Fun[Nat, Complex]]("adic_exponential(adic_field(K, P), y)"),
					a,
					b)))
		charZero := arg.Have(
			"the completion has characteristic zero",
			"characteristic_zero(field_ring(adic_field(K, P)))",
			By(host, below[0], At(AdicCharacteristicZero, K, P)))
		xCarrier := arg.Conjuncts(
			arg.Simplified(xIn, Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
			"x lies in the completion",
			"x is zero or of order at least n")[0]
		yCarrier := arg.Conjuncts(
			arg.Simplified(yIn, Fwd(local_fields.AdicIdealDef), Fwd(field_completion.AdicBallDef)),
			"y lies in the completion",
			"y is zero or of order at least n")[0]
		convolution := arg.Have(
			"the coefficients of the Cauchy product are the terms of the exponential series at x + y",
			"∀k:num. «cauchy»(k) = adic_exponential(adic_field(K, P), adic_field(K, P).add(x, y), k)",
			Derive(func(c *Argument) {
				k := c.FixAs[Nat]("k")
				c.Show(
					"in characteristic zero",
					By(L, charZero, xCarrier, yCarrier, At(Read(valued_series.ExponentialConvolution, L), x, y, k)))
			}))
		arg.Show(
			"so the exponential series at x + y sums to ab",
			By(product, convolution))
	}),
})}
