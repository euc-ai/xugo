// integral_elements.go — the integral elements of a field under the logarithm of a non-archimedean
// absolute value: zero and the elements where ν is at most zero form a subring of the field, and a
// commutative ring under its operations.

package ultrametric_log_abs

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// IntegralElementsSubring — for ν the logarithm of a non-archimedean absolute value on K, the
// elements of K that are zero or where ν is at most zero form a subring of K: ν vanishes at one
// and at minus one, whose square is one, so negation keeps ν; ν adds on products of nonzero
// elements; and a sum of two nonzero summands that does not vanish has ν at most the larger of
// theirs.
var IntegralElementsSubring = integralElementsSubringThm{family.Add(registry.ProofEntry{
	Name: "IntegralElementsSubring",
	Key:  "prop_59a7d8a22236af52",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀ν:(A → real).",
		Hypotheses: []string{"ultrametric_log_abs(K, ν)"},
		Conclusion: "subring(field_ring(K), «integral»)",
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		valuation UltrametricLogAbsFact[on.K],
	) {
		isField := LogAbsField.Read(valuation)
		products := LogAbsProduct.Read(valuation).AsFact()
		ring := field.RingOn.Read(isField)
		one := comm_ring.OneIn.Read(ring)
		unit := a.TermAs[A]("K.one")
		minusUnit := a.TermAs[A]("-K.one")
		valueOne := LogAbsOne.Read(valuation)
		valueMinusOne := a.Have(
			"ν vanishes at minus one, whose square is one",
			"ν(-K.one) = &0",
			ByArith(
				isField,
				one,
				products.At(minusUnit, minusUnit),
				valueOne,
				At(comm_ring.NegIn.Read(ring), unit)))
		a.Show(
			"the integral elements lie in K and are closed under the ring operations",
			Unfold(comm_ring.SubringDef),
			SplitConjAll(
				Case(
					"they are elements of K",
					BySets()),
				Case(
					"zero is integral",
					BySets(comm_ring.ZeroIn.Read(ring))),
				Case(
					"one is integral",
					ByArith(one, valueOne)),
				Case(
					"a sum of integral elements is integral",
					Derive(func(b *Argument) {
						x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
						both := b.Assume()
						sum := At(comm_ring.AddIn.Read(ring), x, y)
						b.Cases(b.TermAs[Bool]("x = K.zero"))
						b.When(
							"with x zero the sum is y",
							func(c *Argument, zero Fact) {
								c.Show(
									"y is integral",
									ByArith(isField, zero, both, sum))
							})
						b.Otherwise(
							"x is not zero",
							func(c *Argument, nonzeroX Fact) {
								c.Cases(c.TermAs[Bool]("y = K.zero"))
								c.When(
									"with y zero the sum is x",
									func(d *Argument, zero Fact) {
										d.Show(
											"x is integral",
											ByArith(isField, zero, both, sum))
									})
								c.Otherwise(
									"with both summands nonzero ν of the sum is at most the larger of theirs",
									func(d *Argument, nonzeroY Fact) {
										d.Show(
											"so it is at most zero",
											ByArith(nonzeroX, nonzeroY, both, LogAbsUltrametric.Read(valuation).AsFact().At(x, y), sum))
									})
							})
					})),
				Case(
					"the negative of an integral element is integral",
					Derive(func(b *Argument) {
						x := b.FixAs[A]("x")
						in := b.Assume()
						b.Cases(b.TermAs[Bool]("x = K.zero"))
						b.When(
							"the negative of zero is zero",
							func(c *Argument, zero Fact) {
								c.Show(
									"zero is integral",
									ByArith(isField, comm_ring.ZeroIn.Read(ring), zero))
							})
						b.Otherwise(
							"otherwise -x is minus one times x, and ν adds",
							func(c *Argument, nonzero Fact) {
								c.Show(
									"so ν(-x) is ν(x)",
									ByArith(
										isField,
										one,
										nonzero,
										in,
										valueMinusOne,
										products.At(minusUnit, x),
										At(comm_ring.NegIn.Read(ring), unit),
										At(comm_ring.NegOneMulOn.Read(ring), x),
										At(comm_ring.NegIn.Read(ring), x)))
							})
					})),
				Case(
					"a product of integral elements is integral, ν adding on nonzero factors",
					Derive(func(b *Argument) {
						x, y := b.FixAs[A]("x"), b.FixAs[A]("y")
						both := b.Assume()
						b.Show(
							"a vanishing product has a vanishing factor, and otherwise the values add",
							ByArith(
								both,
								products.At(x, y),
								At(comm_ring.MulIn.Read(ring), x, y),
								At(field.MulEqZeroOn.Read(isField), x, y)))
					}))))
	}),
})}

// IntegralElementsRing — for ν the logarithm of a non-archimedean absolute value on K, the
// integral elements of K form a commutative ring: K is a field, so a commutative ring, and its
// subring of integral elements (IntegralElementsSubring) is one under the operations it inherits.
var IntegralElementsRing = integralElementsRingThm{family.Add(registry.ProofEntry{
	Name: "IntegralElementsRing",
	Key:  "prop_b104a7fb62889167",
	Build: family.Theorem(Statement{
		Binders:    "∀K:field_ops(A). ∀ν:(A → real).",
		Hypotheses: []string{"ultrametric_log_abs(K, ν)"},
		Conclusion: "comm_ring_on(«integers»)",
		Abbrev: Abbrev{
			{Name: "integers", Text: "restrict_ring(field_ring(K), «integral»)"},
		},
	}, func(
		a *Argument,
		K *Expr[FieldOps[A]],
		ν *Arrow[A, Real],
		valuation UltrametricLogAbsFact[on.K],
	) {
		isField := LogAbsField.Read(valuation)
		a.Show(
			"the integral elements are a subring of the field",
			By(valuation, IntegralElementsSubring, comm_ring.SubringRingOn.Read(field.RingOn.Read(isField))))
	}),
})}
