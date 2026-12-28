package convolution_window

import (
	"github.com/euc-ai/xugo/ext/on"
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/field"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/ultrametric_log_abs"
	"github.com/euc-ai/xugo/library/proofs/algebra/group/comm_monoid"
	"github.com/euc-ai/xugo/library/proofs/algebra/ring/comm_ring"
	"github.com/euc-ai/xugo/library/registry"
)

// CorrectionFactor removes the excess power of γ contributed by
// the two correction blocks. Its inverse power is integral since ν(γ) ≥ 0.
var CorrectionFactor = correctionFactorThm{family.Add(registry.ProofEntry{
	Name: "CorrectionFactor",
	Key:  "prop_e2e0de7e1deef7a3",
	Reading: "The degrees a and b are the residual bidegree of a row and x and y the correction " +
		"degrees of its two blocks; «d» truncates the smaller degree below B to zero, so the excess " +
		"«d»(a, b) + x + y − «d»(a + x, b + y) is a natural number, zero where both minima stay " +
		"below B. integral_valued(K, ν, γ) supplies what the inverse power needs: γ is invertible, " +
		"its inverse has log-absolute value −ν(γ) ≤ 0, and so has every power of the inverse.",
	Build: family.Theorem(Statement{
		Binders: "∀K:field_ops(rational_function(complex)). " +
			"∀ν:(rational_function(complex) → real). " +
			"∀γ:rational_function(complex). " +
			"∀a b x y B:num.",
		Hypotheses: []string{
			"integral_valued(K, ν, γ)",
		},
		Conclusion: "«adjust» ∈ K.carrier ∧ " +
			"«adjust» ≠ K.zero ∧ " +
			"ν(«adjust») ≤ &0 ∧ " +
			"«adjust» * «pow»(γ, «d»(a, b) + x + y) = «pow»(γ, «d»(a + x, b + y))",
		Abbrev: Abbrev{
			{Name: "d", Text: "λi j:num. nat_min(i, j) - B"},
			{Name: "excess", Text: "«d»(a, b) + x + y - «d»(a + x, b + y)"},
			{Name: "pow", Text: "λz:rational_function(complex). λn:num. monoid_pow(K.mul, K.one, z, n)"},
			{Name: "adjust", Text: "«pow»(K.inv(γ), «excess»)"},
		},
	},
		func(
			arg *Argument,
			K *Expr[FieldOps[blockScalar]],
			ν *Arrow[blockScalar, Real],
			γ *Expr[blockScalar],
			a, b, x, y, B *Expr[Nat],
			integral Fact,
		) {
			scale := arg.Conjuncts(
				arg.Unfolded(integral, IntegralValuedDef),
				"ν is an ultrametric log-absolute value on K",
				"γ lies in the field",
				"γ is nonzero",
				"γ has nonnegative log-absolute value")
			valuation, nonzero, nonnegative := scale[0], scale[2], scale[3]
			γm := arg.MemberOf[on.Any](γ, scale[1])
			isField := ultrametric_log_abs.LogAbsField.Read(valuation)
			multiplicative := comm_ring.MulMonoidOn.Read(field.RingOn.Read(isField))
			powers := comm_monoid.PowIn.Read(multiplicative)
			powerZero := field.PowEqZeroOn.Read(isField)
			degree := arg.Have(
				"the smaller degree grows by at most x + y even after truncation",
				"«d»(a, b) + x + y = «excess» + «d»(a + x, b + y)",
				ByArith())
			logPower := arg.Have(
				"each factor of a nonzero power contributes the same logarithm",
				"∀z:rational_function(complex). z ∈ K.carrier ∧ z ≠ K.zero ⇒ ∀n:num. ν(«pow»(z, n)) = &n * ν(z)",
				Derive(func(p *Argument) {
					z := p.FixAs[blockScalar]("z")
					unit := p.Assume()
					n := p.FixAs[Nat]("n")
					p.Induct(n)
					p.Base(
						"the empty product has logarithm zero",
						ByArith(ultrametric_log_abs.LogAbsOne.Read(valuation), comm_monoid.MonoidPowDef))
					p.Step(
						"multiply by one more copy of z",
						func(q *Argument, ih Fact) {
							previous := q.Have(
								"the preceding power is still nonzero",
								"«pow»(z, n) ∈ K.carrier ∧ «pow»(z, n) ≠ K.zero",
								By(unit, powers.AsFact().At(z, n), powerZero.AsFact().At(z, n)))
							zn := q.TermAs[blockScalar]("«pow»(z, n)")
							q.Show(
								"add the logarithms of the two factors",
								ByArith(
									ih,
									unit,
									previous,
									comm_monoid.MonoidPowDef,
									ultrametric_log_abs.LogAbsProduct.Read(valuation).AsFact().At(z, zn)))
						})
				}))
			inverse := field.InvIn.Read(isField).At(γm)
			inverseUnit := arg.Have(
				"the inverse lies in the field and is nonzero",
				"K.inv(γ) ∈ K.carrier ∧ K.inv(γ) ≠ K.zero",
				By(Normalized, nonzero, inverse, field.InvEqZeroOn.Read(isField).At(γm)))
			excess := arg.TermAs[Nat]("«excess»")
			target := arg.TermAs[Nat]("«d»(a + x, b + y)")
			integralPower := arg.Have(
				"each inverse factor has nonpositive logarithm, so the correction is integral",
				"ν(«adjust») ≤ &0",
				ByArith(
					nonnegative,
					nonzero,
					inverseUnit,
					logPower.At(arg.TermAs[blockScalar]("K.inv(γ)"), excess),
					ultrametric_log_abs.LogAbsInverse.Read(valuation).At(γm)))
			split := arg.Have(
				"split off the excess power from the full product",
				"«pow»(γ, «d»(a, b) + x + y) = «pow»(γ, «excess») * «pow»(γ, «d»(a + x, b + y))",
				By(degree, comm_monoid.PowAddOn.Read(multiplicative).At(γm, excess, target)))
			cancel := arg.Have(
				"the correction inverts the excess power",
				"«adjust» * «pow»(γ, «excess») = K.one",
				By(
					nonzero,
					field.MulLeftInverseOn.Read(isField).At(γm),
					comm_monoid.PowInverseOn.Read(multiplicative).At(inverse, γm, excess)))
			adjust := powers.At(inverse, excess)
			retained := powers.At(γm, target)
			corrected := arg.Have(
				"regroup the inverse with the excess to leave the required power",
				"«adjust» * «pow»(γ, «d»(a, b) + x + y) = «pow»(γ, «d»(a + x, b + y))",
				By(
					cancel,
					split,
					comm_monoid.AssocOn.Read(multiplicative).At(adjust, powers.At(γm, excess), retained),
					comm_monoid.LeftIdentityOn.Read(multiplicative).At(retained)))
			arg.Show(
				"the integral correction is nonzero and gives the prescribed degree",
				By(corrected, integralPower, inverseUnit, adjust, powerZero.At(inverse, excess)))
		}),
})}
