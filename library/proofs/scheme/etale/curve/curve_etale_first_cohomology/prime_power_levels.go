// prime_power_levels.go — for a prime ℓ that does not divide the number of
// constants, every power of ℓ is prime to the characteristic: the levels
// of the ℓ-adic limits.

package curve_etale_first_cohomology

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/algebra/field/finite_field"
	"github.com/euc-ai/xugo/library/proofs/scheme/curve_constant_extension"
	"github.com/euc-ai/xugo/library/proofs/scheme/smooth_curve"
	"github.com/euc-ai/xugo/library/registry"
)

// PrimePowerPrimeToCharacteristic — for a prime ℓ that does not divide the
// number of constants, every power of ℓ is prime to the characteristic: the
// constants are a finite subfield of the ambient field, in which no power of
// such a prime vanishes (PrimePowerNumeralNonzero).
var PrimePowerPrimeToCharacteristic = primePowerPrimeToCharacteristicThm{family.Add(registry.ProofEntry{
	Name: "PrimePowerPrimeToCharacteristic",
	Key:  "prop_49d9944b7bd9ee",
	Build: family.Theorem(Statement{
		Binders: "∀X:geometric_curve_on(A). ∀l j:num.",
		Hypotheses: []string{
			"nat_prime(l)",
			"¬(l ∣ card(X.constants))",
		},
		Conclusion: "«primeToCharacteristic»(l ^ j)",
	}, func(a *Argument, x Fact, l, j *Expr[Nat], prime Fact) {
		curveX := smooth_curve.ReadGeometricCurve(a, x)
		M, K, k, A0, A1, A01, t :=
			curveX.Ambient,
			curveX.Functions,
			curveX.Constants,
			curveX.Chart0,
			curveX.Chart1,
			curveX.Overlap,
			curveX.Coordinate
		constants := a.Have(
			"the constants are a finite subfield of the ambient field",
			"subfield(X.ambient, X.constants) ∧ finite(X.constants)",
			By(
				M,
				curveX.Subfield,
				curveX.Smooth,
				curve_constant_extension.CurveChartsInField.At(
					a.TermAs[FieldOps[A]]("X.ambient"), K, k, A0, A1, A01, t),
				smooth_curve.SmoothFiniteFieldCurveDef.At(
					a.TermAs[FieldOps[A]]("restrict_field(X.ambient, X.functions)"), k, A0, A1, A01, t)))
		a.Show(
			"so no power of ℓ is zero in the ambient field",
			By(prime, constants, finite_field.PrimePowerNumeralNonzero.Read(M).At(k, l, j)))
	}),
})}
