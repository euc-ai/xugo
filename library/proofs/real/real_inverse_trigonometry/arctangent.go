// arctangent.go — the arctangent: the tangent takes every value on
// ⟬−π/2, π/2⟭, so arctan y is a point there where the tangent is y; the
// tangent rises strictly there, so it is the only one, arctan undoes the
// tangent on the interval, and its derivative is the reciprocal of the
// tangent's, 1/(1 + y²). The tangent being odd, so is the arctangent; and
// arctan n is at least x once n ≥ tan x, for every x below π/2, so arctan n
// tends to π/2. Arctan is strictly increasing, and the direction of angle
// arctan(y) is the point (1, y) of slope y scaled to length one: its cosine
// is 1/√(1 + y²) and its sine y/√(1 + y²).

package real_inverse_trigonometry

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/proofs/real/real_archimedean"
	"github.com/euc-ai/xugo/library/proofs/real/real_continuous"
	"github.com/euc-ai/xugo/library/proofs/real/real_derivative"
	"github.com/euc-ai/xugo/library/proofs/real/real_sequences"
	"github.com/euc-ai/xugo/library/proofs/real/real_sqrt"
	"github.com/euc-ai/xugo/library/proofs/real/real_sup_inf"
	"github.com/euc-ai/xugo/library/proofs/real/real_trigonometry"
	"github.com/euc-ai/xugo/library/registry"
)

// ArctanSpec — arctan y is a point of ⟬−π/2, π/2⟭ where the tangent is y:
// it is chosen among those points, and the tangent takes every value
// there, so there is one.
var ArctanSpec = arctanSpecThm{family.Add(registry.ProofEntry{
	Name: "ArctanSpec",
	Key:  "prop_f7795404e88a3668",
	Build: family.Theorem("∀y:real. -(pi / &2) < arctan(y) ∧ arctan(y) < pi / &2 ∧ tan(arctan(y)) = y",
		func(arg *Argument, y *Expr[Real]) {
			arg.Show(
				"the tangent is y somewhere in ⟬−π/2, π/2⟭, and arctan y is chosen among those points",
				Cite(TanSurjective, y),
				Unfold(RealArctanDef))
		}),
})}

// ArctanBounds — the arctangent lies in ⟬−π/2, π/2⟭, by its
// specification.
var ArctanBounds = arctanBoundsThm{family.Add(registry.ProofEntry{
	Name: "ArctanBounds",
	Key:  "prop_a5d8497bb9b9c665",
	Build: family.Theorem("∀y:real. -(pi / &2) < arctan(y) ∧ arctan(y) < pi / &2",
		func(arg *Argument, y *Expr[Real]) {
			arg.Show(
				"arctan y is a point of ⟬−π/2, π/2⟭",
				By(ArctanSpec.At(y)))
		}),
})}

// TanArctan — the arctangent is a right inverse of the tangent, by its
// specification.
var TanArctan = tanArctanThm{family.Add(registry.ProofEntry{
	Name: "TanArctan",
	Key:  "prop_138499a0dea2b544",
	Build: family.Theorem("∀y:real. tan(arctan(y)) = y",
		func(arg *Argument, y *Expr[Real]) {
			arg.Show(
				"arctan y is a point where the tangent is y",
				By(ArctanSpec.At(y)))
		}),
})}

// ArctanTan — the arctangent undoes the tangent on ⟬−π/2, π/2⟭: arctan(tan x)
// lies in the interval and has the tangent of x, and the tangent rises
// strictly there, so it is neither below x nor above it.
var ArctanTan = arctanTanThm{family.Add(registry.ProofEntry{
	Name: "ArctanTan",
	Key:  "prop_612bf5182b6c2014",
	Build: family.Theorem(Statement{
		Binders: "∀x:real.",
		Hypotheses: []string{
			"-(pi / &2) < x",
			"x < pi / &2",
		},
		Conclusion: "arctan(tan(x)) = x",
	},
		func(arg *Argument, x *Expr[Real], within Fact) {
			t, back := arg.TermAs[Real]("tan(x)"), arg.TermAs[Real]("arctan(tan(x))")
			arg.Show(
				"tan(arctan(tan x)) = tan x, and a strictly increasing tangent takes that value at x alone",
				ByArith(
					within,
					ArctanSpec.At(t),
					TanStrictlyIncreasing.At(back, x),
					TanStrictlyIncreasing.At(x, back)))
		}),
})}

// ArctanOne — the arctangent of 1 is π/4, where the tangent is 1.
var ArctanOne = arctanOneThm{family.Add(registry.ProofEntry{
	Name: "ArctanOne",
	Key:  "prop_738b4f62bd16d5eb",
	Build: family.Theorem("arctan(&1) = pi / &4",
		func(arg *Argument) {
			arg.Show(
				"π/4 lies in ⟬−π/2, π/2⟭ and tan(π/4) = 1, so arctan 1 = arctan(tan(π/4)) = π/4",
				ByArith(real_trigonometry.PiBounds, TanPiQuarter, ArctanTan.At(arg.TermAs[Real]("pi / &4"))))
		}),
})}

// ArctanZero — the arctangent of 0 is 0: 0 lies in ⟬−π/2, π/2⟭, where the
// arctangent undoes the tangent, and the tangent of 0 is 0.
var ArctanZero = arctanZeroThm{family.Add(registry.ProofEntry{
	Name: "ArctanZero",
	Key:  "prop_64696a7d8021b92e",
	Build: family.Theorem("arctan(&0) = &0",
		func(arg *Argument) {
			zero := arg.TermAs[Real]("&0")
			arg.Show(
				"tan 0 = sin 0 / cos 0 = 0/1 = 0, and 0 lies in ⟬−π/2, π/2⟭, so arctan 0 = arctan(tan 0) = 0",
				ByArith(
					real_trigonometry.PiBounds,
					RealTanDef.At(zero),
					real_trigonometry.SinZero,
					real_trigonometry.CosZero,
					ArctanTan.At(zero)))
		}),
})}

// ArctanNeg — the arctangent is odd. −arctan y lies in ⟬−π/2, π/2⟭, where
// the arctangent undoes the tangent, and the tangent being odd, the tangent
// at −arctan y is −tan(arctan y) = −y; so arctan(−y) = −arctan y.
var ArctanNeg = arctanNegThm{family.Add(registry.ProofEntry{
	Name: "ArctanNeg",
	Key:  "prop_5c17095a6e4947a3",
	Build: family.Theorem("∀y:real. arctan(-y) = -arctan(y)",
		func(arg *Argument, y *Expr[Real]) {
			arg.Show(
				"tan(−arctan y) = −y with −arctan y in ⟬−π/2, π/2⟭, "+
					"so arctan(−y) = arctan(tan(−arctan y)) = −arctan y",
				ByArith(
					ArctanBounds.At(y),
					TanArctan.At(y),
					TanNeg.At(arg.TermAs[Real]("arctan(y)")),
					ArctanTan.At(arg.TermAs[Real]("-arctan(y)"))))
		}),
})}

// ArctanDerivative — the arctangent has derivative 1/(1 + y²) at every y.
// It is the inverse of the tangent, which has derivative
// 1 + tan²(arctan y) = 1 + y², never 0, at arctan y; and it is continuous
// at y, as the inverse of a function strictly increasing on
// ⟬−π/2, π/2⟭, the ball of radius π/2 − |arctan y| about arctan y lying
// inside that interval. Both laws ask that the tangent undo the
// arctangent on some ball about y; it does so at every point, so any
// radius serves, and the proof takes 1.
var ArctanDerivative = arctanDerivativeThm{family.Add(registry.ProofEntry{
	Name: "ArctanDerivative",
	Key:  "prop_335f95de3a900d18",
	Build: family.Theorem("∀y:real. real_derivative_at(real_arctan, y, real_inv(&1 + real_pow(y, 2)))",
		func(arg *Argument, y *Expr[Real]) {
			tan, arctan := arg.TermAs[Fun[Real, Real]]("real_tan"), arg.TermAs[Fun[Real, Real]]("real_arctan")
			a := arg.TermAs[Real]("arctan(y)")
			spec := ArctanSpec.At(y)
			slope := arg.Have(
				"arctan y lies in ⟬−π/2, π/2⟭, so the tangent has derivative 1 + tan²(arctan y) = 1 + y² there",
				"real_derivative_at(real_tan, arctan(y), &1 + real_pow(y, 2))",
				ByArith(spec, TanDerivativeHalfPi.At(a)))
			ball := arg.Have(
				"the ball of radius π/2 − |arctan y| about arctan y lies inside ⟬−π/2, π/2⟭",
				"∀x:real. |x - arctan(y)| < pi / &2 - |arctan(y)| ⇒ -(pi / &2) < x ∧ x < pi / &2",
				arg.ForEach(func(x *Expr[Real]) Action { return ByArith(spec) }))
			rising := arg.Have(
				"the tangent is strictly increasing on ⟬−π/2, π/2⟭",
				"real_strictly_increasing_on(⟬-(pi / &2), pi / &2⟭, real_tan)",
				Unfold(real_continuous.RealStrictlyIncreasingOnDef),
				By(TanStrictlyIncreasing))
			continuous := arg.Have(
				"so the arctangent, inverse to the strictly increasing tangent, is continuous at y",
				"real_continuous_at(real_arctan, y)",
				ByArith(
					ball,
					ArctanSpec,
					spec,
					rising,
					real_continuous.MonotoneInverseContinuous.At(tan, arctan,
						arg.TermAs[Set[Real]]("⟬-(pi / &2), pi / &2⟭"), y,
						arg.TermAs[Real]("&1"), arg.TermAs[Real]("pi / &2 - |arctan(y)|"))))
			arg.Show(
				"the derivative of the inverse is the reciprocal of 1 + y², which is not 0",
				ByArith(
					slope,
					continuous,
					TanArctan,
					real_derivative.DerivativeInverse.At(tan, arctan, y,
						arg.TermAs[Real]("&1 + real_pow(y, 2)"), arg.TermAs[Real]("&1"))))
		}),
})}

// ArctanTendsToHalfPi — the arctangent of n tends to π/2 as n grows. Given
// ε > 0, the point x = π/2 − min(ε, π)/2 of ⟬−π/2, π/2⟭ lies within ε of
// π/2. Past an integer N above tan x, the tangent at arctan n is n ≥ tan x,
// so arctan n is at least x, the tangent rising strictly on ⟬−π/2, π/2⟭;
// and it stays below π/2.
var ArctanTendsToHalfPi = arctanTendsToHalfPiThm{family.Add(registry.ProofEntry{
	Name: "ArctanTendsToHalfPi",
	Key:  "prop_e9c6a9e1144ab124",
	Build: family.Theorem("(λn:num. arctan(&n)) ⟶ pi / &2",
		func(arg *Argument) {
			arg.Do(Unfold(real_sequences.RealConvergesToDef))
			eps := arg.FixAs[Real]("ε")
			pos := arg.Assume()
			pi := arg.TermAs[Real]("pi")
			x, near := arg.ObtainAs[Real](
				"π/2 − min(ε, π)/2 is a point of ⟬−π/2, π/2⟭ within ε of π/2",
				"∃x:real. -(pi / &2) < x ∧ x < pi / &2 ∧ pi / &2 - ε < x",
				Witness(arg.TermAs[Real]("pi / &2 - min(ε, pi) / &2")),
				ByArith(
					pos,
					real_trigonometry.PiBounds,
					real_sup_inf.MinLowerBound.At(eps, pi),
					real_sup_inf.LessThanMin.At(eps, pi, arg.TermAs[Real]("&0"))))
			N, above := arg.ObtainAs[Nat](
				"some integer N lies above tan x",
				"∃N:num. tan(x) ≤ &N",
				By(real_archimedean.ExistsNumAbove.At(arg.TermAs[Real]("tan(x)"))))
			arg.Take(N)
			arg.FixAs[Nat]("n")
			past := arg.Assume()
			nReal := arg.TermAs[Real]("&n")
			climbed := arg.Have(
				"tan(arctan n) = n ≥ N ≥ tan x and the tangent rises strictly, so arctan n is at least x",
				"x ≤ arctan(&n)",
				ByArith(
					past,
					above,
					near,
					ArctanBounds.At(nReal),
					TanArctan.At(nReal),
					TanStrictlyIncreasing.At(arg.TermAs[Real]("arctan(&n)"), x)))
			arg.Show(
				"so π/2 − ε < x ≤ arctan n < π/2",
				ByArith(near, climbed, ArctanBounds.At(nReal)))
		}),
})}

// CosArctanPositive — the cosine of arctan(y) is positive: the angle lies strictly between −π/2
// and π/2, where the cosine is positive.
var CosArctanPositive = cosArctanPositiveThm{family.Add(registry.ProofEntry{
	Name: "CosArctanPositive",
	Key:  "prop_cffab7050426e9af",
	Build: family.Theorem("∀y:real. &0 < cos(arctan(y))",
		func(a *Argument, y *Expr[Real]) {
			a.Show(
				"arctan(y) lies strictly between −π/2 and π/2, where the cosine is positive",
				By(ArctanBounds.At(y), real_trigonometry.CosPositiveHalfPi.At(a.TermAs[Real]("arctan(y)"))))
		}),
})}

// SinArctanCos — the sine of arctan(y) is y times its cosine: the tangent of arctan(y), the
// quotient of the two, is y, and the cosine is not zero.
var SinArctanCos = sinArctanCosThm{family.Add(registry.ProofEntry{
	Name: "SinArctanCos",
	Key:  "prop_8c707aaf11e27989",
	Build: family.Theorem("∀y:real. sin(arctan(y)) = y * cos(arctan(y))",
		func(a *Argument, y *Expr[Real]) {
			a.Show(
				"the tangent of arctan(y) is y, and its cosine is positive",
				ByArith(At(CosArctanPositive, y), TanArctan.At(y), RealTanDef.At(a.TermAs[Real]("arctan(y)"))))
		}),
})}

// CosArctan — the cosine of arctan(y) is 1/√(1 + y²). The cosine is positive
// (CosArctanPositive) and the sine is y times it (SinArctanCos), so sin² + cos² = 1 makes 1 + y²
// the square of the reciprocal of the cosine, whose positive square root that reciprocal is.
var CosArctan = cosArctanThm{family.Add(registry.ProofEntry{
	Name: "CosArctan",
	Key:  "prop_5daa845dc79e21d3",
	Build: family.Theorem("∀y:real. cos(arctan(y)) = &1 / real_sqrt(&1 + y ^ 2)",
		func(a *Argument, y *Expr[Real]) {
			angle := a.TermAs[Real]("arctan(y)")
			positive := At(CosArctanPositive, y)
			sine := At(SinArctanCos, y)
			square := a.Have(
				"by sin² + cos² = 1, 1 + y² is the square of the reciprocal of the cosine",
				"&1 + y ^ 2 = (&1 / cos(arctan(y))) ^ 2",
				ByArith(sine, positive, real_trigonometry.SinSquareAddCosSquare.At(angle)))
			a.Show(
				"that reciprocal is positive, so it is the square root of 1 + y²",
				ByArith(
					square,
					positive,
					real_sqrt.SqrtUnique.At(a.TermAs[Real]("&1 + y ^ 2"), a.TermAs[Real]("&1 / cos(arctan(y))"))))
		}),
})}

// SinArctan — the sine of arctan(y) is y/√(1 + y²): it is y times the cosine (SinArctanCos),
// which is 1/√(1 + y²) (CosArctan).
var SinArctan = sinArctanThm{family.Add(registry.ProofEntry{
	Name: "SinArctan",
	Key:  "prop_aacbb59647b3e459",
	Build: family.Theorem("∀y:real. sin(arctan(y)) = y / real_sqrt(&1 + y ^ 2)",
		func(a *Argument, y *Expr[Real]) {
			a.Show(
				"the sine is y times the cosine, and the cosine is 1/√(1 + y²)",
				ByArith(At(SinArctanCos, y), CosArctan.At(y)))
		}),
})}

// ArctanStrictlyIncreasing — arctan is strictly increasing. For x < y, arctan(y) < arctan(x) is
// ruled out by the tangent, strictly increasing between −π/2 and π/2, which would carry it to
// y < x; and arctan(x) = arctan(y) would give x = tan(arctan(x)) = tan(arctan(y)) = y. That
// leaves arctan(x) < arctan(y).
var ArctanStrictlyIncreasing = arctanStrictlyIncreasingThm{family.Add(registry.ProofEntry{
	Name: "ArctanStrictlyIncreasing",
	Key:  "prop_f4b4fa1d5b5e6c47",
	Build: family.Theorem(Statement{
		Binders:    "∀x y:real.",
		Hypotheses: []string{"x < y"},
		Conclusion: "arctan(x) < arctan(y)",
	}, func(a *Argument, x, y *Expr[Real], ordered Fact) {
		smaller := a.Have(
			"were arctan(y) below arctan(x), the tangent would carry the order of the two angles to y < x",
			"arctan(y) < arctan(x) ⇒ y < x",
			ByArith(
				ArctanBounds.At(x),
				ArctanBounds.At(y),
				TanArctan.At(x),
				TanArctan.At(y),
				TanStrictlyIncreasing.At(a.TermAs[Real]("arctan(y)"), a.TermAs[Real]("arctan(x)"))))
		equal := a.Have(
			"and were the two angles equal, x = tan(arctan(x)) = tan(arctan(y)) = y",
			"arctan(x) = arctan(y) ⇒ x = y",
			By(TanArctan.At(x), TanArctan.At(y)))
		a.Show(
			"x < y rules out both, which leaves arctan(x) < arctan(y)",
			ByArith(ordered, smaller, equal))
	}),
})}
