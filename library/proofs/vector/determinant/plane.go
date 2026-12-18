// plane.go — two by two determinants of real plane vectors, written out in
// coordinates: vectors any two of which are dependent share a nonzero
// perpendicular direction, and Cramer's rule solves two linear equations in
// two unknowns whose coefficients have a nonzero determinant.

package determinant

import (
	. "github.com/euc-ai/xugo/library/authoring"
	"github.com/euc-ai/xugo/library/registry"
)

// CommonPerpendicular — vectors of the plane any two of which are
// dependent share a nonzero perpendicular direction: a nonzero one among
// them, turned a quarter turn, is perpendicular to each of the others,
// and when all of them are zero every direction is.
var CommonPerpendicular = commonPerpendicularThm{family.Add(registry.ProofEntry{
	Name: "CommonPerpendicular",
	Key:  "prop_68ddfa8d7c3d8a0e",
	Build: family.Theorem(
		Statement{
			Binders: "∀R:set(num → real).",
			Hypotheses: []string{
				"∀a b:(num → real). a ∈ R ∧ b ∈ R ⇒ a(0) * b(1) - a(1) * b(0) = &0",
			},
			Conclusion: "∃p q:real. (p ≠ &0 ∨ q ≠ &0) ∧ (∀a:(num → real). a ∈ R ⇒ a(0) * p + a(1) * q = &0)",
		},
		func(a *Argument, R *Expr[Set[Fun[Nat, Real]]], dependent Fact) {
			a.Cases(a.TermAs[Bool]("∃c:(num → real). c ∈ R ∧ (c(0) ≠ &0 ∨ c(1) ≠ &0)"))
			a.When(
				"a nonzero vector c of R, turned a quarter turn, is perpendicular to all of R",
				func(b *Argument, someNonzero Fact) {
					c, nonzero := b.UnpackAs[Fun[Nat, Real]](someNonzero, "c")
					parts := b.Conjuncts(
						nonzero,
						"c lies in R",
						"c is not zero")
					b.Take(b.TermAs[Real]("-c(1)"))
					b.Take(b.TermAs[Real]("c(0)"))
					turned := b.Have(
						"the quarter turn of c is not zero",
						"-c(1) ≠ &0 ∨ c(0) ≠ &0",
						ByArith(parts[1]))
					perpendicular := b.Have(
						"each vector of R is dependent on c, so perpendicular to its quarter turn",
						"∀v:(num → real). v ∈ R ⇒ v(0) * (-c(1)) + v(1) * c(0) = &0",
						Derive(func(d *Argument) {
							v := d.FixAs[Fun[Nat, Real]]("v")
							vIn := d.Assume()
							d.Show(
								"the determinant of c and v vanishes",
								ByArith(GroupPremises(parts[0], vIn, dependent.At(c, v))))
						}))
					b.Show(
						"so the quarter turn of c is a common perpendicular",
						By(turned, perpendicular))
				})
			a.Otherwise(
				"every vector of R is zero, so the first coordinate direction is perpendicular to all of R",
				func(b *Argument, allZero Fact) {
					b.Take(b.TermAs[Real]("&1"))
					b.Take(b.TermAs[Real]("&0"))
					b.Show(
						"each vector of R has first coordinate zero",
						ByArith(allZero))
				})
		}),
})}

// PlaneCramer — Cramer's rule for two linear equations in two unknowns:
// when the determinant of the coefficients is not zero, each unknown is
// the determinant with its column replaced by the right sides, divided by
// the determinant of the coefficients.
var PlaneCramer = planeCramerThm{family.Add(registry.ProofEntry{
	Name: "PlaneCramer",
	Key:  "prop_c292f753c939ceb1",
	Build: family.Theorem(
		Statement{
			Binders: "∀a b x:(num → real). ∀c d:real.",
			Hypotheses: []string{
				"a(0) * x(0) + a(1) * x(1) = c",
				"b(0) * x(0) + b(1) * x(1) = d",
				"«det»(a, b) ≠ &0",
			},
			Conclusion: "x(0) = (c * b(1) - a(1) * d) / «det»(a, b) ∧ " +
				"x(1) = (a(0) * d - c * b(0)) / «det»(a, b)",
			Abbrev: Abbrev{
				{Name: "det", Text: "λa b:(num → real). a(0) * b(1) - a(1) * b(0)"},
			},
		},
		func(arg *Argument, a, b, x *Arrow[Nat, Real], c, d *Expr[Real], first, second, nonsingular Fact) {
			arg.Show(
				"clear the determinant from both quotients and substitute the two equations",
				ByArith(first, second, nonsingular))
		}),
})}
